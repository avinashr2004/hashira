// --- Step 1: Helper function to parse a string value from any base into a BigInt ---
// This function correctly handles alphanumeric digits for bases up to 36.
function parseBigInt(value, base) {
    const digits = '0123456789abcdefghijklmnopqrstuvwxyz';
    let result = 0n;
    const baseBigInt = BigInt(base);

    for (let i = 0; i < value.length; i++) {
        const char = value[i].toLowerCase();
        const digitIndex = digits.indexOf(char);
        
        if (digitIndex < 0 || digitIndex >= base) {
            throw new Error(`Invalid digit '${char}' for base ${base}`);
        }
        
        const digit = BigInt(digitIndex);
        result = result * baseBigInt + digit;
    }
    return result;
}

// --- Step 2: Lagrange Interpolation to find P(x) given a set of points ---
/**
 * Lagrange Interpolation Formula:
 * P(x) = sum(j=0 to k-1) [ y_j * product(m=0 to k-1, m!=j) (x - x_m)/(x_j - x_m) ]
 * 
 * For our Shamir's Secret Sharing scheme:
 * - P(0) is the secret we're trying to recover
 * - The polynomial P must be of degree (k-1) to require k points
 * - All arithmetic is in a finite field (integers modulo a prime), so division must be exact
 */
function lagrangeInterpolate(points, k, x_to_find) {
    let result = 0n;

    for (let j = 0; j < k; j++) {
        const xj = points[j].x;
        const yj = points[j].y;
        
        let numerator = 1n;
        let denominator = 1n;

        for (let m = 0; m < k; m++) {
            if (j === m) continue;
            const xm = points[m].x;
            numerator *= (x_to_find - xm);
            denominator *= (xj - xm);
        }

        // With BigInts, division must be exact (integer division)
        // If not exact, these points don't form a valid polynomial in our field
        if ((yj * numerator) % denominator !== 0n) {
             throw new Error("Inconsistent points lead to non-integer interpolation.");
        }
        const term = yj * numerator / denominator;
        result += term;
    }
    return result;
}

// --- Helper function to get all combinations ---
// This generates all possible groups of 'k' points from the list.
// Optimized version to avoid unnecessary recursion and array spread operations
function* getCombinations(arr, k) {
    if (k > arr.length || k <= 0) return;
    if (k === arr.length) {
        yield [...arr]; // Return a copy to avoid mutation issues
        return;
    }
    if (k === 1) {
        for (const item of arr) {
            yield [item];
        }
        return;
    }

    // Iterative combination generation using indices
    // This is more efficient for larger sets
    const indices = Array(k).fill(0).map((_, i) => i);
    const n = arr.length;
    
    while (true) {
        // Yield current combination
        yield indices.map(i => arr[i]);
        
        // Find the rightmost index that can be incremented
        let i = k - 1;
        while (i >= 0 && indices[i] === n - k + i) {
            i--;
        }
        
        // If no such index exists, we're done
        if (i < 0) break;
        
        // Increment the index and reset all to the right
        indices[i]++;
        for (let j = i + 1; j < k; j++) {
            indices[j] = indices[j-1] + 1;
        }
    }
}


// --- Step 3: Main function to find the secret AND the wrong points ---
/**
 * This function:
 * 1. Parses the input data from JSON
 * 2. Uses a "majority voting" approach to find the most likely secret
 * 3. Identifies which points don't match the consensus polynomial
 * 
 * The approach is robust to errors since it tries all possible subsets of k points
 * and finds the most common result. In Shamir's scheme with degree k-1 polynomials,
 * if we have n points with up to (n-k) incorrect points, we can still recover the secret.
 */
function solveAndFindErrors(inputJson) {
    // Parse the input JSON
    let data;
    try {
        data = JSON.parse(inputJson);
    } catch (e) {
        console.error("Error parsing JSON input:", e.message);
        return;
    }
    
    // Extract metadata from the JSON
    const n = data.keys.n;
    const k = data.keys.k;

    // Validate that we have enough points to proceed
    if (Object.keys(data).length - 1 < k) {
        console.error(`Not enough points to solve: need at least ${k}, but only have ${Object.keys(data).length - 1}`);
        return;
    }

    // Parse each point from the JSON
    const points = [];
    for (const key in data) {
        if (key === 'keys') continue;
        try {
            const x = BigInt(key);
            const y_info = data[key];
            const base = parseInt(y_info.base, 10);
            
            // Validate the base
            if (isNaN(base) || base < 2 || base > 36) {
                console.error(`Invalid base ${y_info.base} for point ${key}`);
                continue;
            }
            
            const y = parseBigInt(y_info.value, base);
            points.push({ x, y, originalKey: key });
        } catch (e) {
            console.error(`Error parsing point ${key}: ${e.message}`);
        }
    }
    
    console.log(`Successfully parsed ${points.length} points.`);
    console.log(`n=${n}, k=${k}`);

    // If we don't have enough valid points after parsing, abort
    if (points.length < k) {
        console.error(`Not enough valid points after parsing: need ${k}, but only have ${points.length}`);
        return;
    }

    // Use a Map to count the occurrences of each calculated secret
    const secretCounts = new Map();
    
    // Iterate through all combinations of k points and "vote" for a secret
    let combinationsCount = 0;
    for (const combo of getCombinations(points, k)) {
        combinationsCount++;
        try {
            const secret = lagrangeInterpolate(combo, k, 0n);
            secretCounts.set(secret, (secretCounts.get(secret) || 0) + 1);
        } catch (e) {
            // Inconsistent points will throw an error, which we safely ignore.
            // This is part of the logic to filter out bad combinations.
        }
    }
    
    // Find the most frequently calculated secret (the consensus)
    let maxCount = 0;
    let correctSecret = null;
    for (const [secret, count] of secretCounts.entries()) {
        if (count > maxCount) {
            maxCount = count;
            correctSecret = secret;
        }
    }
    
    // If no valid secrets were found, abort
    if (correctSecret === null) {
        console.error("Could not determine a consistent secret from any combination of points.");
        return;
    }
    
    // Find a "golden set" of points that we know are correct
    let goodBasisPoints = null;
    for (const combo of getCombinations(points, k)) {
       try {
            if (lagrangeInterpolate(combo, k, 0n) === correctSecret) {
                goodBasisPoints = combo;
                break;
            }
       } catch (e) {
           // Ignore combinations that fail
       }
    }

    if (!goodBasisPoints) {
        console.error("Could not determine a consistent set of points.");
        return;
    }

    // Identify the incorrect points by checking all original points against the golden set
    const wrongPoints = [];
    for (const point of points) {
        try {
            const expectedY = lagrangeInterpolate(goodBasisPoints, k, point.x);
            if (expectedY !== point.y) {
                wrongPoints.push(point);
            }
        } catch (e) {
            console.error(`Error checking point ${point.originalKey}: ${e.message}`);
        }
    }

    // --- Print the final results ---
    console.log("\n--- COMPUTATION COMPLETE ---");
    console.log(`The calculated secret (P(0)) is:`);
    console.log(correctSecret.toString());
    
    console.log(`\nWrong Data Set Points:`);
    if (wrongPoints.length === 0) {
        console.log("None. All points were consistent.");
    } else {
        wrongPoints.forEach(p => {
             console.log(`Point (x=${p.originalKey}) is wrong.`);
        });
    }
}


// --- Main Execution Logic ---

/**
 * This program implements Shamir's Secret Sharing Scheme with error detection.
 * 
 * The scheme works as follows:
 * 1. A secret is shared among n participants
 * 2. At least k shares are needed to reconstruct the secret
 * 3. The shares are created using a polynomial P(x) of degree k-1
 * 4. Each participant gets a point (x, P(x))
 * 5. The secret is P(0)
 * 
 * This program handles:
 * - Shares encoded in different number bases
 * - Detection and identification of incorrect shares
 * - Recovery of the correct secret even in the presence of some incorrect shares
 */

// The test cases are stored inside the code as strings
const testCase1_JSON = `{
    "keys": { "n": 4, "k": 3 },
    "1": { "base": "10", "value": "4" },
    "2": { "base": "2", "value": "111" },
    "3": { "base": "10", "value": "12" },
    "6": { "base": "4", "value": "213" }
}`;

const testCase2_JSON = `{
    "keys": { "n": 10, "k": 7 },
    "1": { "base": "6", "value": "13444211440455345511" },
    "2": { "base": "15", "value": "aed7015a346d635" },
    "3": { "base": "15", "value": "6aeeb69631c227c" },
    "4": { "base": "16", "value": "e1b5e05623d881f" },
    "5": { "base": "8", "value": "316034514573652620673" },
    "6": { "base": "3", "value": "2122212201122002221120200210011020220200" },
    "7": { "base": "3", "value": "20120221122211000100210021102001201112121" },
    "8": { "base": "6", "value": "20220554335330240002224253" },
    "9": { "base": "12", "value": "45153788322a1255483" },
    "10": { "base": "7", "value": "1101613130313526312514143" }
}`;

// Function to handle file input if provided
function processInput(input) {
    if (typeof input === 'string') {
        // If input is a string, assume it's already a JSON string
        return solveAndFindErrors(input);
    }
    else {
        console.error("Invalid input format. Please provide a JSON string.");
    }
}

// Main execution
console.log("--- Solving Test Case 1 ---");
processInput(testCase1_JSON);
console.log("\n=============================\n");
console.log("--- Solving Test Case 2 ---");
processInput(testCase2_JSON);

// Export functions for testing or module usage
if (typeof module !== 'undefined' && module.exports) {
    module.exports = {
        parseBigInt,
        lagrangeInterpolate,
        getCombinations,
        solveAndFindErrors,
        processInput
    };
}

