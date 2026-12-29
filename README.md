# Minimum decimal lunar squares with prescribed root counts (OEIS A202174), n = 1–2002

山下貴史（rosu） · 2026-12-13 · Version 1.0

## Result

For every n from 1 through 2002, row n of b202174.txt gives the least positive integer having exactly n distinct positive square roots in decimal lunar arithmetic. In particular, a(11) = 55555555555. This deposit makes no claim about higher indices, priority or peer review. The first ten values agree with the existing entry by N. J. A. Sloane. The table was computed for this project.

For example the eleven roots at n = 11 are 550555, 551555, 552555, 553555, 554555, 555055, 555155, 555255, 555355, 555455 and 555555. An independent direct enumeration of all positive roots below 10^8 reproduces rows 1–20. This suffices for those rows since a d-digit root has a (2d−1)-digit square and all twenty values have at most 15 digits.

## Verification argument

Number digits from zero at the units place. The digit at k of the square of x is the maximum of min(x_i,x_j) over i+j=k. For each threshold h from 9 down to 1, the positions S with x_i ≥ h produce exactly the sumset S+S at that threshold in the square. A chain of nested sets determines one root, since each digit counts the sets containing its position. A square is likewise recovered by adding the decimal weights of its threshold sets.

For a fixed output history store the number of root chains ending at each possible mask. Start with one empty chain. The entry for the next mask U sums all predecessor entries with S contained in U, including equality. Group U by U+U. Exclude the zero root at the end. Equal states have identical continuations, so for minimization one may keep the least accumulated weight per state. Counts saturate individually at 2003, since subsequent additions have nonnegative terms. Saturation of one entry does not discard the state.

The candidate table is checked separately for exact root counts. All entries lie below 112 × 10^28. Any smaller counterexample would have a root of at most 16 digits. A 16-digit root below the corresponding cutoff starts with 10 or 11. The square of any eligible root has leading digit at position 30 at most 1, so its layers at thresholds 2 through 9 contribute less than 10^30 in total. Window.lean and Endgame.lean justify the bounds. The verified search rules out a cheaper output with the requested multiplicity. Full.lean combines both checks in Moon.allMinima.

## Reproduction

Use an empty directory with Lean 4.36.0, leanc, Python 3 and a POSIX shell. Verify SHA256SUMS before building. Run:

    shasum -a 256 -c SHA256SUMS
    sh replay.sh full

The original full run used Linux CPU on Google Colab with 51 GB of available system RAM capacity. It completed in about 101 minutes. See verification.txt for a transcription of selected output. The exact historical C compiler version and library hashes were not captured. The generated Data.lean is included for comparison. The mathematical theorem concerns its list of integers. The file parser and conversion are separate from the theorem.

The proof relies on Lean's standard axioms and on three native_decide checks (tested, inside and finiteCheck). This requires trust in the compiler, runtime and build artifacts including libEnd.so. The final computation is not kernel-only. Supplement.lean independently proves the bound without axioms and tests a deliberately corrupted entry. It is supplementary and was checked separately. After the main build use:

    LEAN_PATH=. lean -s 65536 -t0 Supplement.lean

For the independent small-range cross-check:

    c++ -std=c++17 -O3 direct.cpp -o direct
    ./direct > direct-result.txt
    head -20 b202174.txt | cmp - direct-result.txt

AI assistance included Codex for development and verification and Claude Opus 5.5 for static review and the direct enumeration code. These checks do not constitute independent human peer review.

## References

- N. J. A. Sloane, OEIS A202174, https://oeis.org/A202174
- D. Applegate, M. LeBrun and N. J. A. Sloane, Dismal Arithmetic, Journal of Integer Sequences 14 (2011), Article 11.9.8, https://arxiv.org/abs/1107.1130

© 2026 山下貴史（rosu）. All rights reserved where applicable. No additional reuse license is granted.
