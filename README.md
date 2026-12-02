# The seventeen-point case of Wiesner's powerset partition game

[中文证明](中文证明.md) · [English proof (PDF)](proof.pdf) · [LaTeX source](proof.tex) · [C++ verifier](verify.cpp) · [Certificate](certificate.txt)

## Problem Statement

Partition the nonempty subsets of a finite nonempty ground set into $m$ nonempty blocks. The first point is free. A block is active if one of its members meets the chosen set. A later move selects a point from a member of an active block that avoids the chosen set. Wiesner asks whether some terminal play activates at least $\lceil m/2\rceil$ blocks. [MathOverflow 455120](https://mathoverflow.net/questions/455120)

## Main Result

The conjecture holds for every block count on seventeen points. Together with the previous result, this covers ground sets of size one through seventeen. The certificate checks 2,290 types of three-terminal covers and 192,655 combinations with block counts after the capacity screen. [Sixteen-point proof and certificate](https://github.com/Thaumy810975/powerset-partition-game-sixteen/tree/a7d9e75bcbe29aef9646d616e8a734f0a9ccef9f)

## How to Verify

```sh
c++ -std=c++20 -O3 verify.cpp -o verify
./verify
```

Compare output with [certificate.txt](certificate.txt). The final line is `PASS: all remaining seventeen-point cases.` Build the English PDF with `tectonic proof.tex`.

## Proof Overview

Covering and intersection bounds treat covers by four or more terminals. In the three-terminal case, the verifier bounds the available move witnesses above and below. The new step uses the residual points after a long prefix to require certain counts of inactive blocks for each signature. Those counts reduce the maximum savings still available to active blocks, excluding residuals that cannot occur in a counterexample. [Brace and Daykin](https://doi.org/10.1017/S0004972700047067) · [Frankl and Tokushige](https://doi.org/10.1017/S0963548311000289)

## AI Assistance Disclosure

Zhang Weizhi (Capital Medical University) initiated and directed the investigation. OpenAI Codex developed the proof, adapted and ran the verifier, and drafted the materials. The proof and code are available for independent checking. Independent human review has not been recorded.

The code is under the [MIT License](LICENSE). The notes, PDF, and certificate are under [CC BY 4.0](LICENSE-CC-BY-4.0.txt).
