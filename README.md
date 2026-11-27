# Pure Lean 4 Collatz Dynamics & Terras Modular Descent Certificates

[![Pure Lean 4 CI](https://github.com)](https://github.com)
[![DOI](https://zenodo.org)](https://doi.org)
[![ORCID](https://shields.io)](https://orcid.org)

**Author:** Mohamed Ghali (`ORCID: 0009-0006-3364-5341`)  
**Software Priority Registration:** INPI e-Soleau Deposit No. `DSO2026046588` (France)

---

## Overview

This repository provides an **autonomous, zero-dependency formalization** (`0 Mathlib`, `0 sorryAx`) of the accelerated Terras Collatz map $T(n)$, its exact piecewise-affine linearity law modulo $2^m$, and executable kernel-checked modular descent certificates in **Pure Lean 4**.

Beyond pure number theory, this symbolic reachability engine establishes verified termination invariants for piecewise-affine bit-vector loops and arithmetic state machines.

---

## Formally Verified Theorems (`PureCollatz.lean`)

1. **`terrasStep_affine`:** Single-step affine decomposition modulo $2^{m+1}$:
   $$T(2^{m+1}q + r) = 2^m \cdot 3^{r \bmod 2} q + T(r).$$
2. **`terras_affine_linearity` (Terras Linearity Theorem):** Exact $m$-step affine law for all $m, q, r \in \mathbb{N}$:
   $$T^m(2^m q + r) = 3^{a(m,r)} q + T^m(r),$$
   where $a(m,r)$ counts odd steps along the $m$-step trajectory of $r$.
3. **`terras_class_strict_descent`:** Infinite congruence-class descent criterion: whenever $3^{a(m,r)} < 2^m$ and $T^m(r) \le r$, every integer $2^m q + r$ ($q \ge 1$) strictly decreases below its initial value within $m$ steps.
4. **`terras_universal_modular_descent`:** Executable bridge connecting the kernel-decidable predicate `isDescendingResidue m (n % 2^m)` to strict descent $T^m(n) < n$ for all $n \ge 2^m$.

---

## Kernel & Modular Coverage Benchmark (`BenchmarkCollatz.lean`)

* **Kernel-certified congruence class coverage (`decide`, `0` axioms):**
  * $m = 4$ ($16$ classes): **11 / 16** infinite residue classes certified descending (`collatz_mod16_coverage_certified`).
  * $m = 6$ ($64$ classes): **42 / 64** infinite residue classes certified descending (`collatz_mod64_coverage_certified`).
  * $m = 8, 10, 12$: **214 / 256** ($83.59\%$), **848 / 1024** ($82.81\%$), and **3302 / 4096** ($80.62\%$) infinite classes certified via `#eval`.
* **Instantaneous giant-integer termination proof (`giant_number_descent_certified`):**
  * Proves $T^4(2^{200} + 3) < 2^{200} + 3$ directly in the Lean 4 kernel without unrolling the $200$-bit integer.
