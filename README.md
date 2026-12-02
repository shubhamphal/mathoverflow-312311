# Asymmetry Between Periodic Syzygies of the Dual and Cosyzygies of a Finite-Dimensional Algebra (MathOverflow 312311)

Unconditional, universe-polymorphic Lean 4 negative resolution of all three questions of
MathOverflow question 312311 (Mare, *"Question on syzygies"*,
[mathoverflow.net/questions/312311](https://mathoverflow.net/questions/312311), October 8, 2018),
together with a standalone AMS LaTeX paper.

## Main Results

For a finite-dimensional algebra `A` over a field `K` (in an arbitrary universe `u`), let
`D(A) = Hom_K(A, K)` (`Mathoverflow312311.regularDual`) be the left `A`-module induced by right
multiplication (`dualAction`), and denote by `Ω^i(M)` (`IsSyzygy`) and `Ω^{-i}(M)` (`IsCosyzygy`)
the `i`-th syzygy and `i`-th cosyzygy defined via iterated projective covers (`IsProjectiveCover`,
with superfluous kernels) and injective envelopes (`IsInjectiveEnvelope`, with essential images).
From a self-contained closed-form syzygy and cosyzygy calculus for basic split radical-square-zero
quiver algebras `A_K(Q)`, we prove:

1. **`Mathoverflow312311.counterexample_all_periods`**: For every field `K : Type u`, there exists a
   5-dimensional connected basic split radical-square-zero `K`-algebra `A₅(K)` (of strictly minimal
   dimension) whose regular dual has a 6-dimensional stationary syzygy `Ω^m(D(A₅(K))) ≅ S₀^6` for
   all `m ≥ 1` (so `Ω^1(D(A₅(K))) ≅ Ω^{1+k}(D(A₅(K)))` for every `k ≥ 1`), whereas
   `Ω^{-1}(A₅(K)) ≅ S₀^2 ⊕ S₁^5` has dimension `7` and `Ω^{-(1+k)}(A₅(K)) ≅ S₀^2 ⊕ S₁^4` has
   dimension `6` for every `k ≥ 1`, so `Ω^{-1}(A₅(K)) ≇ Ω^{-(1+k)}(A₅(K))` for all `k ≥ 1`.
2. **`Mathoverflow312311.counterexample_dimension_all_indices`**: For every field `K : Type u`,
   there exists a 6-dimensional connected basic split radical-square-zero `K`-algebra `A₆(K)` such
   that for every index `i ≥ 1`, both `Ω^i(D(A₆(K))) ≅ S₀^2 ⊕ S₁^2 ⊕ S₂^2` and
   `Ω^{-i}(A₆(K)) ≅ S₂^4` are simultaneously periodic of period `1`, yet
   `dim_K Ω^{-i}(A₆(K)) = 4 ≠ 6 = dim_K Ω^i(D(A₆(K)))` (`vectorDimension`).
3. **`Mathoverflow312311.not_mathoverflow_312311`**: Unconditional disproof of MathOverflow question
   312311 in every universe `u`.

All exported theorems depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero `decide` or
`native_decide`, zero `maxHeartbeats` overrides) over eighteen Mathlib imports.

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (147 lines).
- `Solution.lean` — re-exports `Mathoverflow312311` for mechanical verification by `lake comparator`.
- `Mathoverflow312311.lean` — complete self-contained Lean 4 formalization (2,225 lines).
- `paper/mathoverflow_312311.tex`, `paper/mathoverflow_312311.pdf` — standalone 11-page AMS LaTeX
  paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (3 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
