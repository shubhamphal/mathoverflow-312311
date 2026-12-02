module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Challenge: Periodic Syzygies of the Dual and Cosyzygies of an Algebra (MathOverflow 312311)

Statement module for the negative resolution of MathOverflow question 312311 (Mare, 2018) on
whether periodic syzygies of the dual `D(A) = Hom_K(A, K)` of a finite-dimensional `K`-algebra `A`
imply periodic cosyzygies of the left regular module `A` and equality of `K`-vector-space
dimensions when the period is `1`.
-/

@[expose] public section

namespace Mathoverflow312311

open CategoryTheory

universe u

/-- Left action of `A` on the `K`-linear dual `Hom_K(A, K)` induced by right multiplication. -/
def dualAction (K A : Type u) [Field K] [Ring A] [Algebra K A] :
    A →+* Module.End K (Module.Dual K A) where
  toFun a := (LinearMap.mulRight K a).dualMap
  map_one' := LinearMap.ext fun f => LinearMap.ext fun x => congrArg f (mul_one x)
  map_zero' := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f (mul_zero x)).trans (map_zero f)
  map_add' a b := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f (mul_add x a b)).trans (map_add f (x * a) (x * b))
  map_mul' a b := LinearMap.ext fun f => LinearMap.ext fun x =>
    congrArg f (mul_assoc x a b).symm

/-- The dual `D(A) = Hom_K(A, K)` viewed as a left `A`-module via `dualAction`. -/
def regularDual (K A : Type u) [Field K] [Ring A] [Algebra K A] :
    ModuleCat.{u} A :=
  @ModuleCat.of A _ (Module.Dual K A) _ (Module.compHom _ (dualAction K A))

/-- A morphism `f : P ⟶ M` of left `A`-modules is a projective cover if `P` is projective, `f` is
surjective, and `ker f` is superfluous in `P`. -/
def IsProjectiveCover {A : Type u} [Ring A] {P M : ModuleCat.{u} A}
    (f : P ⟶ M) : Prop :=
  Projective P ∧ Function.Surjective f.hom ∧
    ∀ S : Submodule A P, S ⊔ LinearMap.ker f.hom = ⊤ → S = ⊤

/-- A morphism `f : M ⟶ I` of left `A`-modules is an injective envelope if `I` is injective, `f`
is injective, and `range f` is essential in `I`. -/
def IsInjectiveEnvelope {A : Type u} [Ring A] {M I : ModuleCat.{u} A}
    (f : M ⟶ I) : Prop :=
  Injective I ∧ Function.Injective f.hom ∧
    ∀ S : Submodule A I, S ⊓ LinearMap.range f.hom = ⊥ → S = ⊥

/-- Inductive characterization of an `i`-th syzygy `Ω^i(M)` via iterated projective covers. -/
def IsSyzygy {A : Type u} [Ring A] :
    ℕ → ModuleCat.{u} A → ModuleCat.{u} A → Prop
  | 0, M, N => Nonempty (M ≅ N)
  | i + 1, M, N => ∃ (P : ModuleCat.{u} A) (f : P ⟶ M),
      IsProjectiveCover f ∧
        IsSyzygy i (ModuleCat.of A (LinearMap.ker f.hom)) N

/-- Inductive characterization of an `i`-th cosyzygy `Ω^{-i}(M)` via iterated injective
envelopes. -/
def IsCosyzygy {A : Type u} [Ring A] :
    ℕ → ModuleCat.{u} A → ModuleCat.{u} A → Prop
  | 0, M, N => Nonempty (M ≅ N)
  | i + 1, M, N => ∃ (I : ModuleCat.{u} A) (f : M ⟶ I),
      IsInjectiveEnvelope f ∧
        IsCosyzygy i (ModuleCat.of A (I ⧸ LinearMap.range f.hom)) N

/-- The `K`-vector-space dimension (`finrank`) of a left `A`-module via `algebraMap K A`. -/
noncomputable def vectorDimension (K A : Type u) [Field K] [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : ℕ :=
  @Module.finrank K M _ _ (Module.compHom M (algebraMap K A))


/-- **Five-dimensional counterexample over every field and for every period `k ≥ 1`.**
Over any field `K : Type u`, the `5`-dimensional radical-square-zero `K`-algebra `A₅(K)` admits a
`6`-dimensional module `U` that serves as `Ω^m(D(A₅(K)))` for every `m ≥ 1` (so
`Ω^1(D(A₅(K))) ≅ Ω^{1+k}(D(A₅(K)))` for all `k ≥ 1`), while `Ω^{-1}(A₅(K))` has dimension `7`
and `Ω^{-(1+k)}(A₅(K))` has dimension `6` for every `k ≥ 1`, preventing `Ω^{-1}(A₅(K))` and
`Ω^{-(1+k)}(A₅(K))` from ever being isomorphic. -/
theorem counterexample_all_periods (K : Type u) [Field K] :
    ∃ (A : Type u) (rA : Ring A) (aA : Algebra K A),
      @Module.Finite K A _ _ aA.toModule ∧
      @Module.finrank K A _ _ aA.toModule = 5 ∧
      (∃ U : @ModuleCat.{u} A rA,
        @vectorDimension K A _ rA aA U = 6 ∧
        ∀ m : ℕ, 1 ≤ m → @IsSyzygy A rA m (@regularDual K A _ rA aA) U) ∧
      (∀ k : ℕ, 1 ≤ k →
        (∃ P Q : @ModuleCat.{u} A rA,
          @IsCosyzygy A rA 1 (@ModuleCat.of A rA A rA.toAddCommGroup rA.toSemiring.toModule) P ∧
          @IsCosyzygy A rA (1 + k)
            (@ModuleCat.of A rA A rA.toAddCommGroup rA.toSemiring.toModule) Q ∧
          @vectorDimension K A _ rA aA P = 7 ∧
          @vectorDimension K A _ rA aA Q = 6) ∧
        ∀ P Q : @ModuleCat.{u} A rA,
          @IsCosyzygy A rA 1 (@ModuleCat.of A rA A rA.toAddCommGroup rA.toSemiring.toModule) P →
          @IsCosyzygy A rA (1 + k)
            (@ModuleCat.of A rA A rA.toAddCommGroup rA.toSemiring.toModule) Q →
          ¬ Nonempty (P ≅ Q)) := by
  sorry

/-- **Six-dimensional counterexample to dimension equality for every index `i ≥ 1`.**
Over any field `K : Type u`, the `6`-dimensional radical-square-zero `K`-algebra `A₆(K)` satisfies
both `Ω^i(D(A₆(K))) ≅ Ω^{i+1}(D(A₆(K)))` and `Ω^{-i}(A₆(K)) ≅ Ω^{-(i+1)}(A₆(K))` simultaneously
for every `i ≥ 1`, yet `dim_K Ω^{-i}(A₆(K)) = 4 ≠ 6 = dim_K Ω^i(D(A₆(K)))`. -/
theorem counterexample_dimension_all_indices (K : Type u) [Field K] :
    ∃ (A : Type u) (rA : Ring A) (aA : Algebra K A),
      @Module.Finite K A _ _ aA.toModule ∧
      @Module.finrank K A _ _ aA.toModule = 6 ∧
      (∃ U P : @ModuleCat.{u} A rA,
        @vectorDimension K A _ rA aA U = 6 ∧
        @vectorDimension K A _ rA aA P = 4 ∧
        (∀ i : ℕ, 1 ≤ i → @IsSyzygy A rA i (@regularDual K A _ rA aA) U) ∧
        (∀ i : ℕ, 1 ≤ i →
          @IsCosyzygy A rA i (@ModuleCat.of A rA A rA.toAddCommGroup rA.toSemiring.toModule) P)) ∧
      ∀ (i : ℕ), 1 ≤ i → ∀ U P : @ModuleCat.{u} A rA,
        @IsSyzygy A rA i (@regularDual K A _ rA aA) U →
        @IsCosyzygy A rA i (@ModuleCat.of A rA A rA.toAddCommGroup rA.toSemiring.toModule) P →
        @vectorDimension K A _ rA aA P ≠ @vectorDimension K A _ rA aA U := by
  sorry

/-- **Negative resolution of MathOverflow 312311.** Periodic syzygies of `D(A)` do not imply
periodic cosyzygies of `A` (nor equality of `K`-vector-space dimensions when `k = 1`) for
finite-dimensional `K`-algebras `A`. -/
theorem not_mathoverflow_312311 :
    ¬ (∀ (K A : Type u) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
        ∀ (i k : ℕ), 1 ≤ i → 1 ≤ k →
          ∀ U V : ModuleCat.{u} A,
            IsSyzygy i (regularDual K A) U →
            IsSyzygy (i + k) (regularDual K A) V → Nonempty (U ≅ V) →
              ∃ P Q : ModuleCat.{u} A,
                IsCosyzygy i (ModuleCat.of A A) P ∧
                IsCosyzygy (i + k) (ModuleCat.of A A) Q ∧ Nonempty (P ≅ Q) ∧
                (k = 1 → vectorDimension K A P = vectorDimension K A U)) := by
  sorry

end Mathoverflow312311

end
