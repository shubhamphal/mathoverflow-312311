module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# MathOverflow 312311: Periodic Syzygies of the Dual and Cosyzygies of an Algebra

For a finite-dimensional algebra `A` over a field `K`, let `D(A) = Hom_K(A, K)` be the left
`A`-module induced by right multiplication on `A`, let `Ω^i(D(A))` denote the `i`-th syzygy of
`D(A)` formed via projective covers, and let `Ω^{-i}(A)` denote the `i`-th cosyzygy of the left
regular module `A` formed via injective envelopes. MathOverflow question 312311 (asked by Mare)
poses three questions:

1. If `Ω^i(D(A)) ≅ Ω^{i+1}(D(A))` for some `i ≥ 1`, must `Ω^{-i}(A) ≅ Ω^{-(i+1)}(A)`?
2. When `Ω^{-i}(A) ≅ Ω^{-(i+1)}(A)` also holds, must `Ω^{-i}(A)` and `Ω^i(D(A))` have the same
   `K`-vector-space dimension?
3. More generally, if `Ω^i(D(A)) ≅ Ω^{i+k}(D(A))` for some `i ≥ 1` and `k ≥ 1`, must
   `Ω^{-i}(A) ≅ Ω^{-(i+k)}(A)`?

We develop a self-contained syzygy and cosyzygy calculus for basic split radical-square-zero
quiver algebras `KQ / J^2` over an arbitrary universe-polymorphic field `K : Type u`, and resolve
all three questions in the negative over every field `K`:

* `Mathoverflow312311.counterexample_all_periods`: for every field `K : Type u`, there exists a
  `5`-dimensional connected basic radical-square-zero `K`-algebra `A₅(K)` (with two vertices, one
  loop at vertex `0`, and two parallel arrows from `1` to `0`) such that `Ω^m(D(A₅(K))) ≅ S₀^6`
  (dimension `6`) for every `m ≥ 1` — so `Ω^1(D(A₅(K))) ≅ Ω^{1+k}(D(A₅(K)))` for every `k ≥ 1` —
  whereas `Ω^{-1}(A₅(K)) ≅ S₀^2 ⊕ S₁^5` has dimension `7` and `Ω^{-(1+k)}(A₅(K)) ≅ S₀^2 ⊕ S₁^4`
  has dimension `6`, so `Ω^{-1}(A₅(K))` and `Ω^{-(1+k)}(A₅(K))` are never isomorphic.
* `Mathoverflow312311.counterexample_dimension_all_indices`: for every field `K : Type u`, there
  exists a `6`-dimensional connected basic radical-square-zero `K`-algebra `A₆(K)` (with three
  vertices, a loop at vertex `2`, and one arrow each from `2` to `0` and from `2` to `1`) such
  that for every `i ≥ 1`, both `Ω^i(D(A₆(K))) ≅ Ω^{i+1}(D(A₆(K)))` (each isomorphic to
  `S₀^2 ⊕ S₁^2 ⊕ S₂^2`, of dimension `6`) and `Ω^{-i}(A₆(K)) ≅ Ω^{-(i+1)}(A₆(K))` (each
  isomorphic to `S₂^4`, of dimension `4`) hold simultaneously, yet
  `dim_K Ω^{-i}(A₆(K)) = 4 ≠ 6 = dim_K Ω^i(D(A₆(K)))`.
* `Mathoverflow312311.not_mathoverflow_312311`: refutation of the primary and generalized
  statements in every universe `u` (instantiating `K = ULift.{u} ℚ`, `i = 1`, `k = 1`).
-/

namespace Mathoverflow312311

open CategoryTheory

universe u

@[expose] public section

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

end

section GeneralHomological

/-! ### Section 1: General properties of projective covers, injective envelopes, and `D(A)` -/

private lemma projective_self (A : Type u) [Ring A] :
    Projective (ModuleCat.of A A) := by
  refine ⟨fun {E X} f e he => ?_⟩
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective e).mp he (f.hom 1)
  refine ⟨ModuleCat.ofHom
    { toFun := fun a => a • y
      map_add' := fun a b => add_smul a b y
      map_smul' := fun a b => mul_smul a b y },
    ModuleCat.hom_ext <| LinearMap.ext fun a => ?_⟩
  change e.hom (a • y) = f.hom a
  rw [map_smul, hy, ← map_smul, smul_eq_mul, mul_one]

private lemma projective_of_retract {A : Type u} [Ring A] {P Q : Type u}
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (hQ : Projective (ModuleCat.of A Q))
    (incl : P →ₗ[A] Q) (proj : Q →ₗ[A] P) (hpi : ∀ p, proj (incl p) = p) :
    Projective (ModuleCat.of A P) := by
  refine ⟨fun {E X} f e he => ?_⟩
  obtain ⟨g, hg⟩ := @Projective.factors _ _ _ hQ _ _ (ModuleCat.ofHom proj ≫ f) e he
  refine ⟨ModuleCat.ofHom incl ≫ g, ?_⟩
  rw [Category.assoc, hg, ← Category.assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
  change f.hom (proj (incl p)) = f.hom p
  rw [hpi]

private lemma projective_pi {A : Type u} [Ring A] {ι : Type} [Finite ι]
    (P : ι → Type u) [∀ j, AddCommGroup (P j)] [∀ j, Module A (P j)]
    (hP : ∀ j, Projective (ModuleCat.of A (P j))) :
    Projective (ModuleCat.of A (∀ j, P j)) := by
  cases nonempty_fintype ι
  classical
  refine ⟨fun {E X} f e he => ?_⟩
  have hfac : ∀ j, ∃ g : ModuleCat.of A (P j) ⟶ E,
      g ≫ e = ModuleCat.ofHom (LinearMap.single A P j) ≫ f :=
    fun j => @Projective.factors _ _ _ (hP j) _ _ _ e he
  choose g hg using hfac
  refine ⟨ModuleCat.ofHom
    { toFun := fun q => ∑ j, (g j).hom (q j)
      map_add' := fun q₁ q₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a q => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] },
    ModuleCat.hom_ext <| LinearMap.ext fun q => ?_⟩
  change e.hom (∑ j, (g j).hom (q j)) = f.hom q
  rw [map_sum]
  have hterm : ∀ j, e.hom ((g j).hom (q j)) = f.hom (Pi.single j (q j)) := fun j =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hg j)) (q j)
  simp_rw [hterm, ← map_sum, Finset.univ_sum_single]

private lemma exists_linear_retraction (K : Type u) [Field K] {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (fn : X → Y) (hinj : Function.Injective fn)
    (hadd : ∀ x₁ x₂, fn (x₁ + x₂) = fn x₁ + fn x₂)
    (hsmul : ∀ (c : K) (x : X), fn (c • x) = c • fn x) :
    ∃ ret : Y → X, (∀ x, ret (fn x) = x) ∧
      (∀ y₁ y₂, ret (y₁ + y₂) = ret y₁ + ret y₂) ∧
      (∀ (c : K) (y : Y), ret (c • y) = c • ret y) := by
  let fK : X →ₗ[K] Y :=
    { toFun := fn
      map_add' := hadd
      map_smul' := hsmul }
  obtain ⟨ret, hret⟩ := fK.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨ret, fun x => LinearMap.congr_fun hret x, map_add ret, fun c y => ret.map_smul c y⟩

private lemma finrank_eq_of_bijection (K : Type u) [Field K] {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (toF : X → Y) (invF : Y → X)
    (hadd : ∀ x₁ x₂, toF (x₁ + x₂) = toF x₁ + toF x₂)
    (hsmul : ∀ (c : K) (x : X), toF (c • x) = c • toF x)
    (hleft : ∀ x, invF (toF x) = x) (hright : ∀ y, toF (invF y) = y) :
    Module.finrank K X = Module.finrank K Y :=
  LinearEquiv.finrank_eq
    { toFun := toF
      map_add' := hadd
      map_smul' := hsmul
      invFun := invF
      left_inv := hleft
      right_inv := hright }

private lemma injective_regularDual (K A : Type u) [Field K] [Ring A] [Algebra K A] :
    Injective (regularDual K A) := by
  refine ⟨fun {X Y} g f hf => ?_⟩
  have hfinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
  obtain ⟨ret, hret_apply, hret_add, hret_smul⟩ :=
    @exists_linear_retraction K _ X Y _ _
      (Module.compHom X (algebraMap K A)) (Module.compHom Y (algebraMap K A))
      f.hom hfinj (map_add f.hom) (fun c x => f.hom.map_smul (algebraMap K A c) x)
  let toD : ↥(regularDual K A) → Module.Dual K A := fun φ => φ
  let ev : ↥(regularDual K A) → A → K := fun φ a => (toD φ) a
  have hev_smul : ∀ (a b : A) (φ : regularDual K A), ev (a • φ) b = ev φ (b * a) :=
    fun _ _ _ => rfl
  let ψ : Y → K := fun y => ev (g.hom (ret y)) 1
  have hψ_add : ∀ y₁ y₂ : Y, ψ (y₁ + y₂) = ψ y₁ + ψ y₂ := fun y₁ y₂ => by
    dsimp only [ψ, ev]
    rw [hret_add, map_add]
    rfl
  have hψ_smul : ∀ (c : K) (y : Y), ψ (algebraMap K A c • y) = c * ψ y := fun c y => by
    dsimp only [ψ]
    have hrs : ret (algebraMap K A c • y) = algebraMap K A c • ret y := hret_smul c y
    rw [hrs, map_smul, hev_smul, one_mul, Algebra.algebraMap_eq_smul_one]
    exact (toD (g.hom (ret y))).map_smul c 1
  let hMap : Y → regularDual K A := fun y =>
    ({ toFun := fun a => ψ (a • y)
       map_add' := fun a₁ a₂ => by rw [add_smul, hψ_add]
       map_smul' := fun c a => by
         change ψ ((c • a) • y) = c * ψ (a • y)
         rw [Algebra.smul_def, mul_smul, hψ_smul] } : Module.Dual K A)
  let hLin : @LinearMap A A _ _ (RingHom.id A) Y (regularDual K A) _ _ _
      (regularDual K A).isModule :=
    @LinearMap.mk A A _ _ (RingHom.id A) Y (regularDual K A) _ _ _
      (regularDual K A).isModule
      { toFun := hMap
        map_add' := fun y₁ y₂ => LinearMap.ext fun a => by
          change ψ (a • (y₁ + y₂)) = ψ (a • y₁) + ψ (a • y₂)
          rw [smul_add, hψ_add] }
      (fun b y => LinearMap.ext fun a => by
        change ψ (a • (b • y)) = ψ ((a * b) • y)
        rw [mul_smul])
  refine ⟨ModuleCat.ofHom (X := Y) (Y := regularDual K A) hLin,
    ModuleCat.hom_ext <| LinearMap.ext fun x => LinearMap.ext fun a => ?_⟩
  change ψ (a • f.hom x) = ev (g.hom x) a
  rw [← map_smul]; dsimp only [ψ]; rw [hret_apply]
  rw [map_smul, hev_smul, one_mul]

private lemma injective_pi {A : Type u} [Ring A] {ι : Type}
    (I : ι → Type u) [∀ j, AddCommGroup (I j)] [∀ j, Module A (I j)]
    (hI : ∀ j, Injective (ModuleCat.of A (I j))) :
    Injective (ModuleCat.of A (∀ j, I j)) := by
  refine ⟨fun {X Y} g f hf => ?_⟩
  have hfac : ∀ j, ∃ h : Y ⟶ ModuleCat.of A (I j),
      f ≫ h = g ≫ ModuleCat.ofHom (LinearMap.proj j) :=
    fun j => @Injective.factors _ _ _ (hI j) _ _ _ f hf
  choose h hh using hfac
  refine ⟨ModuleCat.ofHom
    { toFun := fun y j => (h j).hom y
      map_add' := fun y₁ y₂ => funext fun j => map_add (h j).hom y₁ y₂
      map_smul' := fun a y => funext fun j => map_smul (h j).hom a y },
    ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun j =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hh j)) x⟩

/-! #### Uniqueness of syzygies and cosyzygies up to isomorphism -/

private lemma ker_iso_of_isProjectiveCover {A : Type u} [Ring A]
    {P₁ P₂ M : ModuleCat.{u} A} {f₁ : P₁ ⟶ M} {f₂ : P₂ ⟶ M}
    (hf₁ : IsProjectiveCover f₁) (hf₂ : IsProjectiveCover f₂) :
    Nonempty (ModuleCat.of A (LinearMap.ker f₁.hom) ≅
      ModuleCat.of A (LinearMap.ker f₂.hom)) := by
  have hepi₂ : Epi f₂ := (ModuleCat.epi_iff_surjective f₂).mpr hf₂.2.1
  obtain ⟨g, hg⟩ := @Projective.factors _ _ _ hf₁.1 _ _ f₁ f₂ hepi₂
  have hcomp : ∀ x : P₁, f₂.hom (g.hom x) = f₁.hom x :=
    fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) x
  have hrg : LinearMap.range g.hom ⊔ LinearMap.ker f₂.hom = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := hf₁.2.1 (f₂.hom y)
    refine Submodule.mem_sup.mpr ⟨g.hom x, ⟨x, rfl⟩, y - g.hom x, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, hcomp, hx, sub_self]
  have hgsurj : Function.Surjective g.hom :=
    LinearMap.range_eq_top.mp (hf₂.2.2 _ hrg)
  have hepig : Epi g := (ModuleCat.epi_iff_surjective g).mpr hgsurj
  obtain ⟨s, hs⟩ := @Projective.factors _ _ _ hf₂.1 _ _ (𝟙 P₂) g hepig
  have hsg : ∀ y : P₂, g.hom (s.hom y) = y :=
    fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) y
  have hrs : LinearMap.range s.hom ⊔ LinearMap.ker f₁.hom = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine Submodule.mem_sup.mpr
      ⟨s.hom (g.hom x), ⟨g.hom x, rfl⟩, x - s.hom (g.hom x), ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, ← hcomp (s.hom (g.hom x)), hsg (g.hom x), hcomp x, sub_self]
  have hssurj : Function.Surjective s.hom :=
    LinearMap.range_eq_top.mp (hf₁.2.2 _ hrs)
  have hginj : Function.Injective g.hom := by
    intro x₁ x₂ hx
    obtain ⟨y₁, rfl⟩ := hssurj x₁
    obtain ⟨y₂, rfl⟩ := hssurj x₂
    rw [hsg y₁, hsg y₂] at hx
    rw [hx]
  let e : LinearMap.ker f₁.hom ≃ₗ[A] LinearMap.ker f₂.hom :=
    { toFun := fun x => ⟨g.hom x.1, by rw [LinearMap.mem_ker, hcomp]; exact x.2⟩
      map_add' := fun x₁ x₂ => Subtype.ext (map_add g.hom x₁.1 x₂.1)
      map_smul' := fun a x => Subtype.ext (map_smul g.hom a x.1)
      invFun := fun y => ⟨s.hom y.1, by rw [LinearMap.mem_ker, ← hcomp, hsg y.1]; exact y.2⟩
      left_inv := fun x => Subtype.ext (hginj (hsg (g.hom x.1)))
      right_inv := fun y => Subtype.ext (hsg y.1) }
  exact ⟨e.toModuleIso⟩

private lemma coker_iso_of_isInjectiveEnvelope {A : Type u} [Ring A]
    {M I₁ I₂ : ModuleCat.{u} A} {f₁ : M ⟶ I₁} {f₂ : M ⟶ I₂}
    (hf₁ : IsInjectiveEnvelope f₁) (hf₂ : IsInjectiveEnvelope f₂) :
    Nonempty (ModuleCat.of A (I₁ ⧸ LinearMap.range f₁.hom) ≅
      ModuleCat.of A (I₂ ⧸ LinearMap.range f₂.hom)) := by
  have hmono₁ : Mono f₁ := (ModuleCat.mono_iff_injective f₁).mpr hf₁.2.1
  obtain ⟨g, hg⟩ := @Injective.factors _ _ _ hf₂.1 _ _ f₂ f₁ hmono₁
  have hcomp : ∀ m : M, g.hom (f₁.hom m) = f₂.hom m :=
    fun m => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) m
  have hkg : LinearMap.ker g.hom ⊓ LinearMap.range f₁.hom = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hxk, m, rfl⟩
    change g.hom (f₁.hom m) = 0 at hxk
    rw [hcomp] at hxk
    rw [hf₂.2.1 (hxk.trans (map_zero f₂.hom).symm), map_zero]
    exact Submodule.zero_mem ⊥
  have hginj : Function.Injective g.hom :=
    LinearMap.ker_eq_bot.mp (hf₁.2.2 _ hkg)
  have hmonog : Mono g := (ModuleCat.mono_iff_injective g).mpr hginj
  obtain ⟨r, hr⟩ := @Injective.factors _ _ _ hf₁.1 _ _ (𝟙 I₁) g hmonog
  have hrg : ∀ x : I₁, r.hom (g.hom x) = x :=
    fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) x
  have hkr : LinearMap.ker r.hom ⊓ LinearMap.range f₂.hom = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hyk, m, rfl⟩
    change r.hom (f₂.hom m) = 0 at hyk
    rw [← hcomp, hrg] at hyk
    rw [hf₁.2.1 (hyk.trans (map_zero f₁.hom).symm), map_zero]
    exact Submodule.zero_mem ⊥
  have hrinj : Function.Injective r.hom :=
    LinearMap.ker_eq_bot.mp (hf₂.2.2 _ hkr)
  have hgsurj : Function.Surjective g.hom := fun y => ⟨r.hom y, hrinj (hrg (r.hom y))⟩
  let e : I₁ ≃ₗ[A] I₂ := LinearEquiv.ofBijective g.hom ⟨hginj, hgsurj⟩
  have hmap : (LinearMap.range f₁.hom).map (e : I₁ →ₗ[A] I₂) = LinearMap.range f₂.hom := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, (hcomp m).symm⟩
    · rintro ⟨m, rfl⟩; exact ⟨f₁.hom m, ⟨m, rfl⟩, hcomp m⟩
  exact ⟨(Submodule.Quotient.equiv _ _ e hmap).toModuleIso⟩

private lemma isSyzygy_congr_left {A : Type u} [Ring A] :
    ∀ {m : ℕ} {M₁ M₂ N : ModuleCat.{u} A}, (M₁ ≅ M₂) → IsSyzygy m M₁ N → IsSyzygy m M₂ N
  | 0, _, _, _, e, ⟨h⟩ => ⟨e.symm ≪≫ h⟩
  | _ + 1, _, _, _, e, ⟨P, f, hf, hrest⟩ => by
      have hker : LinearMap.ker (f ≫ e.hom).hom = LinearMap.ker f.hom := by
        ext p
        simp only [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.comp_apply]
        refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
        have h0 : e.inv.hom (e.hom.hom (f.hom p)) = 0 := by rw [h, map_zero]
        have hid : e.inv.hom (e.hom.hom (f.hom p)) = f.hom p :=
          LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) (f.hom p)
        exact hid.symm.trans h0
      refine ⟨P, f ≫ e.hom, ⟨hf.1, (ModuleCat.epi_iff_surjective _).mp ?_, ?_⟩, ?_⟩
      · have : Epi f := (ModuleCat.epi_iff_surjective f).mpr hf.2.1
        exact epi_comp f e.hom
      · simpa only [hker] using hf.2.2
      · exact isSyzygy_congr_left (LinearEquiv.ofEq _ _ hker.symm).toModuleIso hrest

private lemma isSyzygy_congr_right {A : Type u} [Ring A] :
    ∀ {m : ℕ} {M N₁ N₂ : ModuleCat.{u} A}, IsSyzygy m M N₁ → (N₁ ≅ N₂) → IsSyzygy m M N₂
  | 0, _, _, _, ⟨h⟩, e => ⟨h ≪≫ e⟩
  | _ + 1, _, _, _, ⟨P, f, hf, hrest⟩, e => ⟨P, f, hf, isSyzygy_congr_right hrest e⟩

private lemma isSyzygy_trans {A : Type u} [Ring A] :
    ∀ {m n : ℕ} {M L N : ModuleCat.{u} A},
      IsSyzygy m M L → IsSyzygy n L N → IsSyzygy (m + n) M N
  | 0, _, _, _, _, ⟨e⟩, h₂ => by
      simpa only [Nat.zero_add] using isSyzygy_congr_left e.symm h₂
  | m + 1, n, _, _, _, ⟨P, f, hf, h₁⟩, h₂ => by
      rw [Nat.succ_add]
      exact ⟨P, f, hf, isSyzygy_trans h₁ h₂⟩

private lemma isSyzygy_unique {A : Type u} [Ring A] :
    ∀ {m : ℕ} {M N₁ N₂ : ModuleCat.{u} A},
      IsSyzygy m M N₁ → IsSyzygy m M N₂ → Nonempty (N₁ ≅ N₂)
  | 0, _, _, _, ⟨e₁⟩, ⟨e₂⟩ => ⟨e₁.symm ≪≫ e₂⟩
  | _ + 1, _, _, _, ⟨_, _, hf₁, h₁⟩, ⟨_, _, hf₂, h₂⟩ => by
      obtain ⟨e⟩ := ker_iso_of_isProjectiveCover hf₁ hf₂
      exact isSyzygy_unique (isSyzygy_congr_left e h₁) h₂

private lemma isCosyzygy_congr_left {A : Type u} [Ring A] :
    ∀ {m : ℕ} {M₁ M₂ N : ModuleCat.{u} A}, (M₁ ≅ M₂) → IsCosyzygy m M₁ N → IsCosyzygy m M₂ N
  | 0, _, _, _, e, ⟨h⟩ => ⟨e.symm ≪≫ h⟩
  | _ + 1, _, _, _, e, ⟨I, f, hf, hrest⟩ => by
      have hrng : LinearMap.range (e.inv ≫ f).hom = LinearMap.range f.hom := by
        ext y
        simp only [LinearMap.mem_range, ModuleCat.hom_comp, LinearMap.comp_apply]
        refine ⟨fun ⟨x, hx⟩ => ⟨e.inv.hom x, hx⟩, fun ⟨x, hx⟩ => ⟨e.hom.hom x, ?_⟩⟩
        simpa only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id,
          ModuleCat.hom_id, LinearMap.id_apply] using hx
      refine ⟨I, e.inv ≫ f, ⟨hf.1, (ModuleCat.mono_iff_injective _).mp ?_, ?_⟩, ?_⟩
      · have : Mono f := (ModuleCat.mono_iff_injective f).mpr hf.2.1
        exact mono_comp e.inv f
      · simpa only [hrng] using hf.2.2
      · exact isCosyzygy_congr_left
          (Submodule.quotEquivOfEq _ _ hrng.symm).toModuleIso hrest

private lemma isCosyzygy_congr_right {A : Type u} [Ring A] :
    ∀ {m : ℕ} {M N₁ N₂ : ModuleCat.{u} A}, IsCosyzygy m M N₁ → (N₁ ≅ N₂) → IsCosyzygy m M N₂
  | 0, _, _, _, ⟨h⟩, e => ⟨h ≪≫ e⟩
  | _ + 1, _, _, _, ⟨I, f, hf, hrest⟩, e => ⟨I, f, hf, isCosyzygy_congr_right hrest e⟩

private lemma isCosyzygy_trans {A : Type u} [Ring A] :
    ∀ {m n : ℕ} {M L N : ModuleCat.{u} A},
      IsCosyzygy m M L → IsCosyzygy n L N → IsCosyzygy (m + n) M N
  | 0, _, _, _, _, ⟨e⟩, h₂ => by
      simpa only [Nat.zero_add] using isCosyzygy_congr_left e.symm h₂
  | m + 1, n, _, _, _, ⟨I, f, hf, h₁⟩, h₂ => by
      rw [Nat.succ_add]
      exact ⟨I, f, hf, isCosyzygy_trans h₁ h₂⟩

private lemma isCosyzygy_unique {A : Type u} [Ring A] :
    ∀ {m : ℕ} {M N₁ N₂ : ModuleCat.{u} A},
      IsCosyzygy m M N₁ → IsCosyzygy m M N₂ → Nonempty (N₁ ≅ N₂)
  | 0, _, _, _, ⟨e₁⟩, ⟨e₂⟩ => ⟨e₁.symm ≪≫ e₂⟩
  | _ + 1, _, _, _, ⟨_, _, hf₁, h₁⟩, ⟨_, _, hf₂, h₂⟩ => by
      obtain ⟨e⟩ := coker_iso_of_isInjectiveEnvelope hf₁ hf₂
      exact isCosyzygy_unique (isCosyzygy_congr_left e h₁) h₂

private lemma vectorDimension_eq_of_iso {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {M N : ModuleCat.{u} A} (e : M ≅ N) :
    vectorDimension K A M = vectorDimension K A N :=
  @finrank_eq_of_bijection K _ M N _ _
    (Module.compHom M (algebraMap K A)) (Module.compHom N (algebraMap K A))
    e.hom.hom e.inv.hom (map_add e.hom.hom)
    (fun c x => e.hom.hom.map_smul (algebraMap K A c) x)
    (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x)
    (fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) y)

/-! #### Finite products of projective covers and injective envelopes -/

private def piMap {A : Type u} [Ring A] {ι : Type}
    {X Y : ι → Type u} [∀ j, AddCommGroup (X j)] [∀ j, Module A (X j)]
    [∀ j, AddCommGroup (Y j)] [∀ j, Module A (Y j)]
    (f : ∀ j, X j →ₗ[A] Y j) : (∀ j, X j) →ₗ[A] (∀ j, Y j) where
  toFun x j := f j (x j)
  map_add' x₁ x₂ := funext fun j => map_add (f j) (x₁ j) (x₂ j)
  map_smul' a x := funext fun j => map_smul (f j) a (x j)

private lemma isProjectiveCover_pi {A : Type u} [Ring A] {ι : Type} [Finite ι]
    {P M : ι → Type u} [∀ j, AddCommGroup (P j)] [∀ j, Module A (P j)]
    [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    (f : ∀ j, P j →ₗ[A] M j)
    (hf : ∀ j, IsProjectiveCover (ModuleCat.ofHom (f j))) :
    IsProjectiveCover (ModuleCat.ofHom (piMap f)) := by
  cases nonempty_fintype ι
  classical
  refine ⟨projective_pi P (fun j => (hf j).1), ?_, ?_⟩
  · intro m
    choose p hp using fun j => (hf j).2.1 (m j)
    exact ⟨p, funext hp⟩
  · intro S hS
    let Ksub : Finset ι → Submodule A (∀ j, P j) := fun s =>
      { carrier := {q | (∀ j, q j ∈ LinearMap.ker (f j)) ∧ ∀ j, j ∉ s → q j = 0}
        add_mem' := fun {a b} ha hb =>
          ⟨fun j => Submodule.add_mem _ (ha.1 j) (hb.1 j),
            fun j hj => by simp only [Pi.add_apply, ha.2 j hj, hb.2 j hj, add_zero]⟩
        zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ _ => rfl⟩
        smul_mem' := fun r {a} ha =>
          ⟨fun j => Submodule.smul_mem _ r (ha.1 j),
            fun j hj => by simp only [Pi.smul_apply, ha.2 j hj, smul_zero]⟩ }
    have hpeel : ∀ s : Finset ι, S ⊔ Ksub s = ⊤ → S = ⊤ := by
      refine Finset.induction ?_ ?_
      · intro h0
        have hbot : Ksub ∅ = ⊥ := by
          rw [eq_bot_iff]
          intro q hq
          exact (Submodule.mem_bot A).mpr (funext fun j => hq.2 j (Finset.notMem_empty j))
        simpa only [hbot, sup_bot_eq] using h0
      · intro j₀ s _ ih htop
        apply ih
        let S' : Submodule A (∀ j, P j) := S ⊔ Ksub s
        have hupd : ∀ b : ∀ j, P j, b ∈ Ksub (insert j₀ s) → Function.update b j₀ 0 ∈ Ksub s := by
          intro b hb
          refine ⟨fun j => ?_, fun j hj => ?_⟩
          · by_cases h : j = j₀
            · subst h; simp only [Function.update_self, Submodule.zero_mem]
            · simp only [Function.update_of_ne h]; exact hb.1 j
          · by_cases h : j = j₀
            · subst h; simp only [Function.update_self]
            · simp only [Function.update_of_ne h]
              exact hb.2 j fun hm => (Finset.mem_insert.mp hm).elim h hj
        have hcomap : S'.comap (LinearMap.single A P j₀) ⊔ LinearMap.ker (f j₀) = ⊤ := by
          rw [eq_top_iff]
          intro p _
          have hmem : Pi.single j₀ p ∈ S ⊔ Ksub (insert j₀ s) := htop.symm ▸ Submodule.mem_top
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
          let b' : ∀ j, P j := Function.update b j₀ 0
          have hsing : Pi.single j₀ (p - b j₀) = a + b' := by
            ext j
            have hj := congrFun hab j
            by_cases h : j = j₀
            · subst h
              simp only [Pi.add_apply, Pi.single_eq_same, b', Function.update_self,
                add_zero] at hj ⊢
              exact (eq_sub_of_add_eq hj).symm
            · simp only [Pi.add_apply, Pi.single_eq_of_ne h, b', Function.update_of_ne h] at hj ⊢
              exact hj.symm
          refine Submodule.mem_sup.mpr ⟨p - b j₀, ?_, b j₀, hb.1 j₀, sub_add_cancel _ _⟩
          change Pi.single j₀ (p - b j₀) ∈ S'
          rw [hsing]
          exact Submodule.add_mem S' (Submodule.mem_sup_left ha)
            (Submodule.mem_sup_right (hupd b hb))
        have hfull : S'.comap (LinearMap.single A P j₀) = ⊤ := (hf j₀).2.2 _ hcomap
        rw [eq_top_iff]
        intro q _
        have hmem : q ∈ S ⊔ Ksub (insert j₀ s) := htop.symm ▸ Submodule.mem_top
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hmem
        let b' : ∀ j, P j := Function.update b j₀ 0
        have hbj₀ : Pi.single j₀ (b j₀) ∈ S' :=
          show b j₀ ∈ S'.comap (LinearMap.single A P j₀) from hfull.symm ▸ Submodule.mem_top
        have hdecomp : b = b' + Pi.single j₀ (b j₀) := by
          ext j
          by_cases h : j = j₀
          · subst h; simp only [Pi.add_apply, b', Function.update_self, Pi.single_eq_same, zero_add]
          · simp only [Pi.add_apply, b', Function.update_of_ne h, Pi.single_eq_of_ne h, add_zero]
        rw [hdecomp]
        exact Submodule.add_mem S' (Submodule.mem_sup_left ha)
          (Submodule.add_mem S' (Submodule.mem_sup_right (hupd b hb)) hbj₀)
    apply hpeel Finset.univ
    have huniv : Ksub Finset.univ = LinearMap.ker (ModuleCat.ofHom (piMap f)).hom := by
      ext q
      exact ⟨fun h => LinearMap.mem_ker.mpr (funext fun j => h.1 j),
        fun h => ⟨fun j => congrFun (LinearMap.mem_ker.mp h) j,
          fun j hj => (hj (Finset.mem_univ j)).elim⟩⟩
    rw [huniv]
    exact hS

private lemma isSyzygy_one_pi {A : Type u} [Ring A] {ι : Type} [Finite ι]
    {M N : ι → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module A (N j)]
    (h : ∀ j, IsSyzygy 1 (ModuleCat.of A (M j)) (ModuleCat.of A (N j))) :
    IsSyzygy 1 (ModuleCat.of A (∀ j, M j)) (ModuleCat.of A (∀ j, N j)) := by
  choose P f hf hiso using h
  have hne : ∀ j, Nonempty (ModuleCat.of A (LinearMap.ker (f j).hom) ≅ ModuleCat.of A (N j)) :=
    hiso
  let e : ∀ j, ModuleCat.of A (LinearMap.ker (f j).hom) ≅ ModuleCat.of A (N j) :=
    fun j => Classical.choice (hne j)
  refine ⟨ModuleCat.of A (∀ j, P j), ModuleCat.ofHom (piMap fun j => (f j).hom),
    isProjectiveCover_pi _ hf, ⟨?_⟩⟩
  let eKer : LinearMap.ker (piMap fun j => (f j).hom) ≃ₗ[A] (∀ j, N j) :=
    { toFun := fun q j => (e j).hom.hom ⟨q.1 j, congrFun q.2 j⟩
      map_add' := fun q₁ q₂ => funext fun j =>
        (e j).hom.hom.map_add ⟨q₁.1 j, congrFun q₁.2 j⟩ ⟨q₂.1 j, congrFun q₂.2 j⟩
      map_smul' := fun a q => funext fun j => (e j).hom.hom.map_smul a ⟨q.1 j, congrFun q.2 j⟩
      invFun := fun n => ⟨fun j => ((e j).inv.hom (n j)).1,
        funext fun j => ((e j).inv.hom (n j)).2⟩
      left_inv := fun q => Subtype.ext <| funext fun j =>
        congrArg Subtype.val
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e j).hom_inv_id)
            ⟨q.1 j, congrFun q.2 j⟩)
      right_inv := fun n => funext fun j =>
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e j).inv_hom_id) (n j) }
  exact eKer.toModuleIso

private lemma isInjectiveEnvelope_pi {A : Type u} [Ring A] {ι : Type} [Finite ι]
    {M I : ι → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    [∀ j, AddCommGroup (I j)] [∀ j, Module A (I j)]
    (f : ∀ j, M j →ₗ[A] I j)
    (hf : ∀ j, IsInjectiveEnvelope (ModuleCat.ofHom (f j))) :
    IsInjectiveEnvelope (ModuleCat.ofHom (piMap f)) := by
  cases nonempty_fintype ι
  classical
  refine ⟨injective_pi I (fun j => (hf j).1), ?_, ?_⟩
  · intro m₁ m₂ hm
    exact funext fun j => (hf j).2.1 (congrFun hm j)
  · intro S hS
    let Rsub : Finset ι → Submodule A (∀ j, I j) := fun s =>
      { carrier := {w | ∀ j, j ∉ s → w j ∈ LinearMap.range (f j)}
        add_mem' := fun {a b} ha hb j hj => Submodule.add_mem _ (ha j hj) (hb j hj)
        zero_mem' := fun _ _ => Submodule.zero_mem _
        smul_mem' := fun r {a} ha j hj => Submodule.smul_mem _ r (ha j hj) }
    have hpeel : ∀ s : Finset ι, S ⊓ Rsub s = ⊥ := by
      refine Finset.induction ?_ ?_
      · have hempty : Rsub ∅ = LinearMap.range (ModuleCat.ofHom (piMap f)).hom := by
          ext w
          refine ⟨fun h => ?_, fun ⟨m, hm⟩ j _ => ⟨m j, congrFun hm j⟩⟩
          choose m hm using fun j => h j (Finset.notMem_empty j)
          exact ⟨m, funext hm⟩
        rw [hempty]
        exact hS
      · intro j₀ s _ ih
        let S' : Submodule A (∀ j, I j) := S ⊓ Rsub (insert j₀ s)
        have hproj : S'.map (LinearMap.proj j₀) ⊓ LinearMap.range (f j₀) = ⊥ := by
          rw [eq_bot_iff]
          rintro _ ⟨⟨w, ⟨hwS, hwR⟩, rfl⟩, hwj₀⟩
          have hmem : w ∈ S ⊓ Rsub s := by
            refine ⟨hwS, fun j hj => ?_⟩
            by_cases h : j = j₀
            · subst h; exact hwj₀
            · exact hwR j fun hm => (Finset.mem_insert.mp hm).elim h hj
          have hw0 : w = 0 := (Submodule.mem_bot A).mp (ih ▸ hmem)
          rw [hw0]
          exact Submodule.zero_mem ⊥
        have hmap0 : S'.map (LinearMap.proj j₀) = ⊥ := (hf j₀).2.2 _ hproj
        rw [eq_bot_iff]
        rintro w ⟨hwS, hwR⟩
        have hwj₀ : w j₀ = 0 :=
          (Submodule.mem_bot A).mp (hmap0 ▸ Submodule.mem_map_of_mem (f := LinearMap.proj j₀)
            (show w ∈ S' from ⟨hwS, hwR⟩))
        have hmem : w ∈ S ⊓ Rsub s := by
          refine ⟨hwS, fun j hj => ?_⟩
          by_cases h : j = j₀
          · subst h; rw [hwj₀]; exact Submodule.zero_mem _
          · exact hwR j fun hm => (Finset.mem_insert.mp hm).elim h hj
        exact ih ▸ hmem
    have huniv : Rsub Finset.univ = ⊤ :=
      eq_top_iff.mpr fun _ _ j hj => (hj (Finset.mem_univ j)).elim
    simpa only [huniv, inf_top_eq] using hpeel Finset.univ

private lemma isCosyzygy_one_pi {A : Type u} [Ring A] {ι : Type} [Finite ι]
    {M N : ι → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module A (N j)]
    (h : ∀ j, IsCosyzygy 1 (ModuleCat.of A (M j)) (ModuleCat.of A (N j))) :
    IsCosyzygy 1 (ModuleCat.of A (∀ j, M j)) (ModuleCat.of A (∀ j, N j)) := by
  choose I f hf hiso using h
  have hne : ∀ j,
      Nonempty (ModuleCat.of A (I j ⧸ LinearMap.range (f j).hom) ≅ ModuleCat.of A (N j)) := hiso
  let e : ∀ j, ModuleCat.of A (I j ⧸ LinearMap.range (f j).hom) ≅ ModuleCat.of A (N j) :=
    fun j => Classical.choice (hne j)
  refine ⟨ModuleCat.of A (∀ j, I j), ModuleCat.ofHom (piMap fun j => (f j).hom),
    isInjectiveEnvelope_pi _ hf, ⟨?_⟩⟩
  let qMap : (∀ j, I j) →ₗ[A] (∀ j, N j) :=
    { toFun := fun w j => (e j).hom.hom (Submodule.Quotient.mk (w j))
      map_add' := fun w₁ w₂ => funext fun j =>
        (e j).hom.hom.map_add (Submodule.Quotient.mk (w₁ j)) (Submodule.Quotient.mk (w₂ j))
      map_smul' := fun a w => funext fun j =>
        (e j).hom.hom.map_smul a (Submodule.Quotient.mk (w j)) }
  have hqsurj : Function.Surjective qMap := by
    intro n
    choose w hw using fun j => Submodule.Quotient.mk_surjective _ ((e j).inv.hom (n j))
    refine ⟨w, funext fun j => ?_⟩
    change (e j).hom.hom (Submodule.Quotient.mk (w j)) = n j
    rw [hw]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e j).inv_hom_id) (n j)
  have hqker : LinearMap.ker qMap = LinearMap.range (piMap fun j => (f j).hom) := by
    ext w
    constructor
    · intro hw
      have hcoord : ∀ j, w j ∈ LinearMap.range (f j).hom := fun j => by
        have hj : (e j).hom.hom (Submodule.Quotient.mk (w j)) = 0 := congrFun hw j
        have hmk : (Submodule.Quotient.mk (w j) : I j ⧸ LinearMap.range (f j).hom) = 0 := by
          have h0 : (e j).inv.hom ((e j).hom.hom (Submodule.Quotient.mk (w j))) = 0 := by
            rw [hj, map_zero]
          have hid := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e j).hom_inv_id)
            (Submodule.Quotient.mk (w j))
          exact hid.symm.trans h0
        exact (Submodule.Quotient.mk_eq_zero _).mp hmk
      choose m hm using hcoord
      exact ⟨m, funext hm⟩
    · rintro ⟨m, rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun j => ?_)
      change (e j).hom.hom (Submodule.Quotient.mk ((f j).hom (m j))) = 0
      have hmem : (f j).hom (m j) ∈ LinearMap.range (f j).hom := ⟨m j, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
  exact ((Submodule.quotEquivOfEq _ _ hqker.symm).trans
    (qMap.quotKerEquivOfSurjective hqsurj)).toModuleIso

end GeneralHomological

section RadicalSquareZero

/-! ### Section 2: Syzygy and cosyzygy calculus for basic radical-square-zero quiver algebras -/

/-- A finite quiver with vertex type `V`, arrow type `Arr`, and source/target maps `src`, `tgt`. -/
private structure FinQuiv where
  V : Type
  Arr : Type
  instFV : Fintype V
  instDV : DecidableEq V
  instFA : Fintype Arr
  instDA : DecidableEq Arr
  src : Arr → V
  tgt : Arr → V

private instance (Q : FinQuiv) : Fintype Q.V := Q.instFV
private instance (Q : FinQuiv) : DecidableEq Q.V := Q.instDV
private instance (Q : FinQuiv) : Fintype Q.Arr := Q.instFA
private instance (Q : FinQuiv) : DecidableEq Q.Arr := Q.instDA

/-- Outgoing arrows from vertex `u`. -/
private abbrev OutArr (Q : FinQuiv) (u : Q.V) : Type := {e : Q.Arr // Q.src e = u}

/-- Incoming arrows to vertex `v`. -/
private abbrev InArr (Q : FinQuiv) (v : Q.V) : Type := {e : Q.Arr // Q.tgt e = v}

/-- The radical-square-zero path algebra `KQ / J^2` over `K : Type u`, represented on the basis of
vertex idempotents `e_v` and arrows `α_e` (with `e_{tgt e} * α_e * e_{src e} = α_e` and all
products of two arrows zero). -/
private structure RSZ (K : Type u) (Q : FinQuiv) : Type u where
  vx : Q.V → K
  ar : Q.Arr → K

namespace RSZ

variable {K : Type u} [Field K] {Q : FinQuiv}

omit [Field K] in
private lemma ext {a b : RSZ K Q} (h₁ : a.vx = b.vx) (h₂ : a.ar = b.ar) : a = b := by
  cases a; cases b; congr

private instance instRing : Ring (RSZ K Q) where
  zero := ⟨0, 0⟩
  one := ⟨fun _ => 1, 0⟩
  add a b := ⟨a.vx + b.vx, a.ar + b.ar⟩
  neg a := ⟨-a.vx, -a.ar⟩
  sub a b := ⟨a.vx - b.vx, a.ar - b.ar⟩
  nsmul n a := ⟨n • a.vx, n • a.ar⟩
  zsmul n a := ⟨n • a.vx, n • a.ar⟩
  mul a b := ⟨fun v => a.vx v * b.vx v,
    fun e => a.vx (Q.tgt e) * b.ar e + a.ar e * b.vx (Q.src e)⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n a := ext (succ_nsmul a.vx n) (succ_nsmul a.ar n)
  zsmul_zero' _ := ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.vx) (SubNegMonoid.zsmul_succ' n a.ar)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.vx) (SubNegMonoid.zsmul_neg' n a.ar)
  one_mul a := ext (funext fun v => one_mul (a.vx v))
    (funext fun e => by change 1 * a.ar e + 0 * a.vx (Q.src e) = a.ar e; ring)
  mul_one a := ext (funext fun v => mul_one (a.vx v))
    (funext fun e => by change a.vx (Q.tgt e) * 0 + a.ar e * 1 = a.ar e; ring)
  zero_mul a := ext (funext fun v => zero_mul (a.vx v))
    (funext fun e => by change 0 * a.ar e + 0 * a.vx (Q.src e) = 0; ring)
  mul_zero a := ext (funext fun v => mul_zero (a.vx v))
    (funext fun e => by change a.vx (Q.tgt e) * 0 + a.ar e * 0 = 0; ring)
  mul_assoc a b c := ext (funext fun v => mul_assoc (a.vx v) (b.vx v) (c.vx v))
    (funext fun e => by
      change (a.vx (Q.tgt e) * b.vx (Q.tgt e)) * c.ar e +
          (a.vx (Q.tgt e) * b.ar e + a.ar e * b.vx (Q.src e)) * c.vx (Q.src e) =
        a.vx (Q.tgt e) * (b.vx (Q.tgt e) * c.ar e + b.ar e * c.vx (Q.src e)) +
          a.ar e * (b.vx (Q.src e) * c.vx (Q.src e))
      ring)
  left_distrib a b c := ext (funext fun v => mul_add (a.vx v) (b.vx v) (c.vx v))
    (funext fun e => by
      change a.vx (Q.tgt e) * (b.ar e + c.ar e) + a.ar e * (b.vx (Q.src e) + c.vx (Q.src e)) =
        (a.vx (Q.tgt e) * b.ar e + a.ar e * b.vx (Q.src e)) +
          (a.vx (Q.tgt e) * c.ar e + a.ar e * c.vx (Q.src e))
      ring)
  right_distrib a b c := ext (funext fun v => add_mul (a.vx v) (b.vx v) (c.vx v))
    (funext fun e => by
      change (a.vx (Q.tgt e) + b.vx (Q.tgt e)) * c.ar e +
          (a.ar e + b.ar e) * c.vx (Q.src e) =
        (a.vx (Q.tgt e) * c.ar e + a.ar e * c.vx (Q.src e)) +
          (b.vx (Q.tgt e) * c.ar e + b.ar e * c.vx (Q.src e))
      ring)

private instance instAlgebra : Algebra K (RSZ K Q) where
  smul c a := ⟨c • a.vx, c • a.ar⟩
  algebraMap :=
    { toFun := fun c => ⟨fun _ => c, 0⟩
      map_one' := rfl
      map_mul' := fun c₁ c₂ => ext rfl (funext fun _ => by
        change (0 : K) = c₁ * 0 + 0 * c₂; ring)
      map_zero' := rfl
      map_add' := fun _ _ => ext rfl (funext fun _ => (add_zero 0).symm) }
  commutes' c a := ext (funext fun v => mul_comm c (a.vx v))
    (funext fun e => by
      change c * a.ar e + 0 * a.vx (Q.src e) = a.vx (Q.tgt e) * 0 + a.ar e * c
      ring)
  smul_def' c a := ext rfl (funext fun e => by
    change c * a.ar e = c * a.ar e + 0 * a.vx (Q.src e)
    ring)

private def basisEquiv (K : Type u) [Field K] (Q : FinQuiv) :
    RSZ K Q ≃ₗ[K] (Q.V ⊕ Q.Arr → K) where
  toFun a := Sum.elim a.vx a.ar
  map_add' _ _ := funext fun s => by cases s <;> rfl
  map_smul' _ _ := funext fun s => by cases s <;> rfl
  invFun f := ⟨f ∘ Sum.inl, f ∘ Sum.inr⟩
  left_inv _ := ext rfl rfl
  right_inv f := funext fun s => by cases s <;> rfl

private instance instModuleFinite : Module.Finite K (RSZ K Q) :=
  Module.Finite.equiv (basisEquiv K Q).symm

private lemma finrank_eq (K : Type u) [Field K] (Q : FinQuiv) :
    Module.finrank K (RSZ K Q) = Fintype.card Q.V + Fintype.card Q.Arr := by
  rw [(basisEquiv K Q).finrank_eq, Module.finrank_pi, Fintype.card_sum]

/-! #### Simple, projective, and injective left `RSZ K Q`-modules -/

/-- The `1`-dimensional simple left module `S_v` at vertex `v`. -/
private structure Simp (K : Type u) (Q : FinQuiv) (v : Q.V) : Type u where
  val : K

private instance instAddCommGroupSimp (v : Q.V) : AddCommGroup (Simp K Q v) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg Simp.mk (add_assoc _ _ _)
  zero_add _ := congrArg Simp.mk (zero_add _)
  add_zero _ := congrArg Simp.mk (add_zero _)
  add_comm _ _ := congrArg Simp.mk (add_comm _ _)
  neg_add_cancel _ := congrArg Simp.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg Simp.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg Simp.mk (zero_smul _ _)
  nsmul_succ n x := congrArg Simp.mk (succ_nsmul x.val n)
  zsmul_zero' _ := congrArg Simp.mk (zero_smul _ _)
  zsmul_succ' n x := congrArg Simp.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg Simp.mk (SubNegMonoid.zsmul_neg' n x.val)

private instance instModuleSimp (v : Q.V) : Module (RSZ K Q) (Simp K Q v) where
  smul a x := ⟨a.vx v * x.val⟩
  one_smul x := congrArg Simp.mk (one_mul x.val)
  mul_smul a b x := congrArg Simp.mk (mul_assoc (a.vx v) (b.vx v) x.val)
  smul_zero a := congrArg Simp.mk (mul_zero (a.vx v))
  smul_add a x y := congrArg Simp.mk (mul_add (a.vx v) x.val y.val)
  add_smul a b x := congrArg Simp.mk (add_mul (a.vx v) (b.vx v) x.val)
  zero_smul x := congrArg Simp.mk (zero_mul x.val)

/-- A finite direct sum of simple modules indexed by `w : α → Q.V`. -/
private abbrev Fam (K : Type u) (Q : FinQuiv) {α : Type} (w : α → Q.V) : Type u :=
  ∀ a : α, Simp K Q (w a)

/-- The standard multiplicity-indexed semisimple module `⨁_v S_v^{m v}`. -/
private abbrev SS (K : Type u) (Q : FinQuiv) (m : Q.V → ℕ) : Type u :=
  Fam K Q (α := Σ v : Q.V, Fin (m v)) Sigma.fst

private lemma vectorDimension_fam {α : Type} [Fintype α] (w : α → Q.V) :
    vectorDimension K (RSZ K Q) (ModuleCat.of (RSZ K Q) (Fam K Q w)) = Fintype.card α :=
  (@finrank_eq_of_bijection K _ (Fam K Q w) (α → K) _ _
    (Module.compHom (Fam K Q w) (algebraMap K (RSZ K Q))) inferInstance
    (fun s a => (s a).val) (fun f a => ⟨f a⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans
    (Module.finrank_pi K)

private lemma vectorDimension_ss (m : Q.V → ℕ) :
    vectorDimension K (RSZ K Q) (ModuleCat.of (RSZ K Q) (SS K Q m)) = ∑ v : Q.V, m v := by
  simp only [SS, vectorDimension_fam, Fintype.card_sigma, Fintype.card_fin]

private noncomputable def famIsoOfCard {α β : Type} [Fintype α] [Fintype β]
    {w₁ : α → Q.V} {w₂ : β → Q.V}
    (hcard : ∀ v : Q.V, Fintype.card {a : α // w₁ a = v} = Fintype.card {b : β // w₂ b = v}) :
    ModuleCat.of (RSZ K Q) (Fam K Q w₁) ≅ ModuleCat.of (RSZ K Q) (Fam K Q w₂) := by
  let σv : ∀ v : Q.V, {a : α // w₁ a = v} ≃ {b : β // w₂ b = v} :=
    fun v => Fintype.equivOfCardEq (hcard v)
  let σ : α ≃ β :=
    (Equiv.sigmaFiberEquiv w₁).symm.trans
      ((Equiv.sigmaCongrRight σv).trans (Equiv.sigmaFiberEquiv w₂))
  have hw : ∀ a : α, w₂ (σ a) = w₁ a := fun a => (σv (w₁ a) ⟨a, rfl⟩).2
  have hwinv : ∀ b : β, w₁ (σ.symm b) = w₂ b := fun b => by
    have := hw (σ.symm b)
    rw [σ.apply_symm_apply] at this
    exact this.symm
  exact LinearEquiv.toModuleIso
    { toFun := fun s b => ⟨(s (σ.symm b)).val⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r s => funext fun b => congrArg Simp.mk
        (congrArg (· * (s (σ.symm b)).val) (congrArg r.vx (hwinv b)))
      invFun := fun t a => ⟨(t (σ a)).val⟩
      left_inv := fun s => funext fun a => by
        change (⟨(s (σ.symm (σ a))).val⟩ : Simp K Q (w₁ a)) = s a
        rw [σ.symm_apply_apply]
      right_inv := fun t => funext fun b => by
        change (⟨(t (σ (σ.symm b))).val⟩ : Simp K Q (w₂ b)) = t b
        rw [σ.apply_symm_apply] }

private noncomputable def famToSSIso {α : Type} [Fintype α] {w : α → Q.V} {m : Q.V → ℕ}
    (hcard : ∀ v : Q.V, Fintype.card {a : α // w a = v} = m v) :
    ModuleCat.of (RSZ K Q) (Fam K Q w) ≅ ModuleCat.of (RSZ K Q) (SS K Q m) := by
  refine famIsoOfCard fun v => (hcard v).trans ?_
  symm
  let eqv : {p : Σ u : Q.V, Fin (m u) // p.1 = v} ≃ Fin (m v) :=
    { toFun := fun p => p.1.2.cast (congrArg m p.2)
      invFun := fun i => ⟨⟨v, i⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => by subst h; rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr eqv).trans (Fintype.card_fin (m v))

/-- The indecomposable projective left module `P_u = (RSZ K Q) * e_u`. -/
private structure Proj (K : Type u) (Q : FinQuiv) (u : Q.V) : Type u where
  top : K
  rad : OutArr Q u → K

omit [Field K] in
private lemma Proj.ext {u : Q.V} {p q : Proj K Q u} (h₁ : p.top = q.top) (h₂ : p.rad = q.rad) :
    p = q := by
  cases p; cases q; congr

private instance instAddCommGroupProj (u : Q.V) : AddCommGroup (Proj K Q u) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.top + q.top, p.rad + q.rad⟩
  neg p := ⟨-p.top, -p.rad⟩
  sub p q := ⟨p.top - q.top, p.rad - q.rad⟩
  nsmul n p := ⟨n • p.top, n • p.rad⟩
  zsmul n p := ⟨n • p.top, n • p.rad⟩
  add_assoc _ _ _ := Proj.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Proj.ext (zero_add _) (zero_add _)
  add_zero _ := Proj.ext (add_zero _) (add_zero _)
  add_comm _ _ := Proj.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Proj.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Proj.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := Proj.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n p := Proj.ext (succ_nsmul p.top n) (succ_nsmul p.rad n)
  zsmul_zero' _ := Proj.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n p := Proj.ext (SubNegMonoid.zsmul_succ' n p.top) (SubNegMonoid.zsmul_succ' n p.rad)
  zsmul_neg' n p := Proj.ext (SubNegMonoid.zsmul_neg' n p.top) (SubNegMonoid.zsmul_neg' n p.rad)

private instance instModuleProj (u : Q.V) : Module (RSZ K Q) (Proj K Q u) where
  smul a p := ⟨a.vx u * p.top, fun e => a.vx (Q.tgt e.1) * p.rad e + a.ar e.1 * p.top⟩
  one_smul p := Proj.ext (one_mul p.top)
    (funext fun e => by change 1 * p.rad e + 0 * p.top = p.rad e; ring)
  mul_smul a b p := Proj.ext (mul_assoc (a.vx u) (b.vx u) p.top)
    (funext fun e => by
      change (a.vx (Q.tgt e.1) * b.vx (Q.tgt e.1)) * p.rad e +
          (a.vx (Q.tgt e.1) * b.ar e.1 + a.ar e.1 * b.vx (Q.src e.1)) * p.top =
        a.vx (Q.tgt e.1) * (b.vx (Q.tgt e.1) * p.rad e + b.ar e.1 * p.top) +
          a.ar e.1 * (b.vx u * p.top)
      rw [e.2]; ring)
  smul_zero a := Proj.ext (mul_zero (a.vx u))
    (funext fun e => by change a.vx (Q.tgt e.1) * 0 + a.ar e.1 * 0 = 0; ring)
  smul_add a p q := Proj.ext (mul_add (a.vx u) p.top q.top)
    (funext fun e => by
      change a.vx (Q.tgt e.1) * (p.rad e + q.rad e) + a.ar e.1 * (p.top + q.top) =
        (a.vx (Q.tgt e.1) * p.rad e + a.ar e.1 * p.top) +
          (a.vx (Q.tgt e.1) * q.rad e + a.ar e.1 * q.top)
      ring)
  add_smul a b p := Proj.ext (add_mul (a.vx u) (b.vx u) p.top)
    (funext fun e => by
      change (a.vx (Q.tgt e.1) + b.vx (Q.tgt e.1)) * p.rad e +
          (a.ar e.1 + b.ar e.1) * p.top =
        (a.vx (Q.tgt e.1) * p.rad e + a.ar e.1 * p.top) +
          (b.vx (Q.tgt e.1) * p.rad e + b.ar e.1 * p.top)
      ring)
  zero_smul p := Proj.ext (zero_mul p.top)
    (funext fun e => by change 0 * p.rad e + 0 * p.top = 0; ring)

private def regEquivProj : RSZ K Q ≃ₗ[RSZ K Q] (∀ u : Q.V, Proj K Q u) where
  toFun a u := ⟨a.vx u, fun e => a.ar e.1⟩
  map_add' _ _ := rfl
  map_smul' a b := funext fun u => Proj.ext rfl (funext fun e => by
    change a.vx (Q.tgt e.1) * b.ar e.1 + a.ar e.1 * b.vx (Q.src e.1) =
      a.vx (Q.tgt e.1) * b.ar e.1 + a.ar e.1 * b.vx u
    rw [e.2])
  invFun q := ⟨fun u => (q u).top, fun e => (q (Q.src e)).rad ⟨e, rfl⟩⟩
  left_inv _ := ext rfl rfl
  right_inv q := funext fun u => Proj.ext rfl (funext fun ⟨e, he⟩ => by subst he; rfl)

private lemma projective_proj (u : Q.V) :
    Projective (ModuleCat.of (RSZ K Q) (Proj K Q u)) :=
  projective_of_retract (projective_self (RSZ K Q))
    ((regEquivProj (K := K) (Q := Q)).symm.toLinearMap.comp
      (LinearMap.single (RSZ K Q) (Proj K Q) u))
    ((LinearMap.proj u).comp (regEquivProj (K := K) (Q := Q)).toLinearMap)
    (fun p => by simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.proj_apply, LinearMap.single_apply,
      Pi.single_eq_same])

private lemma superfluous_of_le_rad {ι : Type} [Finite ι] (u : ι → Q.V)
    (N : Submodule (RSZ K Q) (∀ j, Proj K Q (u j)))
    (hN : ∀ q ∈ N, ∀ j, (q j).top = 0)
    (S : Submodule (RSZ K Q) (∀ j, Proj K Q (u j)))
    (hS : S ⊔ N = ⊤) : S = ⊤ := by
  cases nonempty_fintype ι
  classical
  have hsingle : ∀ (j : ι) (e : OutArr Q (u j)) (c : K),
      Pi.single (M := fun j' => Proj K Q (u j')) j ⟨0, Pi.single e c⟩ ∈ S := by
    intro j e c
    let g₁ : ∀ j', Proj K Q (u j') :=
      Pi.single (M := fun j' => Proj K Q (u j')) j ⟨1, 0⟩
    have hmem : g₁ ∈ S ⊔ N := hS.symm ▸ Submodule.mem_top
    obtain ⟨s, hs, n, hn, hsn⟩ := Submodule.mem_sup.mp hmem
    have htop : ∀ j', (s j').top = if j' = j then 1 else 0 := fun j' => by
      have h1 := congrArg Proj.top (congrFun hsn j')
      change (s j').top + (n j').top = (g₁ j').top at h1
      rw [hN n hn j', add_zero] at h1
      by_cases h : j' = j
      · subst h; simpa only [g₁, Pi.single_eq_same, ↓reduceIte] using h1
      · rw [if_neg h]; simp only [g₁, Pi.single_eq_of_ne h] at h1; exact h1
    let α : RSZ K Q := ⟨0, Pi.single e.1 c⟩
    let gc : ∀ j', Proj K Q (u j') :=
      Pi.single (M := fun j' => Proj K Q (u j')) j ⟨0, Pi.single e c⟩
    have hact : α • s = gc := by
      ext j' : 1
      refine Proj.ext ?_ (funext fun e' => ?_)
      · change 0 * (s j').top = (gc j').top
        rw [zero_mul]
        by_cases h : j' = j
        · subst h; simp only [gc, Pi.single_eq_same]
        · simp only [gc, Pi.single_eq_of_ne h]; rfl
      · change 0 * (s j').rad e' + Pi.single (M := fun _ => K) e.1 c e'.1 * (s j').top =
          (gc j').rad e'
        rw [zero_mul, zero_add, htop j']
        by_cases h : j' = j
        · subst h
          simp only [↓reduceIte, mul_one, gc, Pi.single_eq_same]
          by_cases he : e' = e
          · subst he; simp only [Pi.single_eq_same]
          · have he1 : e'.1 ≠ e.1 := fun hc => he (Subtype.ext hc)
            simp only [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he1]
        · simp only [if_neg h, mul_zero, gc, Pi.single_eq_of_ne h]; rfl
    change gc ∈ S; rw [← hact]; exact S.smul_mem α hs
  have hNle : N ≤ S := by
    intro q hq
    let term : ∀ j : ι, OutArr Q (u j) → (∀ j', Proj K Q (u j')) := fun j e =>
      Pi.single (M := fun j' => Proj K Q (u j')) j ⟨0, Pi.single e ((q j).rad e)⟩
    have htop_sum : ∀ {α : Type} [DecidableEq α] (v : Q.V) (s : Finset α)
        (g : α → Proj K Q v), (∑ a ∈ s, g a).top = ∑ a ∈ s, (g a).top := by
      intro α _ v s g; induction s using Finset.induction with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg _ ih
    have hrad_sum : ∀ {α : Type} [DecidableEq α] (v : Q.V) (s : Finset α)
        (g : α → Proj K Q v) (e₀ : OutArr Q v),
        (∑ a ∈ s, g a).rad e₀ = ∑ a ∈ s, (g a).rad e₀ := by
      intro α _ v s g e₀; induction s using Finset.induction with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg _ ih
    have hqeq : q = ∑ j : ι, ∑ e : OutArr Q (u j), term j e := by
      ext j₀ : 1
      refine Proj.ext ?_ (funext fun e₀ => ?_)
      · rw [hN q hq j₀, Finset.sum_apply, htop_sum]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Finset.sum_apply, htop_sum]
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases h : j₀ = j
        · subst h; simp only [term, Pi.single_eq_same]
        · simp only [term, Pi.single_eq_of_ne h]; rfl
      · rw [Finset.sum_apply, hrad_sum, Finset.sum_eq_single j₀
          (fun j _ hj => by
            rw [Finset.sum_apply, hrad_sum]
            refine Finset.sum_eq_zero fun _ _ => ?_
            simp only [term, Pi.single_eq_of_ne hj.symm]; rfl)
          (fun hj => (hj (Finset.mem_univ j₀)).elim)]
        rw [Finset.sum_apply, hrad_sum]
        simp only [term, Pi.single_eq_same]
        rw [← Finset.sum_apply, Finset.univ_sum_single]
    rw [hqeq]
    exact Submodule.sum_mem S fun j _ => Submodule.sum_mem S fun e _ => hsingle j e _
  exact (sup_eq_left.mpr hNle).symm.trans hS

/-- The indecomposable injective left module `I_v = D(e_v * (RSZ K Q))`. -/
private structure Inj (K : Type u) (Q : FinQuiv) (v : Q.V) : Type u where
  soc : K
  co : InArr Q v → K

omit [Field K] in
private lemma Inj.ext {v : Q.V} {x y : Inj K Q v} (h₁ : x.soc = y.soc) (h₂ : x.co = y.co) :
    x = y := by
  cases x; cases y; congr

private instance instAddCommGroupInj (v : Q.V) : AddCommGroup (Inj K Q v) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.soc + y.soc, x.co + y.co⟩
  neg x := ⟨-x.soc, -x.co⟩
  sub x y := ⟨x.soc - y.soc, x.co - y.co⟩
  nsmul n x := ⟨n • x.soc, n • x.co⟩
  zsmul n x := ⟨n • x.soc, n • x.co⟩
  add_assoc _ _ _ := Inj.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Inj.ext (zero_add _) (zero_add _)
  add_zero _ := Inj.ext (add_zero _) (add_zero _)
  add_comm _ _ := Inj.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Inj.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Inj.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := Inj.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n x := Inj.ext (succ_nsmul x.soc n) (succ_nsmul x.co n)
  zsmul_zero' _ := Inj.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n x := Inj.ext (SubNegMonoid.zsmul_succ' n x.soc) (SubNegMonoid.zsmul_succ' n x.co)
  zsmul_neg' n x := Inj.ext (SubNegMonoid.zsmul_neg' n x.soc) (SubNegMonoid.zsmul_neg' n x.co)

private instance instModuleInj (v : Q.V) : Module (RSZ K Q) (Inj K Q v) where
  smul a x := ⟨a.vx v * x.soc + ∑ e : InArr Q v, a.ar e.1 * x.co e,
    fun e => a.vx (Q.src e.1) * x.co e⟩
  one_smul x := Inj.ext
    (by
      change 1 * x.soc + ∑ e : InArr Q v, (0 : K) * x.co e = x.soc
      simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero])
    (funext fun e => one_mul (x.co e))
  mul_smul a b x := Inj.ext
    (by
      change (a.vx v * b.vx v) * x.soc +
          ∑ e : InArr Q v, (a.vx (Q.tgt e.1) * b.ar e.1 + a.ar e.1 * b.vx (Q.src e.1)) * x.co e =
        a.vx v * (b.vx v * x.soc + ∑ e : InArr Q v, b.ar e.1 * x.co e) +
          ∑ e : InArr Q v, a.ar e.1 * (b.vx (Q.src e.1) * x.co e)
      have hsum :
          ∑ e : InArr Q v, (a.vx (Q.tgt e.1) * b.ar e.1 + a.ar e.1 * b.vx (Q.src e.1)) * x.co e =
            a.vx v * (∑ e : InArr Q v, b.ar e.1 * x.co e) +
              ∑ e : InArr Q v, a.ar e.1 * (b.vx (Q.src e.1) * x.co e) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [e.2]; ring
      rw [hsum]; ring)
    (funext fun e => mul_assoc (a.vx (Q.src e.1)) (b.vx (Q.src e.1)) (x.co e))
  smul_zero a := Inj.ext
    (by
      change a.vx v * 0 + ∑ e : InArr Q v, a.ar e.1 * (0 : K) = 0
      simp only [mul_zero, Finset.sum_const_zero, add_zero])
    (funext fun e => mul_zero (a.vx (Q.src e.1)))
  smul_add a x y := Inj.ext
    (by
      change a.vx v * (x.soc + y.soc) + ∑ e : InArr Q v, a.ar e.1 * (x.co e + y.co e) =
        (a.vx v * x.soc + ∑ e : InArr Q v, a.ar e.1 * x.co e) +
          (a.vx v * y.soc + ∑ e : InArr Q v, a.ar e.1 * y.co e)
      simp only [mul_add, Finset.sum_add_distrib]; ring)
    (funext fun e => mul_add (a.vx (Q.src e.1)) (x.co e) (y.co e))
  add_smul a b x := Inj.ext
    (by
      change (a.vx v + b.vx v) * x.soc + ∑ e : InArr Q v, (a.ar e.1 + b.ar e.1) * x.co e =
        (a.vx v * x.soc + ∑ e : InArr Q v, a.ar e.1 * x.co e) +
          (b.vx v * x.soc + ∑ e : InArr Q v, b.ar e.1 * x.co e)
      simp only [add_mul, Finset.sum_add_distrib]; ring)
    (funext fun e => add_mul (a.vx (Q.src e.1)) (b.vx (Q.src e.1)) (x.co e))
  zero_smul x := Inj.ext
    (by
      change 0 * x.soc + ∑ e : InArr Q v, (0 : K) * x.co e = 0
      simp only [zero_mul, Finset.sum_const_zero, add_zero])
    (funext fun e => zero_mul (x.co e))

private abbrev vxBasis (K : Type u) [Field K] (Q : FinQuiv) (v : Q.V) : RSZ K Q :=
  ⟨Pi.single (M := fun _ => K) v 1, 0⟩

private abbrev arBasis (K : Type u) [Field K] (Q : FinQuiv) (e : Q.Arr) : RSZ K Q :=
  ⟨0, Pi.single (M := fun _ => K) e 1⟩

private lemma rsz_decomp (b : RSZ K Q) :
    b = (∑ v : Q.V, b.vx v • vxBasis K Q v) + ∑ e : Q.Arr, b.ar e • arBasis K Q e := by
  have hvx : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → RSZ K Q) (v₀ : Q.V),
      (∑ x ∈ s, g x).vx v₀ = ∑ x ∈ s, (g x).vx v₀ := by
    intro ι _ s g v₀; induction s using Finset.induction with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg _ ih
  have har : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → RSZ K Q) (e₀ : Q.Arr),
      (∑ x ∈ s, g x).ar e₀ = ∑ x ∈ s, (g x).ar e₀ := by
    intro ι _ s g e₀; induction s using Finset.induction with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg _ ih
  refine ext (funext fun v₀ => ?_) (funext fun e₀ => ?_)
  · change b.vx v₀ = (∑ v, b.vx v • vxBasis K Q v).vx v₀ + (∑ e, b.ar e • arBasis K Q e).vx v₀
    rw [hvx, hvx]
    have h1 : ∑ v : Q.V, (b.vx v • vxBasis K Q v).vx v₀ = b.vx v₀ := by
      rw [Finset.sum_eq_single v₀]
      · change b.vx v₀ * Pi.single (M := fun _ => K) v₀ 1 v₀ = b.vx v₀
        simp only [Pi.single_eq_same, mul_one]
      · intro v _ hv
        change b.vx v * Pi.single (M := fun _ => K) v 1 v₀ = 0
        simp only [Pi.single_eq_of_ne hv.symm, mul_zero]
      · intro h; exact (h (Finset.mem_univ v₀)).elim
    have h2 : ∑ e : Q.Arr, (b.ar e • arBasis K Q e).vx v₀ = 0 :=
      Finset.sum_eq_zero fun e _ => mul_zero (b.ar e)
    rw [h1, h2, add_zero]
  · change b.ar e₀ = (∑ v, b.vx v • vxBasis K Q v).ar e₀ + (∑ e, b.ar e • arBasis K Q e).ar e₀
    rw [har, har]
    have h1 : ∑ v : Q.V, (b.vx v • vxBasis K Q v).ar e₀ = 0 :=
      Finset.sum_eq_zero fun v _ => mul_zero (b.vx v)
    have h2 : ∑ e : Q.Arr, (b.ar e • arBasis K Q e).ar e₀ = b.ar e₀ := by
      rw [Finset.sum_eq_single e₀]
      · change b.ar e₀ * Pi.single (M := fun _ => K) e₀ 1 e₀ = b.ar e₀
        simp only [Pi.single_eq_same, mul_one]
      · intro e _ he
        change b.ar e * Pi.single (M := fun _ => K) e 1 e₀ = 0
        simp only [Pi.single_eq_of_ne he.symm, mul_zero]
      · intro h; exact (h (Finset.mem_univ e₀)).elim
    rw [h1, h2, zero_add]

private def dualIsoInj :
    regularDual K (RSZ K Q) ≅ ModuleCat.of (RSZ K Q) (∀ v : Q.V, Inj K Q v) := by
  let D : ModuleCat.{u} (RSZ K Q) := regularDual K (RSZ K Q)
  let T : Type u := ∀ v : Q.V, Inj K Q v
  let toD : ↥D → Module.Dual K (RSZ K Q) := fun φ => φ
  let eqv : @LinearEquiv (RSZ K Q) (RSZ K Q) _ _ (RingHom.id _) (RingHom.id _) _ _
      D T _ _ D.isModule inferInstance :=
    @LinearEquiv.mk (RSZ K Q) (RSZ K Q) _ _ (RingHom.id _) (RingHom.id _) _ _
      D T _ _ D.isModule inferInstance
      (@LinearMap.mk (RSZ K Q) (RSZ K Q) _ _ (RingHom.id _) D T _ _ D.isModule inferInstance
        { toFun := fun φ v => ⟨toD φ (vxBasis K Q v), fun e => toD φ (arBasis K Q e.1)⟩
          map_add' := fun _ _ => rfl }
        (fun a φ => funext fun v => Inj.ext ?_ (funext fun e => ?_)))
      (fun w =>
        ({ toFun := fun b =>
             (∑ v : Q.V, b.vx v * (w v).soc) + ∑ e : Q.Arr, b.ar e * (w (Q.tgt e)).co ⟨e, rfl⟩
           map_add' := fun b₁ b₂ => by
             change (∑ v, (b₁.vx v + b₂.vx v) * (w v).soc) +
                 (∑ e, (b₁.ar e + b₂.ar e) * (w (Q.tgt e)).co ⟨e, rfl⟩) = _
             simp only [add_mul, Finset.sum_add_distrib]; ring
           map_smul' := fun c b => by
             change (∑ v, (c * b.vx v) * (w v).soc) +
                 (∑ e, (c * b.ar e) * (w (Q.tgt e)).co ⟨e, rfl⟩) = c * _
             simp only [mul_assoc, ← Finset.mul_sum, mul_add] } : Module.Dual K (RSZ K Q)))
      (fun φ => LinearMap.ext fun b => ?_)
      (fun w => funext fun v => Inj.ext ?_ (funext fun ⟨e, he⟩ => ?_))
  · exact @LinearEquiv.toModuleIso (RSZ K Q) _ D T _ _ D.isModule inferInstance eqv
  · let φ' : Module.Dual K (RSZ K Q) := toD φ
    change φ' (vxBasis K Q v * a) =
      a.vx v * φ' (vxBasis K Q v) + ∑ e : InArr Q v, a.ar e.1 * φ' (arBasis K Q e.1)
    have hprod : vxBasis K Q v * a =
        a.vx v • vxBasis K Q v + ∑ e : InArr Q v, a.ar e.1 • arBasis K Q e.1 := by
      refine (rsz_decomp (vxBasis K Q v * a)).trans (congrArg₂ (· + ·) ?_ ?_)
      · rw [Finset.sum_eq_single v]
        · change (Pi.single (M := fun _ => K) v 1 v * a.vx v) • vxBasis K Q v = _
          rw [Pi.single_eq_same, one_mul]
        · intro v' _ hv'
          change (Pi.single (M := fun _ => K) v 1 v' * a.vx v') • vxBasis K Q v' = 0
          rw [Pi.single_eq_of_ne hv', zero_mul, zero_smul]
        · intro h; exact (h (Finset.mem_univ v)).elim
      · have hfilt : (∑ e : Q.Arr, (vxBasis K Q v * a).ar e • arBasis K Q e) =
            ∑ e ∈ Finset.univ.filter (fun e : Q.Arr => Q.tgt e = v),
              (vxBasis K Q v * a).ar e • arBasis K Q e := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          have hne : Q.tgt e ≠ v := fun hc => he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hc⟩)
          change (Pi.single (M := fun _ => K) v 1 (Q.tgt e) * a.ar e + 0 * a.vx (Q.src e)) •
            arBasis K Q e = 0
          rw [Pi.single_eq_of_ne hne, zero_mul, zero_mul, add_zero, zero_smul]
        rw [hfilt, Finset.sum_subtype _ (fun _ => Finset.mem_filter.trans
          (and_iff_right (Finset.mem_univ _)))]
        refine Finset.sum_congr rfl fun e _ => ?_
        change (Pi.single (M := fun _ => K) v 1 (Q.tgt e.1) * a.ar e.1 + 0 * a.vx (Q.src e.1)) •
          arBasis K Q e.1 = _
        rw [e.2, Pi.single_eq_same, one_mul, zero_mul, add_zero]
    rw [hprod, map_add, map_smul, map_sum, smul_eq_mul]
    simp only [map_smul, smul_eq_mul]
  · let φ' : Module.Dual K (RSZ K Q) := toD φ
    change φ' (arBasis K Q e.1 * a) = a.vx (Q.src e.1) * φ' (arBasis K Q e.1)
    have hprod : arBasis K Q e.1 * a = a.vx (Q.src e.1) • arBasis K Q e.1 := by
      refine ext (funext fun v' => ?_) (funext fun e' => ?_)
      · change (0 : K) * a.vx v' = a.vx (Q.src e.1) * 0; ring
      · change (0 : K) * a.ar e' + Pi.single (M := fun _ => K) e.1 1 e' * a.vx (Q.src e') =
          a.vx (Q.src e.1) * Pi.single (M := fun _ => K) e.1 1 e'
        by_cases h : e' = e.1
        · subst h; simp only [Pi.single_eq_same]; ring
        · simp only [Pi.single_eq_of_ne h]; ring
    rw [hprod, map_smul, smul_eq_mul]
  · let φ' : Module.Dual K (RSZ K Q) := toD φ
    change (∑ v, b.vx v * φ' (vxBasis K Q v)) + (∑ e, b.ar e * φ' (arBasis K Q e)) = φ' b
    conv_rhs => rw [rsz_decomp b]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  · change (∑ v', Pi.single (M := fun _ => K) v 1 v' * (w v').soc) +
        (∑ e : Q.Arr, (0 : K) * (w (Q.tgt e)).co ⟨e, rfl⟩) = (w v).soc
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
  · subst he
    change (∑ v', (0 : K) * (w v').soc) +
        (∑ e' : Q.Arr, Pi.single (M := fun _ => K) e 1 e' * (w (Q.tgt e')).co ⟨e', rfl⟩) =
      (w (Q.tgt e)).co ⟨e, rfl⟩
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single e]
    · simp only [Pi.single_eq_same, one_mul]
    · intro e' _ he'; simp only [Pi.single_eq_of_ne he', zero_mul]
    · intro h; exact (h (Finset.mem_univ e)).elim

private lemma injective_inj (v : Q.V) :
    Injective (ModuleCat.of (RSZ K Q) (Inj K Q v)) := by
  let D : ModuleCat.{u} (RSZ K Q) := regularDual K (RSZ K Q)
  have hD : Injective D := injective_regularDual K (RSZ K Q)
  let e : D ≅ ModuleCat.of (RSZ K Q) (∀ v' : Q.V, Inj K Q v') := dualIsoInj
  refine ⟨fun {X Y} g f hf => ?_⟩
  let incl : ModuleCat.of (RSZ K Q) (Inj K Q v) ⟶ D :=
    ModuleCat.ofHom (LinearMap.single (RSZ K Q) (Inj K Q) v) ≫ e.inv
  let proj : D ⟶ ModuleCat.of (RSZ K Q) (Inj K Q v) :=
    e.hom ≫ ModuleCat.ofHom (LinearMap.proj v)
  obtain ⟨h, hh⟩ := @Injective.factors _ _ _ hD _ _ (g ≫ incl) f hf
  refine ⟨h ≫ proj, ?_⟩
  rw [← Category.assoc, hh, Category.assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hid := congrFun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id)
    (Pi.single v (g.hom x))) v
  exact hid.trans (Pi.single_eq_same v (g.hom x))

private lemma essential_of_soc_le {ι : Type} (v : ι → Q.V)
    (R : Submodule (RSZ K Q) (∀ j, Inj K Q (v j)))
    (hR : ∀ w : ∀ j, Inj K Q (v j), (∀ j, (w j).co = 0) → w ∈ R)
    (S : Submodule (RSZ K Q) (∀ j, Inj K Q (v j)))
    (hS : S ⊓ R = ⊥) : S = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  have hco : ∀ j, (w j).co = 0 := by
    intro j₀
    ext e₀
    let α : RSZ K Q := arBasis K Q e₀.1
    have hαR : α • w ∈ R := hR (α • w) fun j => funext fun e => zero_mul ((w j).co e)
    have hα0 : α • w = 0 := (Submodule.mem_bot (RSZ K Q)).mp (hS ▸ ⟨S.smul_mem α hw, hαR⟩)
    have hsoc := congrArg Inj.soc (congrFun hα0 j₀)
    change 0 * (w j₀).soc +
      ∑ e : InArr Q (v j₀), Pi.single (M := fun _ => K) e₀.1 1 e.1 * (w j₀).co e = 0 at hsoc
    rw [zero_mul, zero_add, Finset.sum_eq_single e₀] at hsoc
    · rw [Pi.single_eq_same, one_mul] at hsoc; exact hsoc
    · intro e _ he
      have he1 : e.1 ≠ e₀.1 := fun hc => he (Subtype.ext hc)
      rw [Pi.single_eq_of_ne he1, zero_mul]
    · intro h; exact (h (Finset.mem_univ e₀)).elim
  exact hS ▸ ⟨hw, hR w hco⟩

/-! #### The four one-step syzygy and cosyzygy rules -/

private lemma isSyzygy_one_simp (u : Q.V) :
    IsSyzygy 1 (ModuleCat.of (RSZ K Q) (Simp K Q u))
      (ModuleCat.of (RSZ K Q) (Fam K Q (α := OutArr Q u) (fun e => Q.tgt e.1))) := by
  let f : Proj K Q u →ₗ[RSZ K Q] Simp K Q u :=
    { toFun := fun p => ⟨p.top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ModuleCat.of (RSZ K Q) (Proj K Q u), ModuleCat.ofHom f,
    ⟨projective_proj u, fun s => ⟨⟨s.val, 0⟩, rfl⟩, ?_⟩, ⟨?_⟩⟩
  · intro S hS
    let eUnit : Proj K Q u ≃ₗ[RSZ K Q] (Unit → Proj K Q u) :=
      { toFun := fun p _ => p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        invFun := fun q => q (), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have htop : S.map eUnit.toLinearMap ⊔ (LinearMap.ker f).map eUnit.toLinearMap = ⊤ := by
      have hker : LinearMap.ker (ModuleCat.ofHom f).hom = LinearMap.ker f := rfl
      rw [hker] at hS
      rw [← Submodule.map_sup, hS, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr eUnit.surjective
    have h1 := superfluous_of_le_rad (fun _ : Unit => u)
      ((LinearMap.ker f).map eUnit.toLinearMap)
      (fun _ ⟨p, hp, hq⟩ _ => by rw [← hq]; exact congrArg Simp.val hp)
      (S.map eUnit.toLinearMap) htop
    rw [eq_top_iff]
    intro p _
    obtain ⟨p', hp', hpp'⟩ := Submodule.mem_map.mp (h1.symm ▸ Submodule.mem_top : eUnit p ∈ _)
    exact eUnit.injective hpp' ▸ hp'
  · exact LinearEquiv.toModuleIso
      { toFun := fun p e => ⟨p.1.rad e⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun a p => funext fun e => congrArg Simp.mk <| by
          have hp0 : p.1.top = 0 := congrArg Simp.val p.2
          change a.vx (Q.tgt e.1) * p.1.rad e + a.ar e.1 * p.1.top =
            a.vx (Q.tgt e.1) * p.1.rad e
          rw [hp0, mul_zero, add_zero]
        invFun := fun s => ⟨⟨0, fun e => (s e).val⟩, rfl⟩
        left_inv := fun p => Subtype.ext <| Proj.ext (congrArg Simp.val p.2).symm rfl
        right_inv := fun _ => rfl }

private lemma isSyzygy_one_fam {α : Type} [Finite α] (w : α → Q.V) :
    IsSyzygy 1 (ModuleCat.of (RSZ K Q) (Fam K Q w))
      (ModuleCat.of (RSZ K Q)
        (Fam K Q (α := Σ a : α, OutArr Q (w a)) (fun p => Q.tgt p.2.1))) := by
  refine isSyzygy_congr_right
    (isSyzygy_one_pi fun a => isSyzygy_one_simp (K := K) (Q := Q) (w a)) ?_
  exact LinearEquiv.toModuleIso
    { toFun := fun s p => s p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun t a e => t ⟨a, e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma isCosyzygy_one_simp (v : Q.V) :
    IsCosyzygy 1 (ModuleCat.of (RSZ K Q) (Simp K Q v))
      (ModuleCat.of (RSZ K Q) (Fam K Q (α := InArr Q v) (fun e => Q.src e.1))) := by
  let f : Simp K Q v →ₗ[RSZ K Q] Inj K Q v :=
    { toFun := fun s => ⟨s.val, 0⟩
      map_add' := fun _ _ => Inj.ext rfl (funext fun _ => (add_zero 0).symm)
      map_smul' := fun a s => Inj.ext
        (by
          change a.vx v * s.val = a.vx v * s.val + ∑ e : InArr Q v, a.ar e.1 * (0 : K)
          simp only [mul_zero, Finset.sum_const_zero, add_zero])
        (funext fun e => (mul_zero (a.vx (Q.src e.1))).symm) }
  refine ⟨ModuleCat.of (RSZ K Q) (Inj K Q v), ModuleCat.ofHom f,
    ⟨injective_inj v, fun s₁ s₂ h => by cases s₁; cases s₂; exact congrArg (Simp.mk ∘ Inj.soc) h,
      ?_⟩, ⟨?_⟩⟩
  · intro S hS
    let eUnit : Inj K Q v ≃ₗ[RSZ K Q] (Unit → Inj K Q v) :=
      { toFun := fun x _ => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        invFun := fun w => w (), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hbot : S.map eUnit.toLinearMap ⊓ (LinearMap.range f).map eUnit.toLinearMap = ⊥ := by
      have hrng : LinearMap.range (ModuleCat.ofHom f).hom = LinearMap.range f := rfl
      rw [hrng] at hS
      rw [← Submodule.map_inf eUnit.toLinearMap eUnit.injective, hS, Submodule.map_bot]
    have h1 := essential_of_soc_le (fun _ : Unit => v)
      ((LinearMap.range f).map eUnit.toLinearMap)
      (fun w hw => ⟨w (), ⟨⟨(w ()).soc⟩, Inj.ext rfl (hw ()).symm⟩, rfl⟩)
      (S.map eUnit.toLinearMap) hbot
    rw [eq_bot_iff]
    intro x hx
    have : eUnit x = 0 := (Submodule.mem_bot (RSZ K Q)).mp (h1 ▸ Submodule.mem_map_of_mem hx)
    exact congrFun this ()
  · let π : Inj K Q v →ₗ[RSZ K Q] Fam K Q (α := InArr Q v) (fun e => Q.src e.1) :=
      { toFun := fun x e => ⟨x.co e⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective π := fun t => ⟨⟨0, fun e => (t e).val⟩, rfl⟩
    have hker : LinearMap.ker π = LinearMap.range f := by
      ext x
      exact ⟨fun hx => ⟨⟨x.soc⟩,
        Inj.ext rfl (funext fun e => (congrArg Simp.val (congrFun hx e)).symm)⟩,
        fun ⟨s, hs⟩ => by rw [← hs]; rfl⟩
    exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (π.quotKerEquivOfSurjective hsurj)).toModuleIso

private lemma isCosyzygy_one_fam {α : Type} [Finite α] (w : α → Q.V) :
    IsCosyzygy 1 (ModuleCat.of (RSZ K Q) (Fam K Q w))
      (ModuleCat.of (RSZ K Q)
        (Fam K Q (α := Σ a : α, InArr Q (w a)) (fun p => Q.src p.2.1))) := by
  refine isCosyzygy_congr_right
    (isCosyzygy_one_pi fun a => isCosyzygy_one_simp (K := K) (Q := Q) (w a)) ?_
  exact LinearEquiv.toModuleIso
    { toFun := fun s p => s p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun t a e => t ⟨a, e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- First syzygy of `I_v` when `v` has no incoming arrows (`I_v ≅ S_v`). -/
private lemma isSyzygy_one_inj_empty (v : Q.V) (hemp : IsEmpty (InArr Q v)) :
    IsSyzygy 1 (ModuleCat.of (RSZ K Q) (Inj K Q v))
      (ModuleCat.of (RSZ K Q) (Fam K Q (α := OutArr Q v) (fun e => Q.tgt e.1))) := by
  have e : ModuleCat.of (RSZ K Q) (Simp K Q v) ≅ ModuleCat.of (RSZ K Q) (Inj K Q v) :=
    LinearEquiv.toModuleIso
      { toFun := fun s => ⟨s.val, fun e => (hemp.false e).elim⟩
        map_add' := fun _ _ => Inj.ext rfl (funext fun e => (hemp.false e).elim)
        map_smul' := fun a s => Inj.ext
          (by
            change a.vx v * s.val = a.vx v * s.val + ∑ e : InArr Q v, a.ar e.1 * _
            rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero])
          (funext fun e => (hemp.false e).elim)
        invFun := fun x => ⟨x.soc⟩
        left_inv := fun _ => rfl
        right_inv := fun x => Inj.ext rfl (funext fun e => (hemp.false e).elim) }
  exact isSyzygy_congr_left e (isSyzygy_one_simp v)

/-- Index type for `Ω^1(I_v)` when `e₀ : InArr Q v` is fixed. -/
private abbrev SyzInjIdx (Q : FinQuiv) {v : Q.V} (e₀ : InArr Q v) : Type :=
  {p : Σ e : InArr Q v, OutArr Q (Q.src e.1) // ¬ (p.1 = e₀ ∧ p.2.1 = e₀.1)}

/-- First syzygy of `I_v` when `v` has an incoming arrow `e₀`. -/
private lemma isSyzygy_one_inj_nonempty {v : Q.V} (e₀ : InArr Q v) :
    IsSyzygy 1 (ModuleCat.of (RSZ K Q) (Inj K Q v))
      (ModuleCat.of (RSZ K Q)
        (Fam K Q (α := SyzInjIdx Q e₀) (fun z => Q.tgt z.1.2.1))) := by
  let f : (∀ e : InArr Q v, Proj K Q (Q.src e.1)) →ₗ[RSZ K Q] Inj K Q v :=
    { toFun := fun q => ⟨∑ e : InArr Q v, (q e).rad ⟨e.1, rfl⟩, fun e => (q e).top⟩
      map_add' := fun q₁ q₂ => Inj.ext Finset.sum_add_distrib rfl
      map_smul' := fun a q => Inj.ext
        (by
          change (∑ e : InArr Q v,
              (a.vx (Q.tgt e.1) * (q e).rad ⟨e.1, rfl⟩ + a.ar e.1 * (q e).top)) =
            a.vx v * (∑ e : InArr Q v, (q e).rad ⟨e.1, rfl⟩) +
              ∑ e : InArr Q v, a.ar e.1 * (q e).top
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg (· + _) (Finset.sum_congr rfl fun e _ => ?_)
          rw [e.2])
        rfl }
  refine ⟨ModuleCat.of (RSZ K Q) (∀ e : InArr Q v, Proj K Q (Q.src e.1)), ModuleCat.ofHom f,
    ⟨projective_pi _ (fun e => projective_proj (Q.src e.1)), ?_, ?_⟩, ⟨?_⟩⟩
  · intro x
    refine ⟨fun e => ⟨x.co e, fun e' => if e = e₀ ∧ e'.1 = e₀.1 then x.soc else 0⟩,
      Inj.ext ?_ rfl⟩
    change (∑ e : InArr Q v, if e = e₀ ∧ e.1 = e₀.1 then x.soc else 0) = x.soc
    rw [Finset.sum_eq_single e₀]
    · simp only [and_self, ↓reduceIte]
    · intro e _ he; simp only [he, false_and, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ e₀)).elim
  · exact superfluous_of_le_rad _ (LinearMap.ker f) fun q hq e =>
      congrFun (congrArg Inj.co hq) e
  · refine LinearEquiv.toModuleIso
      { toFun := fun q z => ⟨(q.1 z.1.1).rad z.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun a q => funext fun z => congrArg Simp.mk <| by
          have htop : (q.1 z.1.1).top = 0 := congrFun (congrArg Inj.co q.2) z.1.1
          change a.vx (Q.tgt z.1.2.1) * (q.1 z.1.1).rad z.1.2 + a.ar z.1.2.1 * (q.1 z.1.1).top =
            a.vx (Q.tgt z.1.2.1) * (q.1 z.1.1).rad z.1.2
          rw [htop, mul_zero, add_zero]
        invFun := fun s =>
          ⟨fun e => ⟨0, fun e' =>
            if h : e = e₀ ∧ e'.1 = e₀.1 then
              - ∑ e₁ : {e₁ : InArr Q v // e₁ ≠ e₀},
                  (s ⟨⟨e₁.1, ⟨e₁.1.1, rfl⟩⟩, fun hc => e₁.2 hc.1⟩).val
            else (s ⟨⟨e, e'⟩, h⟩).val⟩,
            Inj.ext
              (by
                change (∑ e : InArr Q v,
                  if h : e = e₀ ∧ e.1 = e₀.1 then
                    - ∑ e₁ : {e₁ : InArr Q v // e₁ ≠ e₀},
                        (s ⟨⟨e₁.1, ⟨e₁.1.1, rfl⟩⟩, fun hc => e₁.2 hc.1⟩).val
                  else (s ⟨⟨e, ⟨e.1, rfl⟩⟩, h⟩).val) = 0
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
                simp only [and_self, ↓reduceDIte]
                have herase :
                    (∑ e ∈ Finset.univ.erase e₀,
                      if h : e = e₀ ∧ e.1 = e₀.1 then
                        - ∑ e₁ : {e₁ : InArr Q v // e₁ ≠ e₀},
                            (s ⟨⟨e₁.1, ⟨e₁.1.1, rfl⟩⟩, fun hc => e₁.2 hc.1⟩).val
                      else (s ⟨⟨e, ⟨e.1, rfl⟩⟩, h⟩).val) =
                    ∑ e₁ : {e₁ : InArr Q v // e₁ ≠ e₀},
                      (s ⟨⟨e₁.1, ⟨e₁.1.1, rfl⟩⟩, fun hc => e₁.2 hc.1⟩).val := by
                  rw [← Finset.sum_coe_sort (Finset.univ.erase e₀)]
                  refine Fintype.sum_equiv
                    { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
                      invFun := fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl } _ _ fun x => ?_
                  have hne : ¬ (x.1 = e₀ ∧ x.1.1 = e₀.1) :=
                    fun hc => (Finset.mem_erase.mp x.2).1 hc.1
                  exact dif_neg hne
                rw [herase, neg_add_cancel])
              rfl⟩
        left_inv := fun q => Subtype.ext <| funext fun e =>
          Proj.ext (congrFun (congrArg Inj.co q.2) e).symm <| funext fun e' => by
            by_cases h : e = e₀ ∧ e'.1 = e₀.1
            · rcases h with ⟨he, he'⟩
              cases he
              have he'eq : e' = ⟨e₀.1, rfl⟩ := Subtype.ext he'
              cases he'eq
              simp only [and_self, ↓reduceDIte]
              have hsum : ∑ e₁ : InArr Q v, (q.1 e₁).rad ⟨e₁.1, rfl⟩ = 0 :=
                congrArg Inj.soc q.2
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)] at hsum
              have hsub : (∑ e₁ : {e₁ : InArr Q v // e₁ ≠ e₀}, (q.1 e₁.1).rad ⟨e₁.1.1, rfl⟩) =
                  ∑ e₁ ∈ Finset.univ.erase e₀, (q.1 e₁).rad ⟨e₁.1, rfl⟩ := by
                rw [← Finset.sum_coe_sort (Finset.univ.erase e₀)]
                exact Fintype.sum_equiv
                  { toFun := fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
                    invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl } _ _ fun _ => rfl
              rw [hsub, eq_neg_of_add_eq_zero_left hsum]
            · simp only [h, ↓reduceDIte]
        right_inv := fun s => funext fun ⟨⟨e, e'⟩, h⟩ => by
          cases hs : s ⟨⟨e, e'⟩, h⟩
          simp only [h, ↓reduceDIte, hs] }

/-- First cosyzygy of `P_u` when `u` has no outgoing arrows (`P_u ≅ S_u`). -/
private lemma isCosyzygy_one_proj_empty (u : Q.V) (hemp : IsEmpty (OutArr Q u)) :
    IsCosyzygy 1 (ModuleCat.of (RSZ K Q) (Proj K Q u))
      (ModuleCat.of (RSZ K Q) (Fam K Q (α := InArr Q u) (fun e => Q.src e.1))) := by
  have e : ModuleCat.of (RSZ K Q) (Simp K Q u) ≅ ModuleCat.of (RSZ K Q) (Proj K Q u) :=
    LinearEquiv.toModuleIso
      { toFun := fun s => ⟨s.val, fun e => (hemp.false e).elim⟩
        map_add' := fun _ _ => Proj.ext rfl (funext fun e => (hemp.false e).elim)
        map_smul' := fun _ _ => Proj.ext rfl (funext fun e => (hemp.false e).elim)
        invFun := fun p => ⟨p.top⟩
        left_inv := fun _ => rfl
        right_inv := fun p => Proj.ext rfl (funext fun e => (hemp.false e).elim) }
  exact isCosyzygy_congr_left e (isCosyzygy_one_simp u)

/-- Index type for `Ω^{-1}(P_u)` when `e₀ : OutArr Q u` is fixed. -/
private abbrev CosyzProjIdx (Q : FinQuiv) {u : Q.V} (e₀ : OutArr Q u) : Type :=
  {p : Σ e : OutArr Q u, InArr Q (Q.tgt e.1) // ¬ (p.1 = e₀ ∧ p.2.1 = e₀.1)}

/-- First cosyzygy of `P_u` when `u` has an outgoing arrow `e₀`. -/
private lemma isCosyzygy_one_proj_nonempty {u : Q.V} (e₀ : OutArr Q u) :
    IsCosyzygy 1 (ModuleCat.of (RSZ K Q) (Proj K Q u))
      (ModuleCat.of (RSZ K Q)
        (Fam K Q (α := CosyzProjIdx Q e₀) (fun z => Q.src z.1.2.1))) := by
  let g : Proj K Q u →ₗ[RSZ K Q] (∀ e : OutArr Q u, Inj K Q (Q.tgt e.1)) :=
    { toFun := fun p e => ⟨p.rad e, fun e' => if e'.1 = e.1 then p.top else 0⟩
      map_add' := fun p₁ p₂ => funext fun e => Inj.ext rfl <| funext fun e' => by
        change (if e'.1 = e.1 then p₁.top + p₂.top else 0) =
          (if e'.1 = e.1 then p₁.top else 0) + (if e'.1 = e.1 then p₂.top else 0)
        split_ifs <;> simp only [add_zero]
      map_smul' := fun a p => funext fun e => Inj.ext
        (by
          change a.vx (Q.tgt e.1) * p.rad e + a.ar e.1 * p.top =
            a.vx (Q.tgt e.1) * p.rad e +
              ∑ e' : InArr Q (Q.tgt e.1), a.ar e'.1 * (if e'.1 = e.1 then p.top else 0)
          refine congrArg (a.vx (Q.tgt e.1) * p.rad e + ·) (Eq.symm ?_)
          rw [Finset.sum_eq_single ⟨e.1, rfl⟩]
          · simp only [↓reduceIte]
          · intro e' _ he'
            have he1 : e'.1 ≠ e.1 := fun hc => he' (Subtype.ext hc)
            simp only [he1, ↓reduceIte, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim)
        (funext fun e' => by
          change (if e'.1 = e.1 then a.vx u * p.top else 0) =
            a.vx (Q.src e'.1) * (if e'.1 = e.1 then p.top else 0)
          by_cases h : e'.1 = e.1
          · simp only [h, ↓reduceIte, e.2]
          · simp only [h, ↓reduceIte, mul_zero]) }
  refine ⟨ModuleCat.of (RSZ K Q) (∀ e : OutArr Q u, Inj K Q (Q.tgt e.1)), ModuleCat.ofHom g,
    ⟨injective_pi _ (fun e => injective_inj (Q.tgt e.1)), ?_, ?_⟩, ⟨?_⟩⟩
  · intro p₁ p₂ hp
    refine Proj.ext ?_ (funext fun e => congrArg Inj.soc (congrFun hp e))
    have h0 := congrFun (congrArg Inj.co (congrFun hp e₀)) ⟨e₀.1, rfl⟩
    change (if e₀.1 = e₀.1 then p₁.top else 0) = (if e₀.1 = e₀.1 then p₂.top else 0) at h0
    simpa only [↓reduceIte] using h0
  · exact essential_of_soc_le _ (LinearMap.range g) fun w hw =>
      ⟨⟨0, fun e => (w e).soc⟩, funext fun e => Inj.ext rfl <| funext fun e' => by
        rw [hw e]; exact ite_self 0⟩
  · let π : (∀ e : OutArr Q u, Inj K Q (Q.tgt e.1)) →ₗ[RSZ K Q]
        Fam K Q (α := CosyzProjIdx Q e₀) (fun z => Q.src z.1.2.1) :=
      { toFun := fun w z =>
          ⟨(w z.1.1).co z.1.2 - if z.1.2.1 = z.1.1.1 then (w e₀).co ⟨e₀.1, rfl⟩ else 0⟩
        map_add' := fun w₁ w₂ => funext fun z => congrArg Simp.mk <| by
          by_cases h : z.1.2.1 = z.1.1.1
          · simp only [h, ↓reduceIte]
            change ((w₁ z.1.1).co z.1.2 + (w₂ z.1.1).co z.1.2) -
                ((w₁ e₀).co ⟨e₀.1, rfl⟩ + (w₂ e₀).co ⟨e₀.1, rfl⟩) = _
            ring
          · simp only [h, ↓reduceIte, sub_zero]; rfl
        map_smul' := fun a w => funext fun z => congrArg Simp.mk <| by
          by_cases h : z.1.2.1 = z.1.1.1
          · change a.vx (Q.src z.1.2.1) * (w z.1.1).co z.1.2 -
                (if z.1.2.1 = z.1.1.1 then a.vx (Q.src e₀.1) * (w e₀).co ⟨e₀.1, rfl⟩ else 0) =
              a.vx (Q.src z.1.2.1) *
                ((w z.1.1).co z.1.2 - if z.1.2.1 = z.1.1.1 then (w e₀).co ⟨e₀.1, rfl⟩ else 0)
            simp only [h, ↓reduceIte, z.1.1.2, e₀.2, mul_sub]
          · simp only [h, ↓reduceIte, sub_zero]; rfl }
    have hsurj : Function.Surjective π := fun s => by
      refine ⟨fun e => ⟨0, fun e' =>
        if h : e = e₀ ∧ e'.1 = e₀.1 then 0 else (s ⟨⟨e, e'⟩, h⟩).val⟩,
        funext fun ⟨⟨e, e'⟩, h⟩ => ?_⟩
      cases hs : s ⟨⟨e, e'⟩, h⟩
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, and_self, ite_self,
        sub_zero, hs]
    have hker : LinearMap.ker π = LinearMap.range g := by
      ext w
      constructor
      · intro hw
        refine ⟨⟨(w e₀).co ⟨e₀.1, rfl⟩, fun e => (w e).soc⟩, funext fun e =>
          Inj.ext rfl <| funext fun e' => ?_⟩
        by_cases h : e = e₀ ∧ e'.1 = e₀.1
        · rcases h with ⟨he, he'⟩
          cases he
          have he'eq : e' = ⟨e₀.1, rfl⟩ := Subtype.ext he'
          cases he'eq
          exact if_pos rfl
        · have hz := congrArg Simp.val (congrFun hw ⟨⟨e, e'⟩, h⟩)
          exact (sub_eq_zero.mp hz).symm
      · rintro ⟨p, rfl⟩
        refine LinearMap.mem_ker.mpr (funext fun z => congrArg Simp.mk ?_)
        change (if z.1.2.1 = z.1.1.1 then p.top else 0) -
            (if z.1.2.1 = z.1.1.1 then if e₀.1 = e₀.1 then p.top else 0 else 0) = 0
        simp only [↓reduceIte, sub_self]
    exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (π.quotKerEquivOfSurjective hsurj)).toModuleIso

/-- Direct-sum assembly of `IsSyzygy 1` on `D(RSZ K Q)` from `IsSyzygy 1` on each `I_v`. -/
private lemma isSyzygy_one_dual {m : Q.V → Q.V → ℕ}
    (h : ∀ v : Q.V, IsSyzygy 1 (ModuleCat.of (RSZ K Q) (Inj K Q v))
      (ModuleCat.of (RSZ K Q) (SS K Q (m v)))) :
    IsSyzygy 1 (regularDual K (RSZ K Q))
      (ModuleCat.of (RSZ K Q) (SS K Q (fun w => ∑ v : Q.V, m v w))) := by
  refine isSyzygy_congr_left (dualIsoInj (K := K) (Q := Q)).symm
    (isSyzygy_congr_right (isSyzygy_one_pi h) ?_)
  let eFlat : ModuleCat.of (RSZ K Q) (∀ v : Q.V, SS K Q (m v)) ≅
      ModuleCat.of (RSZ K Q)
        (Fam K Q (α := Σ v : Q.V, Σ w : Q.V, Fin (m v w)) (fun p => p.2.1)) :=
    LinearEquiv.toModuleIso
      { toFun := fun s p => s p.1 p.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun t v q => t ⟨v, q⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine eFlat ≪≫ famToSSIso fun w₀ => ?_
  calc Fintype.card {p : Σ v : Q.V, Σ w : Q.V, Fin (m v w) // p.2.1 = w₀}
      = Fintype.card (Σ v : Q.V, Fin (m v w₀)) :=
        Fintype.card_congr
          { toFun := fun p => ⟨p.1.1, p.1.2.2.cast (congrArg (m p.1.1) p.2)⟩
            invFun := fun q => ⟨⟨q.1, ⟨w₀, q.2⟩⟩, rfl⟩
            left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, hw⟩ => by subst hw; rfl
            right_inv := fun _ => rfl }
    _ = ∑ v : Q.V, m v w₀ := by simp only [Fintype.card_sigma, Fintype.card_fin]

/-- Direct-sum assembly of `IsCosyzygy 1` on `RSZ K Q` from `IsCosyzygy 1` on each `P_u`. -/
private lemma isCosyzygy_one_reg {m : Q.V → Q.V → ℕ}
    (h : ∀ u : Q.V, IsCosyzygy 1 (ModuleCat.of (RSZ K Q) (Proj K Q u))
      (ModuleCat.of (RSZ K Q) (SS K Q (m u)))) :
    IsCosyzygy 1 (ModuleCat.of (RSZ K Q) (RSZ K Q))
      (ModuleCat.of (RSZ K Q) (SS K Q (fun w => ∑ u : Q.V, m u w))) := by
  refine isCosyzygy_congr_left (regEquivProj (K := K) (Q := Q)).toModuleIso.symm
    (isCosyzygy_congr_right (isCosyzygy_one_pi h) ?_)
  let eFlat : ModuleCat.of (RSZ K Q) (∀ u : Q.V, SS K Q (m u)) ≅
      ModuleCat.of (RSZ K Q)
        (Fam K Q (α := Σ u : Q.V, Σ w : Q.V, Fin (m u w)) (fun p => p.2.1)) :=
    LinearEquiv.toModuleIso
      { toFun := fun s p => s p.1 p.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun t u q => t ⟨u, q⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine eFlat ≪≫ famToSSIso fun w₀ => ?_
  calc Fintype.card {p : Σ u : Q.V, Σ w : Q.V, Fin (m u w) // p.2.1 = w₀}
      = Fintype.card (Σ u : Q.V, Fin (m u w₀)) :=
        Fintype.card_congr
          { toFun := fun p => ⟨p.1.1, p.1.2.2.cast (congrArg (m p.1.1) p.2)⟩
            invFun := fun q => ⟨⟨q.1, ⟨w₀, q.2⟩⟩, rfl⟩
            left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, hw⟩ => by subst hw; rfl
            right_inv := fun _ => rfl }
    _ = ∑ u : Q.V, m u w₀ := by simp only [Fintype.card_sigma, Fintype.card_fin]

/-- Adjacency multiplicity `M_{u, w} = |{e : Q.Arr | src e = u ∧ tgt e = w}|`. -/
private def arrCount (Q : FinQuiv) (u w : Q.V) : ℕ :=
  ∑ e : Q.Arr, if Q.src e = u ∧ Q.tgt e = w then 1 else 0

private lemma card_arr_eq (Q : FinQuiv) (u w : Q.V) :
    Fintype.card {e : Q.Arr // Q.src e = u ∧ Q.tgt e = w} = arrCount Q u w := by
  rw [Fintype.card_subtype, Finset.card_filter, arrCount]

/-- One-step syzygy of `SS K Q m` in closed multiplicity form. -/
private lemma isSyzygy_one_ss (m : Q.V → ℕ) :
    IsSyzygy 1 (ModuleCat.of (RSZ K Q) (SS K Q m))
      (ModuleCat.of (RSZ K Q) (SS K Q (fun w => ∑ u : Q.V, m u * arrCount Q u w))) := by
  refine isSyzygy_congr_right (isSyzygy_one_fam (K := K) (Q := Q)
    (α := Σ u : Q.V, Fin (m u)) Sigma.fst) (famToSSIso fun w => ?_)
  calc Fintype.card {p : Σ a : (Σ u : Q.V, Fin (m u)), OutArr Q a.1 // Q.tgt p.2.1 = w}
      = Fintype.card (Σ u : Q.V, Fin (m u) × {e : Q.Arr // Q.src e = u ∧ Q.tgt e = w}) :=
        Fintype.card_congr
          { toFun := fun p => ⟨p.1.1.1, p.1.1.2, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
            invFun := fun q => ⟨⟨⟨q.1, q.2.1⟩, ⟨q.2.2.1, q.2.2.2.1⟩⟩, q.2.2.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    _ = ∑ u : Q.V, m u * arrCount Q u w := by
        simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, card_arr_eq]

/-- One-step cosyzygy of `SS K Q m` in closed multiplicity form. -/
private lemma isCosyzygy_one_ss (m : Q.V → ℕ) :
    IsCosyzygy 1 (ModuleCat.of (RSZ K Q) (SS K Q m))
      (ModuleCat.of (RSZ K Q) (SS K Q (fun u => ∑ v : Q.V, m v * arrCount Q u v))) := by
  refine isCosyzygy_congr_right (isCosyzygy_one_fam (K := K) (Q := Q)
    (α := Σ v : Q.V, Fin (m v)) Sigma.fst) (famToSSIso fun u => ?_)
  calc Fintype.card {p : Σ a : (Σ v : Q.V, Fin (m v)), InArr Q a.1 // Q.src p.2.1 = u}
      = Fintype.card (Σ v : Q.V, Fin (m v) × {e : Q.Arr // Q.src e = u ∧ Q.tgt e = v}) :=
        Fintype.card_congr
          { toFun := fun p => ⟨p.1.1.1, p.1.1.2, ⟨p.1.2.1, p.2, p.1.2.2⟩⟩
            invFun := fun q => ⟨⟨⟨q.1, q.2.1⟩, ⟨q.2.2.1, q.2.2.2.2⟩⟩, q.2.2.2.1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    _ = ∑ v : Q.V, m v * arrCount Q u v := by
        simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, card_arr_eq]

private lemma card_syzInjIdx {v : Q.V} (e₀ : InArr Q v) (w : Q.V) :
    Fintype.card {z : SyzInjIdx Q e₀ // Q.tgt z.1.2.1 = w} =
      (∑ e : Q.Arr, if Q.tgt e = v then arrCount Q (Q.src e) w else 0) -
      if v = w then 1 else 0 := by
  classical
  let Total : Type := {p : Σ e : InArr Q v, OutArr Q (Q.src e.1) // Q.tgt p.2.1 = w}
  have htot : Fintype.card Total =
      ∑ e : Q.Arr, if Q.tgt e = v then arrCount Q (Q.src e) w else 0 := by
    calc Fintype.card Total
        = Fintype.card (Σ e : InArr Q v, {e' : Q.Arr // Q.src e' = Q.src e.1 ∧ Q.tgt e' = w}) :=
          Fintype.card_congr
            { toFun := fun p => ⟨p.1.1, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
              invFun := fun q => ⟨⟨q.1, ⟨q.2.1, q.2.2.1⟩⟩, q.2.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
      _ = ∑ e : InArr Q v, arrCount Q (Q.src e.1) w := by
          simp only [Fintype.card_sigma, card_arr_eq]
      _ = _ := by
          rw [← Finset.sum_filter]
          exact (Finset.sum_subtype (Finset.univ.filter fun e : Q.Arr => Q.tgt e = v)
            (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            (fun e => arrCount Q (Q.src e) w)).symm
  rw [← htot]
  let Sub : Type := {t : Total // ¬ (t.1.1 = e₀ ∧ t.1.2.1 = e₀.1)}
  have hsub : Fintype.card {z : SyzInjIdx Q e₀ // Q.tgt z.1.2.1 = w} = Fintype.card Sub :=
    Fintype.card_congr
      { toFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
        invFun := fun t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hsub]
  by_cases hvw : v = w
  · subst hvw
    let t₀ : Total := ⟨⟨e₀, ⟨e₀.1, rfl⟩⟩, e₀.2⟩
    have hiff : ∀ t : Total, ¬ (t.1.1 = e₀ ∧ t.1.2.1 = e₀.1) ↔ t ≠ t₀ := by
      intro ⟨⟨e, e'⟩, _⟩
      constructor
      · intro hn heq
        exact hn ⟨congrArg (fun x : Total => x.1.1) heq, congrArg (fun x : Total => x.1.2.1) heq⟩
      · rintro hne ⟨he, he'⟩
        change e = e₀ at he
        change e'.1 = e₀.1 at he'
        subst e
        have he'eq : e' = ⟨e₀.1, rfl⟩ := Subtype.ext he'
        subst e'
        exact hne rfl
    simp only [↓reduceIte]
    refine (Fintype.card_congr (Equiv.subtypeEquivRight hiff)).trans ?_
    have hc := Fintype.card_subtype_compl (fun t : Total => t = t₀)
    have heq1 : Fintype.card {t : Total // t = t₀} = 1 := Fintype.card_unique
    simpa only [heq1] using hc
  · simp only [hvw, ↓reduceIte, Nat.sub_zero]
    refine Fintype.card_congr
      { toFun := fun t => t.1
        invFun := fun t => ⟨t, fun ⟨_, he'⟩ => hvw (e₀.2.symm.trans (he' ▸ t.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

private lemma card_cosyzProjIdx {u : Q.V} (e₀ : OutArr Q u) (w : Q.V) :
    Fintype.card {z : CosyzProjIdx Q e₀ // Q.src z.1.2.1 = w} =
      (∑ e : Q.Arr, if Q.src e = u then arrCount Q w (Q.tgt e) else 0) -
      if u = w then 1 else 0 := by
  classical
  let Total : Type := {p : Σ e : OutArr Q u, InArr Q (Q.tgt e.1) // Q.src p.2.1 = w}
  have htot : Fintype.card Total =
      ∑ e : Q.Arr, if Q.src e = u then arrCount Q w (Q.tgt e) else 0 := by
    calc Fintype.card Total
        = Fintype.card (Σ e : OutArr Q u, {e' : Q.Arr // Q.src e' = w ∧ Q.tgt e' = Q.tgt e.1}) :=
          Fintype.card_congr
            { toFun := fun p => ⟨p.1.1, ⟨p.1.2.1, p.2, p.1.2.2⟩⟩
              invFun := fun q => ⟨⟨q.1, ⟨q.2.1, q.2.2.2⟩⟩, q.2.2.1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
      _ = ∑ e : OutArr Q u, arrCount Q w (Q.tgt e.1) := by
          simp only [Fintype.card_sigma, card_arr_eq]
      _ = _ := by
          rw [← Finset.sum_filter]
          exact (Finset.sum_subtype (Finset.univ.filter fun e : Q.Arr => Q.src e = u)
            (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            (fun e => arrCount Q w (Q.tgt e))).symm
  rw [← htot]
  let Sub : Type := {t : Total // ¬ (t.1.1 = e₀ ∧ t.1.2.1 = e₀.1)}
  have hsub : Fintype.card {z : CosyzProjIdx Q e₀ // Q.src z.1.2.1 = w} = Fintype.card Sub :=
    Fintype.card_congr
      { toFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
        invFun := fun t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hsub]
  by_cases huw : u = w
  · subst huw
    let t₀ : Total := ⟨⟨e₀, ⟨e₀.1, rfl⟩⟩, e₀.2⟩
    have hiff : ∀ t : Total, ¬ (t.1.1 = e₀ ∧ t.1.2.1 = e₀.1) ↔ t ≠ t₀ := by
      intro ⟨⟨e, e'⟩, _⟩
      constructor
      · intro hn heq
        exact hn ⟨congrArg (fun x : Total => x.1.1) heq, congrArg (fun x : Total => x.1.2.1) heq⟩
      · rintro hne ⟨he, he'⟩
        change e = e₀ at he
        change e'.1 = e₀.1 at he'
        subst e
        have he'eq : e' = ⟨e₀.1, rfl⟩ := Subtype.ext he'
        subst e'
        exact hne rfl
    simp only [↓reduceIte]
    refine (Fintype.card_congr (Equiv.subtypeEquivRight hiff)).trans ?_
    have hc := Fintype.card_subtype_compl (fun t : Total => t = t₀)
    have heq1 : Fintype.card {t : Total // t = t₀} = 1 := Fintype.card_unique
    simpa only [heq1] using hc
  · simp only [huw, ↓reduceIte, Nat.sub_zero]
    refine Fintype.card_congr
      { toFun := fun t => t.1
        invFun := fun t => ⟨t, fun ⟨_, he'⟩ => huw (e₀.2.symm.trans (he' ▸ t.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

end RSZ

/-! ### Section 3: The 5-dimensional counterexample `A₅(K)` (refuting Q1 and Q3) -/

/-- Quiver `Q₅` with two vertices `{0, 1}`, one loop `0 : 0 → 0`, and two parallel arrows
`1, 2 : 1 → 0`. -/
private abbrev quiv5 : FinQuiv where
  V := Fin 2
  Arr := Fin 3
  instFV := inferInstance
  instDV := inferInstance
  instFA := inferInstance
  instDA := inferInstance
  src e := if e = 0 then 0 else 1
  tgt _ := 0

private lemma arrCount_quiv5 (u w : Fin 2) :
    RSZ.arrCount quiv5 u w = if w = 0 then (if u = 0 then 1 else 2) else 0 := by
  simp only [RSZ.arrCount, Fin.sum_univ_three]
  fin_cases u <;> fin_cases w <;> simp

private def m5Dual : Fin 2 → ℕ := ![6, 0]
private def m5Reg1 : Fin 2 → ℕ := ![2, 5]
private def m5Reg2 : Fin 2 → ℕ := ![2, 4]

private lemma quiv5_isSyzygy_dual (K : Type u) [Field K] :
    ∀ m : ℕ, 1 ≤ m →
      IsSyzygy m (regularDual K (RSZ K quiv5))
        (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Dual)) := by
  have h1 : IsSyzygy 1 (regularDual K (RSZ K quiv5))
      (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Dual)) := by
    let mI : Fin 2 → Fin 2 → ℕ := fun v => if v = 0 then ![4, 0] else ![2, 0]
    have hstep : IsSyzygy 1 (regularDual K (RSZ K quiv5))
        (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 (fun w => ∑ v : Fin 2, mI v w))) := by
      refine RSZ.isSyzygy_one_dual fun v => ?_
      fin_cases v
      · refine isSyzygy_congr_right
          (RSZ.isSyzygy_one_inj_nonempty (K := K) (Q := quiv5) (v := 0) ⟨0, rfl⟩)
          (RSZ.famToSSIso fun w => ?_)
        rw [RSZ.card_syzInjIdx]
        simp only [arrCount_quiv5, Fin.sum_univ_three]
        fin_cases w <;> simp [mI]
      · refine isSyzygy_congr_right
          (RSZ.isSyzygy_one_inj_empty (K := K) (Q := quiv5) 1 ⟨fun ⟨_, h⟩ => Fin.zero_ne_one h⟩)
          (RSZ.famToSSIso fun w => ?_)
        have hc : Fintype.card {e : OutArr quiv5 1 // quiv5.tgt e.1 = w} =
            Fintype.card {e : quiv5.Arr // quiv5.src e = 1 ∧ quiv5.tgt e = w} :=
          Fintype.card_congr
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hc, RSZ.card_arr_eq, arrCount_quiv5]
        fin_cases w <;> simp [mI]
    have heq : (fun w => ∑ v : Fin 2, mI v w) = m5Dual := by
      ext w; fin_cases w <;> simp [Fin.sum_univ_two, mI, m5Dual]
    exact heq ▸ hstep
  have hfix : IsSyzygy 1 (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Dual))
      (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Dual)) := by
    have hstep := RSZ.isSyzygy_one_ss (K := K) (Q := quiv5) m5Dual
    have heq : (fun w => ∑ u : Fin 2,
        m5Dual u * RSZ.arrCount quiv5 u w) = m5Dual := by
      ext w; fin_cases w <;> simp [Fin.sum_univ_two, arrCount_quiv5, m5Dual]
    exact heq ▸ hstep
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact h1
  | succ d ih => exact Nat.add_assoc 1 d 1 ▸ isSyzygy_trans ih hfix

private lemma quiv5_isCosyzygy_one (K : Type u) [Field K] :
    IsCosyzygy 1 (ModuleCat.of (RSZ K quiv5) (RSZ K quiv5))
      (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg1)) := by
  let mP : Fin 2 → Fin 2 → ℕ := fun u => if u = 0 then ![0, 2] else ![2, 3]
  have hstep : IsCosyzygy 1 (ModuleCat.of (RSZ K quiv5) (RSZ K quiv5))
      (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 (fun w => ∑ u : Fin 2, mP u w))) := by
    refine RSZ.isCosyzygy_one_reg fun u => ?_
    fin_cases u
    · refine isCosyzygy_congr_right
        (RSZ.isCosyzygy_one_proj_nonempty (K := K) (Q := quiv5) (u := 0) ⟨0, rfl⟩)
        (RSZ.famToSSIso fun w => ?_)
      rw [RSZ.card_cosyzProjIdx]
      simp only [arrCount_quiv5, Fin.sum_univ_three]
      fin_cases w <;> simp [mP]
    · refine isCosyzygy_congr_right
        (RSZ.isCosyzygy_one_proj_nonempty (K := K) (Q := quiv5) (u := 1) ⟨1, rfl⟩)
        (RSZ.famToSSIso fun w => ?_)
      rw [RSZ.card_cosyzProjIdx]
      simp only [arrCount_quiv5, Fin.sum_univ_three]
      fin_cases w <;> simp [mP]
  have heq : (fun w => ∑ u : Fin 2, mP u w) = m5Reg1 := by
    ext w; fin_cases w <;> simp [Fin.sum_univ_two, mP, m5Reg1]
  exact heq ▸ hstep

private lemma quiv5_isCosyzygy_add (K : Type u) [Field K] (k : ℕ) (hk : 1 ≤ k) :
    IsCosyzygy (1 + k) (ModuleCat.of (RSZ K quiv5) (RSZ K quiv5))
      (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg2)) := by
  have h12 : IsCosyzygy 1 (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg1))
      (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg2)) := by
    have hstep := RSZ.isCosyzygy_one_ss (K := K) (Q := quiv5) m5Reg1
    have heq : (fun u => ∑ v : Fin 2,
        m5Reg1 v * RSZ.arrCount quiv5 u v) = m5Reg2 := by
      ext u; fin_cases u <;> simp [arrCount_quiv5, m5Reg1, m5Reg2]
    exact heq ▸ hstep
  have h22 : IsCosyzygy 1 (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg2))
      (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg2)) := by
    have hstep := RSZ.isCosyzygy_one_ss (K := K) (Q := quiv5) m5Reg2
    have heq : (fun u => ∑ v : Fin 2,
        m5Reg2 v * RSZ.arrCount quiv5 u v) = m5Reg2 := by
      ext u; fin_cases u <;> simp [arrCount_quiv5, m5Reg2]
    exact heq ▸ hstep
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact isCosyzygy_trans (quiv5_isCosyzygy_one K) h12
  | succ d ih =>
      have hassoc : 1 + (1 + (d + 1)) = 1 + (1 + d) + 1 := by omega
      exact hassoc.symm ▸ isCosyzygy_trans ih h22

/-! ### Section 4: The 6-dimensional counterexample `A₆(K)` (refuting Q2 for all `i ≥ 1`) -/

/-- Quiver `Q₆` with three vertices `{0, 1, 2}` and arrows `0 : 2 → 0`, `1 : 2 → 1`, `2 : 2 → 2`. -/
private abbrev quiv6 : FinQuiv where
  V := Fin 3
  Arr := Fin 3
  instFV := inferInstance
  instDV := inferInstance
  instFA := inferInstance
  instDA := inferInstance
  src _ := 2
  tgt e := e

private lemma arrCount_quiv6 (u w : Fin 3) :
    RSZ.arrCount quiv6 u w = if u = 2 then 1 else 0 := by
  simp only [RSZ.arrCount, Fin.sum_univ_three]
  fin_cases u <;> fin_cases w <;> simp

private def m6Dual : Fin 3 → ℕ := ![2, 2, 2]
private def m6Reg : Fin 3 → ℕ := ![0, 0, 4]

private lemma quiv6_isSyzygy_dual (K : Type u) [Field K] :
    ∀ m : ℕ, 1 ≤ m →
      IsSyzygy m (regularDual K (RSZ K quiv6))
        (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Dual)) := by
  have h1 : IsSyzygy 1 (regularDual K (RSZ K quiv6))
      (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Dual)) := by
    let mI : Fin 3 → Fin 3 → ℕ := fun v w => if v = w then 0 else 1
    have hstep : IsSyzygy 1 (regularDual K (RSZ K quiv6))
        (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 (fun w => ∑ v : Fin 3, mI v w))) := by
      refine RSZ.isSyzygy_one_dual fun v => ?_
      refine isSyzygy_congr_right
        (RSZ.isSyzygy_one_inj_nonempty (K := K) (Q := quiv6) (v := v) ⟨v, rfl⟩)
        (RSZ.famToSSIso fun w => ?_)
      refine Eq.trans (by convert RSZ.card_syzInjIdx (Q := quiv6) (v := v) ⟨v, rfl⟩ w) ?_
      simp only [arrCount_quiv6, Fin.sum_univ_three]
      fin_cases v <;> fin_cases w <;> simp [mI]
    have heq : (fun w => ∑ v : Fin 3, mI v w) = m6Dual := by
      ext w; fin_cases w <;> simp [Fin.sum_univ_three, mI, m6Dual]
    exact heq ▸ hstep
  have hfix : IsSyzygy 1 (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Dual))
      (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Dual)) := by
    have hstep := RSZ.isSyzygy_one_ss (K := K) (Q := quiv6) m6Dual
    have heq : (fun w => ∑ u : Fin 3,
        m6Dual u * RSZ.arrCount quiv6 u w) = m6Dual := by
      ext w; fin_cases w <;> simp [arrCount_quiv6, m6Dual]
    exact heq ▸ hstep
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact h1
  | succ d ih => exact Nat.add_assoc 1 d 1 ▸ isSyzygy_trans ih hfix

private lemma quiv6_isCosyzygy_reg (K : Type u) [Field K] :
    ∀ m : ℕ, 1 ≤ m →
      IsCosyzygy m (ModuleCat.of (RSZ K quiv6) (RSZ K quiv6))
        (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Reg)) := by
  have h1 : IsCosyzygy 1 (ModuleCat.of (RSZ K quiv6) (RSZ K quiv6))
      (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Reg)) := by
    let mP : Fin 3 → Fin 3 → ℕ := fun u => if u = 2 then ![0, 0, 2] else ![0, 0, 1]
    have hstep : IsCosyzygy 1 (ModuleCat.of (RSZ K quiv6) (RSZ K quiv6))
        (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 (fun w => ∑ u : Fin 3, mP u w))) := by
      refine RSZ.isCosyzygy_one_reg fun u => ?_
      fin_cases u
      · refine isCosyzygy_congr_right
          (RSZ.isCosyzygy_one_proj_empty (K := K) (Q := quiv6) 0
            ⟨fun ⟨_, h⟩ => by simp [quiv6] at h⟩)
          (RSZ.famToSSIso fun w => ?_)
        have hc : Fintype.card {e : InArr quiv6 0 // quiv6.src e.1 = w} =
            Fintype.card {e : quiv6.Arr // quiv6.src e = w ∧ quiv6.tgt e = 0} :=
          Fintype.card_congr
            { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hc, RSZ.card_arr_eq, arrCount_quiv6]
        fin_cases w <;> simp [mP]
      · refine isCosyzygy_congr_right
          (RSZ.isCosyzygy_one_proj_empty (K := K) (Q := quiv6) 1
            ⟨fun ⟨_, h⟩ => by simp [quiv6] at h⟩)
          (RSZ.famToSSIso fun w => ?_)
        have hc : Fintype.card {e : InArr quiv6 1 // quiv6.src e.1 = w} =
            Fintype.card {e : quiv6.Arr // quiv6.src e = w ∧ quiv6.tgt e = 1} :=
          Fintype.card_congr
            { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hc, RSZ.card_arr_eq, arrCount_quiv6]
        fin_cases w <;> simp [mP]
      · refine isCosyzygy_congr_right
          (RSZ.isCosyzygy_one_proj_nonempty (K := K) (Q := quiv6) (u := 2) ⟨2, rfl⟩)
          (RSZ.famToSSIso fun w => ?_)
        refine (@Fintype.card_congr _ _ _ _ (Equiv.refl _)).trans
          ((RSZ.card_cosyzProjIdx (Q := quiv6) (u := 2) ⟨2, rfl⟩ w).trans ?_)
        simp only [arrCount_quiv6, Fin.sum_univ_three]
        fin_cases w <;> simp [mP]
    have heq : (fun w => ∑ u : Fin 3, mP u w) = m6Reg := by
      ext w; fin_cases w <;> simp [Fin.sum_univ_three, mP, m6Reg]
    exact heq ▸ hstep
  have hfix : IsCosyzygy 1 (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Reg))
      (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Reg)) := by
    have hstep := RSZ.isCosyzygy_one_ss (K := K) (Q := quiv6) m6Reg
    have heq : (fun u => ∑ v : Fin 3,
        m6Reg v * RSZ.arrCount quiv6 u v) = m6Reg := by
      ext u; fin_cases u <;> simp [Fin.sum_univ_three, arrCount_quiv6, m6Reg]
    exact heq ▸ hstep
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact h1
  | succ d ih => exact Nat.add_assoc 1 d 1 ▸ isCosyzygy_trans ih hfix

end RadicalSquareZero

/-! ### Section 5: Main exported theorems -/

@[expose] public section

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
  refine ⟨RSZ K quiv5, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact (RSZ.finrank_eq K quiv5).trans (by simp only [Fintype.card_fin])
  · refine ⟨ModuleCat.of _ (RSZ.SS K quiv5 m5Dual), ?_, quiv5_isSyzygy_dual K⟩
    exact (RSZ.vectorDimension_ss (K := K) (Q := quiv5) m5Dual).trans (by simp [m5Dual])
  · intro k hk
    have hP0 := quiv5_isCosyzygy_one K
    have hQ0 := quiv5_isCosyzygy_add K k hk
    have hdP0 : vectorDimension K (RSZ K quiv5)
        (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg1)) = 7 := by
      exact (RSZ.vectorDimension_ss (K := K) (Q := quiv5) m5Reg1).trans (by simp [m5Reg1])
    have hdQ0 : vectorDimension K (RSZ K quiv5)
        (ModuleCat.of (RSZ K quiv5) (RSZ.SS K quiv5 m5Reg2)) = 6 := by
      exact (RSZ.vectorDimension_ss (K := K) (Q := quiv5) m5Reg2).trans (by simp [m5Reg2])
    refine ⟨⟨_, _, hP0, hQ0, hdP0, hdQ0⟩, fun P Q hP hQ ⟨ePQ⟩ => ?_⟩
    obtain ⟨eP⟩ := isCosyzygy_unique hP hP0
    obtain ⟨eQ⟩ := isCosyzygy_unique hQ hQ0
    have h7 : vectorDimension K (RSZ K quiv5) P = 7 :=
      (vectorDimension_eq_of_iso eP).trans hdP0
    have h6 : vectorDimension K (RSZ K quiv5) Q = 6 :=
      (vectorDimension_eq_of_iso eQ).trans hdQ0
    have h76 : (7 : ℕ) = 6 := h7.symm.trans ((vectorDimension_eq_of_iso ePQ).trans h6)
    omega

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
  refine ⟨RSZ K quiv6, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact (RSZ.finrank_eq K quiv6).trans (by simp only [Fintype.card_fin])
  · have hdU : vectorDimension K (RSZ K quiv6)
        (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Dual)) = 6 := by
      exact (RSZ.vectorDimension_ss (K := K) (Q := quiv6) m6Dual).trans
        (by simp [Fin.sum_univ_three, m6Dual])
    have hdP : vectorDimension K (RSZ K quiv6)
        (ModuleCat.of (RSZ K quiv6) (RSZ.SS K quiv6 m6Reg)) = 4 := by
      exact (RSZ.vectorDimension_ss (K := K) (Q := quiv6) m6Reg).trans
        (by simp [Fin.sum_univ_three, m6Reg])
    exact ⟨_, _, hdU, hdP, quiv6_isSyzygy_dual K, quiv6_isCosyzygy_reg K⟩
  · intro i hi U P hU hP
    obtain ⟨eU⟩ := isSyzygy_unique hU (quiv6_isSyzygy_dual K i hi)
    obtain ⟨eP⟩ := isCosyzygy_unique hP (quiv6_isCosyzygy_reg K i hi)
    have h6 : vectorDimension K (RSZ K quiv6) U = 6 :=
      (vectorDimension_eq_of_iso eU).trans
        ((RSZ.vectorDimension_ss (K := K) (Q := quiv6) m6Dual).trans
          (by simp [Fin.sum_univ_three, m6Dual]))
    have h4 : vectorDimension K (RSZ K quiv6) P = 4 :=
      (vectorDimension_eq_of_iso eP).trans
        ((RSZ.vectorDimension_ss (K := K) (Q := quiv6) m6Reg).trans
          (by simp [Fin.sum_univ_three, m6Reg]))
    rw [h4, h6]
    omega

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
  intro hall
  obtain ⟨A, rA, aA, hfin, -, ⟨U, -, hU⟩, hnot⟩ := counterexample_all_periods (ULift.{u} ℚ)
  obtain ⟨P, Q, hP, hQ, hiso, -⟩ :=
    @hall (ULift.{u} ℚ) A _ rA aA hfin 1 1 le_rfl le_rfl U U
      (hU 1 le_rfl) (hU 2 (by omega)) ⟨Iso.refl U⟩
  exact (hnot 1 le_rfl).2 P Q hP hQ hiso

end

end Mathoverflow312311

set_option linter.hashCommand false in
/--
info: 'Mathoverflow312311.counterexample_all_periods' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow312311.counterexample_all_periods

set_option linter.hashCommand false in
/--
info: 'Mathoverflow312311.counterexample_dimension_all_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow312311.counterexample_dimension_all_indices

set_option linter.hashCommand false in
/--
info: 'Mathoverflow312311.not_mathoverflow_312311' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow312311.not_mathoverflow_312311
