module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_or_derivation_monomial_multiple`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_derivation_monomial_multiple` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_derivation_monomial_multiple

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TopologicalSpace
open TopologicalSpace




section DerivationAlgebra

lemma d_pow_succ {A : Type*} [CommRing A] (d : A →+ A)
    (hd : ∀ x y, d (x * y) = x * d y + y * d x) (x : A) (n : ℕ) :
    d (x ^ (n + 1)) = ((n + 1 : ℕ) : A) * x ^ n * d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', hd, ih]
    push_cast
    ring




end DerivationAlgebra

section LocalToGlobal


lemma mem_primeIdealOf_iff {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) (x : V)
    (s : Γ(X, V)) : s ∈ (hV.primeIdealOf x).asIdeal ↔
      X.presheaf.germ V x x.2 s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := hV.isLocalization_stalk x
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x) _ s).symm

lemma germ_injective_of_isDomain {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    [IsDomain Γ(X, V)] (x : V) : Function.Injective (X.presheaf.germ V x x.2) := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := hV.isLocalization_stalk x
  exact IsLocalization.injective (X.presheaf.stalk x)
    (hV.primeIdealOf x).asIdeal.primeCompl_le_nonZeroDivisors

lemma fromSpec_mem {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (p : PrimeSpectrum Γ(X, V)) : hV.fromSpec p ∈ V := by
  have : hV.fromSpec p ∈ Set.range hV.fromSpec := ⟨p, rfl⟩
  rwa [hV.range_fromSpec] at this

lemma primeIdealOf_fromSpec {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (p : PrimeSpectrum Γ(X, V)) : hV.primeIdealOf ⟨hV.fromSpec p, fromSpec_mem hV p⟩ = p := by
  apply hV.fromSpec.isOpenEmbedding.injective
  exact hV.fromSpec_primeIdealOf _



lemma germ_res_top {X : Scheme.{u}} (W : X.Opens) (z : X) (hz : z ∈ W) (a : Γ(X, ⊤)) :
    X.presheaf.germ W z hz (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a) =
      X.presheaf.germ ⊤ z trivial a := by
  have := X.presheaf.germ_res_apply (homOfLE (le_top : W ≤ ⊤)) z hz a
  erw [this]

lemma res_res {X : Scheme.{u}} {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Γ(X, W)) : X.presheaf.map (homOfLE hUV).op (X.presheaf.map (homOfLE hVW).op s) =
      X.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl


end LocalToGlobal

section Toric


lemma exists_add_eq_nsmul_sum' {Q ι : Type*} [AddCommMonoid Q] [Fintype ι] (g : ι → Q)
    (hg : AddSubmonoid.closure (Set.range g) = ⊤) (c : Q) :
    ∃ (n : ℕ) (c' : Q), c + c' = n • ∑ i, g i := by
  classical
  have hc : c ∈ AddSubmonoid.closure (Set.range g) := by rw [hg]; trivial
  induction hc using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, ∑ j ∈ Finset.univ.erase i, g j, by
      rw [one_nsmul, Finset.add_sum_erase _ _ (Finset.mem_univ i)]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    exact ⟨n + m, a + b, by rw [add_nsmul, ← ha, ← hb]; abel⟩



end Toric

end Helpers_lem_tzn1_or_derivation_monomial_multiple
