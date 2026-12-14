module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tsr_tor_snc_local_equation`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_tor_snc_local_equation` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_tor_snc_local_equation

universe u

open CategoryTheory AlgebraicGeometry

theorem exists_mem_forall_mul_mem_of_map_le' {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] {J J' : Ideal A} (hJ : J.FG)
    (h : J.map (algebraMap A S) ≤ J'.map (algebraMap A S)) : ∃ a ∈ M, ∀ g ∈ J, a * g ∈ J' := by
  classical
  obtain ⟨G, rfl⟩ := hJ
  have hg : ∀ g ∈ G, ∃ a ∈ M, a * g ∈ J' := by
    intro g hg
    have hmem : algebraMap A S g ∈ J'.map (algebraMap A S) :=
      h (Ideal.mem_map_of_mem _ (Ideal.subset_span hg))
    obtain ⟨⟨b, c⟩, hbc⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hmem
    rw [← map_mul] at hbc
    obtain ⟨d, hd⟩ := IsLocalization.exists_of_eq (M := M) hbc
    refine ⟨d * c, mul_mem d.2 c.2, ?_⟩
    have : (d : A) * c * g = d * b := by
      rw [← hd]
      ring
    rw [this]
    exact J'.mul_mem_left _ b.2
  choose! a ha hag using hg
  refine ⟨∏ g ∈ G, a g, prod_mem fun g hg => ha g hg, fun g hgJ => ?_⟩
  induction hgJ using Submodule.span_induction with
  | mem g hg =>
    rw [← Finset.mul_prod_erase G a hg, mul_comm (a g), mul_assoc]
    exact J'.mul_mem_left _ (hag g hg)
  | zero => simp
  | add u v _ _ hu hv =>
    rw [mul_add]
    exact J'.add_mem hu hv
  | smul c u _ hu =>
    rw [smul_eq_mul, mul_left_comm]
    exact J'.mul_mem_left _ hu

theorem map_le_map_of_isUnit_of_forall_mul_mem' {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {K K' : Ideal A} {b : A} (hb : IsUnit (f b)) (hK : ∀ g ∈ K, b * g ∈ K') :
    K.map f ≤ K'.map f := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hb, ← map_mul]
  exact Ideal.mem_map_of_mem _ (hK g hg)

theorem map_homOfLE_comp_apply' {Y : Scheme.{u}} {U V W : Y.Opens} (h1 : V ≤ W)
    (h2 : U ≤ V) (a : Γ(Y, W)) :
    (Y.presheaf.map (homOfLE h2).op).hom ((Y.presheaf.map (homOfLE h1).op).hom a) =
      (Y.presheaf.map (homOfLE (h2.trans h1)).op).hom a := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl


end Helpers_lem_tsr_tor_snc_local_equation
