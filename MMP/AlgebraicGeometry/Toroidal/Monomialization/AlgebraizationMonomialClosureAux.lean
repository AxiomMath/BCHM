module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_algebraization_general_closure`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_algebraization_general_closure` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_algebraization_general_closure

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry





/-- If every element of an ideal `𝔍` of a noetherian ring is killed, modulo `𝔎`, by an element
outside each prime not containing `𝔦`, then a power of `𝔦` multiplies `𝔍` into `𝔎`. -/
theorem exists_pow_mul_le_of_forall_prime {R : Type*} [CommRing R] [IsNoetherianRing R]
    (𝔎 𝔦 𝔍 : Ideal R)
    (h : ∀ a ∈ 𝔍, ∀ P : Ideal R, P.IsPrime → ¬ 𝔦 ≤ P → ∃ s ∉ P, s * a ∈ 𝔎) :
    ∃ l : ℕ, 𝔦 ^ l * 𝔍 ≤ 𝔎 := by
  classical
  let T : R → Ideal R := fun a =>
    { carrier := {s | s * a ∈ 𝔎}
      add_mem' := fun {x y} hx hy => by
        simpa [add_mul] using 𝔎.add_mem (show x * a ∈ 𝔎 from hx) (show y * a ∈ 𝔎 from hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show c • x * a ∈ 𝔎
        rw [smul_eq_mul, mul_assoc]
        exact 𝔎.mul_mem_left c hx }
  have hT : ∀ a ∈ 𝔍, ∃ n, 𝔦 ^ n ≤ T a := by
    intro a ha
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian 𝔦)
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hTP, hP⟩
    by_contra hcon
    obtain ⟨s, hs, hsa⟩ := h a ha P hP hcon
    exact hs (hTP hsa)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔍
  have hS' : ∀ a ∈ S, ∃ n, 𝔦 ^ n ≤ T a := fun a ha => hT a (hS ▸ Submodule.subset_span ha)
  choose! n hn using hS'
  refine ⟨S.sup n, ?_⟩
  rw [Ideal.mul_le]
  intro r hr a' ha'
  rw [← hS] at ha'
  induction ha' using Submodule.span_induction with
  | mem a ha =>
    have : r ∈ 𝔦 ^ n a := Ideal.pow_le_pow_right (Finset.le_sup ha) hr
    exact hn a ha this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact 𝔎.add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact 𝔎.mul_mem_left c hx

/-- Membership of the image of a ring element in an ideal extended to a localization at a prime. -/
theorem algebraMap_mem_map_iff_aux {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P] (I : Ideal R) (a : R) :
    algebraMap R S a ∈ I.map (algebraMap R S) ↔ ∃ t : R, t ∉ P ∧ t * a ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl]
  constructor
  · rintro ⟨⟨i, m⟩, h⟩
    rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c * m, (c * m).2, ?_⟩
    have : (c : R) * m * a = c * i := by
      calc (c : R) * m * a = c * (a * m) := by ring
        _ = _ := hc
    rw [this]
    exact I.mul_mem_left _ i.2
  · rintro ⟨t, ht, hta⟩
    refine ⟨⟨⟨t * a, hta⟩, ⟨t, ht⟩⟩, ?_⟩
    simp only [map_mul]
    ring

section Scheme

variable {X : Scheme.{u}}

/-- The generizations `y` of `x` at which the ideal `𝔦 ⊆ 𝒪_{X,x}` is not contained in the
maximal ideal of `𝒪_{X,y}` (pulled back to `𝒪_{X,x}`). -/
def genSet (x : X) (𝔦 : Ideal (X.presheaf.stalk x)) : Set X :=
  {y | y ⤳ x ∧ ∀ hy : y ⤳ x, ¬ 𝔦 ≤ (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap
    (X.presheaf.stalkSpecializes hy).hom}

theorem genSet_specializes {x : X} {𝔦 : Ideal (X.presheaf.stalk x)} {y : X}
    (h : y ∈ genSet x 𝔦) : y ⤳ x := h.1


theorem germ_comp_stalkSpecializes {x y : X} (V : X.Opens) (hxV : x ∈ V) (hyx : y ⤳ x)
    (hyV : y ∈ V) (a : Γ(X, V)) :
    (X.presheaf.stalkSpecializes hyx).hom ((X.presheaf.germ V x hxV).hom a) =
      (X.presheaf.germ V y hyV).hom a :=
  congrArg (fun F => F.hom a) (X.presheaf.germ_stalkSpecializes hxV hyx)



end Scheme

theorem stalkSpec_mem_max {B : Scheme.{u}} {p q : B} (e : p = q) (h : p ⤳ q)
    {z : B.presheaf.stalk q} (hz : z ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk q)) :
    (B.presheaf.stalkSpecializes h).hom z ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk p) := by
  subst e
  have : h = specializes_refl p := rfl
  subst this
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact hz

theorem stalkMap_mem_max {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {z : Y.presheaf.stalk (f.base x)}
    (hz : z ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base x))) :
    (f.stalkMap x).hom z ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
  exact fun hu => hz (IsLocalHom.map_nonunit _ hu)

/-- If `y ⤳ x` lies over the same point of the base as `x`, the extension of the maximal ideal of
the base stalk to `𝒪_{X,x}` is contained in the maximal ideal of `𝒪_{X,y}`. -/
theorem map_le_comap_maximalIdeal_of_eq {B B' X : Scheme.{u}} (m : B' ⟶ B) (n : X ⟶ B')
    (b₀ : B') (x : X) (hx : n.base x = b₀) (y : X) (hyx : y ⤳ x)
    (hy : (n ≫ m).base y = m.base b₀) :
    (((IsLocalRing.maximalIdeal (B.presheaf.stalk (m.base b₀))).map (m.stalkMap b₀).hom).map
      ((n.stalkMap x).hom.comp (B'.presheaf.stalkSpecializes (specializes_of_eq hx)).hom)) ≤
      (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap
        (X.presheaf.stalkSpecializes hyx).hom := by
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  have hny0 : n.base y ⤳ n.base x := hyx.map n.continuous
  have hny : n.base y ⤳ b₀ := hx ▸ hny0
  have hnm : m.base (n.base y) ⤳ m.base b₀ := hny.map m.continuous
  have e1 := Scheme.Hom.stalkSpecializes_stalkMap n y x hyx
  have e2 := B'.presheaf.stalkSpecializes_comp hny0 (specializes_of_eq hx)
  have e3 := Scheme.Hom.stalkSpecializes_stalkMap m (n.base y) b₀ hny
  have k : ∀ z, (X.presheaf.stalkSpecializes hyx).hom ((n.stalkMap x).hom
      ((B'.presheaf.stalkSpecializes (specializes_of_eq hx)).hom ((m.stalkMap b₀).hom z))) =
      (n.stalkMap y).hom ((m.stalkMap (n.base y)).hom
        ((B.presheaf.stalkSpecializes hnm).hom z)) := by
    intro z
    have h1 := congrArg (fun F => F.hom ((B'.presheaf.stalkSpecializes
      (specializes_of_eq hx)).hom ((m.stalkMap b₀).hom z))) e1
    have h2 := congrArg (fun F => F.hom ((m.stalkMap b₀).hom z)) e2
    have h3 := congrArg (fun F => F.hom z) e3
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2 h3
    rw [← h1, h2, ← h3]
  intro z hz
  rw [Ideal.mem_comap]
  show (X.presheaf.stalkSpecializes hyx).hom ((n.stalkMap x).hom
      ((B'.presheaf.stalkSpecializes (specializes_of_eq hx)).hom ((m.stalkMap b₀).hom z))) ∈ _
  rw [k]
  exact stalkMap_mem_max n y (stalkMap_mem_max m (n.base y) (stalkSpec_mem_max hy hnm hz))



end Helpers_lem_tzn1_or_algebraization_general_closure
