module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux

/-!
Helpers of card `lem_tzn1_qt_toroidal_etale`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_toroidal_etale` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_toroidal_etale

universe u

open CategoryTheory AlgebraicGeometry
open IsLocalRing




section Aux


theorem isLocalHom_algHom_iff' {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) : IsLocalHom f ↔ IsLocalHom (f : A →+* B) :=
  ⟨fun h => ⟨h.map_nonunit⟩, fun h => ⟨h.map_nonunit⟩⟩

/-- A ring homomorphism out of a henselization `Hw` of `R`, compatible with a local homomorphism
`R → S` and a local homomorphism `S → Hx`, is local. -/
theorem isLocalHom_of_compat {R S Hw Hx : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] [CommRing Hw] [IsLocalRing Hw] [CommRing Hx]
    [IsLocalRing Hx] [Algebra R Hw] [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Hw]
    (f : R →+* S) [IsLocalHom f] [Algebra S Hx] [IsLocalHom (algebraMap S Hx)] (g : Hw →+* Hx)
    (hg : g.comp (algebraMap R Hw) = (algebraMap S Hx).comp f) : IsLocalHom g := by
  have h1 := IsLocalRing.map_maximalIdeal_le f
  have h2 := IsLocalRing.map_maximalIdeal_le (algebraMap S Hx)
  have key : Ideal.map g (IsLocalRing.maximalIdeal Hw) ≤ IsLocalRing.maximalIdeal Hx := by
    rw [← IsLocalRing.IsHenselization.map_maximalIdeal (R := R)
      (L := IsLocalRing.ResidueField R) (Rh := Hw), Ideal.map_map, hg, ← Ideal.map_map]
    exact (Ideal.map_mono h1).trans h2
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hmem : a ∈ IsLocalRing.maximalIdeal Hw := hna
  exact key (Ideal.mem_map_of_mem g hmem) ha



theorem map_equiv_maximalIdeal {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (E : A ≃+* B) : Ideal.map E (maximalIdeal A) = maximalIdeal B := by
  haveI := (Ideal.map_isMaximal_of_equiv E (p := maximalIdeal A))
  exact (IsLocalRing.eq_maximalIdeal this)

/-- Transport of the toroidality condition along a ring isomorphism. -/
theorem toroidalCond_iff {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (E : A ≃+* B) (σ : A →+* A) (σ' : B →+* B) (hσ : ∀ a, E (σ a) = σ' (E a))
    (Bs : Set (Ideal A)) (Bs' : Set (Ideal B)) (hB : Bs' = Ideal.map E '' Bs) :
    ((∀ 𝔭 ∈ Bs, 𝔭.map σ = 𝔭) ∧ ∀ a ∈ maximalIdeal A, σ a - a ∈ maximalIdeal A ^ 2 ⊔ sSup Bs) ↔
    ((∀ 𝔭 ∈ Bs', 𝔭.map σ' = 𝔭) ∧
      ∀ a ∈ maximalIdeal B, σ' a - a ∈ maximalIdeal B ^ 2 ⊔ sSup Bs') := by
  have hK : maximalIdeal B ^ 2 ⊔ sSup Bs' = Ideal.map E (maximalIdeal A ^ 2 ⊔ sSup Bs) := by
    rw [Ideal.map_sup, Ideal.map_pow, map_equiv_maximalIdeal, hB, Ideal.map_sSup, sSup_image]
  have hmap : ∀ I : Ideal A, (I.map σ).map E = (I.map E).map σ' := by
    intro I
    have h1 := Ideal.map_map (f := σ) (g := E.toRingHom) (I := I)
    have h2 := Ideal.map_map (f := E.toRingHom) (g := σ') (I := I)
    have h3 : E.toRingHom.comp σ = σ'.comp E.toRingHom := by ext a; exact hσ a
    change Ideal.map E.toRingHom (Ideal.map σ I) = Ideal.map σ' (Ideal.map E.toRingHom I)
    rw [h1, h2, h3]
  have hmem : ∀ (I : Ideal A) (b : B), b ∈ I.map E ↔ E.symm b ∈ I := by
    intro I b
    rw [← Ideal.comap_symm]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hB]
      rintro _ ⟨𝔭, h𝔭, rfl⟩
      rw [← hmap, h1 𝔭 h𝔭]
    · intro b hb
      rw [hK, hmem]
      have hb' : E.symm b ∈ maximalIdeal A := by
        rw [← map_equiv_maximalIdeal E, hmem] at hb; exact hb
      have := h2 _ hb'
      have e : E.symm (σ' b - b) = σ (E.symm b) - E.symm b := by
        rw [map_sub]
        congr 1
        rw [E.symm_apply_eq]
        simpa using (hσ (E.symm b)).symm
      rw [e]; exact this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro 𝔭 h𝔭
      have := h1 _ (hB ▸ Set.mem_image_of_mem _ h𝔭)
      rw [← hmap] at this
      have h4 := congrArg (Ideal.comap E.toRingHom) this
      change Ideal.comap E.toRingHom (Ideal.map E.toRingHom _) =
        Ideal.comap E.toRingHom (Ideal.map E.toRingHom _) at h4
      have hb : Function.Bijective E.toRingHom := E.bijective
      rwa [Ideal.comap_map_of_bijective E.toRingHom hb,
        Ideal.comap_map_of_bijective E.toRingHom hb] at h4
    · intro a ha
      have hb : E a ∈ maximalIdeal B := by
        rw [← map_equiv_maximalIdeal E]; exact Ideal.mem_map_of_mem _ ha
      have := h2 _ hb
      rw [hK, hmem] at this
      have e : E.symm (σ' (E a) - E a) = σ a - a := by
        rw [map_sub, ← hσ]; simp
      rwa [e] at this

theorem minimalPrimes_eq_of_radical_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I.radical = J.radical) : I.minimalPrimes = J.minimalPrimes := by
  have : (fun q : Ideal R => q.IsPrime ∧ I ≤ q) = (fun q : Ideal R => q.IsPrime ∧ J ≤ q) := by
    funext q
    apply propext
    refine and_congr_right fun hq => ?_
    rw [← hq.radical_le_iff (I := I), h, hq.radical_le_iff]
  ext p
  simp only [Ideal.minimalPrimes, Set.mem_setOf_eq]
  unfold Ideal.IsMinimalPrime
  rw [this]

theorem minimalPrimes_map_equiv {A B : Type*} [CommRing A] [CommRing B] (E : A ≃+* B)
    (J : Ideal A) : (J.map E).minimalPrimes = Ideal.map E '' J.minimalPrimes := by
  have := Ideal.minimalPrimes_map_of_surjective (f := E.toRingHom) E.surjective J
  have hk : RingHom.ker E.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot E.toRingHom).1 E.injective
  rw [hk, sup_bot_eq] at this
  exact this

theorem branches_map_equiv {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A]
    [CommRing B] (ψ : R →+* R') (ι : R →+* A) (ι' : R' →+* B) (E : A ≃+* B)
    (hE : E.toRingHom.comp ι = ι'.comp ψ) (I : Ideal R) (I' : Ideal R')
    (hI : I'.radical = (I.map ψ).radical) :
    (I'.map ι').minimalPrimes = Ideal.map E '' (I.map ι).minimalPrimes := by
  have h1 : (I'.map ι').radical = ((I.map ψ).map ι').radical := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.radical_le_radical_iff]
      calc I'.map ι' ≤ (I'.radical).map ι' := Ideal.map_mono Ideal.le_radical
        _ = ((I.map ψ).radical).map ι' := by rw [hI]
        _ ≤ ((I.map ψ).map ι').radical := Ideal.map_radical_le ι'
    · rw [Ideal.radical_le_radical_iff]
      calc (I.map ψ).map ι' ≤ ((I.map ψ).radical).map ι' := Ideal.map_mono Ideal.le_radical
        _ = I'.radical.map ι' := by rw [hI]
        _ ≤ (I'.map ι').radical := Ideal.map_radical_le ι'
  rw [minimalPrimes_eq_of_radical_eq h1, Ideal.map_map, ← hE, ← Ideal.map_map]
  exact minimalPrimes_map_equiv E _

/-- The toroidality condition for a ring endomorphism `hs` of a local ring `R` and an ideal `I`:
the condition of `MMP.IsToroidalEndomorphismAt` at the level of local rings. -/
def ToroidalCond {R : Type u} [CommRing R] [IsLocalRing R] (hs : R →+* R)
    (I : Ideal R) : Prop :=
  ∀ (Rh : Type u) [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] (σ : Rh →+* Rh),
    σ.comp (algebraMap R Rh) = (algebraMap R Rh).comp hs →
    (∀ 𝔭 ∈ (I.map (algebraMap R Rh)).minimalPrimes, 𝔭.map σ = 𝔭) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal Rh,
        σ a - a ∈ IsLocalRing.maximalIdeal Rh ^ 2 ⊔ sSup (I.map (algebraMap R Rh)).minimalPrimes


/-- The stalk of the radical of an ideal sheaf has the same radical as the stalk of the sheaf. -/
theorem radical_stalk_radical {X : Scheme.{u}} (K : X.IdealSheafData) (y : X) :
    (IdealSheafData.stalk K.radical y).radical = (IdealSheafData.stalk K y).radical := by
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := y) (U := ⊤) (by simp)
  rw [IdealSheafData.stalk_eq_map_germ _ y ⟨U, hU⟩ hyU,
    IdealSheafData.stalk_eq_map_germ _ y ⟨U, hU⟩ hyU, Scheme.IdealSheafData.radical_ideal]
  refine le_antisymm ?_ ?_
  · rw [Ideal.radical_le_radical_iff]; exact Ideal.map_radical_le _
  · exact Ideal.radical_mono (Ideal.map_mono Ideal.le_radical)

lemma stalkCongr_trans_hom' {X : Scheme} {a b c : X} (hab : a = b) (hbc : b = c)
    (hac : a = c) :
    (X.presheaf.stalkCongr (.of_eq hab)).hom ≫ (X.presheaf.stalkCongr (.of_eq hbc)).hom =
      (X.presheaf.stalkCongr (.of_eq hac)).hom := by
  subst_vars; simp

/-- The stalk maps of `h` and `h'` are compatible with the stalk map of `g`. -/
theorem stalkMap_compat {X X' : Scheme} (g : X' ⟶ X) (h : X ⟶ X) (h' : X' ⟶ X')
    (hcomm : h' ≫ g = g ≫ h) {x' : X'} (hx' : h' x' = x') (hx : h (g x') = g x') :
    (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap (g x') ≫ g.stalkMap x' =
      g.stalkMap x' ≫ (X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫ h'.stalkMap x' := by
  have e1 := Scheme.Hom.stalkMap_congr_point g x' (h' x') hx'.symm
  have e2 := Scheme.Hom.stalkMap_congr_hom (h' ≫ g) (g ≫ h) hcomm x'
  rw [← Category.assoc (g.stalkMap x'), e1, Category.assoc, ← Scheme.Hom.stalkMap_comp (h') g, e2,
    Scheme.Hom.stalkMap_comp g h]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  congr 1
  exact (stalkCongr_trans_hom' (a := g x') (b := g (h' x')) (c := h (g x')) (congrArg g hx'.symm)
    (by rw [← Scheme.Hom.comp_apply, hcomm]; rfl) hx.symm).symm

end Aux

end Helpers_lem_tzn1_qt_toroidal_etale
