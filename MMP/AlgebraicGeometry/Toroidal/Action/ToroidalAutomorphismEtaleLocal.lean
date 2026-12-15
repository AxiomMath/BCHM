module
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationIso
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux
import all MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism

/-!
# Toroidality of automorphisms is étale local

Let `g : X' ⟶ X` be an étale morphism of schemes over an algebraically closed field `k`, with `X'`
locally of finite type over `k`, and let `D ⊆ X` be a closed subscheme with reduced preimage
`D' = (g⁻¹ D)_red ⊆ X'`. Let `h`, `h'` be endomorphisms of `X`, `X'` with `g ∘ h' = h ∘ g`, and
let `x' ∈ X'` be a closed point fixed by `h'`, so that `x = g x'` is fixed by `h`. Then `h'` is
toroidal at `x'` with respect to `D'` if and only if `h` is toroidal at `x` with respect to `D`
(`IsToroidalEndomorphismAt`). Indeed, `g` identifies the henselizations of the local rings at `x'`
and `x`, compatibly with the maps induced by `h'` and `h` and with the branches of `D'` and `D`.

## Main results

* `isToroidalEndomorphismAt_iff_of_etale`: toroidality of `h'` at `x'` with respect to `D'` is
  equivalent to toroidality of `h` at `g x'` with respect to `D`.

## Implementation notes

* Abramovich and Karu work over `ℂ` with `X`, `X'` of finite type; here `ℂ` is replaced by any
  algebraically closed field `k` and only `X'` is assumed locally of finite type over `k`.
* The reduced preimage `g⁻¹(D)` is `(D.comap g).radical`. Abramovich and Karu also assume `D`
  reduced, `h`, `h'` automorphisms and `h(D) = D`, `h'(D') = D'`; toroidality only involves the
  minimal primes of `𝓘_D 𝒪^h_{X,x}`, which depend only on the radical, and the equivalence is a
  transport along the isomorphism of henselizations, so these assumptions are not needed.
* The fixed point `h (g x') = g x'` is derived from `h' x' = x'` and `h' ≫ g = g ≫ h`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section Aux

open IsLocalRing

private theorem isLocalHom_algHom_iff' {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) : IsLocalHom f ↔ IsLocalHom (f : A →+* B) :=
  ⟨fun h => ⟨h.map_nonunit⟩, fun h => ⟨h.map_nonunit⟩⟩

/-- A ring homomorphism out of a henselization `Hw` of `R`, compatible with a local homomorphism
`R → S` and a local homomorphism `S → Hx`, is local. -/
private theorem isLocalHom_of_compat {R S Hw Hx : Type*} [CommRing R]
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

/-- The universal property of the henselization: existence of the local lift. -/
private theorem exists_hom_of_isHenselization {R Rh T : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh]
    [CommRing T] [IsLocalRing T] [HenselianLocalRing T] (κ : R →+* T) [IsLocalHom κ] :
    ∃ F : Rh →+* T, IsLocalHom F ∧ F.comp (algebraMap R Rh) = κ := by
  letI : Algebra R T := κ.toAlgebra
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom κ)
  haveI : IsLocalHom (algebraMap R Rh) := IsLocalRing.IsHenselization.isLocalHom
    (L := IsLocalRing.ResidueField R)
  have hind : StacksDraft.IndEtale R Rh :=
    IsLocalRing.IsHenselization.ind_etale (R := R) (IsLocalRing.ResidueField R)
  have hres := (IsLocalRing.IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let F : Rh →ₐ[R] T := HenselianLocalRing.indEtaleAlgHom hind hres
  refine ⟨F.toRingHom, ?_, ?_⟩
  · exact (isLocalHom_algHom_iff' F).1 (HenselianLocalRing.isLocalHom_indEtaleAlgHom hind hres)
  · ext r
    exact F.commutes r

/-- The universal property of the henselization: uniqueness of the local lift. -/
private theorem hom_ext_of_isHenselization {R Rh T : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh]
    [CommRing T] [IsLocalRing T] [HenselianLocalRing T] (F G : Rh →+* T) [IsLocalHom F]
    [IsLocalHom G] (h : F.comp (algebraMap R Rh) = G.comp (algebraMap R Rh)) : F = G := by
  haveI : IsLocalHom (algebraMap R Rh) := IsLocalRing.IsHenselization.isLocalHom
    (L := IsLocalRing.ResidueField R)
  letI : Algebra R T := (F.comp (algebraMap R Rh)).toAlgebra
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom (F.comp (algebraMap R Rh)))
  have hind : StacksDraft.IndEtale R Rh :=
    IsLocalRing.IsHenselization.ind_etale (R := R) (IsLocalRing.ResidueField R)
  have hres := (IsLocalRing.IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let F' : Rh →ₐ[R] T := { F with commutes' := fun r => rfl }
  let G' : Rh →ₐ[R] T :=
    { G with commutes' := fun r => (congrArg (fun φ => φ r) h).symm }
  have hF : IsLocalHom F' := (isLocalHom_algHom_iff' F').2 ‹_›
  have hG : IsLocalHom G' := (isLocalHom_algHom_iff' G').2 ‹_›
  have := (HenselianLocalRing.indEtaleAlgHom_unique hind hres F' hF).trans
    (HenselianLocalRing.indEtaleAlgHom_unique hind hres G' hG).symm
  ext x
  exact congrArg (fun φ : Rh →ₐ[R] T => φ x) this

private theorem map_equiv_maximalIdeal {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (E : A ≃+* B) : Ideal.map E (maximalIdeal A) = maximalIdeal B :=
  IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv E (p := maximalIdeal A))

/-- Transport of the toroidality condition along a ring isomorphism. -/
private theorem toroidalCond_iff {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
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
        rwa [← map_equiv_maximalIdeal E, hmem] at hb
      have := h2 _ hb'
      have e : E.symm (σ' b - b) = σ (E.symm b) - E.symm b := by
        rw [map_sub]
        congr 1
        rw [E.symm_apply_eq]
        simpa using (hσ (E.symm b)).symm
      rwa [e]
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
        rw [← map_equiv_maximalIdeal E]
        exact Ideal.mem_map_of_mem _ ha
      have := h2 _ hb
      rw [hK, hmem] at this
      have e : E.symm (σ' (E a) - E a) = σ a - a := by
        rw [map_sub, ← hσ]; simp
      rwa [e] at this

private theorem minimalPrimes_eq_of_radical_eq {R : Type*} [CommRing R] {I J : Ideal R}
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

private theorem minimalPrimes_map_equiv {A B : Type*} [CommRing A] [CommRing B] (E : A ≃+* B)
    (J : Ideal A) : (J.map E).minimalPrimes = Ideal.map E '' J.minimalPrimes := by
  have := Ideal.minimalPrimes_map_of_surjective (f := E.toRingHom) E.surjective J
  have hk : RingHom.ker E.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot E.toRingHom).1 E.injective
  rwa [hk, sup_bot_eq] at this

private theorem branches_map_equiv {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A]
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

/-- A ring endomorphism `hs` of a local ring `R` is toroidal with respect to an ideal `I` if for
every henselization `Rh` of `R` and every endomorphism `σ` of `Rh` lifting `hs`, `σ` fixes each
minimal prime of `I Rh` and `σ a - a ∈ 𝔪² + ∑ 𝔭` for every `a` in the maximal ideal `𝔪` of `Rh`,
the sum running over the minimal primes `𝔭` of `I Rh`. -/
private def ToroidalCond {R : Type u} [CommRing R] [IsLocalRing R] (hs : R →+* R)
    (I : Ideal R) : Prop :=
  ∀ (Rh : Type u) [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] (σ : Rh →+* Rh),
    σ.comp (algebraMap R Rh) = (algebraMap R Rh).comp hs →
    (∀ 𝔭 ∈ (I.map (algebraMap R Rh)).minimalPrimes, 𝔭.map σ = 𝔭) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal Rh,
        σ a - a ∈ IsLocalRing.maximalIdeal Rh ^ 2 ⊔ sSup (I.map (algebraMap R Rh)).minimalPrimes

section Bijective

variable {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
  (ψ : R →+* R') [IsLocalHom ψ] (hs : R →+* R) (hs' : R' →+* R') [IsLocalHom hs] [IsLocalHom hs']
  (hc : ψ.comp hs = hs'.comp ψ) (I : Ideal R) (I' : Ideal R')
  (hI : I'.radical = (I.map ψ).radical)
  (hbij : ∀ (Rh Rh' : Type u) [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] [CommRing Rh']
    [IsLocalRing Rh'] [Algebra R' Rh']
    [IsLocalRing.IsHenselization R' (IsLocalRing.ResidueField R') Rh'] (E : Rh →+* Rh'),
    E.comp (algebraMap R Rh) = (algebraMap R' Rh').comp ψ → Function.Bijective E)

include hc hI hbij

private theorem toroidalCond_of_bijective_mp (H : ToroidalCond hs I) :
    ToroidalCond hs' I' := by
  intro Rh' _ _ _ _ σ' hσ'
  obtain ⟨Rh, _, _, _, hRh⟩ := IsLocalRing.exists_isHenselization_residueField R
  haveI : IsLocalHom (algebraMap R' Rh') := IsLocalRing.IsHenselization.isLocalHom
    (L := IsLocalRing.ResidueField R')
  haveI : IsLocalHom σ' := isLocalHom_of_compat (R := R') hs' σ' hσ'
  haveI : HenselianLocalRing Rh' :=
    IsLocalRing.IsHenselization.henselian R' (IsLocalRing.ResidueField R')
  haveI : IsLocalHom (algebraMap R Rh) := IsLocalRing.IsHenselization.isLocalHom
    (L := IsLocalRing.ResidueField R)
  obtain ⟨E, hEl, hE⟩ := exists_hom_of_isHenselization (R := R) (Rh := Rh) (T := Rh')
    ((algebraMap R' Rh').comp ψ)
  let Ee : Rh ≃+* Rh' := RingEquiv.ofBijective E (hbij Rh Rh' E hE)
  let σ : Rh →+* Rh := (Ee.symm.toRingHom.comp σ').comp Ee.toRingHom
  have hσE : ∀ a, Ee (σ a) = σ' (Ee a) := fun a => by simp [σ]
  have hσ : σ.comp (algebraMap R Rh) = (algebraMap R Rh).comp hs := by
    ext r
    have h1 : Ee (algebraMap R Rh r) = algebraMap R' Rh' (ψ r) :=
      congrArg (fun φ => φ r) hE
    apply Ee.injective
    change Ee (σ (algebraMap R Rh r)) = Ee (algebraMap R Rh (hs r))
    rw [hσE, h1]
    have h2 : Ee (algebraMap R Rh (hs r)) = algebraMap R' Rh' (ψ (hs r)) :=
      congrArg (fun φ => φ (hs r)) hE
    rw [h2]
    have h3 := congrArg (fun φ => φ (ψ r)) hσ'
    have h4 := congrArg (fun φ => φ r) hc
    simp only [RingHom.comp_apply] at h3 h4
    rw [h3, ← h4]
  have hB := branches_map_equiv ψ (algebraMap R Rh) (algebraMap R' Rh') Ee
    (RingHom.ext fun r => congrArg (fun φ => φ r) hE) I I' hI
  exact (toroidalCond_iff Ee σ σ' hσE _ _ hB).1 (H Rh σ hσ)

private theorem toroidalCond_of_bijective_mpr (H' : ToroidalCond hs' I') :
    ToroidalCond hs I := by
  intro Rh _ _ _ _ σ hσ
  obtain ⟨Rh', _, _, _, hRh'⟩ := IsLocalRing.exists_isHenselization_residueField R'
  haveI : IsLocalHom (algebraMap R Rh) := IsLocalRing.IsHenselization.isLocalHom
    (L := IsLocalRing.ResidueField R)
  haveI : IsLocalHom (algebraMap R' Rh') := IsLocalRing.IsHenselization.isLocalHom
    (L := IsLocalRing.ResidueField R')
  haveI : IsLocalHom σ := isLocalHom_of_compat (R := R) hs σ hσ
  haveI : HenselianLocalRing Rh' :=
    IsLocalRing.IsHenselization.henselian R' (IsLocalRing.ResidueField R')
  obtain ⟨E, hEl, hE⟩ := exists_hom_of_isHenselization (R := R) (Rh := Rh) (T := Rh')
    ((algebraMap R' Rh').comp ψ)
  obtain ⟨σ', hσ'l, hσ'⟩ := exists_hom_of_isHenselization (R := R') (Rh := Rh') (T := Rh')
    ((algebraMap R' Rh').comp hs')
  let Ee : Rh ≃+* Rh' := RingEquiv.ofBijective E (hbij Rh Rh' E hE)
  have hσE : ∀ a, Ee (σ a) = σ' (Ee a) := by
    intro a
    have := hom_ext_of_isHenselization (R := R) (Rh := Rh) (T := Rh') (E.comp σ)
      (σ'.comp E) (by
        ext r
        have h1 := congrArg (fun φ => φ r) hE
        have h2 := congrArg (fun φ => φ r) hσ
        have h3 := congrArg (fun φ => φ (ψ r)) hσ'
        have h4 := congrArg (fun φ => φ r) hc
        have h5 := congrArg (fun φ => φ (hs r)) hE
        simp only [RingHom.comp_apply] at h1 h2 h3 h4 h5 ⊢
        rw [h2, h5, h1, h3, ← h4])
    exact congrArg (fun φ => φ a) this
  have hB := branches_map_equiv ψ (algebraMap R Rh) (algebraMap R' Rh') Ee
    (RingHom.ext fun r => congrArg (fun φ => φ r) hE) I I' hI
  exact (toroidalCond_iff Ee σ σ' hσE _ _ hB).2 (H' Rh' σ' hσ')

/-- Toroidality is invariant under a local homomorphism of local rings inducing isomorphisms of
henselizations. -/
private theorem toroidalCond_iff_of_bijective :
    ToroidalCond hs I ↔ ToroidalCond hs' I' :=
  ⟨toroidalCond_of_bijective_mp ψ hs hs' hc I I' hI hbij,
    toroidalCond_of_bijective_mpr ψ hs hs' hc I I' hI hbij⟩

end Bijective

/-- The stalk of the radical of an ideal sheaf has the same radical as the stalk of the sheaf. -/
private theorem radical_stalk_radical {X : Scheme.{u}} (K : X.IdealSheafData) (y : X) :
    (IdealSheafData.stalk K.radical y).radical = (IdealSheafData.stalk K y).radical := by
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := y) (U := ⊤) (by simp)
  rw [IdealSheafData.stalk_eq_map_germ _ y ⟨U, hU⟩ hyU,
    IdealSheafData.stalk_eq_map_germ _ y ⟨U, hU⟩ hyU, Scheme.IdealSheafData.radical_ideal]
  refine le_antisymm ?_ ?_
  · rw [Ideal.radical_le_radical_iff]
    exact Ideal.map_radical_le _
  · exact Ideal.radical_mono (Ideal.map_mono Ideal.le_radical)

private lemma stalkCongr_trans_hom' {X : Scheme} {a b c : X} (hab : a = b) (hbc : b = c)
    (hac : a = c) :
    (X.presheaf.stalkCongr (.of_eq hab)).hom ≫ (X.presheaf.stalkCongr (.of_eq hbc)).hom =
      (X.presheaf.stalkCongr (.of_eq hac)).hom := by
  subst_vars
  simp

/-- The stalk maps of `h` and `h'` are compatible with the stalk map of `g`. -/
private theorem stalkMap_compat {X X' : Scheme} (g : X' ⟶ X) (h : X ⟶ X) (h' : X' ⟶ X')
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

/-- **Toroidality is étale local.** Let `g : X' ⟶ X` be an étale morphism of `k`-schemes, `k`
algebraically closed and `X'` locally of finite type over `k`, let `D` be a closed subscheme of `X`
and `D' = (g⁻¹ D)_red`. Let `h`, `h'` be endomorphisms of `X`, `X'` with `h' ≫ g = g ≫ h` and let
`x'` be a closed point of `X'` fixed by `h'`. Then `h'` is toroidal at `x'` with respect to `D'` if
and only if `h` is toroidal at `g x'` with respect to `D`. -/
@[mmp "lem_tzn1_qt_toroidal_etale"]
public theorem isToroidalEndomorphismAt_iff_of_etale {k : Type u} [Field k] [IsAlgClosed k]
    {X X' : Scheme.{u}} (s : X ⟶ Spec (.of k)) (s' : X' ⟶ Spec (.of k))
    [LocallyOfFiniteType s'] (g : X' ⟶ X) [Etale g] (hg : g ≫ s = s')
    (D : X.IdealSheafData) (D' : X'.IdealSheafData) (hD : D' = (D.comap g).radical)
    (h : X ⟶ X) (h' : X' ⟶ X') (hcomm : h' ≫ g = g ≫ h)
    {x' : X'} (hx'c : IsClosed ({x'} : Set X')) (hx' : h' x' = x') :
    IsToroidalEndomorphismAt h' D' x' hx' ↔
      IsToroidalEndomorphismAt h D (g x')
        (by rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply, hx']) := by
  have hx : h (g x') = g x' := by
    rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply, hx']
  haveI hls : IsLocalHom
      ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap (g x')).hom := by
    rw [CommRingCat.hom_comp]
    haveI : IsLocalHom (X.presheaf.stalkCongr (.of_eq hx.symm)).hom.hom :=
      isLocalHom_of_iso _
    infer_instance
  haveI hls' : IsLocalHom
      ((X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫ h'.stalkMap x').hom := by
    rw [CommRingCat.hom_comp]
    haveI : IsLocalHom (X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom.hom :=
      isLocalHom_of_iso _
    infer_instance
  have hc : (g.stalkMap x').hom.comp
      ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap (g x')).hom =
      ((X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫ h'.stalkMap x').hom.comp
        (g.stalkMap x').hom := by
    have e := congrArg CommRingCat.Hom.hom (stalkMap_compat g h h' hcomm hx' hx)
    simpa [CommRingCat.hom_comp, RingHom.comp_assoc] using e
  have hI : (IdealSheafData.stalk D' x').radical =
      ((IdealSheafData.stalk D (g x')).map (g.stalkMap x').hom).radical := by
    rw [hD, radical_stalk_radical, Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_aux]
  change ToroidalCond ((X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫ h'.stalkMap x').hom
      (IdealSheafData.stalk D' x') ↔
    ToroidalCond ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap (g x')).hom
      (IdealSheafData.stalk D (g x'))
  refine (toroidalCond_iff_of_bijective (g.stalkMap x').hom _ _ hc _ _ hI ?_).symm
  intro Rh Rh' _ _ _ _ _ _ _ _ E hE
  exact bijective_henselizationMap_of_etale s' s g hg hx'c Rh Rh' E hE

end MMP
