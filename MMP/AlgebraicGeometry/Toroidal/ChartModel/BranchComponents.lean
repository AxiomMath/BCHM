module
public import MMP.RingTheory.Henselian.HenselizationContraction
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.Defs
public import MMP.AlgebraicGeometry.Toric.BoundaryPointFace
public import MMP.RingTheory.Henselian.HenselizationNormalDomain
public import MMP.RingTheory.Henselian.HenselizationQuotientResidueField
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux

/-!
# Branches of the model of a toroidal chart are the toric boundary components

Let `(V, u_1, …, u_r)` be a base chart of `(B, D_B)` (`IsBaseChart`), `Q` a toric monoid with
a homomorphism `θ : ℕ^r → Q` and `m ≥ 0`, and let `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` be the model of a
toroidal chart, with boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m` and smooth projection
`ϖ : M → 𝔸_Q`. For a point `x ∈ M` with image `a = ϖ x` and a henselization `R = 𝒪^h_{M,x}`,
the branches of `∂M` at `x` (`IdealSheafData.branches`) are exactly the ideals `I_E R`, where
`E` runs over the irreducible components of `∂𝔸_Q` containing `a` and `I_E ⊆ k[Q]` is the reduced
ideal of `E`, extended along `k[Q] → 𝒪_{M,x} → R`.

## Main results

* `IsBaseChart.branches_toroidalModel_eq_map_vanishingIdeal`: the set of branches of the
  boundary of the model `M` at `x` is the set of the `I_E 𝒪^h_{M,x}` for the irreducible
  components `E ∋ ϖ x` of `∂𝔸_Q`.

## Implementation notes

* The model `M` is the affine space `𝔸^m` over the fibre product of `V → 𝔸^r`, given by the `u_i`,
  and `𝔸_Q → 𝔸^r`, given by `θ`. The boundary `∂M` is the pullback of `monoidToricBoundary k Q`
  along `ϖ`, and the ring map `k[Q] → R` is `ϖ^*` followed by the germ at `x` and the algebra map
  to `R`.
* An irreducible component of `∂𝔸_Q` is an irreducible closed subset of `𝔸_Q` maximal among those
  contained in the support of `monoidToricBoundary k Q`; its reduced ideal is
  `PrimeSpectrum.vanishingIdeal E ⊆ k[Q]`.
* In [AK00] the point `x` is closed and the base field is `ℂ`. The argument uses neither: the
  `I_E R` with `ϖ x ∈ E` are prime, and since `R` is faithfully flat over `𝒪_{M,x}`, which is
  faithfully flat over `𝒪_{𝔸_Q, ϖ x}`, an inclusion `I_{E'} R ⊆ I_E R` contracts to
  `I_{E'} ⊆ I_E` in `k[Q]`. So `x` is an arbitrary point and `k` an arbitrary field. The
  conditions on `θ` are not used.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u v

namespace MMP

section BranchComponentsAux

open Helpers_lem_tzn1_cb_branches_monomial

private theorem exists_face_eq_of_mem_minimalPrimes_bc {k Q : Type*} [Field k] [AddCommMonoid Q]
    [AddMonoid.FG Q] (Ib : Ideal (AddMonoidAlgebra k Q))
    (hI1 : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      Ib ≤ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))
    (hI2 : ∀ r, (∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      r ∈ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) → r ∈ Ib)
    (hPprime : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)).IsPrime)
    (p : Ideal (AddMonoidAlgebra k Q)) (hp : p ∈ Ib.minimalPrimes) :
    ∃ F : AddSubmonoid Q, F.AddSaturated ∧ F ≠ ⊤ ∧
      p = Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) := by
  classical
  have := exists_face_of_mem_minimalPrimes_aux (RingHom.id _) Ib hI1 hI2
    (fun F hF hne _ => by simpa [Ideal.map_id] using hPprime F hF hne) p
    (by simpa [Ideal.map_id] using hp)
  simpa [Ideal.map_id] using this

private theorem span_compl_le_of_isUnit_bc {k Q : Type*} [Field k] [AddCommMonoid Q]
    {T : Type*} [CommRing T] (h : AddMonoidAlgebra k Q →+* T) (a : Ideal (AddMonoidAlgebra k Q))
    (hunit : ∀ s, s ∉ a → IsUnit (h s)) (F : AddSubmonoid Q) (𝔭 : Ideal T) (h𝔭p : 𝔭.IsPrime)
    (hFeq : 𝔭 = Ideal.map h (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))) :
    Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) ≤ a := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  by_contra hqa
  have hmem : h (AddMonoidAlgebra.of' k Q q) ∈ 𝔭 := by
    rw [hFeq]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨q, hq, rfl⟩)
  exact h𝔭p.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hunit _ hqa))

/-- The minimal primes of the extension `Ib T` are the extensions of the
minimal primes of `Ib` inside `a`, provided the extensions of face ideals are prime, the extension
is injective on the primes inside `a`, and elements outside `a` become units. -/
private theorem minimalPrimes_map_eq_bc {k Q : Type*} [Field k] [AddCommMonoid Q]
    [AddMonoid.FG Q] {T : Type*} [CommRing T] (h : AddMonoidAlgebra k Q →+* T)
    (Ib a : Ideal (AddMonoidAlgebra k Q))
    (hI1 : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      Ib ≤ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))
    (hI2 : ∀ r, (∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      r ∈ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) → r ∈ Ib)
    (hPprime : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)).IsPrime)
    (hprime : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      Ideal.map h (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) ≠ ⊤ →
      (Ideal.map h (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))).IsPrime)
    (hcontr : ∀ P : Ideal (AddMonoidAlgebra k Q), P.IsPrime → P ≤ a →
      (P.map h).comap h = P)
    (hunit : ∀ s, s ∉ a → IsUnit (h s)) :
    (Ib.map h).minimalPrimes = {𝔭 | ∃ p ∈ Ib.minimalPrimes, p ≤ a ∧ 𝔭 = p.map h} := by
  classical
  set P : AddSubmonoid Q → Ideal (AddMonoidAlgebra k Q) :=
    fun F => Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)
  have hfaceId : ∀ p ∈ Ib.minimalPrimes, ∃ F : AddSubmonoid Q, F.AddSaturated ∧ F ≠ ⊤ ∧
      p = P F := fun p hp => exists_face_eq_of_mem_minimalPrimes_bc Ib hI1 hI2 hPprime p hp
  ext 𝔭
  constructor
  · intro hmin
    obtain ⟨F, hFsat, hFne, hFeq⟩ :=
      exists_face_of_mem_minimalPrimes_aux h Ib hI1 hI2 hprime 𝔭 hmin
    have h𝔭p : 𝔭.IsPrime := hmin.1.1
    have hPF : (P F).IsPrime := hPprime F hFsat hFne
    have hFa : P F ≤ a := span_compl_le_of_isUnit_bc h a hunit F 𝔭 h𝔭p hFeq
    refine ⟨P F, ⟨⟨hPF, hI1 F hFsat hFne⟩, ?_⟩, hFa, hFeq⟩
    rintro q ⟨hqp, hIq⟩ hqF
    obtain ⟨p', hp', hp'q⟩ := Ideal.exists_minimalPrimes_le hIq
    obtain ⟨F', hF'sat, hF'ne, rfl⟩ := hfaceId p' hp'
    have hP'p := hPprime F' hF'sat hF'ne
    have h1 : Ideal.map h (P F') ≤ 𝔭 := hFeq ▸ Ideal.map_mono (hp'q.trans hqF)
    have hne : Ideal.map h (P F') ≠ ⊤ := fun htop => h𝔭p.ne_top (top_le_iff.1 (htop ▸ h1))
    haveI := hprime F' hF'sat hF'ne hne
    have h2 : 𝔭 ≤ Ideal.map h (P F') :=
      hmin.2 ⟨inferInstance, Ideal.map_mono (hI1 F' hF'sat hF'ne)⟩ h1
    have h3 : Ideal.map h (P F') = Ideal.map h (P F) := (le_antisymm h1 h2).trans hFeq
    have h4 : P F' = P F := by
      rw [← hcontr (P F') hP'p ((hp'q.trans hqF).trans hFa), h3, hcontr (P F) hPF hFa]
    exact h4 ▸ hp'q
  · rintro ⟨p, hp, hpa, rfl⟩
    obtain ⟨F, hFsat, hFne, rfl⟩ := hfaceId p hp
    have hPF := hPprime F hFsat hFne
    have hne : Ideal.map h (P F) ≠ ⊤ := fun htop => by
      have := hcontr (P F) hPF hpa
      rw [htop, Ideal.comap_top] at this
      exact hPF.ne_top this.symm
    haveI := hprime F hFsat hFne hne
    refine ⟨⟨inferInstance, Ideal.map_mono hp.1.2⟩, ?_⟩
    rintro q ⟨hqp, hIq⟩ hqle
    obtain ⟨𝔮', h𝔮', h𝔮'q⟩ := Ideal.exists_minimalPrimes_le hIq
    obtain ⟨F', hF'sat, hF'ne, hF'eq⟩ :=
      exists_face_of_mem_minimalPrimes_aux h Ib hI1 hI2 hprime 𝔮' h𝔮'
    have hP'p := hPprime F' hF'sat hF'ne
    have h5 : P F' ≤ P F := by
      calc P F' ≤ (Ideal.map h (P F')).comap h := Ideal.le_comap_map
        _ = 𝔮'.comap h := by rw [hF'eq]
        _ ≤ (Ideal.map h (P F)).comap h := Ideal.comap_mono (h𝔮'q.trans hqle)
        _ = P F := hcontr _ hPF hpa
    rw [le_antisymm (hp.2 ⟨hP'p, hI1 F' hF'sat hF'ne⟩ h5) h5]
    exact hF'eq.symm.le.trans h𝔮'q

/-- The germ at `y` of the pullback of `χ ∈ S` along `ρ : Y ⟶ Spec S` is a unit iff `χ` does not
vanish at `ρ y`. -/
private theorem isUnit_germ_iff_bc {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (ρ : Y ⟶ Spec (CommRingCat.of S)) (y : Y) (s : S) :
    IsUnit ((Y.presheaf.germ ⊤ y trivial).hom
      (ρ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s))) ↔ s ∉ (ρ y).asIdeal := by
  have hmem : ρ y ∈ (Spec (CommRingCat.of S)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) ↔ s ∉ (ρ y).asIdeal := by
    rw [basicOpen_eq_of_affine]
    exact PrimeSpectrum.mem_basicOpen _ _
  rw [← hmem]
  have h2 : y ∈ ρ ⁻¹ᵁ (Spec (CommRingCat.of S)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) ↔ ρ y ∈ (Spec (CommRingCat.of S)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) := Iff.rfl
  rw [← h2, Scheme.preimage_basicOpen]
  exact (Scheme.mem_basicOpen Y _ y (U := ⊤) trivial).symm

/-- Contraction of an extended prime along the germ map of an affine open, when the prime maps into
the maximal ideal of the stalk. -/
private theorem comap_map_germ_aux {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    (P0 : Ideal Γ(X, U)) [hP0 : P0.IsPrime]
    (hle : ∀ t ∈ P0, (X.presheaf.germ U x x.2).hom t ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk (x : X))) :
    (P0.map (X.presheaf.germ U x x.2).hom).comap (X.presheaf.germ U x x.2).hom = P0 := by
  have hloc := hU.isLocalization_stalk x
  set q := (hU.primeIdealOf x).asIdeal
  have hle' : P0 ≤ q := fun t ht => by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (x : X)) q t]
    exact hle t ht
  exact IsLocalization.comap_map_of_isPrime_disjoint q.primeCompl (X.presheaf.stalk (x : X))
    hP0 (Set.disjoint_left.2 fun t ht htP => ht (hle' htP))

/-- Contraction of extended primes along `S → 𝒪_{Y,y}` for a flat `ρ : Y ⟶ Spec S`. -/
private theorem comap_map_germ_bc {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (ρ : Y ⟶ Spec (CommRingCat.of S)) [Flat ρ] (y : Y) (P : Ideal S) [hPp : P.IsPrime]
    (hP : P ≤ (ρ y).asIdeal) :
    (P.map ((Y.presheaf.germ ⊤ y trivial).hom.comp
      (ρ.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom))).comap
      ((Y.presheaf.germ ⊤ y trivial).hom.comp
      (ρ.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom)) = P := by
  set ι : S →+* Γ(Spec (CommRingCat.of S), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
  set B := (Spec (CommRingCat.of S)).presheaf.stalk (ρ y)
  set f : B ⟶ Y.presheaf.stalk y := ρ.stalkMap y
  set g : S →+* B := ((Spec (CommRingCat.of S)).presheaf.germ ⊤ (ρ y) trivial).hom.comp ι with hg
  have hσ : (Y.presheaf.germ ⊤ y trivial).hom.comp (ρ.appTop.hom.comp ι) = f.hom.comp g := by
    ext t
    exact (Scheme.Hom.germ_stalkMap_apply ρ ⊤ y trivial (ι t)).symm
  rw [hσ]
  have key : (P.map g).comap g = P := by
    have hbij : Function.Bijective ι := ConcreteCategory.bijective_of_isIso _
    let e : S ≃+* Γ(Spec (CommRingCat.of S), ⊤) := RingEquiv.ofBijective ι hbij
    haveI hP0 : (P.map ι).IsPrime := Ideal.map_isPrime_of_equiv e
    have hle : ∀ t ∈ P.map ι,
        (((Spec (CommRingCat.of S)).presheaf.germ ⊤ (ρ y) trivial).hom t) ∈
          IsLocalRing.maximalIdeal B := by
      have : P.map ι ≤ Ideal.comap ((Spec (CommRingCat.of S)).presheaf.germ ⊤ (ρ y)
          trivial).hom (IsLocalRing.maximalIdeal B) := by
        rw [Ideal.map_le_iff_le_comap]
        intro s hs
        refine (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu => ?_)
        have := (isUnit_germ_iff_bc (𝟙 (Spec (CommRingCat.of S))) (ρ y) s).1 (by simpa using hu)
        exact this (hP hs)
      exact fun t ht => this ht
    have h1 := comap_map_germ_aux (isAffineOpen_top (Spec (CommRingCat.of S))) ⟨ρ y, trivial⟩
      (P.map ι) hle
    have h2 : P.map g = (P.map ι).map ((Spec (CommRingCat.of S)).presheaf.germ ⊤ (ρ y)
        trivial).hom := by
      rw [Ideal.map_map]
    rw [h2, hg, ← Ideal.comap_comap, h1]
    exact Ideal.comap_map_of_bijective ι hbij
  letI : Algebra B (Y.presheaf.stalk y) := f.hom.toAlgebra
  haveI hflat : Module.Flat B (Y.presheaf.stalk y) := Flat.stalkMap ρ y
  haveI hlh : IsLocalHom (algebraMap B (Y.presheaf.stalk y)) := inferInstanceAs (IsLocalHom f.hom)
  haveI hff0 : Module.FaithfullyFlat B (Y.presheaf.stalk y) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom B (Y.presheaf.stalk y) _ _ _ _ _ hflat hlh
  have hff := Ideal.comap_map_eq_self_of_faithfullyFlat (A := B) (B := Y.presheaf.stalk y)
    (P.map g)
  have hff' : ((P.map g).map f.hom).comap f.hom = P.map g := hff
  rw [← Ideal.map_map, ← Ideal.comap_comap, hff', key]

/-- The support of an ideal sheaf on an affine scheme is the zero locus of its ideal of global
sections. -/
private theorem coe_support_eq_zeroLocus_bc {S : Type u} [CommRing S]
    (D : (Spec (CommRingCat.of S)).IdealSheafData) :
    (D.support : Set (Spec (CommRingCat.of S))) = PrimeSpectrum.zeroLocus
      ((Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
        (D.ideal ⟨⊤, isAffineOpen_top _⟩) : Ideal S) : Set S) := by
  ext y
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩)
    (x := y) trivial]
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).2
  have h := Spec_zeroLocus_eq_zeroLocus (R := CommRingCat.of S)
    (((Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
        (D.ideal ⟨⊤, isAffineOpen_top _⟩) : Ideal S) : Set S))
  rw [← h, Ideal.coe_comap, Set.image_preimage_eq _ hsurj]

private theorem vanishingIdeal_mem_minimalPrimes_bc {S : Type u} [CommRing S] (I : Ideal S)
    (E : IrreducibleCloseds (PrimeSpectrum S))
    (hE : Maximal (fun W : IrreducibleCloseds (PrimeSpectrum S) =>
      (W : Set (PrimeSpectrum S)) ⊆ PrimeSpectrum.zeroLocus (I : Set S)) E) :
    PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S)) ∈ I.minimalPrimes := by
  have hp : (PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S))).IsPrime :=
    PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.1 E.isIrreducible
  have hIp : I ≤ PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S)) :=
    (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).1 hE.1
  refine ⟨⟨hp, hIp⟩, fun q ⟨hq, hIq⟩ hqp => ?_⟩
  let W : IrreducibleCloseds (PrimeSpectrum S) :=
    ⟨PrimeSpectrum.zeroLocus (q : Set S),
      (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical q hq.isRadical).2 hq,
      PrimeSpectrum.isClosed_zeroLocus _⟩
  have hEW : (E : Set (PrimeSpectrum S)) ⊆ PrimeSpectrum.zeroLocus (q : Set S) :=
    (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).2 hqp
  have hWI : (W : Set (PrimeSpectrum S)) ⊆ PrimeSpectrum.zeroLocus (I : Set S) :=
    PrimeSpectrum.zeroLocus_anti_mono hIq
  have hWE : (W : Set (PrimeSpectrum S)) ⊆ (E : Set (PrimeSpectrum S)) := hE.2 (y := W) hWI hEW
  have := PrimeSpectrum.vanishingIdeal_anti_mono hWE
  rwa [show (W : Set (PrimeSpectrum S)) = PrimeSpectrum.zeroLocus (q : Set S) from rfl,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

private theorem exists_maximal_of_mem_minimalPrimes_bc {S : Type u} [CommRing S] (I : Ideal S)
    {p : Ideal S} (hp : p ∈ I.minimalPrimes) :
    ∃ E : IrreducibleCloseds (PrimeSpectrum S),
      Maximal (fun W : IrreducibleCloseds (PrimeSpectrum S) =>
        (W : Set (PrimeSpectrum S)) ⊆ PrimeSpectrum.zeroLocus (I : Set S)) E ∧
      PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S)) = p := by
  haveI := hp.1.1
  let E : IrreducibleCloseds (PrimeSpectrum S) :=
    ⟨PrimeSpectrum.zeroLocus (p : Set S),
      (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical p hp.1.1.isRadical).2 hp.1.1,
      PrimeSpectrum.isClosed_zeroLocus _⟩
  have hvE : PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S)) = p := by
    rw [show (E : Set (PrimeSpectrum S)) = PrimeSpectrum.zeroLocus (p : Set S) from rfl,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hp.1.1.radical]
  refine ⟨E, ⟨PrimeSpectrum.zeroLocus_anti_mono hp.1.2, fun W hW hEW => ?_⟩, hvE⟩
  have hWp : (PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum S))).IsPrime :=
    PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.1 W.isIrreducible
  have hIW : I ≤ PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum S)) :=
    (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).1 hW
  have h1 : PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum S)) ≤ p := by
    have := PrimeSpectrum.vanishingIdeal_anti_mono (show (E : Set (PrimeSpectrum S)) ⊆ W from hEW)
    rwa [hvE] at this
  have h2 : p ≤ PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum S)) :=
    hp.2 ⟨hWp, hIW⟩ h1
  exact (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).2 h2

/-- The minimal primes of the extension of `I` are the extensions of the reduced
ideals of the components of `V(I)` through `a`, once they are the extensions of the minimal
primes of `I` inside `a`. -/
private theorem branches_set_eq_bc {S : Type u} [CommRing S] {T : Type*} [CommRing T]
    (h : S →+* T) (I : Ideal S) (a : PrimeSpectrum S) (supp : Set (PrimeSpectrum S))
    (hsupp : supp = PrimeSpectrum.zeroLocus (I : Set S))
    (hmin : (I.map h).minimalPrimes =
      {𝔭 | ∃ p ∈ I.minimalPrimes, p ≤ a.asIdeal ∧ 𝔭 = p.map h}) :
    (I.map h).minimalPrimes = {𝔭 | ∃ E : IrreducibleCloseds (PrimeSpectrum S),
      Maximal (fun W : IrreducibleCloseds (PrimeSpectrum S) ↦ (W : Set (PrimeSpectrum S)) ⊆ supp)
        E ∧ a ∈ (E : Set (PrimeSpectrum S)) ∧
      𝔭 = (PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S))).map h} := by
  subst hsupp
  have hmem : ∀ E : IrreducibleCloseds (PrimeSpectrum S),
      a ∈ (E : Set (PrimeSpectrum S)) ↔
        PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S)) ≤ a.asIdeal := by
    intro E
    have h1 : (E : Set (PrimeSpectrum S)) = PrimeSpectrum.zeroLocus
        (PrimeSpectrum.vanishingIdeal (E : Set (PrimeSpectrum S)) : Set S) := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, E.isClosed.closure_eq]
    conv_lhs => rw [h1]
    exact PrimeSpectrum.mem_zeroLocus _ _
  rw [hmin]
  ext 𝔭
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp, hpa, rfl⟩
    obtain ⟨E, hE, hEp⟩ := exists_maximal_of_mem_minimalPrimes_bc I hp
    exact ⟨E, hE, (hmem E).2 (hEp ▸ hpa), by rw [hEp]⟩
  · rintro ⟨E, hE, hEa, rfl⟩
    exact ⟨_, vanishingIdeal_mem_minimalPrimes_bc I E hE, (hmem E).1 hEa, rfl⟩

private theorem ι_mem_boundary_ideal_of_forall_bc {k Q : Type u} [Field k] [AddCommMonoid Q]
    [AddMonoid.FG Q] (r : AddMonoidAlgebra k Q)
    (hr : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      r ∈ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom r ∈
      (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  unfold monoidToricBoundary
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro x hx
  have hsupp : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
      ((monoidToricBoundary k Q).support : Set _) := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hx
  obtain ⟨F, hFc, hFsat, hFne⟩ :=
    exists_addSaturated_ne_top_of_mem_support_monoidToricBoundary k Q _ hsupp
  have hle : Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) ≤
      Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom x.asIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : ¬ (q ∈ (F : Set Q)) := hq
    rw [hFc] at h1
    exact (eval_ne_zero_iff_notMem_aux x ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))).not_left.mp h1
  exact hle (hr F hFsat hFne)

private theorem comap_boundary_ideal_le_bc {k Q : Type u} [Field k] [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hne : F ≠ ⊤)
    (hprime : (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)).IsPrime) :
    Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
      ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩) ≤
      Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) := by
  set P := Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)
  set ι := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
  have hbij : Function.Bijective ι := ConcreteCategory.bijective_of_isIso _
  let e : AddMonoidAlgebra k Q ≃+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    RingEquiv.ofBijective ι hbij
  let x : Spec Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    ⟨Ideal.comap e.symm.toRingHom P, Ideal.comap_isPrime _ _⟩
  intro r hr
  unfold monoidToricBoundary at hr
  rw [Ideal.mem_comap, Scheme.IdealSheafData.vanishingIdeal_ideal,
    PrimeSpectrum.mem_vanishingIdeal] at hr
  have hxZ : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
    refine subset_closure ?_
    obtain ⟨q, hq⟩ : ∃ q, q ∉ F := by
      by_contra hcon
      exact hne (eq_top_iff.2 fun q _ => by_contra fun h => hcon ⟨q, h⟩)
    have hs : ι (AddMonoidAlgebra.of' k Q q) ∈ x.asIdeal := by
      show e.symm.toRingHom (ι (AddMonoidAlgebra.of' k Q q)) ∈ P
      have : e.symm.toRingHom (ι (AddMonoidAlgebra.of' k Q q)) = AddMonoidAlgebra.of' k Q q :=
        e.symm_apply_apply _
      rw [this]
      exact Ideal.subset_span ⟨q, hq, rfl⟩
    rintro ⟨t, ht⟩
    have hu := isUnit_appTop_torus_aux (k := k) q
    have h1 : (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))) ⁻¹ᵁ
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q))
        = ⊤ := by
      rw [Scheme.preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ hu
    have h2 : t ∈ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))) ⁻¹ᵁ
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q)) := by
      rw [h1]; trivial
    have h3 : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q)) := by
      rw [← ht]; exact h2
    exact (fromSpec_mem_basicOpen_iff_aux x _).1 h3 hs
  have := hr x hxZ
  have h4 : e.symm.toRingHom (ι r) ∈ P := this
  have h5 : e.symm.toRingHom (ι r) = r := e.symm_apply_apply _
  rwa [h5] at h4

/-- If `ρ : Y ⟶ Spec R` is smooth and `R / P` is a normal domain, then the local ring of `Y` at a
point where `P` does not generate the unit ideal, modulo `P`, is a noetherian normal domain. -/
private theorem isNoetherianRing_isDomain_isIntegrallyClosed_stalk_quotient_bc {R : Type u}
    [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}} (ρ : Y ⟶ Spec (CommRingCat.of R))
    [Smooth ρ] (y : Y) (P : Ideal R) [IsDomain (R ⧸ P)] [IsIntegrallyClosed (R ⧸ P)]
    (hne : Ideal.map (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
      (Scheme.ΓSpecIso (.of R)).inv.hom) P ≠ ⊤) :
    IsNoetherianRing (Y.presheaf.stalk y ⧸ Ideal.map
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) P) ∧
    IsDomain (Y.presheaf.stalk y ⧸ Ideal.map
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) P) ∧
    IsIntegrallyClosed (Y.presheaf.stalk y ⧸ Ideal.map
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) P) := by
  obtain ⟨V, hyV, -⟩ := exists_affineOpens_le (x := y) (U := ⊤) trivial
  have hV : IsAffineOpen V.1 := V.2
  obtain ⟨y', rfl⟩ : ∃ y' : V.1, (y' : Y) = y := ⟨⟨y, hyV⟩, rfl⟩
  letI : Algebra R Γ(Y, V.1) :=
    ((Scheme.Hom.appLE ρ ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
  haveI : Algebra.Smooth R Γ(Y, V.1) := by
    have h1 := HasRingHomProperty.appLE @Smooth ρ inferInstance ⟨⊤, isAffineOpen_top _⟩ V le_top
    have h2 : ((Scheme.Hom.appLE ρ ⊤ V.1 le_top).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom).Smooth :=
      RingHom.Smooth.comp (RingHom.Smooth.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)) h1
    exact RingHom.smooth_algebraMap.mp h2
  letI : Algebra R (Y.presheaf.stalk (y' : Y)) :=
    ((algebraMap Γ(Y, V.1) (Y.presheaf.stalk (y' : Y))).comp
      (algebraMap R Γ(Y, V.1))).toAlgebra
  haveI : IsScalarTower R Γ(Y, V.1) (Y.presheaf.stalk (y' : Y)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI hloc : IsLocalization.AtPrime (Y.presheaf.stalk (y' : Y)) (hV.primeIdealOf y').asIdeal :=
    hV.isLocalization_stalk y'
  have hσ : (((Y.presheaf.germ ⊤ (y' : Y) trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) = algebraMap R (Y.presheaf.stalk (y' : Y)) := by
    ext t
    change _ = (Y.presheaf.germ V.1 (y' : Y) hyV).hom ((Scheme.Hom.appLE ρ ⊤ V.1 le_top).hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom t))
    exact (germ_appLE (W := ⊤) (U := V.1) ρ le_top _ hyV).symm
  rw [hσ] at hne ⊢
  have hP : P.map (algebraMap R Γ(Y, V.1)) ≤ (hV.primeIdealOf y').asIdeal := by
    intro s hs
    by_contra hsn
    apply hne
    have hu : IsUnit (algebraMap Γ(Y, V.1) (Y.presheaf.stalk (y' : Y)) s) :=
      IsLocalization.map_units (Y.presheaf.stalk (y' : Y))
        (⟨s, hsn⟩ : (hV.primeIdealOf y').asIdeal.primeCompl)
    have hmem : algebraMap Γ(Y, V.1) (Y.presheaf.stalk (y' : Y)) s ∈
        P.map (algebraMap R (Y.presheaf.stalk (y' : Y))) := by
      have : P.map (algebraMap R (Y.presheaf.stalk (y' : Y))) =
          (P.map (algebraMap R Γ(Y, V.1))).map
            (algebraMap Γ(Y, V.1) (Y.presheaf.stalk (y' : Y))) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
      rw [this]
      exact Ideal.mem_map_of_mem _ hs
    exact (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  obtain ⟨hdom, hint⟩ := isDomain_isIntegrallyClosed_quotient_localization_aux
    (R := R) (S := Γ(Y, V.1)) (A := Y.presheaf.stalk (y' : Y)) (hV.primeIdealOf y').asIdeal P hP
  haveI := hdom
  haveI := hint
  refine ⟨?_, hdom, hint⟩
  haveI : Algebra.FiniteType R Γ(Y, V.1) := inferInstance
  haveI : IsNoetherianRing Γ(Y, V.1) := Algebra.FiniteType.isNoetherianRing R _
  haveI : IsNoetherianRing (Y.presheaf.stalk (y' : Y)) :=
    IsLocalization.isNoetherianRing (hV.primeIdealOf y').asIdeal.primeCompl _ inferInstance
  infer_instance

/-- If the quotient of a local ring `A` by `I` is a noetherian normal domain and `I` extends to a
proper ideal of a henselization `Hx` of `A`, then the extension of `I` to `Hx` is prime. -/
private theorem isPrime_map_of_quotient_normal_bc {A : Type u} [CommRing A] [IsLocalRing A]
    (Hx : Type v) [CommRing Hx] [IsLocalRing Hx] [Algebra A Hx]
    [IsLocalRing.IsHenselization A (IsLocalRing.ResidueField A) Hx] (I : Ideal A)
    (hne : I.map (algebraMap A Hx) ≠ ⊤) [IsNoetherianRing (A ⧸ I)] [IsDomain (A ⧸ I)]
    [IsIntegrallyClosed (A ⧸ I)] : (I.map (algebraMap A Hx)).IsPrime := by
  have hI : I ≤ IsLocalRing.maximalIdeal A := by
    refine IsLocalRing.le_maximalIdeal ?_
    rintro rfl
    exact hne (Ideal.map_top _)
  haveI : Nontrivial (A ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal A).ne_top hI)
  haveI : IsLocalRing (A ⧸ I) :=
    .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI : Nontrivial (Hx ⧸ I.map (algebraMap A Hx)) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  haveI : IsLocalRing (Hx ⧸ I.map (algebraMap A Hx)) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI := isHenselization_quotient (R := A) (Rh := Hx) hI
  obtain ⟨-, hD, -⟩ := isNoetherianRing_and_isDomain_and_isIntegrallyClosed_of_isHenselization
    (A ⧸ I) (Hx ⧸ I.map (algebraMap A Hx))
  exact (Ideal.Quotient.isDomain_iff_prime _).1 hD

private theorem isPrime_map_span_compl_bc {k Q : Type u} [Field k] [AddCommMonoid Q]
    [IsToricAddMonoid Q] {Y : Scheme.{u}} (ρ : Y ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k Q)))
    [Smooth ρ] (y : Y) (R : Type v) [CommRing R] [IsLocalRing R] [Algebra (Y.presheaf.stalk y) R]
    [IsLocalRing.IsHenselization (Y.presheaf.stalk y)
      (IsLocalRing.ResidueField (Y.presheaf.stalk y)) R]
    (F : AddSubmonoid Q) (hF : F.AddSaturated)
    (hne : Ideal.map ((algebraMap (Y.presheaf.stalk y) R).comp
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom))
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) ≠ ⊤) :
    (Ideal.map ((algebraMap (Y.presheaf.stalk y) R).comp
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom))
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))).IsPrime := by
  obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  obtain ⟨-, hD, hI⟩ := isDomain_isIntegrallyClosed_quotient_span_compl_of_addSaturated k Q F hF
  haveI := hN
  haveI := hD
  haveI := hI
  rw [← Ideal.map_map] at hne ⊢
  obtain ⟨hN', hD', hI'⟩ := isNoetherianRing_isDomain_isIntegrallyClosed_stalk_quotient_bc ρ y
    (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))
    fun h => hne (by rw [h, Ideal.map_top])
  haveI := hN'
  haveI := hD'
  haveI := hI'
  exact isPrime_map_of_quotient_normal_bc R _ hne

private theorem map_stalk_comap_monoidToricBoundary_bc {k Q : Type u} [Field k] [AddCommMonoid Q]
    {Y : Scheme.{u}} (ρ : Y ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k Q))) (y : Y)
    (R : Type v) [CommRing R] [Algebra (Y.presheaf.stalk y) R] :
    Ideal.map (algebraMap (Y.presheaf.stalk y) R)
      (IdealSheafData.stalk ((monoidToricBoundary k Q).comap ρ) y) =
    Ideal.map ((algebraMap (Y.presheaf.stalk y) R).comp
      ((Y.presheaf.germ ⊤ y trivial).hom.comp
        (ρ.appTop.hom.comp (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom)))
      (Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
        ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)) := by
  rw [Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_top_aux]
  set ι : AddMonoidAlgebra k Q →+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
  set Ib : Ideal (AddMonoidAlgebra k Q) :=
    Ideal.comap ι ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)
  have hsurj : Function.Surjective ι := (ConcreteCategory.bijective_of_isIso _).2
  have hJ : Ideal.map ι Ib = (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ :=
    Ideal.map_comap_of_surjective ι hsurj _
  rw [← hJ, Ideal.map_map, Ideal.map_map]
  exact congrArg (fun f => Ideal.map f Ib) (RingHom.ext fun t => rfl)

end BranchComponentsAux

/-- **Branches of a chart model are the toric boundary components.** Let
`M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` be the model of a toroidal chart built from a base chart `(V, u)`, a
toric monoid `Q` and `θ : ℕ^r → Q`, with boundary `∂M` the preimage of `∂𝔸_Q` under the
projection `ϖ : M → 𝔸_Q`. For a point `x ∈ M` and a henselization `R` of `𝒪_{M,x}`, the branches
of `∂M` at `x` are exactly the ideals `I_E R`, for the irreducible components `E` of `∂𝔸_Q`
containing `ϖ x`, where `I_E ⊆ k[Q]` is the reduced ideal of `E`. -/
@[mmp "lem_tzn1_qt_model_branch_components"]
public theorem IsBaseChart.branches_toroidalModel_eq_map_vanishingIdeal {k : Type u} [Field k]
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens}
    {r : ℕ} {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u)
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (m : ℕ)
    (x : 𝔸(ULift.{u} (Fin m); pullback
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
    (R : Type v) [CommRing R] [IsLocalRing R]
    [Algebra ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x) R]
    [IsLocalRing.IsHenselization ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x)
      (IsLocalRing.ResidueField ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x)) R] :
    -- the projection `ϖ : M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin m); _) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    -- the ring map `k[Q] → 𝒪_{M,x} → R`, `χ^q ↦ ϖ^* χ^q`
    let σ : AddMonoidAlgebra k Q →+* R :=
      (algebraMap ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x) R).comp
        (((𝔸(ULift.{u} (Fin m); _)).presheaf.germ ⊤ x trivial).hom.comp
          (prQ.appTop.hom.comp (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom))
    IdealSheafData.branches ((monoidToricBoundary k Q).comap prQ) x R =
      {𝔭 | ∃ E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
        Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) E ∧
        prQ x ∈ (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
        𝔭 = (PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k Q))))).map σ} := by
  intro prQ σ
  haveI hu := hV.smooth
  haveI : Smooth (pullback.snd
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _) hu
  haveI hρ : Smooth prQ := by
    dsimp only [prQ]
    infer_instance
  obtain ⟨-, hnoethR, -⟩ :=
    isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI := hnoethR
  set ι : AddMonoidAlgebra k Q →+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
  set σ0 : AddMonoidAlgebra k Q →+* ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x) :=
    ((𝔸(ULift.{u} (Fin m); _)).presheaf.germ ⊤ x trivial).hom.comp
      (prQ.appTop.hom.comp ι)
  set Ib : Ideal (AddMonoidAlgebra k Q) :=
    Ideal.comap ι ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)
  have hprimeF : ∀ F : AddSubmonoid Q, F.AddSaturated →
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)).IsPrime := fun F hF =>
    (Ideal.Quotient.isDomain_iff_prime _).1
      (isDomain_isIntegrallyClosed_quotient_span_compl_of_addSaturated k Q F hF).2.1
  have hEq : Ideal.map (algebraMap _ R) (IdealSheafData.stalk
      ((monoidToricBoundary k Q).comap prQ) x) = Ideal.map ((algebraMap _ R).comp σ0) Ib :=
    map_stalk_comap_monoidToricBoundary_bc prQ x R
  have hunit : ∀ s, s ∉ (prQ x).asIdeal → IsUnit ((algebraMap _ R).comp σ0 s) := fun s hs =>
    ((isUnit_germ_iff_bc prQ x s).2 hs).map (algebraMap _ R)
  have hcontr : ∀ P : Ideal (AddMonoidAlgebra k Q), P.IsPrime → P ≤ (prQ x).asIdeal →
      (P.map ((algebraMap _ R).comp σ0)).comap ((algebraMap _ R).comp σ0) = P := by
    intro P hP hPa
    rw [← Ideal.map_map, ← Ideal.comap_comap,
      comap_map_eq_self_of_isHenselization (R := (𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x)
        (Rh := R)]
    exact comap_map_germ_bc prQ x P hPa
  have hmin := minimalPrimes_map_eq_bc ((algebraMap _ R).comp σ0) Ib (prQ x).asIdeal
    (fun F hF hne => comap_boundary_ideal_le_bc F hne (hprimeF F hF))
    (fun r hr => ι_mem_boundary_ideal_of_forall_bc r hr)
    (fun F hF _ => hprimeF F hF)
    (fun F hF _ hne' => isPrime_map_span_compl_bc prQ x R F hF hne') hcontr hunit
  have hsup := coe_support_eq_zeroLocus_bc (monoidToricBoundary k Q)
  show ((Ideal.map (algebraMap _ R) (IdealSheafData.stalk
      ((monoidToricBoundary k Q).comap prQ) x))).minimalPrimes = _
  rw [hEq]
  exact branches_set_eq_bc ((algebraMap _ R).comp σ0) Ib (prQ x) _ hsup hmin

end MMP
