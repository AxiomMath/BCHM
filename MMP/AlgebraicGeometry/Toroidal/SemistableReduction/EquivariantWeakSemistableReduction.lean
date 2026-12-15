module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.BaseChangeMainComponent
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Toroidal.Vertical
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.MainComponentAction
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.EquivariantToroidalization
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.ExistsVerticalModification
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalSetComposite
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftDominant
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.IdealSheafComapNeBot
public import MMP.AlgebraicGeometry.Geometrically.IntegralBirational
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.Toroidal.ReducedFibres.AbelianGaloisCover
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.OfChartwise
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.MainComponentDominant

/-!
# Equivariant weak semistable reduction

Let `f : X → B` be a surjective morphism of projective varieties over an algebraically closed
field `k` of characteristic zero whose generic fibre `X_η` is geometrically integral over the
function field `k(B)`, let a finite group `G` act on `X` by automorphisms `γ` with `f ∘ γ = f`,
and let `Z ⊊ B` be a closed subset. Then there are

* a smooth projective variety `W` with an snc divisor `Σ_W` and a projective birational morphism
  `σ : W → B` with `σ⁻¹(Z) ⊆ Supp Σ_W` and `Ex(σ) ⊆ Supp Σ_W`;
* a smooth projective variety `T` and a finite surjective morphism `τ : T → W` such that
  `Σ_T = τ⁻¹(Supp Σ_W)`, with its reduced structure, is an snc divisor;
* a normal projective variety `V` with an action of `G` by automorphisms `γ_V` and a
  `G`-invariant morphism `h : V → T` which is weakly semistable with respect to `Σ_T`;
* a `G`-equivariant morphism `ρ : V → X` with `f ∘ ρ = σ ∘ τ ∘ h`,

such that `(ρ, h) : V → X ×_B T` is a projective birational morphism onto the main component of
`X ×_B T`.

## Main results

* `exists_equivariant_weakSemistableReduction`: equivariant weak semistable reduction of a
  surjective morphism `f : X → B` of projective varieties with geometrically integral generic
  fibre and a `G`-action over `B`.

## Implementation notes

* The varieties are `k`-schemes: `B` has structure morphism `sB`, and `X`, `W`, `T`, `V` are
  `k`-schemes through `f ≫ sB`, `σ ≫ sB`, `τ ≫ σ ≫ sB` and `h ≫ τ ≫ σ ≫ sB`. Abramovich and
  Karu work over `ℂ`; the statement is made over any algebraically closed field of characteristic
  zero.
* The generic fibre `X_η → Spec k(B)` is `f.fiberToSpecResidueField (genericPoint B)`, and its
  geometric integrality is `AlgebraicGeometry.GeometricallyIntegral`. The irreducibility of `B`
  needed to name its generic point is an instance argument; it follows from `B` being a variety.
* The reduced divisor `τ⁻¹(Supp Σ_W)_red` is `Mori.preimageDivisor τ (Supp Σ_W)`, the sum of the
  prime divisors that are irreducible components of `τ⁻¹(Supp Σ_W)`; that this set is the support
  of `Σ_T` is part of the conclusion.
* An action of `G` on a scheme is a group homomorphism `G →* Aut`. Equivariance of `ρ` is
  `(γ_V) ≫ ρ = ρ ≫ γ` and invariance of `h` is `γ_V ≫ h = h`.
* The main component of `X ×_B T` is the closed subscheme of the ideal sheaf
  `baseChangeMainComponent f (τ ≫ σ)`. That `(ρ, h)` is a projective birational morphism onto it is
  written as a factorization `μ ≫ i` of `(ρ, h)` through the inclusion `i` of the main component,
  with `μ` projective and birational; the irreducibility of `T` needed to form the main component
  is part of the conclusion.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], Theorem 0.3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace MMP

open MMP.Mori

/-! ### Auxiliary results for `wsr4_equivariant_verticalToroidal_model` -/

open TopologicalSpace in
private theorem wsr4c1_not_mem_bot {B : Scheme.{u}} {x : B} (hx : x ∈ (⊥ : Closeds B)) :
    False := by
  have : x ∈ ((⊥ : Closeds B) : Set B) := hx
  rw [Closeds.coe_bot] at this
  exact this

private theorem wsr4c1_mem_support_pow {B : Scheme.{u}} (J : B.IdealSheafData) (n : ℕ) {x : B}
    (hx : x ∈ (J ^ n).support) : x ∈ J.support := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (wsr4c1_not_mem_bot hx).elim
  | succ n ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ih hx
    · exact hx

private theorem wsr4c1_exists_mem_support_prod {B : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (J : ι → B.IdealSheafData) {x : B} (hx : x ∈ (∏ i ∈ s, J i).support) :
    ∃ i ∈ s, x ∈ (J i).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (wsr4c1_not_mem_bot hx).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self a s, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

/-- The monomial ideal of a nonempty set of exponents is nonzero on an integral scheme. -/
private theorem wsr4c1_monomialIdealSheaf_ne_bot {B : Scheme.{u}} [IsIntegral B] {ι : Type*}
    [Fintype ι] (C : ι → Mori.PrimeDivisor B) (A : Finset (ι → ℕ)) (hA : A.Nonempty) :
    monomialIdealSheaf C A ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have hle : (∏ i, (C i).idealSheaf ^ a i) ≤ monomialIdealSheaf C A :=
    Finset.single_le_sum (f := fun a => ∏ i, (C i).idealSheaf ^ a i) (fun _ _ => bot_le) ha
  have h0 : (∏ i, (C i).idealSheaf ^ a i) = ⊥ := le_bot_iff.mp (h ▸ hle)
  have hξ : genericPoint B ∈ ((∏ i, (C i).idealSheaf ^ a i).support : Set B) := by
    rw [h0]
    simp [Scheme.IdealSheafData.support_bot]
  obtain ⟨i, -, hi⟩ := wsr4c1_exists_mem_support_prod Finset.univ
    (fun i => (C i).idealSheaf ^ a i) hξ
  have hi' := wsr4c1_mem_support_pow _ _ hi
  have h1 : (genericPoint B) ∈ (C i).support := hi'
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  have h2 : (C i).genericPoint ⤳ genericPoint B := specializes_iff_mem_closure.2 h1
  have h3 : (C i).genericPoint = genericPoint B :=
    (Specializes.antisymm h2 (genericPoint_specializes _)).eq
  have h4 : Order.coheight (genericPoint B) = 0 :=
    Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
  have h5 := (C i).coheight_genericPoint
  rw [h3, h4] at h5
  exact zero_ne_one h5

/-- The generic point of an integral scheme lies on no prime divisor. -/
private theorem wsr4c1_genericPoint_notMem_support {X : Scheme.{u}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- The generic point of an integral scheme is not in the support of a divisor. -/
private theorem wsr4c1_genericPoint_notMem_supp {X : Scheme.{u}} [IsIntegral X] (D : Divisor X) :
    genericPoint X ∉ (D.supp : Set X) := by
  intro hmem
  obtain ⟨E, -, hE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hmem
  exact wsr4c1_genericPoint_notMem_support E hE

/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem wsr4c1_supp_preimageDivisor_eq {X B : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ B) (Z : TopologicalSpace.Closeds B)
    (hcod : ∀ T : TopologicalSpace.IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((Mori.preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T →
      T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  have hcover : ∀ y ∈ Z', ∃ T : Set X,
      Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧ y ∈ T := by
    intro y hy
    have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
    obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
    have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
    obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
    refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
    rintro T' ⟨hT'i, hT'Z⟩ htT'
    obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
    have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
    exact hT't'.trans this
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : Mori.preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (Mori.preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, Mori.DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, Mori.DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hyE⟩
    exact ((hcoeff E).mp hE).1.2 hyE
  · intro hy
    obtain ⟨T, hT, hyT⟩ := hcover y hy
    have hTc : IsClosed T := by
      have : closure T ⊆ T :=
        hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure
      exact closure_subset_iff_isClosed.mp this
    let C : TopologicalSpace.IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
    have hC : Order.coheight C = 1 := hcod C hT
    set e := irreducibleSetEquivPoints (α := X) with he
    have hCe : e.symm (e C) = C := e.symm_apply_apply C
    have hCη : (T : Set X) = closure {e C} := by
      have : ((e.symm (e C) : TopologicalSpace.IrreducibleCloseds X) : Set X) = T := by
        rw [hCe]; rfl
      rw [← this]; rfl
    have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
    refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, ?_⟩
    · rw [hcoeff]
      show Maximal _ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hT
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hyT

/-- The support of the divisorial part of the preimage of the boundary of an snc pair under a
dominant morphism from a compact, locally noetherian, integral scheme is the preimage of the
boundary. -/
private theorem wsr4c1_supp_preimageDivisor_eq_preimage {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB)
    (f : X ⟶ B) [IsDominant f] [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] :
    ((Mori.preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  refine wsr4c1_supp_preimageDivisor_eq f DB.supp ?_
  intro T hT
  obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal f hT
  set e := irreducibleSetEquivPoints (α := X) with he
  have hTE : T = e.symm E.genericPoint := by
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    rfl
  rw [hTE, Order.coheight_orderIso]
  exact E.coheight_genericPoint

/-- A birational morphism is an open immersion on a nonempty open of a nonempty source. -/
private theorem wsr4c1_exists_isOpenImmersion {X X' : Scheme.{u}} [Nonempty X'] {μ : X' ⟶ X}
    (hμ : Mori.IsBirationalMorphism μ) :
    ∃ W : X'.Opens, (W : Set X').Nonempty ∧ IsOpenImmersion (W.ι ≫ μ) := by
  obtain ⟨e, he⟩ := hμ
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  refine ⟨W, hW.nonempty, ?_⟩
  have h' : W.ι ≫ μ = (e.toPartialMap.restrict W hW hWe).hom := by
    rw [h]
    simp only [Scheme.PartialMap.restrict, Scheme.Hom.toPartialMap_hom, Scheme.topIso_hom]
    exact (Scheme.homOfLE_ι_assoc X' hWf μ).symm
  rw [h']
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom]
  have : IsOpenImmersion e.iso.hom := IsOpenImmersion.of_isIso _
  have : IsOpenImmersion (e.iso.hom ≫ e.target.ι) := IsOpenImmersion.comp _ _
  exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance this

private theorem wsr4c1_isIso_morphismRestrict {U V Z : Scheme.{u}} [IsReduced V] (p : V ⟶ Z)
    [IsSeparated p] (u : U ⟶ V) [IsOpenImmersion (u ≫ p)] [IsDominant u] :
    IsIso (p ∣_ (u ≫ p).opensRange) := by
  set O := (u ≫ p).opensRange
  let σ := (u ≫ p).isoOpensRange
  have hu : Set.range u ⊆ Set.range (p ⁻¹ᵁ O).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
  let u' : U ⟶ p ⁻¹ᵁ O := IsOpenImmersion.lift (p ⁻¹ᵁ O).ι u hu
  have hu' : u' ≫ (p ⁻¹ᵁ O).ι = u := IsOpenImmersion.lift_fac _ _ _
  have h1 : u' ≫ p ∣_ O = σ.hom := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hu']
    exact (Scheme.Hom.isoOpensRange_hom_ι _).symm
  have : IsDominant u' := by
    have : IsDominant (u' ≫ (p ⁻¹ᵁ O).ι) := by rw [hu']; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion u' (p ⁻¹ᵁ O).ι
  let s' := σ.inv ≫ u'
  have h2 : s' ≫ p ∣_ O = 𝟙 _ := by simp [s', h1]
  refine ⟨s', ?_, h2⟩
  refine ext_of_isDominant_of_isSeparated (p ∣_ O)
    (by rw [Category.assoc, h2, Category.comp_id, Category.id_comp]) u' ?_
  simp [s', reassoc_of% h1]

/-- A separated birational morphism from an integral scheme is an isomorphism over a nonempty
open of the target. -/
private theorem wsr4c1_exists_isBiregular {V Z : Scheme.{u}} [IsReduced V] [IrreducibleSpace V]
    {p : V ⟶ Z} [IsSeparated p] (hp : Mori.IsBirationalMorphism p) :
    ∃ O : Z.Opens, (O : Set Z).Nonempty ∧ IsIso (p ∣_ O) := by
  have : Nonempty V := IrreducibleSpace.toNonempty
  obtain ⟨W, hW, hWp⟩ := wsr4c1_exists_isOpenImmersion hp
  have : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense hW)
  refine ⟨(W.ι ≫ p).opensRange, ?_, wsr4c1_isIso_morphismRestrict p W.ι⟩
  obtain ⟨x, hx⟩ := hW
  exact ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩

/-- A universally closed morphism `f_A` with `π_X ≫ f' = f_A ≫ π_B`, `π_X ≫ f'` surjective, onto
an irreducible scheme over which `π_B` is an isomorphism over an open with nonempty preimage, is
surjective. -/
private theorem wsr4c1_surjective {XA W B' X' : Scheme.{u}} [IrreducibleSpace W]
    (fA : XA ⟶ W) (πB : W ⟶ B') (πJ : XA ⟶ X') (f' : X' ⟶ B') (h : πJ ≫ f' = fA ≫ πB)
    (hs : Function.Surjective (πJ ≫ f')) [UniversallyClosed fA] (U : B'.Opens)
    [IsIso (πB ∣_ U)] (hU : ((πB ⁻¹ᵁ U : W.Opens) : Set W).Nonempty) : Surjective fA := by
  have hinj : Function.Injective (πB ∣_ U) := (πB ∣_ U).isOpenEmbedding.injective
  have key : ∀ a b : (πB ⁻¹ᵁ U).toScheme, πB a.1 = πB b.1 → a = b := fun a b hab =>
    hinj (Subtype.ext (by rw [morphismRestrict_base_coe, morphismRestrict_base_coe]; exact hab))
  have hsub : ((πB ⁻¹ᵁ U : W.Opens) : Set W) ⊆ Set.range fA := by
    intro w hw
    obtain ⟨x, hx⟩ := hs (πB w)
    rw [h, Scheme.Hom.comp_apply] at hx
    have hxU : fA x ∈ πB ⁻¹ᵁ U := by
      show πB (fA x) ∈ U
      rw [hx]; exact hw
    have : (⟨fA x, hxU⟩ : (πB ⁻¹ᵁ U).toScheme) = ⟨w, hw⟩ := key _ _ hx
    exact ⟨x, congrArg Subtype.val this⟩
  have hcl : IsClosed (Set.range fA) := fA.isClosedMap.isClosed_range
  have hd : Dense ((πB ⁻¹ᵁ U : W.Opens) : Set W) := (πB ⁻¹ᵁ U).isOpen.dense hU
  have huniv : Set.range fA = Set.univ := by
    have := (hd.mono hsub).closure_eq
    rwa [hcl.closure_eq] at this
  refine ⟨fun w => ?_⟩
  have : w ∈ Set.range fA := by rw [huniv]; trivial
  exact this

/-- A lift of a group action along a morphism `P : Y ⟶ X` all of whose elements lift uniquely. -/
private theorem wsr4c1_action {C : Type*} [Category C] {G : Type v} [Group G] {Y X : C}
    (P : Y ⟶ X) (act : G →* Aut X)
    (huniq : ∀ γ : G, ∃! g : Y ⟶ Y, g ≫ P = P ≫ (act γ).asIso.hom) :
    ∃ actA : G →* Aut Y, ∀ γ, (actA γ).asIso.hom ≫ P = P ≫ (act γ).asIso.hom := by
  choose L hL0 hLu using huniq
  have hL : ∀ γ, L γ ≫ P = P ≫ (act γ).asIso.hom := hL0
  have hcomp : ∀ γ δ, L δ ≫ L γ = L (γ * δ) := by
    intro γ δ
    refine hLu (γ * δ) _ ?_
    show (L δ ≫ L γ) ≫ P = _
    rw [Category.assoc, hL γ, reassoc_of% (hL δ)]
    simp [map_mul, Aut.mul_asIso]
  have h1 : L 1 = 𝟙 Y := (hLu 1 (𝟙 Y) (by simp)).symm
  let e : G → (Y ≅ Y) := fun γ =>
    { hom := L γ
      inv := L γ⁻¹
      hom_inv_id := by rw [hcomp, inv_mul_cancel, h1]
      inv_hom_id := by rw [hcomp, mul_inv_cancel, h1] }
  refine ⟨{ toFun := fun γ => Aut.of (e γ), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · ext1; ext1
    exact h1
  · intro γ δ
    ext1; ext1
    exact (hcomp γ δ).symm
  · intro γ
    exact hL γ

/-- An automorphism of a normal variety preserving a nonzero ideal sheaf lifts uniquely to the
normalized blow-up. -/
private theorem wsr4c1_existsUnique_lift {k : Type u} [Field k] {Y : Scheme.{u}}
    (fY : Y ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k fY] [IsNormal Y]
    (J : Y.IdealSheafData) (hJ0 : J ≠ ⊥)
    (hJ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (g : Y ⟶ Y) [IsIso g] (hg : J.comap g = J) :
    ∃! gJ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ,
      gJ ≫ normalizedBlowUp J hJ = normalizedBlowUp J hJ ≫ g := by
  have hJ' : ∀ U : (blowUp (J.comap g)).Opens, IsCompact (U : Set (blowUp (J.comap g))) →
      (irreducibleComponents U).Finite := by
    rw [hg]; exact hJ
  have key := existsUnique_lift_normalizedBlowUp_comap fY fY g J hJ0 hJ hJ'
  have aux : ∀ (J₁ : Y.IdealSheafData) (_ : J₁ = J)
      (hJ₁ : ∀ U : (blowUp J₁).Opens, IsCompact (U : Set (blowUp J₁)) →
        (irreducibleComponents U).Finite),
      (∃! gI : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J₁) hJ₁ ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ,
        gI ≫ normalizedBlowUp J hJ = normalizedBlowUp J₁ hJ₁ ≫ g) →
      ∃! gJ : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hJ,
        gJ ≫ normalizedBlowUp J hJ = normalizedBlowUp J hJ ≫ g := by
    rintro J₁ rfl hJ₁ h
    exact h
  exact aux _ hg hJ' key

/-- There are an snc pair `(W, Σ_W)` with a projective birational `σ : W ⟶ B` such that
`σ⁻¹(Z) ⊆ Supp Σ_W` and `Ex(σ) ⊆ Supp Σ_W`, and a vertical toroidal model `f_A : X_A ⟶ W` over
`(W, Σ_W)` with a `G`-action over `W` and a `G`-equivariant projective morphism `μ_A : X_A ⟶ X`
over `σ` that is an isomorphism over a nonempty open of `X`. -/
private theorem wsr4_equivariant_verticalToroidal_model {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : X ⟶ B)
    (hB : Mori.IsProjectiveVariety k sB) (hX : Mori.IsProjectiveVariety k (f ≫ sB))
    (hf : Surjective f) {G : Type v} [Group G] [Finite G] (act : G →* Aut X)
    (hact : ∀ γ : G, (act γ).asIso.hom ≫ f = f)
    (Z : TopologicalSpace.Closeds B) (hZ : Z ≠ ⊤) :
    ∃ (W : Scheme.{u}) (DW : Divisor W) (σ : W ⟶ B),
      IsSNCPair (σ ≫ sB) DW ∧ Mori.IsProjectiveVariety k (σ ≫ sB) ∧
      IsProjective σ ∧ Mori.IsBirationalMorphism σ ∧
      σ ⁻¹' (Z : Set B) ⊆ DW.supp ∧
      (Mori.exceptionalSet σ : Set W) ⊆ DW.supp ∧
      ∃ (XA : Scheme.{u}) (fA : XA ⟶ W) (actA : G →* Aut XA) (μA : XA ⟶ X),
        IsNormalVariety k (fA ≫ σ ≫ sB) ∧ Mori.IsProjectiveVariety k (fA ≫ σ ≫ sB) ∧
        IsProjective fA ∧ Surjective fA ∧
        IsVerticalToroidal (σ ≫ sB) DW fA ∧
        (∀ γ : G, (actA γ).asIso.hom ≫ fA = fA) ∧
        (∀ γ : G, (actA γ).asIso.hom ≫ μA = μA ≫ (act γ).asIso.hom) ∧
        μA ≫ f = fA ≫ σ ∧ IsProjective μA ∧
        ∃ O : X.Opens, (O : Set X).Nonempty ∧ IsIso (μA ∣_ O) := by
  classical
  obtain ⟨B', DB', mB, hsncB', hB'p, hmBp, hmBb, hZB', hExB', X', f', act', mX, hX'sm, hX'p,
    heqX, hmXp, hmXb, hinv', hf's, hw', hchart⟩ :=
    exists_equivariant_toroidalization_smooth sB f hB hX hf act hact Z hZ
  haveI : IsIntegral B := hB.toIsIntegral
  haveI : IsIntegral X := hX.toIsIntegral
  haveI hvB' : AlgebraicGeometry.IsVariety k (mB ≫ sB) := hsncB'.isVariety
  haveI : IsIntegral B' := hvB'.toIsIntegral
  haveI hvX' : AlgebraicGeometry.IsVariety k (f' ≫ mB ≫ sB) := hX'sm.toIsVariety
  haveI : IsIntegral X' := hvX'.toIsIntegral
  haveI : Smooth (f' ≫ mB ≫ sB) := hX'sm.toSmooth
  haveI hnX' : IsNormal X' := isNormal_of_smooth_over_field (f' ≫ mB ≫ sB)
  haveI : Smooth (mB ≫ sB) := (isSmoothScheme_iff (mB ≫ sB)).mp hsncB'.isSmoothScheme
  haveI hnB' : IsNormal B' := isNormal_of_smooth_over_field (mB ≫ sB)
  haveI : Surjective f' := hf's
  haveI : IsDominant f' := inferInstance
  haveI : LocallyOfFiniteType (mB ≫ sB) := hvB'.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B' := LocallyOfFiniteType.isLocallyNoetherian (mB ≫ sB)
  haveI : IsSeparated (mB ≫ sB) := hvB'.toIsSeparated
  haveI : QuasiCompact sB := hB.toQuasiCompact
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  haveI : IsSeparated sB := hB.toIsSeparated
  haveI : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated sB
  haveI : QuasiCompact (f ≫ sB) := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : IsSeparated (f ≫ sB) := hX.toIsSeparated
  haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (f ≫ sB)
  have hX'proj : IsProjective (f' ≫ mB ≫ sB) :=
    ((isProjectiveVariety_iff_isProjective' k _).1 hX'p).2
  have hsBproj : IsProjective sB := ((isProjectiveVariety_iff_isProjective' k _).1 hB).2
  have hf'p : IsGrothendieckProjective f' := IsProjective.of_comp f' (mB ≫ sB) hX'proj
  obtain ⟨A, hA, hI, hJ, fA, hfA, hsncW, hvt, hπBp, hπJp, hπBb, hπJb, hπBiso, hπJiso, -⟩ :=
    exists_isVerticalToroidal_normalizedBlowUp_monomialIdealSheaf f' hsncB' ⟨hvX', hnX'⟩ hf'p
      (fun x hx => by
        obtain ⟨c, hc⟩ := hchart x hx
        exact ⟨c, fun ρ hρ v _ hv => hc ρ v hρ hv⟩)
  set I := monomialIdealSheaf (Subtype.val : DB'.support → Mori.PrimeDivisor B') A with hIdef
  have hI0 : I ≠ ⊥ := wsr4c1_monomialIdealSheaf_ne_bot _ A hA
  have hJ0 : I.comap f' ≠ ⊥ := Scheme.IdealSheafData.comap_ne_bot f' I hI0
  set πB := normalizedBlowUp I hI with hπBdef
  set πJ := normalizedBlowUp (I.comap f') hJ with hπJdef
  haveI := hπBiso
  -- the variety `W`
  haveI hvW : AlgebraicGeometry.IsVariety k (πB ≫ mB ≫ sB) := hsncW.isVariety
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI) :=
    hvW.toIsIntegral
  haveI : LocallyOfFiniteType (πB ≫ mB ≫ sB) := hvW.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI) :=
    LocallyOfFiniteType.isLocallyNoetherian (πB ≫ mB ≫ sB)
  haveI : QuasiCompact (πB ≫ mB ≫ sB) := inferInstance
  haveI : CompactSpace
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI) :=
    QuasiCompact.compactSpace_of_compactSpace (πB ≫ mB ≫ sB)
  haveI : IsDominant πB := hπBb.isDominant
  have hsuppW := wsr4c1_supp_preimageDivisor_eq_preimage hsncB' πB
  -- the variety `X_A`
  obtain ⟨hvXA, hnXA⟩ := isVariety_normalizedBlowUp_and_isNormal (f' ≫ mB ≫ sB) (I.comap f')
    hJ0 hJ
  haveI := hvXA
  haveI := hnXA
  haveI : IsIntegral
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap f')) hJ) :=
    hvXA.toIsIntegral
  have hσp : IsProjective (πB ≫ mB) := IsProjective.comp hπBp hmBp
  have hWproj : IsProjective ((πB ≫ mB) ≫ sB) := IsProjective.comp hσp hsBproj
  have hfa' : fA ≫ (πB ≫ mB) ≫ sB = πJ ≫ f' ≫ mB ≫ sB := by
    rw [reassoc_of% hfA]; simp only [Category.assoc]
  have hXAproj : IsProjective (πJ ≫ f' ≫ mB ≫ sB) := IsProjective.comp hπJp hX'proj
  haveI : IsSeparated ((πB ≫ mB) ≫ sB) := by rw [Category.assoc]; exact hvW.toIsSeparated
  have hfAp : IsProjective fA := IsProjective.of_comp fA ((πB ≫ mB) ≫ sB) (hfa' ▸ hXAproj)
  have hlift : ∀ γ : G, ∃! g : _ ⟶ _, g ≫ πJ = πJ ≫ (act' γ).asIso.hom := by
    intro γ
    refine wsr4c1_existsUnique_lift (f' ≫ mB ≫ sB) (I.comap f') hJ0 hJ _ ?_
    rw [← Scheme.IdealSheafData.comap_comp, hinv' γ]
  obtain ⟨actA, hactA⟩ := wsr4c1_action πJ act' hlift
  have huniqA := existsUnique_lift_normalizedBlowUp_comap (f' ≫ mB ≫ sB) (mB ≫ sB) f' I hI0 hI hJ
  have hinvA : ∀ γ : G, (actA γ).asIso.hom ≫ fA = fA := by
    intro γ
    refine huniqA.unique ?_ hfA.symm
    rw [Category.assoc, ← hfA, reassoc_of% (hactA γ), hinv' γ]
  -- the morphism `μ_A`
  haveI : IsSeparated (πJ ≫ mX) := by
    haveI : IsSeparated (πJ ≫ f' ≫ mB ≫ sB) := hvXA.toIsSeparated
    have : IsSeparated ((πJ ≫ mX) ≫ f ≫ sB) := by
      rw [Category.assoc, reassoc_of% hw']; simpa only [Category.assoc] using this
    exact IsSeparated.of_comp (πJ ≫ mX) (f ≫ sB)
  haveI : IsReduced
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap f')) hJ) :=
    (fun (Y : Scheme.{u}) [IsIntegral Y] => (inferInstance : IsReduced Y)) _
  have hμb : Mori.IsBirationalMorphism (πJ ≫ mX) := Mori.isBirationalMorphism_comp hπJb hmXb
  obtain ⟨O, hO, hμO⟩ := wsr4c1_exists_isBiregular hμb
  refine ⟨_, preimageDivisor πB DB'.supp, πB ≫ mB, ?_, ?_, hσp,
    Mori.isBirationalMorphism_comp hπBb hmBb, ?_, ?_, _, fA, actA, πJ ≫ mX, ?_, ?_, hfAp, ?_,
    ?_, hinvA, ?_, ?_, IsProjective.comp hπJp hmXp, O, hO, hμO⟩
  · rw [Category.assoc]; exact hsncW
  · exact (isProjectiveVariety_iff_isProjective' k _).2
      ⟨by rw [Category.assoc]; exact hvW, hWproj⟩
  · intro w hw
    rw [SetLike.mem_coe, ← SetLike.mem_coe, hsuppW]
    exact hZB' (show mB (πB w) ∈ (Z : Set B) by simpa [Scheme.Hom.comp_apply] using hw)
  · have hβ : (Mori.exceptionalSet mB : Set B') ⊆ ((DB'.supp.compl : B'.Opens) : Set B')ᶜ := by
      intro x hx hx'
      exact hx' (hExB' hx)
    have hsub := exceptionalSet_comp_subset_compl_preimage mB πB DB'.supp.compl hβ
    intro w hw
    rw [SetLike.mem_coe, ← SetLike.mem_coe, hsuppW]
    by_contra hwc
    exact hsub hw hwc
  · rw [hfa']; exact ⟨hvXA, hnXA⟩
  · rw [hfa']; exact (isProjectiveVariety_iff_isProjective' k _).2 ⟨hvXA, hXAproj⟩
  · haveI : UniversallyClosed fA := hfAp.isProper.toUniversallyClosed
    haveI : IsDominant πJ := hπJb.isDominant
    haveI : UniversallyClosed πJ := hπJp.isProper.toUniversallyClosed
    refine wsr4c1_surjective fA πB πJ f' hfA (πJ ≫ f').surjective DB'.supp.compl ?_
    refine ⟨genericPoint _, ?_⟩
    show πB (genericPoint _) ∉ (DB'.supp : Set B')
    rw [genericPoint_eq_of_isDominant]
    exact wsr4c1_genericPoint_notMem_supp DB'
  · rw [Category.assoc]; exact hvt
  · intro γ
    rw [reassoc_of% (hactA γ), heqX γ, Category.assoc]
  · rw [Category.assoc, hw', reassoc_of% hfA]

/-- A pullback square stays a pullback square, and conversely, when the cospan is composed with a
monomorphism. -/
private theorem wsr4c2_isPullback_comp_mono_iff {C : Type*} [Category C] {P X Y Z E : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (m : Z ⟶ E) [Mono m] :
    IsPullback fst snd (f ≫ m) (g ≫ m) ↔ IsPullback fst snd f g := by
  have R : IsPullback (𝟙 X) f (f ≫ m) m := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  constructor
  · intro H
    refine IsPullback.of_right (h₁₂ := 𝟙 X) (by rw [Category.comp_id]; exact H) ?_ R
    rw [← cancel_mono m]
    simpa only [Category.assoc] using H.w
  · intro H
    have := H.paste_horiz R
    rwa [Category.comp_id] at this

/-- A morphism between two pullbacks of the same cospan, compatible with the projections, is an
isomorphism. -/
private theorem wsr4c2_isIso_of_isPullback {C : Type*} [Category C] {P P' X Y Z : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {fst' : P' ⟶ X} {snd' : P' ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (h' : IsPullback fst' snd' f g) (k : P ⟶ P')
    (hk₁ : k ≫ fst' = fst) (hk₂ : k ≫ snd' = snd) : IsIso k := by
  have : k = (h.isoIsPullback _ _ h').hom := h'.hom_ext (by simp [hk₁]) (by simp [hk₂])
  rw [this]
  infer_instance

/-- A birational morphism is an open immersion on a dense open. -/
private theorem wsr4c2_exists_isOpenImmersion {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : Mori.IsBirationalMorphism f) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsOpenImmersion (U.ι ≫ f) := by
  obtain ⟨e, he⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict_hom] at h
  have : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  refine ⟨W, hW, ?_⟩
  have : W.ι ≫ f = X.homOfLE hWf ≫ f.toPartialMap.hom := by
    change W.ι ≫ f = (X.homOfLE (le_top : W ≤ ⊤) ≫ X.topIso.hom) ≫ f
    simp only [Scheme.topIso_hom, Scheme.homOfLE_ι]
  rw [this, ← h]
  infer_instance

/-- A separated morphism `p` which is an open immersion on a dominant `u` is an isomorphism over
the image of `u`. -/
private theorem wsr4c2_isIso_morphismRestrict {U V Z : Scheme.{u}} [IsReduced V] (p : V ⟶ Z)
    [IsSeparated p] (u : U ⟶ V) [IsOpenImmersion (u ≫ p)] [IsDominant u] :
    IsIso (p ∣_ (u ≫ p).opensRange) := by
  set O := (u ≫ p).opensRange
  let σ := (u ≫ p).isoOpensRange
  have hu : Set.range u ⊆ Set.range (p ⁻¹ᵁ O).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
  let u' : U ⟶ p ⁻¹ᵁ O := IsOpenImmersion.lift (p ⁻¹ᵁ O).ι u hu
  have hu' : u' ≫ (p ⁻¹ᵁ O).ι = u := IsOpenImmersion.lift_fac _ _ _
  have h1 : u' ≫ p ∣_ O = σ.hom := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hu']
    exact (Scheme.Hom.isoOpensRange_hom_ι _).symm
  have : IsDominant u' := by
    have : IsDominant (u' ≫ (p ⁻¹ᵁ O).ι) := by rw [hu']; infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion u' (p ⁻¹ᵁ O).ι
  let s' := σ.inv ≫ u'
  have h2 : s' ≫ p ∣_ O = 𝟙 _ := by simp [s', h1]
  refine ⟨s', ?_, h2⟩
  refine ext_of_isDominant_of_isSeparated (p ∣_ O)
    (by rw [Category.assoc, h2, Category.comp_id, Category.id_comp]) u' ?_
  simp [s', reassoc_of% h1]

/-- A separated birational morphism out of an integral scheme is an isomorphism over a nonempty
open. -/
private theorem wsr4c2_exists_isIso {V Z : Scheme.{u}} [IsReduced V] [IrreducibleSpace V]
    {p : V ⟶ Z} [IsSeparated p] (hp : Mori.IsBirationalMorphism p) :
    ∃ O : Z.Opens, (O : Set Z).Nonempty ∧ IsIso (p ∣_ O) := by
  obtain ⟨W, hW, hWp⟩ := wsr4c2_exists_isOpenImmersion hp
  have : IsDominant W.ι := AlgebraicGeometry.Opens.isDominant_ι hW
  refine ⟨(W.ι ≫ p).opensRange, ?_, wsr4c2_isIso_morphismRestrict p W.ι⟩
  have : Nonempty V := IrreducibleSpace.toNonempty
  obtain ⟨x, hx⟩ := hW.nonempty
  exact ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩

/-- A point specializing to every point of a dense set is the generic point. -/
private theorem wsr4c2_eq_genericPoint {Y : Scheme.{u}} [IrreducibleSpace Y] {y : Y} {S : Set Y}
    (hS : Dense S) (hy : S ⊆ closure {y}) : y = genericPoint Y := by
  refine ((genericPoint_spec Y).eq ?_).symm
  change closure {y} = ⊤
  refine eq_top_iff.mpr ?_
  rw [Set.top_eq_univ, ← hS.closure_eq]
  exact closure_minimal hy isClosed_closure

/-- If `μ_A : X_A ⟶ X` over a birational `σ : W ⟶ B` is an isomorphism over a nonempty open of
`X`, and the generic fibre of `f` is geometrically integral, then so is the generic fibre of
`f_A`. -/
private theorem wsr4_geometricallyIntegral_genericFiber {k : Type u} [Field k] [CharZero k]
    {X B XA W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : X ⟶ B) (σ : W ⟶ B) (fA : XA ⟶ W)
    (μA : XA ⟶ X) (w : μA ≫ f = fA ≫ σ)
    (hB : Mori.IsVariety k sB) (hX : Mori.IsVariety k (f ≫ sB)) (hW : Mori.IsVariety k (σ ≫ sB))
    (hXA : Mori.IsVariety k (fA ≫ σ ≫ sB)) [IsDominant f] [IsDominant fA]
    (hσ : Mori.IsBirationalMorphism σ)
    (O : X.Opens) (hO : (O : Set X).Nonempty) (hμ : IsIso (μA ∣_ O))
    [IrreducibleSpace B] [IrreducibleSpace W]
    (hη : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint B))) :
    GeometricallyIntegral (fA.fiberToSpecResidueField (genericPoint W)) := by
  haveI : IsIntegral XA := hXA.toIsIntegral
  haveI : IsIntegral W := hW.toIsIntegral
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsSeparated (σ ≫ sB) := hW.toIsSeparated
  haveI : IsSeparated σ := IsSeparated.of_comp σ sB
  obtain ⟨OB, hOBne, hOB⟩ := wsr4c2_exists_isIso hσ
  set ηW := genericPoint W with hηWdef
  set ηB := genericPoint B with hηBdef
  have hηB : ηB ∈ OB :=
    ((genericPoint_spec B).mem_open_set_iff OB.isOpen).mpr (by simpa using hOBne)
  -- `σ` maps the generic point to the generic point
  have hση : σ ηW = ηB := by
    obtain ⟨p, hp⟩ := Surjective.surj (f := σ ∣_ OB) ⟨ηB, hηB⟩
    have hp' : σ p.1 = ηB := by
      have := congrArg Subtype.val hp
      rwa [morphismRestrict_base_coe] at this
    have h1 : σ ηW ⤳ ηB := hp' ▸ (genericPoint_specializes p.1).map σ.continuous
    refine wsr4c2_eq_genericPoint (S := closure {ηB}) ?_ ?_
    · rw [(genericPoint_spec B).def]
      exact dense_univ
    · exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h1))
        isClosed_closure
  -- the base points
  set t : Spec (W.residueField ηW) ⟶ W := W.fromSpecResidueField ηW with ht
  let sZ : pullback f (t ≫ σ) ⟶ Spec (W.residueField ηW) := pullback.snd f (t ≫ σ)
  let hmap : pullback fA t ⟶ pullback f (t ≫ σ) :=
    pullback.map fA t f (t ≫ σ) μA (𝟙 _) σ w.symm (by simp)
  have hfst : hmap ≫ pullback.fst f (t ≫ σ) = pullback.fst fA t ≫ μA :=
    pullback.lift_fst _ _ _
  have hsnd : hmap ≫ pullback.snd f (t ≫ σ) = pullback.snd fA t :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  -- `κ(η_W)` is perfect
  haveI : CharZero (W.residueField ηW) := by
    let φ : k →+* W.residueField ηW := (Spec.preimage (t ≫ σ ≫ sB)).hom
    exact charZero_of_injective_ringHom φ.injective
  -- `X ×_B Spec κ(η_W)` is geometrically integral over `κ(η_W)`
  have hη' : GeometricallyIntegral (f.fiberToSpecResidueField (σ ηW)) := by rw [hση]; exact hη
  have hsq : IsPullback (pullback.fst f (t ≫ σ)) sZ f
      (Spec.map (σ.residueFieldMap ηW) ≫ B.fromSpecResidueField (σ ηW)) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact IsPullback.of_hasPullback _ _
  have hfib : IsPullback (f.fiberι (σ ηW)) (f.fiberToSpecResidueField (σ ηW)) f
      (B.fromSpecResidueField (σ ηW)) := IsPullback.of_hasPullback _ _
  haveI : GeometricallyIntegral sZ :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) (hsq.of_right' hfib) hη'
  haveI : IsIntegral (fA.fiber ηW) := isIntegral_fiber_genericPoint fA
  -- `μA` is an isomorphism over `Q = O ∩ f⁻¹(OB)`, and `σ` over `OB`
  haveI : IsIso (μA ∣_ (O ⊓ f ⁻¹ᵁ OB)) :=
    isBiregular_iff_le_biregularLocus.mpr
      (inf_le_left.trans ((isBiregular_iff_le_biregularLocus (f := μA) (V := O)).mp hμ))
  have hPWB : μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB) ≤ fA ⁻¹ᵁ (σ ⁻¹ᵁ OB) := by
    intro a ha
    show σ (fA a) ∈ OB
    rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply]
    exact ha.2
  have htWB : Set.range t ⊆ Set.range (σ ⁻¹ᵁ OB).ι := by
    rw [ht, Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι, Set.singleton_subset_iff]
    show σ ηW ∈ OB
    rw [hση]
    exact hηB
  let tW : Spec (W.residueField ηW) ⟶ σ ⁻¹ᵁ OB := IsOpenImmersion.lift (σ ⁻¹ᵁ OB).ι t htWB
  have htW : tW ≫ (σ ⁻¹ᵁ OB).ι = t := IsOpenImmersion.lift_fac _ _ _
  haveI : Mono ((σ ⁻¹ᵁ OB).ι ≫ σ) := by
    rw [← morphismRestrict_ι]
    infer_instance
  -- the preimage of `μA⁻¹(Q)` in `XA ×_W Spec κ(η_W)` is a pullback of `Q ⟶ B ⟵ Spec κ(η_W)`
  have S1 : IsPullback (pullback.fst fA t ∣_ (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)) ≫ μA ∣_ (O ⊓ f ⁻¹ᵁ OB))
      ((pullback.fst fA t ⁻¹ᵁ (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))).ι ≫ pullback.snd fA t)
      ((O ⊓ f ⁻¹ᵁ OB).ι ≫ f) (t ≫ σ) := by
    have H0 : IsPullback (pullback.fst fA t ∣_ (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)))
        ((pullback.fst fA t ⁻¹ᵁ (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))).ι ≫ pullback.snd fA t)
        ((μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)).ι ≫ fA) t :=
      (isPullback_morphismRestrict (pullback.fst fA t) (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))).paste_vert
        (IsPullback.of_hasPullback fA t)
    have H1 : IsPullback (pullback.fst fA t ∣_ (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)))
        ((pullback.fst fA t ⁻¹ᵁ (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))).ι ≫ pullback.snd fA t)
        (fA.resLE (σ ⁻¹ᵁ OB) (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)) hPWB) tW := by
      rw [← wsr4c2_isPullback_comp_mono_iff (σ ⁻¹ᵁ OB).ι, fA.resLE_comp_ι, htW]
      exact H0
    have H2 := (wsr4c2_isPullback_comp_mono_iff ((σ ⁻¹ᵁ OB).ι ≫ σ)).mpr H1
    have e1 : fA.resLE (σ ⁻¹ᵁ OB) (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)) hPWB ≫ (σ ⁻¹ᵁ OB).ι ≫ σ =
        μA ∣_ (O ⊓ f ⁻¹ᵁ OB) ≫ (O ⊓ f ⁻¹ᵁ OB).ι ≫ f := by
      rw [fA.resLE_comp_ι_assoc, ← w]
      exact (morphismRestrict_ι_assoc μA (O ⊓ f ⁻¹ᵁ OB) f).symm
    have e2 : tW ≫ (σ ⁻¹ᵁ OB).ι ≫ σ = t ≫ σ := by rw [reassoc_of% htW]
    rw [e1, e2] at H2
    have R : IsPullback (μA ∣_ (O ⊓ f ⁻¹ᵁ OB)) (μA ∣_ (O ⊓ f ⁻¹ᵁ OB) ≫ (O ⊓ f ⁻¹ᵁ OB).ι ≫ f)
        ((O ⊓ f ⁻¹ᵁ OB).ι ≫ f) (𝟙 _) :=
      IsPullback.of_horiz_isIso_mono ⟨by simp⟩
    have := H2.paste_horiz R
    rwa [Category.comp_id] at this
  -- the preimage of `Q` in `X ×_B Spec κ(η_W)` is a pullback of the same cospan
  have S2 : IsPullback (pullback.fst f (t ≫ σ) ∣_ (O ⊓ f ⁻¹ᵁ OB))
      ((pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)).ι ≫ pullback.snd f (t ≫ σ))
      ((O ⊓ f ⁻¹ᵁ OB).ι ≫ f) (t ≫ σ) :=
    (isPullback_morphismRestrict (pullback.fst f (t ≫ σ)) (O ⊓ f ⁻¹ᵁ OB)).paste_vert
      (IsPullback.of_hasPullback f (t ≫ σ))
  have hVeq : hmap ⁻¹ᵁ (pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)) =
      pullback.fst fA t ⁻¹ᵁ (μA ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)) := by
    change (hmap ≫ pullback.fst f (t ≫ σ)) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB) = _
    rw [hfst]
    rfl
  -- hence `hmap` is an isomorphism over the preimage of `Q`
  haveI hiso : IsIso (hmap ∣_ (pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))) := by
    let e := (pullback fA t).isoOfEq hVeq
    have hk : IsIso (e.inv ≫ hmap ∣_ (pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))) := by
      refine wsr4c2_isIso_of_isPullback S1 S2 _ ?_ ?_
      · rw [← cancel_mono (O ⊓ f ⁻¹ᵁ OB).ι]
        simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
          Scheme.isoOfEq_inv_ι_assoc, e, hfst]
      · simp only [Category.assoc, morphismRestrict_ι_assoc, Scheme.isoOfEq_inv_ι_assoc,
          e, hsnd]
    have : hmap ∣_ (pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB)) =
        e.hom ≫ (e.inv ≫ hmap ∣_ (pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))) := by simp
    rw [this]
    infer_instance
  -- the preimage of `Q` is nonempty: it contains a point over the generic point of `X`
  have hO'ne : (SetLike.coe (pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))).Nonempty := by
    have hξO : genericPoint X ∈ O :=
      ((genericPoint_spec X).mem_open_set_iff O.isOpen).mpr (by simpa using hO)
    have hfξ : f (genericPoint X) = ηB := by
      refine wsr4c2_eq_genericPoint f.denseRange ?_
      rintro _ ⟨x, rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map f.continuous)
    let s : Spec (W.residueField ηW) := IsLocalRing.closedPoint (W.residueField ηW)
    have hs : (t ≫ σ) s = ηB := by
      rw [Scheme.Hom.comp_apply, ht, Scheme.fromSpecResidueField_apply, hση]
    obtain ⟨z, hz, -⟩ :=
      Scheme.Pullback.exists_preimage_pullback (genericPoint X) s (hfξ.trans hs.symm)
    refine ⟨z, ?_⟩
    show pullback.fst f (t ≫ σ) z ∈ O ⊓ f ⁻¹ᵁ OB
    rw [hz]
    exact ⟨hξO, show f (genericPoint X) ∈ OB from hfξ ▸ hηB⟩
  haveI : PerfectField (W.residueField ηW) := PerfectField.ofCharZero
  haveI : IsIso (morphismRestrict (X := fA.fiber ηW) hmap
      (pullback.fst f (t ≫ σ) ⁻¹ᵁ (O ⊓ f ⁻¹ᵁ OB))) := hiso
  exact geometricallyIntegral_of_isIso_morphismRestrict (K := W.residueField ηW)
    (fA.fiberToSpecResidueField ηW) sZ hmap hsnd _ hO'ne

open TopologicalSpace in
/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem wsr4c3_supp_preimageDivisor_eq {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  have hcover : ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
      y ∈ T := by
    intro y hy
    have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
    obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
    have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
    obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
    refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
    rintro T' ⟨hT'i, hT'Z⟩ htT'
    obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
    have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
    exact hT't'.trans this
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hyE⟩
    exact ((hcoeff E).mp hE).1.2 hyE
  · intro hy
    obtain ⟨T, hT, hyT⟩ := hcover y hy
    have hTc : IsClosed T := by
      have : closure T ⊆ T := hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure
      exact closure_subset_iff_isClosed.mp this
    let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
    have hC : Order.coheight C = 1 := hcod C hT
    set e := irreducibleSetEquivPoints (α := X) with he
    have hCe : e.symm (e C) = C := e.symm_apply_apply C
    have hCη : (T : Set X) = closure {e C} := by
      have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = T := by rw [hCe]; rfl
      rw [← this]; rfl
    have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
    refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, ?_⟩
    · rw [hcoeff]
      show Maximal _ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hT
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
      exact hyT

open TopologicalSpace in
/-- The support of the divisorial part of the preimage of the boundary of an snc pair under a
dominant morphism from a variety is the preimage of the boundary. -/
private theorem wsr4c3_supp_preimageDivisor_eq_preimage {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB) {f : X ⟶ B} [IsDominant f]
    (hX : AlgebraicGeometry.IsVariety k (f ≫ sB)) :
    ((preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) := by
  classical
  haveI := hX
  haveI hloc : IsLocallyNoetherian X := by
    haveI := hX.toLocallyOfFiniteType
    exact LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  haveI : LocallyOfFiniteType (f ≫ sB) := hX.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sB) := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : NoetherianSpace X := inferInstance
  haveI : IsIntegral X := hX.toIsIntegral
  refine wsr4c3_supp_preimageDivisor_eq f DB.supp ?_
  intro T hT
  obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal f hT
  set e := irreducibleSetEquivPoints (α := X) with he
  have hTE : T = e.symm E.genericPoint := by
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    rfl
  rw [hTE, Order.coheight_orderIso]
  exact E.coheight_genericPoint


/-- An isomorphism of integral schemes is birational. -/
private theorem wsr4c3_isBirational_of_isIso {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsIso f] : IsBirational f := by
  refine ⟨?_, fun _ _ ↦ inferInstance⟩
  rw [genericPoints_eq_singleton, genericPoints_eq_singleton, Set.bijOn_singleton]
  exact genericPoint_eq_of_isOpenImmersion f

/-- A morphism of integral schemes, locally of finite type and birational in the sense of
`AlgebraicGeometry.IsBirational`, is a birational morphism. -/
private theorem wsr4c3_isBirationalMorphism_of_isBirational {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : IsBirational f) :
    Mori.IsBirationalMorphism f := by
  have : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  have : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ :=
    exists_dense_opens_isIso_resLE_of_isBirational f hf (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE f U V hU.nonempty hV.nonempty hUV hiso

/-- A dominant morphism of irreducible schemes maps the generic point to the generic point. -/
private theorem wsr4c3_map_genericPoint {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

/-- The fibre of a base change `X_A ×_W T ⟶ T` over a point `t` lying over a point `w` with
geometrically integral fibre is irreducible. -/
private theorem wsr4c3_isIrreducible_fiber {XA W T : Scheme.{u}} (fA : XA ⟶ W) (τ : T ⟶ W)
    (t : T) (w : W) (htw : τ t = w)
    (hη : GeometricallyIntegral (fA.fiberToSpecResidueField w)) :
    IsIrreducible ((pullback.snd fA τ).base ⁻¹' {t}) := by
  subst htw
  haveI := hη
  have hpb := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback fA τ) t
  haveI : GeometricallyIrreducible ((pullback.snd fA τ).fiberToSpecResidueField t) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIrreducible) hpb
      (@instGeometricallyIrreducibleOfGeometricallyIntegral _ _ _ hη)
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton
    ((pullback.snd fA τ).fiberToSpecResidueField t)
  rw [← Scheme.Hom.range_fiberι, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _
    (Scheme.Hom.continuous _).continuousOn

/-- The closure of the irreducible fibre of `g` over the generic point of the base is an
irreducible component of the source. -/
private theorem wsr4c3_mem_irreducibleComponents {P T : Scheme.{u}} [IrreducibleSpace T]
    (g : P ⟶ T) (hirr : IsIrreducible (g.base ⁻¹' {genericPoint T})) :
    closure (g.base ⁻¹' {genericPoint T}) ∈ irreducibleComponents P := by
  refine ⟨hirr.closure, fun Y hY hsub => ?_⟩
  obtain ⟨y, hy⟩ := QuasiSober.sober hY.closure isClosed_closure
  obtain ⟨s, hs⟩ := hirr.nonempty
  have hsY : s ∈ closure Y := subset_closure (hsub (subset_closure hs))
  have hys : y ⤳ s := hy.specializes hsY
  have hgy : g y = genericPoint T := by
    have h1 := hys.map g.continuous
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hs
    rw [hs] at h1
    exact (h1.antisymm ((genericPoint_spec T).specializes (Set.mem_univ _))).eq
  intro x hx
  have hyx : y ⤳ x := hy.specializes (subset_closure hx)
  have hxy : x ∈ closure {y} := specializes_iff_mem_closure.mp hyx
  exact closure_mono (Set.singleton_subset_iff.mpr (show y ∈ g.base ⁻¹' {genericPoint T} from hgy))
    hxy

/-- The range of a coproduct inclusion of schemes is open and closed. -/
private theorem wsr4c3_isClopen_range_sigmaι {σ : Type u} (g : σ → Scheme.{u}) (i : σ) :
    IsClopen (Set.range (Sigma.ι g i).base) := by
  have : Set.range (Sigma.ι g i).base = (sigmaMk g).symm ⁻¹' Set.range (Sigma.mk i) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [Homeomorph.eq_symm_apply, sigmaMk_mk]⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [Homeomorph.eq_symm_apply, sigmaMk_mk] at hy
      exact hy
  rw [this]
  exact isClopen_range_sigmaMk.preimage (sigmaMk g).symm.continuous

/-- Automorphisms of an integral scheme lift uniquely to its normalization. -/
private theorem wsr4c3_existsUnique_lift_iso {M : Scheme.{u}} [IsIntegral M]
    (hM : ∀ U : M.Opens, IsCompact (U : Set M) → (irreducibleComponents U).Finite)
    (ε : M ≅ M) :
    ∃! εV : M.normalizationScheme hM ≅ M.normalizationScheme hM,
      εV.hom ≫ M.normalization hM = M.normalization hM ≫ ε.hom := by
  have hb := M.isBirational_normalization hM
  have hgen : ∀ (g : M ⟶ M) [IsIso g], ∀ η : genericPoints (M.normalizationScheme hM),
      (M.normalization hM ≫ g) η.1 ∈ genericPoints M := by
    intro g _ η
    have h1 : M.normalization hM η.1 ∈ genericPoints M := hb.1.mapsTo η.2
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1 ⊢
    rw [Scheme.Hom.comp_apply, h1]
    exact genericPoint_eq_of_isOpenImmersion g
  haveI := M.isNormal_normalizationScheme hM
  obtain ⟨a, ha, hau⟩ := Scheme.existsUnique_lift_normalization hM
    (M.normalization hM ≫ ε.hom) (hgen ε.hom)
  obtain ⟨b, hb', -⟩ := Scheme.existsUnique_lift_normalization hM
    (M.normalization hM ≫ ε.inv) (hgen ε.inv)
  obtain ⟨c, -, hcu⟩ := Scheme.existsUnique_lift_normalization hM
    (M.normalization hM ≫ 𝟙 M) (hgen (𝟙 M))
  have hab : a ≫ b = 𝟙 _ :=
    (hcu _ (by show (a ≫ b) ≫ _ = _; rw [Category.assoc, hb', reassoc_of% ha]; simp)).trans
      (hcu _ (by simp)).symm
  have hba : b ≫ a = 𝟙 _ :=
    (hcu _ (by show (b ≫ a) ≫ _ = _; rw [Category.assoc, ha, reassoc_of% hb']; simp)).trans
      (hcu _ (by simp)).symm
  refine ⟨⟨a, b, hab, hba⟩, ha, fun εV hεV => ?_⟩
  ext1
  exact hau _ hεV

/-- Let `τ : T ⟶ W` be finite surjective with `(T, τ⁻¹(Supp Σ_W)_red)` an snc pair, such that
every connected component of the normalization of `X_A ×_W T` is a normal projective variety,
weakly semistable over `T`. Then `T` is a projective variety, `τ⁻¹(Supp Σ_W)` is the support of
`τ⁻¹(Supp Σ_W)_red`, and there is a projective birational `ν : V ⟶ M_A` onto the irreducible
main component of `X_A ×_W T`, weakly semistable with reduced fibres over `T`, to which every
automorphism of `M_A` lifts uniquely. -/
private theorem wsr4c3_main {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {XA W T : Scheme.{u}} (sW : W ⟶ Spec (.of k)) (DW : Divisor W) (fA : XA ⟶ W)
    (τ : T ⟶ W) (hW : IsSNCPair sW DW) (hXA : IsNormalVariety k (fA ≫ sW))
    (hfA : IsProjective fA) [IrreducibleSpace W]
    (hη : GeometricallyIntegral (fA.fiberToSpecResidueField (genericPoint W)))
    [IsFinite τ] [Surjective τ] (hproj : IsGrothendieckProjective (τ ≫ sW))
    (hsnc : IsSNCPair (τ ≫ sW) (preimageDivisor τ DW.supp))
    (hY : ∀ U : (pullback fA τ).Opens, IsCompact (U : Set (pullback fA τ : Scheme.{u})) →
      (irreducibleComponents U).Finite)
    (hcomp : ∀ Z : ((pullback fA τ).normalizationScheme hY).Opens,
      (∃ z : (pullback fA τ).normalizationScheme hY,
        (Z : Set ((pullback fA τ).normalizationScheme hY)) = connectedComponent z) →
      IsNormalVariety k (Z.ι ≫ (pullback fA τ).normalization hY ≫
        pullback.snd fA τ ≫ τ ≫ sW) ∧
      IsGrothendieckProjective (Z.ι ≫ (pullback fA τ).normalization hY ≫
        pullback.snd fA τ ≫ τ ≫ sW) ∧
      IsWeaklySemistable (τ ≫ sW) (preimageDivisor τ DW.supp)
        (Z.ι ≫ (pullback fA τ).normalization hY ≫ pullback.snd fA τ)) :
    Mori.IsProjectiveVariety k (τ ≫ sW) ∧ IsFinite τ ∧ Surjective τ ∧
      IsSNCPair (τ ≫ sW) (preimageDivisor τ DW.supp) ∧
      ((preimageDivisor τ DW.supp).supp : Set T) = τ ⁻¹' (DW.supp : Set W) ∧
      ∃ (_ : IrreducibleSpace T) (V : Scheme.{u})
        (ν : V ⟶ (baseChangeMainComponent fA τ).subscheme),
        Mori.IsProjectiveVariety k (ν ≫ (baseChangeMainComponent fA τ).subschemeι ≫
          pullback.snd fA τ ≫ τ ≫ sW) ∧
        IsWeaklySemistableWithReducedFibres (τ ≫ sW) (preimageDivisor τ DW.supp)
          (ν ≫ (baseChangeMainComponent fA τ).subschemeι ≫ pullback.snd fA τ) ∧
        IrreducibleSpace (baseChangeMainComponent fA τ).subscheme ∧
        IsProjective ν ∧ Mori.IsBirationalMorphism ν ∧
        (∀ ε : (baseChangeMainComponent fA τ).subscheme ≅
            (baseChangeMainComponent fA τ).subscheme,
          ∃! εV : V ≅ V, εV.hom ≫ ν = ν ≫ ε.hom) := by
  classical
  haveI hWv : AlgebraicGeometry.IsVariety k sW := hW.isVariety
  haveI hTv : AlgebraicGeometry.IsVariety k (τ ≫ sW) := hsnc.isVariety
  haveI : IsIntegral T := hTv.toIsIntegral
  have hTp : Mori.IsProjectiveVariety k (τ ≫ sW) :=
    (isProjectiveVariety_iff_isProjective' k _).2 ⟨hTv, hproj⟩
  have hsupp := wsr4c3_supp_preimageDivisor_eq_preimage hW (f := τ) hTv
  have hτη : τ (genericPoint T) = genericPoint W := wsr4c3_map_genericPoint τ
  have hirr := wsr4c3_isIrreducible_fiber fA τ _ _ hτη hη
  set P := pullback fA τ with hP
  set C : irreducibleComponents P :=
    ⟨_, wsr4c3_mem_irreducibleComponents (pullback.snd fA τ) hirr⟩ with hC
  -- the main component is the reduced component `C`
  have hRC := P.finite_irreducibleComponents_reducedComponent C
  haveI : IsIntegral (P.reducedComponent C) := Scheme.isIntegral_reducedComponent P C
  haveI hfAl : LocallyOfFiniteType fA := by
    haveI : LocallyOfFiniteType (fA ≫ sW) := hXA.1.toLocallyOfFiniteType
    exact locallyOfFiniteType_of_comp fA sW
  haveI : LocallyOfFiniteType sW := hWv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (P.reducedComponentι C ≫ pullback.snd fA τ ≫ τ ≫ sW) :=
    inferInstance
  haveI : IsFinite ((P.reducedComponent C).normalization hRC) :=
    Scheme.isFinite_normalization (isNagataScheme_of_locallyOfFiniteType_over_field k
      (P.reducedComponentι C ≫ pullback.snd fA τ ≫ τ ≫ sW)) hRC
  haveI : Surjective ((P.reducedComponent C).normalization hRC) :=
    Scheme.surjective_normalization _ hRC
  -- the component of the normalization of `P` over `C`
  obtain ⟨e, he⟩ := P.exists_iso_normalizationScheme_sigma_reducedComponent hY
  let j : (P.reducedComponent C).normalizationScheme hRC ⟶ P.normalizationScheme hY :=
    Sigma.ι (fun Z : irreducibleComponents P => (P.reducedComponent Z).normalizationScheme
      (P.finite_irreducibleComponents_reducedComponent Z)) C ≫ e.hom
  haveI : IsOpenImmersion j := by dsimp only [j]; infer_instance
  have hj : j ≫ P.normalization hY =
      (P.reducedComponent C).normalization hRC ≫ P.reducedComponentι C := by
    simp only [j, Category.assoc, he, Sigma.ι_desc]
  have hjcl : IsClopen (Set.range j.base) := by
    have h1 := wsr4c3_isClopen_range_sigmaι (fun Z : irreducibleComponents P =>
      (P.reducedComponent Z).normalizationScheme
        (P.finite_irreducibleComponents_reducedComponent Z)) C
    have : Set.range j.base = e.inv.base ⁻¹' Set.range (Sigma.ι (fun Z : irreducibleComponents P =>
        (P.reducedComponent Z).normalizationScheme
          (P.finite_irreducibleComponents_reducedComponent Z)) C).base := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨y, ?_⟩
        rw [← Scheme.Hom.comp_apply]
        simp [j]
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        show (Sigma.ι (fun Z : irreducibleComponents P =>
        (P.reducedComponent Z).normalizationScheme
          (P.finite_irreducibleComponents_reducedComponent Z)) C ≫ e.hom) y = x
        rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply]
        simp
    rw [this]
    exact h1.preimage e.inv.continuous
  set Zo := j.opensRange with hZo
  have hZcc : (Zo : Set (P.normalizationScheme hY)) =
      connectedComponent (j (genericPoint ((P.reducedComponent C).normalizationScheme hRC))) := by
    show Set.range j.base = _
    apply subset_antisymm
    · have hpc : _root_.IsPreconnected (Set.range j.base) := by
        rw [← Set.image_univ]
        exact (IrreducibleSpace.isIrreducible_univ _).2.isPreconnected.image _
          j.continuous.continuousOn
      exact hpc.subset_connectedComponent ⟨_, rfl⟩
    · exact hjcl.connectedComponent_subset ⟨_, rfl⟩
  obtain ⟨hZn, hZp, hZws⟩ := hcomp Zo ⟨_, hZcc⟩
  set φ := j.isoOpensRange with hφ
  have hφι : φ.hom ≫ Zo.ι = j := j.isoOpensRange_hom_ι
  set ν : Zo.toScheme ⟶ P.reducedComponent C :=
    φ.inv ≫ (P.reducedComponent C).normalization hRC with hν
  have hνι : ν ≫ P.reducedComponentι C = Zo.ι ≫ P.normalization hY := by
    rw [hν, Category.assoc, ← hj, ← Category.assoc,
      show φ.inv ≫ j = Zo.ι from (Iso.inv_comp_eq φ).2 hφι.symm]
  have hνι' : ν ≫ P.reducedComponentι C ≫ pullback.snd fA τ =
      Zo.ι ≫ P.normalization hY ≫ pullback.snd fA τ := by
    rw [reassoc_of% hνι]
  haveI : IsIntegral Zo.toScheme := hZn.1.toIsIntegral
  haveI : IsFinite ν := by rw [hν]; infer_instance
  have hνb : Mori.IsBirationalMorphism ν :=
    wsr4c3_isBirationalMorphism_of_isBirational ν
      ((wsr4c3_isBirational_of_isIso φ.inv).comp
        ((P.reducedComponent C).isBirational_normalization hRC))
  -- the morphism `h : V ⟶ T`
  haveI : IsProper fA := hfA.isProper
  haveI : IsDominant (P.reducedComponentι C ≫ pullback.snd fA τ) :=
    isDominant_baseChangeMainComponent_subschemeι_comp_snd fA τ hirr.nonempty
  haveI : Surjective ν := by rw [hν]; infer_instance
  have hhs : Surjective (Zo.ι ≫ P.normalization hY ≫ pullback.snd fA τ) := by
    rw [← hνι']
    infer_instance
  haveI : IsSeparated (τ ≫ sW) := hTv.toIsSeparated
  have hhp : IsGrothendieckProjective (Zo.ι ≫ P.normalization hY ≫ pullback.snd fA τ) :=
    IsProjective.of_comp _ (τ ≫ sW) (by simpa only [Category.assoc] using hZp)
  have hhn : IsNormalVariety k ((Zo.ι ≫ P.normalization hY ≫ pullback.snd fA τ) ≫ τ ≫ sW) := by
    simpa only [Category.assoc] using hZn
  refine ⟨hTp, inferInstance, inferInstance, hsnc, hsupp, inferInstance, Zo.toScheme,
    (ν : Zo.toScheme ⟶ (baseChangeMainComponent fA τ).subscheme), ?_, ?_,
    Scheme.irreducibleSpace_reducedComponent P C,
    Stacks.FiniteMorphismProjective.isProjective_of_isFinite ν, hνb, ?_⟩
  · show Mori.IsProjectiveVariety k (ν ≫ P.reducedComponentι C ≫ pullback.snd fA τ ≫ τ ≫ sW)
    rw [reassoc_of% hνι']
    exact (isProjectiveVariety_iff_isProjective' k _).2 ⟨hZn.1, hZp⟩
  · show IsWeaklySemistableWithReducedFibres (τ ≫ sW) (preimageDivisor τ DW.supp)
      (ν ≫ P.reducedComponentι C ≫ pullback.snd fA τ)
    rw [hνι']
    exact IsWeaklySemistable.isWeaklySemistableWithReducedFibres hsnc hhn hhp hhs hZws
  · intro ε
    let ε' : P.reducedComponent C ≅ P.reducedComponent C := ε
    change ∃! εV : Zo.toScheme ≅ Zo.toScheme, εV.hom ≫ ν = ν ≫ ε'.hom
    obtain ⟨a, ha, hau⟩ := wsr4c3_existsUnique_lift_iso hRC ε'
    refine ⟨φ.symm ≪≫ a ≪≫ φ, ?_, fun b hb => ?_⟩
    · simp only [Iso.trans_hom, Iso.symm_hom, hν, Category.assoc, Iso.hom_inv_id_assoc, ha]
    · have hb' : b.hom ≫ φ.inv ≫ (P.reducedComponent C).normalization hRC =
          φ.inv ≫ (P.reducedComponent C).normalization hRC ≫ ε'.hom := by
        simpa only [hν, Category.assoc] using hb
      have : φ ≪≫ b ≪≫ φ.symm = a := hau _ (by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [hb', Iso.hom_inv_id_assoc])
      ext1
      rw [← this]
      simp

/-- The reduced-fibres cover `τ : T ⟶ W` and the normalization `ν : V ⟶ M_A` of the main
component of `X_A ×_W T`, which is weakly semistable over `(T, Σ_T)`. -/
private theorem wsr4_reducedFibres_mainComponent {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {XA W : Scheme.{u}} (sW : W ⟶ Spec (.of k)) (DW : Divisor W) (fA : XA ⟶ W)
    (hW : IsSNCPair sW DW) (hWp : Mori.IsProjectiveVariety k sW)
    (hXA : IsNormalVariety k (fA ≫ sW)) (hfA : IsProjective fA) (hs : Surjective fA)
    (hvt : IsVerticalToroidal sW DW fA) [IrreducibleSpace W]
    (hη : GeometricallyIntegral (fA.fiberToSpecResidueField (genericPoint W))) :
    ∃ (T : Scheme.{u}) (τ : T ⟶ W),
      Mori.IsProjectiveVariety k (τ ≫ sW) ∧ IsFinite τ ∧ Surjective τ ∧
      IsSNCPair (τ ≫ sW) (preimageDivisor τ DW.supp) ∧
      ((preimageDivisor τ DW.supp).supp : Set T) = τ ⁻¹' (DW.supp : Set W) ∧
      ∃ (_ : IrreducibleSpace T) (V : Scheme.{u})
        (ν : V ⟶ (baseChangeMainComponent fA τ).subscheme),
        Mori.IsProjectiveVariety k (ν ≫ (baseChangeMainComponent fA τ).subschemeι ≫
          pullback.snd fA τ ≫ τ ≫ sW) ∧
        IsWeaklySemistableWithReducedFibres (τ ≫ sW) (preimageDivisor τ DW.supp)
          (ν ≫ (baseChangeMainComponent fA τ).subschemeι ≫ pullback.snd fA τ) ∧
        IrreducibleSpace (baseChangeMainComponent fA τ).subscheme ∧
        IsProjective ν ∧ Mori.IsBirationalMorphism ν ∧
        (∀ ε : (baseChangeMainComponent fA τ).subscheme ≅
            (baseChangeMainComponent fA τ).subscheme,
          ∃! εV : V ≅ V, εV.hom ≫ ν = ν ≫ ε.hom) := by
  haveI : IsIntegral W := hWp.toIsIntegral
  haveI : Surjective fA := hs
  have hsWp : IsGrothendieckProjective sW := ((isProjectiveVariety_iff_isProjective' k sW).1 hWp).2
  obtain ⟨L, _, _, -, -, hfin, hsurj, hproj, hsnc, hY, hcomp⟩ :=
    IsVerticalToroidal.exists_isAbelianGalois_isWeaklySemistable_normalizationScheme hW hsWp hXA
      hfA hvt
  haveI := hfin
  haveI := hsurj
  exact ⟨_, _, wsr4c3_main sW DW fA _ hW hXA hfA hη hproj hsnc hY hcomp⟩

private theorem wsr4c4_isIrreducible_fiber {X B T : Scheme.{u}} (f : X ⟶ B) (a : T ⟶ B)
    [IrreducibleSpace T] [IrreducibleSpace B] (ha : a (genericPoint T) = genericPoint B)
    (hη : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint B))) :
    IsIrreducible ((pullback.snd f a).base ⁻¹' {genericPoint T}) := by
  have L := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f a)
    (genericPoint T)
  have hη' : GeometricallyIntegral (f.fiberToSpecResidueField (a (genericPoint T))) := ha ▸ hη
  haveI : GeometricallyIntegral
      ((pullback.snd f a).fiberToSpecResidueField (genericPoint T)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) L hη'
  haveI : IsIntegral ((pullback.snd f a).fiber (genericPoint T)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton
      ((pullback.snd f a).fiberToSpecResidueField (genericPoint T))
  haveI hirr : IrreducibleSpace ((pullback.snd f a).fiber (genericPoint T)) :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced _).1 this).1
  change IsIrreducible (pullback.snd f a ⁻¹' {genericPoint T})
  rw [← Scheme.Hom.range_fiberι, ← Set.image_univ]
  exact (@IrreducibleSpace.isIrreducible_univ _ _ hirr).image _ (Scheme.Hom.continuous _).continuousOn

private theorem wsr4c4_irreducibleSpace_mainComponent {X B T : Scheme.{u}} (f : X ⟶ B)
    (a : T ⟶ B) [IrreducibleSpace T]
    (hirr : IsIrreducible ((pullback.snd f a).base ⁻¹' {genericPoint T})) :
    IrreducibleSpace (baseChangeMainComponent f a).subscheme := by
  set I := baseChangeMainComponent f a with hI
  have hrange : IsIrreducible (Set.range I.subschemeι) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hI]
    unfold baseChangeMainComponent genericFiberMainComponent
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure]
    exact hirr.closure
  haveI : IrreducibleSpace (Set.range I.subschemeι) := Subtype.irreducibleSpace hrange
  exact Function.Surjective.irreducibleSpace
    (f := (I.subschemeι.isEmbedding.toHomeomorph).symm)
    (I.subschemeι.isEmbedding.toHomeomorph).symm.continuous
    (I.subschemeι.isEmbedding.toHomeomorph).symm.surjective

private theorem wsr4c4_exists_lift {Y Z : Scheme.{u}} [IsReduced Y]
    (C : TopologicalSpace.Closeds Z) (g : Y ⟶ Z) (h : Set.range g ⊆ C) :
    ∃ l : Y ⟶ (Scheme.IdealSheafData.vanishingIdeal C).subscheme,
      l ≫ (Scheme.IdealSheafData.vanishingIdeal C).subschemeι = g := by
  refine ⟨IsClosedImmersion.lift _ g ?_, IsClosedImmersion.lift_fac _ _ _⟩
  rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot,
    ← Scheme.nilradical_eq_bot, ← Scheme.IdealSheafData.vanishingIdeal_top,
    Scheme.IdealSheafData.map_vanishingIdeal]
  apply Scheme.IdealSheafData.vanishingIdeal_antimono
  rw [TopologicalSpace.Closeds.closure_le]
  rintro _ ⟨x, -, rfl⟩
  exact h ⟨x, rfl⟩

private theorem wsr4c4_exists_lift_mainComponent {X₁ S₁ X₂ S₂ T : Scheme.{u}} (g₁ : X₁ ⟶ S₁)
    (a₁ : T ⟶ S₁) (g₂ : X₂ ⟶ S₂) (a₂ : T ⟶ S₂) [IrreducibleSpace T]
    (φ : pullback g₁ a₁ ⟶ pullback g₂ a₂) (hφ : φ ≫ pullback.snd g₂ a₂ = pullback.snd g₁ a₁) :
    ∃ m : (baseChangeMainComponent g₁ a₁).subscheme ⟶ (baseChangeMainComponent g₂ a₂).subscheme,
      m ≫ (baseChangeMainComponent g₂ a₂).subschemeι =
        (baseChangeMainComponent g₁ a₁).subschemeι ≫ φ := by
  haveI : IsReduced (baseChangeMainComponent g₁ a₁).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  refine wsr4c4_exists_lift _ _ ?_
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.IdealSheafData.range_subschemeι]
  unfold baseChangeMainComponent genericFiberMainComponent
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure,
    TopologicalSpace.Closeds.coe_closure]
  refine (image_closure_subset_closure_image φ.continuous).trans (closure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  change pullback.snd g₂ a₂ (φ x) = genericPoint T
  rw [← Scheme.Hom.comp_apply, hφ]
  exact hx

private theorem wsr4c4_eq_of_comp_eq {S Y Z : Scheme.{u}} (g : Y ⟶ Z) (U : Y.Opens)
    [Mono (U.ι ≫ g)] (d₁ d₂ : S ⟶ Y) (h₁ : Set.range d₁ ⊆ U) (h₂ : Set.range d₂ ⊆ U)
    (h : d₁ ≫ g = d₂ ≫ g) : d₁ = d₂ := by
  have e₁ := IsOpenImmersion.lift_fac U.ι d₁ (by rw [Scheme.Opens.range_ι]; exact h₁)
  have e₂ := IsOpenImmersion.lift_fac U.ι d₂ (by rw [Scheme.Opens.range_ι]; exact h₂)
  rw [← e₁, ← e₂]
  congr 1
  rw [← cancel_mono (U.ι ≫ g)]
  simp only [← Category.assoc, e₁, e₂]
  exact h

private theorem wsr4c4_surj_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (y : Y) :
    ∃ x, f x = y :=
  ⟨inv f y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩

private theorem wsr4c4_isBirationalMorphism {X₁ S₁ X₂ S₂ T : Scheme.{u}} (g₁ : X₁ ⟶ S₁)
    (a₁ : T ⟶ S₁) (g₂ : X₂ ⟶ S₂) (a₂ : T ⟶ S₂) [IrreducibleSpace T]
    (φ : pullback g₁ a₁ ⟶ pullback g₂ a₂) (hφ : φ ≫ pullback.snd g₂ a₂ = pullback.snd g₁ a₁)
    (m : (baseChangeMainComponent g₁ a₁).subscheme ⟶ (baseChangeMainComponent g₂ a₂).subscheme)
    (hm : m ≫ (baseChangeMainComponent g₂ a₂).subschemeι =
      (baseChangeMainComponent g₁ a₁).subschemeι ≫ φ)
    [IrreducibleSpace (baseChangeMainComponent g₁ a₁).subscheme]
    [IrreducibleSpace (baseChangeMainComponent g₂ a₂).subscheme]
    (G : (pullback g₂ a₂).Opens) [IsIso (φ ∣_ G)] (y : ↥(pullback g₂ a₂)) (hyG : y ∈ G)
    (hy : pullback.snd g₂ a₂ y = genericPoint T) :
    IsBirationalMorphism m := by
  set F₁ : Set ↥(pullback g₁ a₁) := (pullback.snd g₁ a₁).base ⁻¹' {genericPoint T} with hF₁
  set F₂ : Set ↥(pullback g₂ a₂) := (pullback.snd g₂ a₂).base ⁻¹' {genericPoint T} with hF₂
  have hsupp₁ : Set.range (baseChangeMainComponent g₁ a₁).subschemeι = closure F₁ := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    unfold baseChangeMainComponent genericFiberMainComponent
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure]
  have hsupp₂ : Set.range (baseChangeMainComponent g₂ a₂).subschemeι = closure F₂ := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    unfold baseChangeMainComponent genericFiberMainComponent
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure]
  haveI : IsReduced (baseChangeMainComponent g₂ a₂).subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  set V : (baseChangeMainComponent g₂ a₂).subscheme.Opens := (baseChangeMainComponent g₂ a₂).subschemeι ⁻¹ᵁ G with hV
  set k : (φ ⁻¹ᵁ G).toScheme ⟶ pullback g₂ a₂ := φ ∣_ G ≫ G.ι with hk
  have hkφ : (φ ⁻¹ᵁ G).ι ≫ φ = k := (morphismRestrict_ι φ G).symm
  have hkapp : ∀ x, k x = ((φ ∣_ G) x).1 := fun x => by
    rw [hk, Scheme.Hom.comp_apply]; rfl
  have hkemb : Topology.IsOpenEmbedding k := k.isOpenEmbedding
  have key : ∀ v : (baseChangeMainComponent g₂ a₂).subscheme, (baseChangeMainComponent g₂ a₂).subschemeι v ∈ G → ∃ u, m u = v := by
    intro v hv
    have hy'cl : (baseChangeMainComponent g₂ a₂).subschemeι v ∈ closure F₂ := by rw [← hsupp₂]; exact ⟨v, rfl⟩
    obtain ⟨x', hx'⟩ := wsr4c4_surj_of_isIso (φ ∣_ G) ⟨_, hv⟩
    have hkx' : k x' = (baseChangeMainComponent g₂ a₂).subschemeι v := by rw [hkapp, hx']
    set s : Set ↥(φ ⁻¹ᵁ G).toScheme := (φ ⁻¹ᵁ G).ι ⁻¹' F₁ with hs
    have hsub : (G : Set ↥(pullback g₂ a₂)) ∩ F₂ ⊆ k '' s := by
      rintro z ⟨hzG, hz⟩
      obtain ⟨z', hz'⟩ := wsr4c4_surj_of_isIso (φ ∣_ G) ⟨z, hzG⟩
      have hkz : k z' = z := by rw [hkapp, hz']
      refine ⟨z', ?_, hkz⟩
      change pullback.snd g₁ a₁ ((φ ⁻¹ᵁ G).ι z') = genericPoint T
      rw [← hφ, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (φ ⁻¹ᵁ G).ι φ, hkφ, hkz]
      exact hz
    have hy'cl2 : k x' ∈ closure (k '' s) := by
      rw [hkx']
      exact closure_mono hsub (G.isOpen.inter_closure ⟨hv, hy'cl⟩)
    have hx'cl : x' ∈ closure s := by
      rw [hkemb.isInducing.closure_eq_preimage_closure_image]
      exact hy'cl2
    have hx0 : (φ ⁻¹ᵁ G).ι x' ∈ closure F₁ := by
      have h1 := image_closure_subset_closure_image (φ ⁻¹ᵁ G).ι.continuous ⟨x', hx'cl, rfl⟩
      exact closure_mono (Set.image_preimage_subset _ _) h1
    rw [← hsupp₁] at hx0
    obtain ⟨u, hu⟩ := hx0
    refine ⟨u, (baseChangeMainComponent g₂ a₂).subschemeι.isEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply, hu, ← Scheme.Hom.comp_apply, hkφ,
      hkx']
  have hyS : y ∈ Set.range (baseChangeMainComponent g₂ a₂).subschemeι := by rw [hsupp₂]; exact subset_closure hy
  obtain ⟨v, hv⟩ := hyS
  have hvV : v ∈ V := show (baseChangeMainComponent g₂ a₂).subschemeι v ∈ G from hv ▸ hyG
  obtain ⟨u, hu⟩ := key v hvV
  have huU : u ∈ m ⁻¹ᵁ V := show m u ∈ V from hu ▸ hvV
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE m (m ⁻¹ᵁ V) V ⟨u, huU⟩ ⟨v, hvV⟩ le_rfl ?_
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  haveI : IsClosedImmersion (m ∣_ V) := by
    haveI : IsClosedImmersion ((baseChangeMainComponent g₁ a₁).subschemeι ∣_ φ ⁻¹ᵁ G) :=
      IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance _
    haveI : IsClosedImmersion ((baseChangeMainComponent g₂ a₂).subschemeι ∣_ G) :=
      IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance _
    have h1 : IsClosedImmersion (((baseChangeMainComponent g₁ a₁).subschemeι ≫ φ) ∣_ G) := by
      haveI : IsClosedImmersion (φ ∣_ G) := inferInstance
      rw [morphismRestrict_comp]
      exact MorphismProperty.comp_mem @IsClosedImmersion _ _
        (IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance _) inferInstance
    have h2 : IsClosedImmersion ((m ≫ (baseChangeMainComponent g₂ a₂).subschemeι) ∣_ G) := by
      rw [hm]; exact h1
    rw [morphismRestrict_comp] at h2
    haveI : IsSeparated ((baseChangeMainComponent g₂ a₂).subschemeι ∣_ G) := by
      haveI : IsClosedImmersion ((baseChangeMainComponent g₂ a₂).subschemeι ∣_ G) :=
        IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance _
      infer_instance
    exact @IsClosedImmersion.of_comp _ _ _ _ _ h2 inferInstance
  haveI : Surjective (m ∣_ V) := by
    refine ⟨fun v' => ?_⟩
    obtain ⟨u', hu'⟩ := key (V.ι v') v'.2
    have hu'V : u' ∈ Set.range (m ⁻¹ᵁ V).ι := by
      rw [Scheme.Opens.range_ι]; exact show m u' ∈ V from hu' ▸ v'.2
    obtain ⟨z, hz⟩ := hu'V
    refine ⟨z, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, hz, hu']
  exact isIso_of_isClosedImmersion_of_surjective _

private theorem wsr4c4_map_genericPoint {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h1 := (genericPoint_spec X).image f.continuous
  have h2 : closure (f '' (Set.univ : Set X)) = Set.univ := by
    rw [Set.image_univ]
    exact (IsDominant.denseRange (f := f)).closure_eq
  rw [h2] at h1
  exact h1.eq (genericPoint_spec Y)

private theorem wsr4c4_exists_open_isIso {X B XA W T : Scheme.{u}} (f : X ⟶ B) (σ : W ⟶ B)
    (fA : XA ⟶ W) (μA : XA ⟶ X) (τ : T ⟶ W) (w : μA ≫ f = fA ≫ σ)
    [IrreducibleSpace XA] [IrreducibleSpace W] [IrreducibleSpace T]
    [IsDominant fA] [IsDominant τ] (hσ : IsBirationalMorphism σ)
    (O : X.Opens) (hμ : IsIso (μA ∣_ O)) (hO : (O : Set X).Nonempty) :
    ∃ G : (pullback f (τ ≫ σ)).Opens,
      IsIso ((pullback.map fA τ f (τ ≫ σ) μA (𝟙 T) σ (by simp [w]) (by simp)) ∣_ G) ∧
      ∃ y ∈ G, pullback.snd f (τ ≫ σ) y = genericPoint T := by
  haveI := hμ
  haveI : Nonempty W := ⟨genericPoint W⟩
  obtain ⟨W₀, hW₀, hW₀i⟩ := hσ.exists_isOpenImmersion
  set φ := pullback.map fA τ f (τ ≫ σ) μA (𝟙 T) σ (by simp [w]) (by simp) with hφdef
  have hφ₁ : φ ≫ pullback.fst f (τ ≫ σ) = pullback.fst fA τ ≫ μA := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd f (τ ≫ σ) = pullback.snd fA τ := by
    rw [hφdef, pullback.lift_snd, Category.comp_id]
  set s : O.toScheme ⟶ XA := inv (μA ∣_ O) ≫ (μA ⁻¹ᵁ O).ι with hsdef
  have hs : s ≫ μA = O.ι := by
    rw [hsdef, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hsO : ∀ q, s q ∈ μA ⁻¹ᵁ O := fun q => by
    rw [hsdef, Scheme.Hom.comp_apply]
    exact (inv (μA ∣_ O) q).2
  haveI hmono : IsOpenImmersion ((μA ⁻¹ᵁ O).ι ≫ μA) := by
    rw [← morphismRestrict_ι]; infer_instance
  set O₁ : X.Opens := O.ι ''ᵁ (s ⁻¹ᵁ fA ⁻¹ᵁ W₀) with hO₁
  have hO₁O : ∀ x ∈ O₁, x ∈ O := by
    rintro x ⟨o, -, rfl⟩
    exact o.2
  set G : (pullback f (τ ≫ σ)).Opens :=
    pullback.fst f (τ ≫ σ) ⁻¹ᵁ O₁ ⊓ pullback.snd f (τ ≫ σ) ⁻¹ᵁ τ ⁻¹ᵁ W₀ with hG
  have hr : Set.range (G.ι ≫ pullback.fst f (τ ≫ σ)) ⊆ Set.range O.ι := by
    rintro _ ⟨g, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hO₁O _ g.2.1
  set a₀ : G.toScheme ⟶ O.toScheme := IsOpenImmersion.lift O.ι _ hr with ha₀def
  have ha₀ : a₀ ≫ O.ι = G.ι ≫ pullback.fst f (τ ≫ σ) := IsOpenImmersion.lift_fac _ _ _
  have ha₀pt : ∀ g, a₀ g ∈ s ⁻¹ᵁ fA ⁻¹ᵁ W₀ := by
    intro g
    obtain ⟨o, ho, heq⟩ := g.2.1
    have h1 : O.ι (a₀ g) = O.ι o := by
      rw [← Scheme.Hom.comp_apply, ha₀, Scheme.Hom.comp_apply]
      exact heq.symm
    rw [O.ι.isOpenEmbedding.injective h1]
    exact ho
  set a : G.toScheme ⟶ XA := a₀ ≫ s with hadef
  set b : G.toScheme ⟶ T := G.ι ≫ pullback.snd f (τ ≫ σ) with hbdef
  have hab : a ≫ fA = b ≫ τ := by
    refine wsr4c4_eq_of_comp_eq σ W₀ _ _ ?_ ?_ ?_
    · rintro _ ⟨g, rfl⟩
      exact ha₀pt g
    · rintro _ ⟨g, rfl⟩
      exact g.2.2
    · rw [hadef, hbdef]
      simp only [Category.assoc, ← w]
      rw [reassoc_of% hs, reassoc_of% ha₀, pullback.condition]
  set ψ₀ : G.toScheme ⟶ pullback fA τ := pullback.lift a b hab with hψ₀def
  have hψ₀ : ψ₀ ≫ φ = G.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφ₁, pullback.lift_fst_assoc, hadef, Category.assoc, hs, ha₀]
    · rw [Category.assoc, hφ₂, pullback.lift_snd]
  have hr₀ : Set.range ψ₀ ⊆ Set.range (φ ⁻¹ᵁ G).ι := by
    rintro _ ⟨g, rfl⟩
    rw [Scheme.Opens.range_ι]
    show φ (ψ₀ g) ∈ G
    rw [← Scheme.Hom.comp_apply, hψ₀]
    exact g.2
  set ψ : G.toScheme ⟶ (φ ⁻¹ᵁ G).toScheme := IsOpenImmersion.lift _ _ hr₀ with hψdef
  have hψ : ψ ≫ (φ ⁻¹ᵁ G).ι = ψ₀ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨G, ⟨⟨ψ, ?_, ?_⟩⟩, ?_⟩
  · rw [← cancel_mono (φ ⁻¹ᵁ G).ι, Category.assoc, hψ, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      refine wsr4c4_eq_of_comp_eq μA (μA ⁻¹ᵁ O) _ _ ?_ ?_ ?_
      · rintro _ ⟨z, rfl⟩
        rw [hadef, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact hsO _
      · rintro _ ⟨z, rfl⟩
        show μA (pullback.fst fA τ ((φ ⁻¹ᵁ G).ι z)) ∈ O
        rw [← Scheme.Hom.comp_apply, ← hφ₁, Scheme.Hom.comp_apply]
        exact hO₁O _ z.2.1
      · rw [hadef]
        simp only [Category.assoc]
        rw [hs, ha₀, ← hφ₁, ← Category.assoc, morphismRestrict_ι]
        simp only [Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, hbdef, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, hφ₂]
  · rw [← cancel_mono G.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hψ, hψ₀,
      Category.id_comp]
  · -- a point of `G` over the generic point of `T`
    have hηW : genericPoint W ∈ W₀ := by
      obtain ⟨w₀, hw₀⟩ := hW₀
      exact ((genericPoint_spec W).mem_open_set_iff W₀.isOpen).2 ⟨w₀, trivial, hw₀⟩
    have hfAξ : fA (genericPoint XA) = genericPoint W := wsr4c4_map_genericPoint fA
    have hτη : τ (genericPoint T) = genericPoint W := wsr4c4_map_genericPoint τ
    have hξO : genericPoint XA ∈ μA ⁻¹ᵁ O := by
      obtain ⟨x, hx⟩ := hO
      obtain ⟨p, -⟩ := wsr4c4_surj_of_isIso (μA ∣_ O) ⟨x, hx⟩
      exact ((genericPoint_spec XA).mem_open_set_iff (μA ⁻¹ᵁ O).isOpen).2 ⟨p.1, trivial, p.2⟩
    set ξ' : (μA ⁻¹ᵁ O).toScheme := ⟨genericPoint XA, hξO⟩ with hξ'
    set o : O.toScheme := (μA ∣_ O) ξ' with hodef
    have hso : s o = genericPoint XA := by
      rw [hsdef, Scheme.Hom.comp_apply, hodef, ← Scheme.Hom.comp_apply (μA ∣_ O),
        IsIso.hom_inv_id]
      rfl
    have hox : O.ι o = μA (genericPoint XA) := by
      rw [hodef, ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      rfl
    have hxO₁ : μA (genericPoint XA) ∈ O₁ := by
      refine ⟨o, ?_, hox⟩
      show fA (s o) ∈ W₀
      rw [hso, hfAξ]
      exact hηW
    have hfx : f (μA (genericPoint XA)) = (τ ≫ σ) (genericPoint T) := by
      rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hfAξ, hτη]
    obtain ⟨y, hy1, hy2⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hfx
    refine ⟨y, ⟨?_, ?_⟩, hy2⟩
    · show pullback.fst f (τ ≫ σ) y ∈ O₁
      rw [hy1]; exact hxO₁
    · show τ (pullback.snd f (τ ≫ σ) y) ∈ W₀
      rw [hy2, hτη]; exact hηW

private theorem wsr4c4_isProjective {k : Type u} [Field k] {X B XA W T : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : X ⟶ B) (σ : W ⟶ B) (fA : XA ⟶ W) (τ : T ⟶ W)
    (hB : Mori.IsProjectiveVariety k sB) (hX : Mori.IsProjectiveVariety k (f ≫ sB))
    (hW : Mori.IsProjectiveVariety k (σ ≫ sB)) (hXA : Mori.IsProjectiveVariety k (fA ≫ σ ≫ sB))
    [IrreducibleSpace T] (φ : pullback fA τ ⟶ pullback f (τ ≫ σ))
    (hφ : φ ≫ pullback.snd f (τ ≫ σ) = pullback.snd fA τ)
    (m : (baseChangeMainComponent fA τ).subscheme ⟶ (baseChangeMainComponent f (τ ≫ σ)).subscheme)
    (hm : m ≫ (baseChangeMainComponent f (τ ≫ σ)).subschemeι =
      (baseChangeMainComponent fA τ).subschemeι ≫ φ) :
    IsProjective m := by
  haveI : IsSeparated (σ ≫ sB) := hW.toIsSeparated
  have hfA : IsProjective fA :=
    IsProjective.of_comp fA (σ ≫ sB) (IsProjectiveMorphism.isProjective hXA.isProjective)
  have h2 : IsProjective (pullback.snd fA τ) :=
    IsProjective.of_isPullback (IsPullback.of_hasPullback fA τ).flip hfA
  obtain ⟨E, h1, h2', hqc, i, hi, hcomp⟩ := h2
  have h3 : IsProjective ((baseChangeMainComponent fA τ).subschemeι ≫ pullback.snd fA τ) :=
    ⟨E, h1, h2', hqc, _ ≫ i, inferInstance, by rw [Category.assoc, hcomp]⟩
  haveI : IsSeparated (f ≫ sB) := hX.toIsSeparated
  haveI : IsSeparated sB := hB.toIsSeparated
  haveI : IsSeparated f := IsSeparated.of_comp f sB
  haveI : IsSeparated (pullback.snd f (τ ≫ σ)) := inferInstance
  rw [← hφ, ← Category.assoc, ← hm] at h3
  exact IsProjective.of_comp m _ (IsProjective.of_comp _ (pullback.snd f (τ ≫ σ)) h3)

/-- The induced map of main components `M_A ⟶ M_X` is projective and birational. -/
private theorem wsr4_mainComponent_map {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B XA W T : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : X ⟶ B) (σ : W ⟶ B) (fA : XA ⟶ W)
    (μA : XA ⟶ X) (τ : T ⟶ W) (w : μA ≫ f = fA ≫ σ)
    (hB : Mori.IsProjectiveVariety k sB) (hX : Mori.IsProjectiveVariety k (f ≫ sB))
    (hW : Mori.IsProjectiveVariety k (σ ≫ sB)) (hXA : Mori.IsProjectiveVariety k (fA ≫ σ ≫ sB))
    (hT : Mori.IsProjectiveVariety k (τ ≫ σ ≫ sB))
    (hf : Surjective f) (hfA : Surjective fA) (hτ : IsFinite τ) (hτs : Surjective τ)
    (hσ : Mori.IsBirationalMorphism σ) (hμp : IsProjective μA)
    (O : X.Opens) (hO : (O : Set X).Nonempty) (hμ : IsIso (μA ∣_ O))
    [IrreducibleSpace B] [IrreducibleSpace T]
    (hη : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint B))) :
    ∃ m : (baseChangeMainComponent fA τ).subscheme ⟶ (baseChangeMainComponent f (τ ≫ σ)).subscheme,
      m ≫ (baseChangeMainComponent f (τ ≫ σ)).subschemeι =
        (baseChangeMainComponent fA τ).subschemeι ≫
          pullback.map fA τ f (τ ≫ σ) μA (𝟙 T) σ (by simp [w]) (by simp) ∧
      IrreducibleSpace (baseChangeMainComponent f (τ ≫ σ)).subscheme ∧
      IsProjective m ∧ Mori.IsBirationalMorphism m := by
  haveI : IsIntegral XA := hXA.toIsIntegral
  haveI : IsIntegral W := hW.toIsIntegral
  haveI : IsDominant f := inferInstance
  haveI : IsDominant fA := inferInstance
  haveI : IsDominant τ := inferInstance
  haveI : IsDominant σ := hσ.isDominant
  have hτη : τ (genericPoint T) = genericPoint W := wsr4c4_map_genericPoint τ
  have hτση : (τ ≫ σ) (genericPoint T) = genericPoint B := by
    rw [Scheme.Hom.comp_apply, hτη, wsr4c4_map_genericPoint σ]
  have hηA := wsr4_geometricallyIntegral_genericFiber sB f σ fA μA w hB.toIsVariety
    hX.toIsVariety hW.toIsVariety hXA.toIsVariety hσ O hO hμ hη
  haveI hMX : IrreducibleSpace (baseChangeMainComponent f (τ ≫ σ)).subscheme :=
    wsr4c4_irreducibleSpace_mainComponent f (τ ≫ σ)
      (wsr4c4_isIrreducible_fiber f (τ ≫ σ) hτση hη)
  haveI hMA : IrreducibleSpace (baseChangeMainComponent fA τ).subscheme :=
    wsr4c4_irreducibleSpace_mainComponent fA τ (wsr4c4_isIrreducible_fiber fA τ hτη hηA)
  have hφ : pullback.map fA τ f (τ ≫ σ) μA (𝟙 T) σ (by simp [w]) (by simp) ≫
      pullback.snd f (τ ≫ σ) = pullback.snd fA τ := by
    rw [pullback.lift_snd, Category.comp_id]
  obtain ⟨m, hm⟩ := wsr4c4_exists_lift_mainComponent fA τ f (τ ≫ σ) _ hφ
  obtain ⟨G, hG, y, hyG, hy⟩ := wsr4c4_exists_open_isIso f σ fA μA τ w hσ O hμ hO
  exact ⟨m, hm, hMX, wsr4c4_isProjective sB f σ fA τ hB hX hW hXA _ hφ m hm,
    @wsr4c4_isBirationalMorphism _ _ _ _ _ fA τ f (τ ≫ σ) _ _ hφ m hm hMA hMX G hG y hyG hy⟩

/-- `pullback.map` along `γ × id` composes. -/
private theorem wsr4_map_comp {XA W T : Scheme.{u}} (fA : XA ⟶ W) (τ : T ⟶ W) (a b : XA ⟶ XA)
    (ha : a ≫ fA = fA) (hb : b ≫ fA = fA) :
    pullback.map fA τ fA τ a (𝟙 T) (𝟙 W) (by simp [ha]) (by simp) ≫
        pullback.map fA τ fA τ b (𝟙 T) (𝟙 W) (by simp [hb]) (by simp) =
      pullback.map fA τ fA τ (a ≫ b) (𝟙 T) (𝟙 W) (by simp [ha, hb]) (by simp) := by
  apply pullback.hom_ext <;> simp

private theorem wsr4_map_id {XA W T : Scheme.{u}} (fA : XA ⟶ W) (τ : T ⟶ W) :
    pullback.map fA τ fA τ (𝟙 XA) (𝟙 T) (𝟙 W) (by simp) (by simp) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- A `G`-action on `X_A` over `W` induces a `G`-action on `V`, compatible through `ν` with the
induced action on `X_A ×_W T`, when every automorphism of the main component `M_A` lifts uniquely
along `ν : V ⟶ M_A`. -/
private theorem wsr4_action {G : Type v} [Group G] {XA W T V : Scheme.{u}} (fA : XA ⟶ W)
    (τ : T ⟶ W) [IrreducibleSpace T] (actA : G →* Aut XA)
    (hinv : ∀ γ : G, (actA γ).asIso.hom ≫ fA = fA)
    (ν : V ⟶ (baseChangeMainComponent fA τ).subscheme)
    (hlift : ∀ ε : (baseChangeMainComponent fA τ).subscheme ≅
        (baseChangeMainComponent fA τ).subscheme,
      ∃! εV : V ≅ V, εV.hom ≫ ν = ν ≫ ε.hom) :
    ∃ actV : G →* Aut V, ∀ γ : G,
      (actV γ).asIso.hom ≫ ν ≫ (baseChangeMainComponent fA τ).subschemeι =
        ν ≫ (baseChangeMainComponent fA τ).subschemeι ≫
          pullback.map fA τ fA τ (actA γ).asIso.hom (𝟙 T) (𝟙 W) (by simp [hinv γ]) (by simp) := by
  have hε := fun γ : G => existsUnique_baseChangeMainComponent_iso_comm fA τ (actA γ).asIso (hinv γ)
  let ε : G → ((baseChangeMainComponent fA τ).subscheme ≅ (baseChangeMainComponent fA τ).subscheme) := fun γ => (hε γ).exists.choose
  have hεs : ∀ γ, (ε γ).hom ≫ (baseChangeMainComponent fA τ).subschemeι = (baseChangeMainComponent fA τ).subschemeι ≫
      pullback.map fA τ fA τ (actA γ).asIso.hom (𝟙 T) (𝟙 W) (by simp [hinv γ]) (by simp) :=
    fun γ => (hε γ).exists.choose_spec
  let εV : G → (V ≅ V) := fun γ => (hlift (ε γ)).exists.choose
  have hεVs : ∀ γ, (εV γ).hom ≫ ν = ν ≫ (ε γ).hom := fun γ => (hlift (ε γ)).exists.choose_spec
  have hε1 : ε 1 = Iso.refl _ := by
    refine (hε 1).unique (hεs 1) ?_
    simp only [map_one, Aut.one_asIso, Iso.refl_hom, Category.id_comp]
    rw [wsr4_map_id, Category.comp_id]
  have hεmul : ∀ γ δ, ε (γ * δ) = ε δ ≪≫ ε γ := by
    intro γ δ
    refine (hε (γ * δ)).unique (hεs (γ * δ)) ?_
    simp only [Iso.trans_hom, Category.assoc, hεs]
    rw [reassoc_of% (hεs δ), wsr4_map_comp _ _ _ _ (hinv δ) (hinv γ)]
    simp [map_mul, Aut.mul_asIso]
  refine ⟨{ toFun := fun γ => Aut.of (εV γ), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · ext1
    refine (hlift (ε 1)).unique (hεVs 1) ?_
    simp [hε1]
  · intro γ δ
    ext1
    refine (hlift (ε (γ * δ))).unique (hεVs (γ * δ)) ?_
    simp only [Aut.mul_asIso, Iso.trans_hom, Category.assoc, hεVs, hεmul]
    rw [reassoc_of% (hεVs δ)]
  · intro γ
    change (εV γ).hom ≫ ν ≫ (baseChangeMainComponent fA τ).subschemeι = _
    rw [reassoc_of% (hεVs γ), hεs]

/-- **Equivariant weak semistable reduction.** Let `f : X ⟶ B` be a surjective morphism of
projective varieties over `k`, with geometrically integral generic fibre; let a finite group `G`
act on `X` by `act` over `B`, and let `Z ⊊ B` be closed. Then there are an snc pair `(W, Σ_W)`
with `W` projective and a projective birational `σ : W ⟶ B` with `σ⁻¹(Z) ⊆ Supp Σ_W` and
`Ex(σ) ⊆ Supp Σ_W`; a finite surjective `τ : T ⟶ W` from a smooth projective variety such that
`Σ_T = τ⁻¹(Supp Σ_W)_red` is an snc divisor with support `τ⁻¹(Supp Σ_W)`; a projective variety
`V` with a `G`-action `actV` and a `G`-invariant `h : V ⟶ T` weakly semistable with respect to
`Σ_T`; and a `G`-equivariant `ρ : V ⟶ X` with `ρ ≫ f = h ≫ τ ≫ σ`, such that `(ρ, h)` factors as
a projective birational morphism `μ` onto the main component of `X ×_B T` followed by its
inclusion. -/
@[mmp "thm_tzn2_weak_semistable_reduction"]
public theorem exists_equivariant_weakSemistableReduction {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : X ⟶ B) [IrreducibleSpace B]
    (hB : Mori.IsProjectiveVariety k sB) (hX : Mori.IsProjectiveVariety k (f ≫ sB))
    (hf : Surjective f)
    (hη : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint B)))
    {G : Type v} [Group G] [Finite G] (act : G →* Aut X)
    (hact : ∀ γ : G, (act γ).asIso.hom ≫ f = f)
    (Z : TopologicalSpace.Closeds B) (hZ : Z ≠ ⊤) :
    ∃ (W : Scheme.{u}) (DW : Divisor W) (σ : W ⟶ B),
      IsSNCPair (σ ≫ sB) DW ∧ Mori.IsProjectiveVariety k (σ ≫ sB) ∧
      IsProjective σ ∧ Mori.IsBirationalMorphism σ ∧
      σ ⁻¹' (Z : Set B) ⊆ DW.supp ∧
      (Mori.exceptionalSet σ : Set W) ⊆ DW.supp ∧
      ∃ (T : Scheme.{u}) (τ : T ⟶ W),
        Mori.IsProjectiveVariety k (τ ≫ σ ≫ sB) ∧ IsFinite τ ∧ Surjective τ ∧
        IsSNCPair (τ ≫ σ ≫ sB) (preimageDivisor τ DW.supp) ∧
        ((preimageDivisor τ DW.supp).supp : Set T) = τ ⁻¹' (DW.supp : Set W) ∧
        ∃ (V : Scheme.{u}) (h : V ⟶ T) (actV : G →* Aut V) (ρ : V ⟶ X),
          Mori.IsProjectiveVariety k (h ≫ τ ≫ σ ≫ sB) ∧
          IsWeaklySemistableWithReducedFibres (τ ≫ σ ≫ sB) (preimageDivisor τ DW.supp) h ∧
          (∀ γ : G, (actV γ).asIso.hom ≫ h = h) ∧
          (∀ γ : G, (actV γ).asIso.hom ≫ ρ = ρ ≫ (act γ).asIso.hom) ∧
          ρ ≫ f = h ≫ τ ≫ σ ∧
          ∃ (_ : IrreducibleSpace T) (μ : V ⟶ (baseChangeMainComponent f (τ ≫ σ)).subscheme),
            μ ≫ (baseChangeMainComponent f (τ ≫ σ)).subschemeι ≫ pullback.fst f (τ ≫ σ) = ρ ∧
            μ ≫ (baseChangeMainComponent f (τ ≫ σ)).subschemeι ≫ pullback.snd f (τ ≫ σ) = h ∧
            IsProjective μ ∧ Mori.IsBirationalMorphism μ := by
  obtain ⟨W, DW, σ, hsnc, hWp, hσp, hσb, hZW, hEx, XA, fA, actA, μA, hXAn, hXAp, hfAp, hfAs,
    hvt, hinvA, heqA, hw, hμp, O, hO, hμO⟩ :=
    wsr4_equivariant_verticalToroidal_model sB f hB hX hf act hact Z hZ
  haveI : IsIntegral W := hWp.toIsIntegral
  haveI : IsDominant f := inferInstance
  haveI : IsDominant fA := inferInstance
  have hηA := wsr4_geometricallyIntegral_genericFiber sB f σ fA μA hw hB.toIsVariety
    hX.toIsVariety hWp.toIsVariety hXAp.toIsVariety hσb O hO hμO hη
  obtain ⟨T, τ, hTp, hτf, hτs, hTsnc, hsupp, hTirr, V, ν, hVp, hws, hMAirr, hνp, hνb, hlift⟩ :=
    wsr4_reducedFibres_mainComponent (σ ≫ sB) DW fA hsnc hWp hXAn hfAp hfAs hvt hηA
  obtain ⟨m, hm, hMXirr, hmp, hmb⟩ := wsr4_mainComponent_map sB f σ fA μA τ hw hB hX hWp hXAp hTp
    hf hfAs hτf hτs hσb hμp O hO hμO hη
  obtain ⟨actV, hactV⟩ := wsr4_action fA τ actA hinvA ν hlift
  haveI : QuasiCompact (f ≫ sB) := hX.toQuasiCompact
  haveI : IsSeparated sB := hB.toIsSeparated
  haveI : QuasiCompact f := QuasiCompact.of_comp f sB
  haveI : QuasiCompact (τ ≫ σ ≫ sB) := hTp.toQuasiCompact
  haveI : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace (τ ≫ σ ≫ sB)
  haveI : CompactSpace (baseChangeMainComponent f (τ ≫ σ)).subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (baseChangeMainComponent f (τ ≫ σ)).subschemeι
  haveI : IsSeparated (f ≫ sB) := hX.toIsSeparated
  haveI : IsSeparated f := IsSeparated.of_comp f sB
  haveI : IsSeparated (τ ≫ σ ≫ sB) := hTp.toIsSeparated
  haveI : QuasiSeparatedSpace T := quasiSeparatedSpace_of_quasiSeparated (τ ≫ σ ≫ sB)
  haveI h1 : IsSeparated (pullback.snd f (τ ≫ σ)) :=
    IsSeparated.instSndScheme f (τ ≫ σ)
  haveI h2 : IsSeparated (baseChangeMainComponent f (τ ≫ σ)).subschemeι := inferInstance
  haveI h3 : QuasiSeparated ((baseChangeMainComponent f (τ ≫ σ)).subschemeι ≫
      pullback.snd f (τ ≫ σ)) := by
    have : IsSeparated ((baseChangeMainComponent f (τ ≫ σ)).subschemeι ≫
      pullback.snd f (τ ≫ σ)) := MorphismProperty.comp_mem _ _ _ h2 h1
    exact IsSeparated.instQuasiSeparated _
  haveI : QuasiSeparatedSpace (baseChangeMainComponent f (τ ≫ σ)).subscheme :=
    quasiSeparatedSpace_of_quasiSeparated
      ((baseChangeMainComponent f (τ ≫ σ)).subschemeι ≫ pullback.snd f (τ ≫ σ))
  have hμproj : IsProjective (ν ≫ m) := AlgebraicGeometry.IsProjective.comp hνp hmp
  refine ⟨W, DW, σ, hsnc, hWp, hσp, hσb, hZW, hEx, T, τ, hTp, hτf, hτs, hTsnc, hsupp,
    V, ν ≫ (baseChangeMainComponent fA τ).subschemeι ≫ pullback.snd fA τ, actV, ν ≫ (baseChangeMainComponent fA τ).subschemeι ≫ pullback.fst fA τ ≫ μA,
    by simpa only [Category.assoc] using hVp, hws, ?_, ?_, ?_, hTirr, ν ≫ m, ?_, ?_,
    hμproj, ?_⟩
  · intro γ
    rw [reassoc_of% (hactV γ)]
    simp
  · intro γ
    rw [reassoc_of% (hactV γ)]
    simp [heqA]
  · simp [hw, pullback.condition_assoc]
  · simp [reassoc_of% hm]
  · simp [reassoc_of% hm]
  · haveI : IsIntegral V := hVp.toIsIntegral
    exact Mori.isBirationalMorphism_comp hνb hmb

end MMP

end
