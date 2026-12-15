module
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.RingTheory.KrullDimension.PrincipalIdealHeight
public import MMP.AlgebraicGeometry.Singularities.Snc.ComponentLocalEquation

/-!
# The preimage of an snc boundary is a divisor

Let `(B, D_B)` be an snc pair over a field `k` (`IsSNCPair`): `B` is a smooth variety and
`D_B = ∑_{i ∈ I} D_i` a reduced simple normal crossing divisor on `B`. Let `X` be an integral
locally noetherian scheme and `f : X ⟶ B` a dominant morphism. Then every irreducible component of
`f⁻¹(Supp D_B)`, that is every maximal irreducible subset of it, is the support of a prime divisor
of `X` (`Mori.PrimeDivisor`).

Near a point of `B`, the boundary `D_B` is cut out by one regular function `g`, the product of
local equations of the components through a nearby closed point. On an affine open `Spec R` of
`X` meeting only one component `Z` of `f⁻¹(D_B)`, the set `Z ∩ Spec R` is `V(f^♯ g)`; dominance
makes `f^♯ g ≠ 0` in the domain `R`, so `Z ∩ Spec R` is `V(𝔭)` for a prime `𝔭` minimal over
`f^♯ g`, which has height one by Krull's principal ideal theorem.

## Main results

* `IsSNCPair.exists_primeDivisor_support_eq_of_maximal`: every irreducible component of
  `f⁻¹(Supp D_B)` is a prime divisor of `X`.

## Implementation notes

* The base field `k` is arbitrary, and `X` need not be a variety: only integrality and local
  noetherianity of `X` are used. Integrality makes `f^♯ g` nonzero, and local noetherianity gives
  Krull's theorem and the local finiteness of the components of `f⁻¹(D_B)`. The morphism `f` need
  not be over `k`.
* An irreducible component of the subset `f⁻¹(Supp D_B)` is expressed, as in
  `Mori.preimageDivisor`, as a maximal element among the irreducible subsets of `X`
  contained in it.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- The generic point of an integral scheme lies on no prime divisor, hence not on the support of
any divisor. -/
private theorem genericPoint_notMem_supp {B : Scheme.{u}} [IsIntegral B] {R : Type*} [Zero R]
    (D : DivisorWithCoeffs R B) : genericPoint B ∉ (D.supp : Set B) := by
  intro h
  rw [SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff] at h
  obtain ⟨E, -, hE⟩ := h
  have h1 : E.genericPoint ⤳ genericPoint B := by
    refine specializes_iff_mem_closure.2 ?_
    rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact hE
  have h2 : E.genericPoint = genericPoint B :=
    (Specializes.antisymm h1 (genericPoint_specializes _)).eq
  have h3 : Order.coheight (genericPoint B) = 0 :=
    Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
  have h4 := E.coheight_genericPoint
  rw [h2, h3] at h4
  exact zero_ne_one h4

/-- Near a point `b` of an snc pair there is an affine open `U ∋ b` and a regular function `g`
on `U` whose non-vanishing locus is the complement of the support of the boundary. -/
private theorem exists_affineOpen_supp_eq_zeroLocus {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} (hB : IsSNCPair sB D) (b : B) :
    ∃ (U : B.Opens) (_ : IsAffineOpen U) (_ : b ∈ U) (g : Γ(B, U)),
      ∀ y ∈ U, y ∈ (D.supp : Set B) ↔ y ∉ B.basicOpen g := by
  classical
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  obtain ⟨b₀, hb₀, hb₀c⟩ := (MMP.closedPoints_of_locallyOfFiniteType_field k).2.1 sB
    (closure {b}) isClosed_closure ⟨b, subset_closure rfl⟩
  have hloc : ∀ E : {E : Mori.PrimeDivisor B // E ∈ D.support}, ∃ (O : B.Opens) (_ : b₀ ∈ O)
      (gE : Γ(B, O)), ∀ y ∈ O, y ∈ E.1.support ↔ y ∉ B.basicOpen gE := by
    rintro ⟨E, hED⟩
    by_cases hE : b₀ ∈ E.support
    · obtain ⟨n, z, j, -, -, hz⟩ := hB.isSNCDivisor.2.2 b₀ hb₀c
      have hy := hz ⟨E, hED, hE⟩
      obtain ⟨U, hU, hxU, f, -, hI, -⟩ :=
        MMP.IdealSheafData.exists_isAffineOpen_germ_eq_and_ideal_eq_span_singleton
          E.idealSheaf hy
      refine ⟨U, hxU, f, fun y hy => ?_⟩
      have := Scheme.IdealSheafData.mem_support_iff_of_mem (I := E.idealSheaf)
        (U := ⟨U, hU⟩) hy
      change y ∈ (E.idealSheaf.support : Set B) ↔ _
      rw [SetLike.mem_coe, this, hI, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
      rfl
    · refine ⟨⟨(E.support)ᶜ, E.idealSheaf.support.isClosed.isOpen_compl⟩, hE, 1, fun y hy => ?_⟩
      rw [Scheme.basicOpen_one]
      exact ⟨fun h => absurd h hy, fun h => absurd hy h⟩
  choose O hbO gE hgE using hloc
  have hopen : IsOpen (⋂ E, (O E : Set B)) := isOpen_iInter_of_finite fun E => (O E).isOpen
  obtain ⟨U, hU, hb₀U, hUsub⟩ := exists_isAffineOpen_mem_and_subset
    (x := b₀) (U := (⟨_, hopen⟩ : B.Opens)) (by simpa using hbO)
  have hUO : ∀ E, U ≤ O E := fun E y hy => by
    have := hUsub hy
    simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_mk, Set.mem_iInter] at this
    exact this E
  have hbU : b ∈ U := by
    have : b ⤳ b₀ := specializes_iff_mem_closure.2 hb₀
    exact this.mem_open U.isOpen hb₀U
  refine ⟨U, hU, hbU, ∏ E, (B.presheaf.map (homOfLE (hUO E)).op).hom (gE E), fun y hy => ?_⟩
  have hprod : ∀ (s : Finset {E : Mori.PrimeDivisor B // E ∈ D.support}),
      y ∈ B.basicOpen (∏ E ∈ s, (B.presheaf.map (homOfLE (hUO E)).op).hom (gE E)) ↔
        ∀ E ∈ s, y ∈ B.basicOpen ((B.presheaf.map (homOfLE (hUO E)).op).hom (gE E)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Scheme.basicOpen_one, hy]
    | insert E s hE ih =>
      rw [Finset.prod_insert hE, Scheme.basicOpen_mul]
      simp [ih]
  rw [hprod, SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hyE⟩ hall
    have hEs : E ∈ D.support := by simpa [DivisorWithCoeffs.coeff_apply] using hE
    have := hall (⟨E, hEs⟩ : {E : Mori.PrimeDivisor B // E ∈ D.support}) (Finset.mem_univ _)
    rw [Scheme.basicOpen_res, TopologicalSpace.Opens.mem_inf] at this
    exact ((hgE ⟨E, hEs⟩ y (hUO _ hy)).1 hyE) this.2
  · intro hnot
    simp only [not_forall] at hnot
    obtain ⟨E, -, hE⟩ := hnot
    refine ⟨E.1, by rw [DivisorWithCoeffs.coeff_apply]; exact Finsupp.mem_support_iff.1 E.2, ?_⟩
    refine (hgE E y (hUO _ hy)).2 fun h => hE ?_
    rw [Scheme.basicOpen_res, TopologicalSpace.Opens.mem_inf]
    exact ⟨hy, h⟩

/-- If `V` is a nonempty open of an integral scheme `X` and `h : Γ(X, V)` cuts out the preimage of
the support of a divisor `D` under a dominant morphism `f` (`x ∈ f⁻¹(Supp D) ↔ x ∉ basicOpen h` for
`x ∈ V`), then `h ≠ 0`. -/
public theorem ne_zero_of_preimage_supp_eq_compl_basicOpen {X B : Scheme.{u}} [IsIntegral X]
    [IsIntegral B] (f : X ⟶ B) [IsDominant f] {R : Type*} [Zero R] (D : DivisorWithCoeffs R B)
    {V : X.Opens} (hV : (V : Set X).Nonempty) {h : Γ(X, V)}
    (key : ∀ x ∈ V, x ∈ f.base ⁻¹' (D.supp : Set B) ↔ x ∉ X.basicOpen h) : h ≠ 0 := by
  intro h0
  have hall : ∀ x ∈ V, f.base x ∈ (D.supp : Set B) := fun x hx =>
    (key x hx).2 (by rw [h0, Scheme.basicOpen_zero]; simp)
  have hd : Dense (f.base '' (V : Set X)) :=
    IsDominant.denseRange.dense_image f.continuous (V.isOpen.dense hV)
  have hsub : f.base '' (V : Set X) ⊆ (D.supp : Set B) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hall x hx
  have huniv : (D.supp : Set B) = Set.univ := by
    rw [← D.supp.isClosed.closure_eq]
    exact (hd.mono hsub).closure_eq
  exact genericPoint_notMem_supp D (huniv ▸ Set.mem_univ _)

/-- If `ξ` is the generic point of a maximal irreducible subset `C` of a closed set `Z`, and `Z`
is cut out by `h` on an affine open `V ∋ ξ`, then every prime `q` with `fromSpec q = ξ` is minimal
over `(h)`. -/
public theorem mem_minimalPrimes_span_of_maximal_irreducible {X : Scheme.{u}} {Z C : Set X}
    (hZ : IsClosed Z) (hCmax : ∀ ⦃y : Set X⦄, IsIrreducible y ∧ y ⊆ Z → C ⊆ y → y ⊆ C)
    {V : X.Opens} (hV : IsAffineOpen V) {ξ : X} (hξgen : closure {ξ} = C) (hξV : ξ ∈ V)
    (hξZ : ξ ∈ Z) {h : Γ(X, V)} (key : ∀ x ∈ V, x ∈ Z ↔ x ∉ X.basicOpen h)
    (q : PrimeSpectrum Γ(X, V)) (hq : hV.fromSpec q = ξ) :
    q.asIdeal ∈ (Ideal.span {h}).minimalPrimes := by
  have hhq : h ∈ q.asIdeal := by
    have h1 : ξ ∉ X.basicOpen h := (key ξ hξV).1 hξZ
    have : q ∉ PrimeSpectrum.basicOpen h := by
      rw [← hV.fromSpec_preimage_basicOpen h]
      change hV.fromSpec q ∉ X.basicOpen h
      rwa [hq]
    simpa using this
  refine ⟨⟨q.isPrime, by simpa [Ideal.span_singleton_le_iff_mem] using hhq⟩, ?_⟩
  rintro P ⟨hP, hhP⟩ hPq
  rw [Ideal.span_singleton_le_iff_mem] at hhP
  let 𝔭 : PrimeSpectrum Γ(X, V) := ⟨P, hP⟩
  have hp1 : hV.fromSpec 𝔭 ∈ V := by
    rw [← SetLike.mem_coe, ← hV.range_fromSpec]
    exact ⟨_, rfl⟩
  have hp2 : hV.fromSpec 𝔭 ∈ Z := by
    rw [key _ hp1]
    intro hmem
    have : 𝔭 ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen h := hmem
    rw [hV.fromSpec_preimage_basicOpen h] at this
    exact this hhP
  have hpξ : hV.fromSpec 𝔭 ⤳ ξ := by
    rw [← hq]
    exact ((PrimeSpectrum.le_iff_specializes 𝔭 q).1 hPq).map hV.fromSpec.continuous
  have hcl : closure {hV.fromSpec 𝔭} ⊆ Z := closure_minimal (by simpa using hp2) hZ
  have hle : C ⊆ closure {hV.fromSpec 𝔭} := by
    rw [← hξgen]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hpξ))
      isClosed_closure
  have hpC : closure {hV.fromSpec 𝔭} ⊆ C := hCmax ⟨isIrreducible_singleton.closure, hcl⟩ hle
  have hξp : ξ ⤳ hV.fromSpec 𝔭 :=
    specializes_iff_mem_closure.2 (hξgen ▸ hpC (subset_closure rfl))
  have h𝔭q : 𝔭 = q :=
    hV.fromSpec.isOpenEmbedding.injective ((Specializes.antisymm hpξ hξp).eq.trans hq.symm)
  rw [← h𝔭q]

/-- If `h ≠ 0` and the prime of `ξ` is minimal over `(h)` in an affine open `V ∋ ξ` of an integral
locally noetherian scheme, then `ξ` has coheight one. -/
public theorem coheight_eq_one_of_mem_minimalPrimes {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {V : X.Opens} (hV : IsAffineOpen V) {ξ : X} (hξV : ξ ∈ V)
    {h : Γ(X, V)} (hne : h ≠ 0)
    (hmin : (hV.primeIdealOf ⟨ξ, hξV⟩).asIdeal ∈ (Ideal.span {h}).minimalPrimes) :
    Order.coheight ξ = 1 := by
  haveI : Nonempty V := ⟨⟨ξ, hξV⟩⟩
  haveI : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let q := hV.primeIdealOf ⟨ξ, hξV⟩
  have hdim := (Ideal.ringKrullDim_atPrime_eq_height_le_one_of_mem_minimalPrimes hmin).2.2
    (mem_nonZeroDivisors_of_ne_zero hne)
  letI : Algebra Γ(X, V) (X.presheaf.stalk ξ) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨ξ, hξV⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk ξ) q.asIdeal :=
    hV.isLocalization_stalk ⟨ξ, hξV⟩
  have hst : ringKrullDim (X.presheaf.stalk ξ) = 1 := by
    rw [← ringKrullDim_eq_of_ringEquiv
      (IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
        (X.presheaf.stalk ξ)).toRingEquiv]
    exact hdim
  have h2 := ringKrullDim_stalk_eq_coheight ξ
  rw [hst] at h2
  exact_mod_cast h2.symm

/-- **The preimage of an snc boundary is a divisor.** Let `(B, D_B)` be an snc pair over a field
`k` and `f : X ⟶ B` a dominant morphism from an integral locally noetherian scheme. Then every
irreducible component of `f⁻¹(Supp D_B)` is the support of a prime divisor of `X`. -/
@[mmp "lem_tsr_ak_preimage_divisor"]
public theorem IsSNCPair.exists_primeDivisor_support_eq_of_maximal {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB)
    [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ B) [IsDominant f] {C : Set X}
    (hC : Maximal (fun W : Set X => IsIrreducible W ∧ W ⊆ f.base ⁻¹' (DB.supp : Set B)) C) :
    ∃ E : Mori.PrimeDivisor X, (E.support : Set X) = C := by
  classical
  haveI : IsIntegral B := hB.isVariety.toIsIntegral
  have hSuppClosed : IsClosed (f.base ⁻¹' (DB.supp : Set B)) :=
    DB.supp.isClosed.preimage f.continuous
  obtain ⟨⟨hCirr, hCsub⟩, hCmax⟩ := hC
  have hCclosed : IsClosed C := by
    have := hCmax (y := closure C) ⟨hCirr.closure, closure_minimal hCsub hSuppClosed⟩
      subset_closure
    exact closure_subset_iff_isClosed.1 this
  set ξ := hCirr.genericPoint with hξdef
  have hξgen : closure {ξ} = C := hCirr.closure_genericPoint hCclosed
  have hξC : ξ ∈ C := hξgen ▸ subset_closure rfl
  suffices hcoh : Order.coheight ξ = 1 by
    refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne ξ hcoh, ?_⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]
    exact hξgen
  obtain ⟨U, hU, hbU, g, hg⟩ := exists_affineOpen_supp_eq_zeroLocus hB (f.base ξ)
  obtain ⟨V, hV, hξV, hVsub⟩ := exists_isAffineOpen_mem_and_subset (x := ξ)
    (U := f ⁻¹ᵁ U) hbU
  have hVU : V ≤ f ⁻¹ᵁ U := hVsub
  obtain ⟨h, key⟩ : ∃ h : Γ(X, V), ∀ x ∈ V,
      x ∈ f.base ⁻¹' (DB.supp : Set B) ↔ x ∉ X.basicOpen h := by
    refine ⟨(X.presheaf.map (homOfLE hVU).op).hom (f.app U g), fun x hx => ?_⟩
    have hxU : f.base x ∈ U := hVU hx
    rw [Set.mem_preimage, hg _ hxU, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen,
      TopologicalSpace.Opens.mem_inf]
    simp only [hx, true_and]
    rfl
  have hne := ne_zero_of_preimage_supp_eq_compl_basicOpen f DB ⟨ξ, hξV⟩ key
  exact coheight_eq_one_of_mem_minimalPrimes hV hξV hne
    (mem_minimalPrimes_span_of_maximal_irreducible hSuppClosed hCmax hV hξgen hξV (hCsub hξC) key
      _ (hV.fromSpec_primeIdealOf ⟨ξ, hξV⟩))

end MMP
