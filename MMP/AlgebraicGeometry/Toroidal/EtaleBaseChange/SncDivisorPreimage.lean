module
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Resolution.BirationalTransformTriple

/-!
# Étale preimages of snc divisors

Let `B` be a smooth scheme over a field `k` and `D_B` a (reduced) simple normal crossing divisor
on `B`. If `π : B₁ ⟶ B` is étale, then `B₁` is smooth over `k` and the divisorial part
`π⁻¹(D_B)_red` of the preimage of `Supp D_B` is a simple normal crossing divisor on `B₁`.

At a closed point `b₁ ∈ B₁` the image `b = π(b₁)` is closed, the local homomorphism
`𝒪_{B,b} → 𝒪_{B₁,b₁}` is flat and unramified, so a regular system of parameters of `𝒪_{B,b}`
adapted to the components of `D_B` through `b` maps to a regular system of parameters of
`𝒪_{B₁,b₁}`, whose members are local equations of the components of `π⁻¹(D_B)_red` through `b₁`.

## Main results

* `isSmoothScheme_and_isSNCDivisor_preimageDivisor_of_etale`: `B₁` is smooth over `k` and
  `π⁻¹(D_B)_red` is an snc divisor on it.

## Implementation notes

* The base field `k` is arbitrary, and `B` is only assumed smooth over `k`; it need not be
  irreducible or separated.
* `π⁻¹(D_B)_red` is `Mori.preimageDivisor π D_B.supp`, the sum of the irreducible components of
  `π⁻¹(Supp D_B)` that are prime divisors. When `B₁` is quasi-compact there are finitely many of
  them and this is the genuine reduced divisor; otherwise the sum is `0` by convention, and the
  assertion holds trivially for it.
* Over an imperfect field a regular scheme need not be smooth, so smoothness of a component `E`
  of `π⁻¹(D_i)` is not deduced from regularity. Instead `E` is exhibited as an open subscheme of
  `π⁻¹(D_i) = D_i ×_B B₁`, which is étale over the smooth `D_i`: the closed immersion
  `E ↪ π⁻¹(D_i)` is flat, since the stalks of the ideal sheaves of `E` and of `π⁻¹(D_i)`
  agree, hence an open immersion.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe u

namespace MMP

namespace EtaleSNCAux

/-- A morphism that is smooth at every point is smooth. -/
private theorem smooth_of_isSmoothScheme {X S : Scheme.{u}} {f : X ⟶ S}
    (h : Mori.IsSmoothScheme f) : Smooth f := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun U : {U : X.Opens // Smooth (U.ι ≫ f)} => U.1) ?_ fun U => U.2
  rw [← h, Mori.smoothLocus, sSup_eq_iSup']
  rfl

/-- The inverse image of a closed subscheme smooth over `k` under an étale morphism is smooth
over `k`. -/
private theorem smooth_comap_subscheme {k : Type u} [Field k] {B B₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} (π : B₁ ⟶ B) [Etale π] (I : B.IdealSheafData)
    (hI : Smooth (I.subschemeι ≫ sB)) :
    Smooth ((I.comap π).subschemeι ≫ π ≫ sB) := by
  rw [← I.comapIso_hom_fst π, Category.assoc, pullback.condition_assoc]
  have : Smooth (pullback.snd π I.subschemeι) := inferInstance
  have : Smooth (I.comapIso π).hom := inferInstance
  infer_instance

/-- The stalk of the ideal sheaf of a closed subscheme smooth over a field is a prime ideal. -/
private theorem isPrime_stalk_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) (K : X.IdealSheafData) [Smooth (K.subschemeι ≫ t)] {x : X}
    (hx : x ∈ K.support) : (IdealSheafData.stalk K x).IsPrime := by
  obtain ⟨z, rfl⟩ : ∃ z, K.subschemeι z = x := by
    rwa [← SetLike.mem_coe, ← K.range_subschemeι] at hx
  haveI := isRegularLocalRing_stalk_of_smooth_over_field (K.subschemeι ≫ t) z
  haveI := IsRegularLocalRing.isDomain (K.subscheme.presheaf.stalk z)
  have : IsDomain (X.presheaf.stalk (K.subschemeι z) ⧸
      IdealSheafData.stalk K (K.subschemeι z)) :=
    (MMP.Flips.ResolutionInputs.stalkQuotientEquiv K z).toMulEquiv.isDomain
  exact Ideal.Quotient.isDomain_iff_prime _ |>.1 this

/-- The ideal sheaf of a prime divisor is the vanishing ideal of its support. -/
private theorem idealSheaf_eq_vanishingIdeal_support {X : Scheme.{u}} (D : Mori.PrimeDivisor X) :
    D.idealSheaf = Scheme.IdealSheafData.vanishingIdeal D.idealSheaf.support := by
  have := D.integral
  exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl

/-- A prime divisor `E` which is a maximal irreducible subset of a closed set `T`, and which lies
in the support of an ideal sheaf `K ⊆ T` with prime stalks, has the same stalks as `K`. -/
private theorem stalk_eq_of_maximal {X : Scheme.{u}} {T : Set X} (hT : IsClosed T)
    (K : X.IdealSheafData) (E : Mori.PrimeDivisor X)
    (hEmax : Maximal (fun W : Set X => IsIrreducible W ∧ W ⊆ T) (E.support : Set X))
    (hEK : (E.support : Set X) ⊆ K.support)
    (hKT : (K.support : Set X) ⊆ T)
    (hprime : ∀ x ∈ K.support, (IdealSheafData.stalk K x).IsPrime) :
    K ≤ E.idealSheaf ∧
      ∀ x ∈ (E.support : Set X), IdealSheafData.stalk E.idealSheaf x = IdealSheafData.stalk K x := by
  have hKE : K ≤ E.idealSheaf := by
    rw [idealSheaf_eq_vanishingIdeal_support E]
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 hEK
  refine ⟨hKE, fun x hx => ?_⟩
  have hξ : E.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact hx
  obtain ⟨q, hq⟩ : E.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact hξ
  have hE : E.idealSheaf = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ({X.fromSpecStalk x q} : Set X)) := by
    rw [idealSheaf_eq_vanishingIdeal_support E]
    congr 1
    ext1
    rw [TopologicalSpace.Closeds.coe_closure, hq]
    exact AlgebraicGeometry.PrimeDivisor.support_eq_closure E
  have hEx : IdealSheafData.stalk E.idealSheaf x = q.asIdeal := by
    rw [hE]; exact Stacks.Chow.idealStalk_vanishingIdeal_closure_fromSpecStalk x q
  have hxK : x ∈ K.support := hEK hx
  set p : PrimeSpectrum (X.presheaf.stalk x) := ⟨IdealSheafData.stalk K x, hprime x hxK⟩ with hp
  have hpq' : p.asIdeal ≤ q.asIdeal := by
    rw [← hEx]
    exact MMP.Flips.ResolutionInputs.stalk_mono hKE x
  have hpq : p ≤ (q : PrimeSpectrum (X.presheaf.stalk x)) := hpq'
  have hζK : X.fromSpecStalk x p ∈ (K.support : Set X) :=
    (MMP.Resolution.fromSpecStalk_mem_support_iff_stalk_le K x p).2 le_rfl
  have hsp : X.fromSpecStalk x p ⤳ E.genericPoint := by
    rw [← hq]
    exact ((PrimeSpectrum.le_iff_specializes _ _).1 hpq).map (X.fromSpecStalk x).continuous
  have hsub : (E.support : Set X) ⊆ closure {X.fromSpecStalk x p} := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hsp))
      isClosed_closure
  have hcl : closure {X.fromSpecStalk x p} ⊆ (E.support : Set X) :=
    hEmax.2 ⟨isIrreducible_singleton.closure,
      closure_minimal (Set.singleton_subset_iff.2 (hKT hζK)) hT⟩ hsub
  have hback : E.genericPoint ⤳ X.fromSpecStalk x p := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact hcl (subset_closure rfl)
  have heq : X.fromSpecStalk x p = E.genericPoint := (hsp.antisymm hback).eq
  have : p = (q : PrimeSpectrum (X.presheaf.stalk x)) :=
    (X.fromSpecStalk x).isEmbedding.injective (heq.trans hq.symm)
  rw [hEx, ← this]

/-- If `K ≤ E` are ideal sheaves with the same stalks on the support of `E`, and `K` cuts out a
closed subscheme locally of finite type over `k`, then the inclusion `E ↪ K` of closed
subschemes is an open immersion. -/
private theorem isOpenImmersion_inclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) {K E : X.IdealSheafData} (hK : K ≤ E)
    (hle : ∀ x ∈ E.support, IdealSheafData.stalk E x ≤ IdealSheafData.stalk K x)
    [LocallyOfFiniteType (K.subschemeι ≫ t)] :
    IsOpenImmersion (Scheme.IdealSheafData.inclusion hK) := by
  set g := Scheme.IdealSheafData.inclusion hK with hgdef
  have hg : g ≫ K.subschemeι = E.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι hK
  haveI : Flat g := by
    rw [Flat.iff_flat_stalkMap]
    intro z
    have hcomp : ∀ r, ((g ≫ K.subschemeι).stalkMap z).hom r =
        (g.stalkMap z).hom ((K.subschemeι.stalkMap (g z)).hom r) := by
      intro r
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    have hsurj : Function.Surjective ((g ≫ K.subschemeι).stalkMap z).hom := by
      rw [hg]; exact E.subschemeι.stalkMap_surjective z
    have hker : RingHom.ker ((g ≫ K.subschemeι).stalkMap z).hom =
        IdealSheafData.stalk E ((g ≫ K.subschemeι) z) := by
      rw [hg]; exact IdealSheafData.ker_stalkMap_subschemeι_eq_stalk E z
    have hker' : RingHom.ker (K.subschemeι.stalkMap (g z)).hom =
        IdealSheafData.stalk K (K.subschemeι (g z)) :=
      IdealSheafData.ker_stalkMap_subschemeι_eq_stalk K (g z)
    have hmem : K.subschemeι (g z) ∈ E.support := by
      have : K.subschemeι (g z) = E.subschemeι z := by
        rw [← hg]; rfl
      rw [this, ← SetLike.mem_coe, ← E.range_subschemeι]
      exact ⟨z, rfl⟩
    have hbij : Function.Bijective (g.stalkMap z).hom := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
      · obtain ⟨r, rfl⟩ := K.subschemeι.stalkMap_surjective (g z) y
        have h1 : (r : X.presheaf.stalk ((g ≫ K.subschemeι) z)) ∈
            RingHom.ker ((g ≫ K.subschemeι).stalkMap z).hom :=
          RingHom.mem_ker.2 ((hcomp r).trans hy)
        rw [hker] at h1
        have h2 : r ∈ IdealSheafData.stalk K (K.subschemeι (g z)) := hle _ hmem h1
        rw [← hker'] at h2
        exact RingHom.mem_ker.1 h2
      · obtain ⟨r, hr⟩ := hsurj y
        exact ⟨_, by rw [← hcomp]; exact hr⟩
    exact RingHom.Flat.of_bijective hbij
  haveI : Mono g := mono_of_mono_fac hg
  haveI : LocallyOfFiniteType g :=
    LocallyOfFiniteType.of_comp (f := g) (g := K.subschemeι) (by rw [hg]; infer_instance)
  haveI : IsLocallyNoetherian K.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (K.subschemeι ≫ t)
  haveI : LocallyOfFinitePresentation g :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := g)).mpr inferInstance
  exact IsOpenImmersion.of_flat_of_mono g

/-- Every coefficient of `f⁻¹(Z)_red` is `0` or `1`, and it is `1` only on the prime divisors
whose support is an irreducible component of `f⁻¹(Z)`. -/
private theorem preimageDivisor_apply {X B : Scheme.{u}} (f : X ⟶ B) (Z : Closeds B)
    (E : Mori.PrimeDivisor X) :
    Mori.preimageDivisor f Z E = 0 ∨
      (Mori.preimageDivisor f Z E = 1 ∧
        Maximal (fun W : Set X => IsIrreducible W ∧ W ⊆ f.base ⁻¹' (Z : Set B)) E.support) := by
  classical
  by_cases hfin : {E : PrimeDivisor X | Maximal
      (fun W : Set X => IsIrreducible W ∧ W ⊆ f.base ⁻¹' (Z : Set B)) E.support}.Finite
  · have hD : Mori.preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
      finsum_mem_eq_finite_toFinset_sum
        (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
    rw [hD, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    by_cases h : E ∈ hfin.toFinset
    · rw [if_pos h]
      exact Or.inr ⟨rfl, by simpa using h⟩
    · rw [if_neg h]; exact Or.inl rfl
  · left
    have : Mori.preimageDivisor f Z = 0 := by
      unfold Mori.preimageDivisor
      refine finsum_mem_eq_zero_of_infinite fun hfin' => hfin (hfin'.subset ?_)
      intro E' hE'
      refine ⟨hE', ?_⟩
      exact Finsupp.single_ne_zero.2 one_ne_zero
    rw [this]; rfl

/-- A component `E` of the preimage of the boundary lies over a component `D_i` of the boundary,
and has the same stalks as the inverse image of `D_i`, which is smooth over `k`. -/
private theorem exists_data {k : Type u} [Field k] {B B₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} (hsm : Smooth sB) (hDB : Flips.IsSNCDivisor sB DB) (π : B₁ ⟶ B)
    [Etale π] (E : Mori.PrimeDivisor B₁)
    (hE : E ∈ (Mori.preimageDivisor π DB.supp).support) :
    ∃ i : {E : Mori.PrimeDivisor B // E ∈ DB.support},
      Smooth ((i.1.idealSheaf.comap π).subschemeι ≫ π ≫ sB) ∧
      (E.support : Set B₁) ⊆ π.base ⁻¹' (i.1.support : Set B) ∧
      i.1.idealSheaf.comap π ≤ E.idealSheaf ∧
      ∀ x ∈ (E.support : Set B₁), IdealSheafData.stalk E.idealSheaf x =
        IdealSheafData.stalk (i.1.idealSheaf.comap π) x := by
  have hmax : Maximal (fun W : Set B₁ => IsIrreducible W ∧ W ⊆ π.base ⁻¹' (DB.supp : Set B))
      E.support := by
    rcases preimageDivisor_apply π DB.supp E with h | ⟨-, h⟩
    · exact absurd h (Finsupp.mem_support_iff.1 hE)
    · exact h
  have hgen : E.genericPoint ∈ (E.support : Set B₁) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hξ := hmax.1.2 hgen
  rw [Set.mem_preimage, Mori.DivisorWithCoeffs.coe_supp] at hξ
  simp only [Set.mem_iUnion, exists_prop] at hξ
  obtain ⟨i, hi, hπi⟩ := hξ
  refine ⟨⟨i, hi⟩, ?_⟩
  have hsmI : Smooth (i.idealSheaf.subschemeι ≫ sB) := smooth_of_isSmoothScheme (hDB.2.1 i hi)
  haveI hsmK := smooth_comap_subscheme (sB := sB) π i.idealSheaf hsmI
  have hiclosed : IsClosed (π.base ⁻¹' (i.support : Set B)) := by
    refine IsClosed.preimage π.continuous ?_
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have hEsub : (E.support : Set B₁) ⊆ π.base ⁻¹' (i.support : Set B) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact closure_minimal (Set.singleton_subset_iff.2 hπi) hiclosed
  have hKsupp : ((i.idealSheaf.comap π).support : Set B₁) = π.base ⁻¹' (i.support : Set B) := by
    ext y
    exact MMP.Resolution.mem_support_comap_iff π i.idealSheaf y
  have hKT : ((i.idealSheaf.comap π).support : Set B₁) ⊆ π.base ⁻¹' (DB.supp : Set B) := by
    rw [hKsupp, Mori.DivisorWithCoeffs.coe_supp]
    intro y hy
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨i, hi, hy⟩
  have hTcl : IsClosed (π.base ⁻¹' (DB.supp : Set B)) := DB.supp.isClosed.preimage π.continuous
  obtain ⟨hKE, hst⟩ := stalk_eq_of_maximal hTcl (i.idealSheaf.comap π) E hmax
    (by rw [hKsupp]; exact hEsub) hKT
    (fun x hx => isPrime_stalk_of_smooth (π ≫ sB) _ hx)
  exact ⟨hsmK, hEsub, hKE, hst⟩

/-- The local-coordinates clause of the snc condition for `π⁻¹(D_B)_red`, for `π` étale. -/
private theorem coordinates_preimageDivisor_of_etale {k : Type u} [Field k] {B B₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} [IsLocallyNoetherian B]
    [IsLocallyNoetherian B₁] [JacobsonSpace B] (hsm : Smooth sB)
    (hDB : Flips.IsSNCDivisor sB DB) (π : B₁ ⟶ B) [Etale π] :
    ∀ p : B₁, IsClosed ({p} : Set B₁) →
      ∃ (n : ℕ) (z : Fin n → B₁.presheaf.stalk p)
        (j : {E : Mori.PrimeDivisor B₁ //
          E ∈ (Mori.preimageDivisor π DB.supp).support ∧ p ∈ E.support} → Fin n),
        Mori.IsRegularSystemOfParameters z ∧ Function.Injective j ∧
          ∀ E, IdealSheafData.stalk E.1.idealSheaf p = Ideal.span {z (j E)} := by
  classical
  haveI := hsm
  haveI : Smooth (π ≫ sB) := inferInstance
  intro p hp
  have hπp : IsClosed ({π p} : Set B) :=
    mem_closedPoints_iff.1 (Scheme.Hom.closedPoints_subset_preimage_closedPoints π
      (mem_closedPoints_iff.2 hp))
  obtain ⟨n, z₀, j₀, hz₀, hj₀, hI₀⟩ := hDB.2.2 (π p) hπp
  let Fam : {E : Mori.PrimeDivisor B // E ∈ DB.support} → B.IdealSheafData :=
    fun i => i.1.idealSheaf
  let c : {i // π p ∈ (Fam i).support} → Fin n := fun i => j₀ ⟨i.1.1, i.1.2, i.2⟩
  have hc : Function.Injective c := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun x => x.1) (hj₀ h)))
  obtain ⟨m, w, c', hw, hstalk, hc'⟩ := MMP.Resolution.exists_coordinates_comap_of_flat π p
    (Flat.stalkMap π p) (MMP.Resolution.isRegularLocalRing_closedFibre_of_smooth π p) Fam hz₀
    (fun i => hI₀ ⟨i.1.1, i.1.2, i.2⟩) hc
  have hex : ∀ E : {E : Mori.PrimeDivisor B₁ //
      E ∈ (Mori.preimageDivisor π DB.supp).support ∧ p ∈ E.support},
      ∃ i : {E : Mori.PrimeDivisor B // E ∈ DB.support},
        π p ∈ (Fam i).support ∧
        IdealSheafData.stalk E.1.idealSheaf p = IdealSheafData.stalk ((Fam i).comap π) p := by
    intro E
    obtain ⟨i, -, hEsub, -, hst⟩ := exists_data hsm hDB π E.1 E.2.1
    exact ⟨i, hEsub E.2.2, hst p E.2.2⟩
  choose ι hι hιst using hex
  refine ⟨m, w, fun E => c' ⟨ι E, (MMP.Resolution.mem_support_comap_iff π _ p).2 (hι E)⟩, hw,
    ?_, ?_⟩
  · intro E E' h
    have h1 : ι E = ι E' := congrArg Subtype.val (hc' h)
    apply Subtype.ext
    refine MMP.Intersection.eq_of_stalk_idealSheaf_eq E.2.2 E'.2.2 ?_
    rw [hιst E, hιst E', h1]
  · intro E
    rw [hιst E]
    exact hstalk ⟨ι E, _⟩

end EtaleSNCAux

open EtaleSNCAux

/-- **Étale preimages of snc divisors.** Let `B` be smooth over a field `k`, `D_B` an snc divisor
on `B` and `π : B₁ ⟶ B` étale. Then `B₁` is smooth over `k` and `π⁻¹(D_B)_red` is an snc divisor
on `B₁`. -/
@[mmp "lem_tzn1_or_etale_snc"]
public theorem isSmoothScheme_and_isSNCDivisor_preimageDivisor_of_etale {k : Type u} [Field k]
    {B B₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    (hB : Mori.IsSmoothScheme sB) (hDB : Flips.IsSNCDivisor sB DB) (π : B₁ ⟶ B) [Etale π] :
    Mori.IsSmoothScheme (π ≫ sB) ∧
      Flips.IsSNCDivisor (π ≫ sB) (Mori.preimageDivisor π DB.supp) := by
  classical
  have hsm : Smooth sB := smooth_of_isSmoothScheme hB
  haveI := hsm
  haveI : Smooth (π ≫ sB) := inferInstance
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsLocallyNoetherian B₁ := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sB)
  haveI : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace sB
  refine ⟨(Mori.isSmoothScheme_iff _).2 inferInstance, ?_, ?_, ?_⟩
  · intro E
    rw [Mori.DivisorWithCoeffs.coeff_apply]
    rcases preimageDivisor_apply π DB.supp E with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · intro E hE
    obtain ⟨i, hsmK, hEsub, hKE, hst⟩ := exists_data hsm hDB π E hE
    haveI := hsmK
    haveI := isOpenImmersion_inclusion (π ≫ sB) hKE (fun x hx => (hst x hx).le)
    refine (Mori.isSmoothScheme_iff _).2 ?_
    rw [← Scheme.IdealSheafData.inclusion_subschemeι hKE, Category.assoc]
    haveI : Smooth (Scheme.IdealSheafData.inclusion hKE) := inferInstance
    infer_instance
  · exact coordinates_preimageDivisor_of_etale hsm hDB π

end MMP
