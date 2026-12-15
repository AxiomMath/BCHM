module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.LogResolution
public import MMP.AlgebraicGeometry.GenericFibre.CanonicalDivisor
public import MMP.AlgebraicGeometry.GenericFibre.GeometricCartier
public import MMP.AlgebraicGeometry.GenericFibre.Pullback
public import MMP.AlgebraicGeometry.GenericFibre.GeometricNormal
public import MMP.AlgebraicGeometry.GenericFibre.ProjectiveVariety
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldBirational
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Geometrically.BaseFieldExtensionPrimeImage
public import MMP.AlgebraicGeometry.GenericFibre.PrimeDivisors
public import MMP.AlgebraicGeometry.GenericFibre.Coefficients
public import MMP.AlgebraicGeometry.GenericFibre.Noetherian
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
public import MMP.AlgebraicGeometry.SpreadingOut.GeometricGenericFibre

/-!
# Klt pairs restrict to klt pairs on the geometric generic fibre

Let `π : X ⟶ U` be a surjective projective morphism over `ℂ`, from a normal projective variety
`X` to a normal projective variety `U` of dimension `b`, with generic point `η`, generic fibre
`j : X_η ⟶ X`, Stein field `K' = Γ(X_η, 𝒪)` and a field embedding `ι : K' → ℂ` such that `ℂ` is
algebraic over `ι(K')`. Let `Y = X_η ×_{K', ι} Spec ℂ` be the geometric generic fibre, with
projection `q : Y ⟶ X_η`, and for a divisor `D` on `X` write `D_Y = q^♮ j^♮ D` for its restriction
to `Y`. If `(X, Δ)` is a klt pair of dimension `n` with canonical divisor `K_X`, then `(Y, Δ_Y)` is
a klt pair of dimension `n - b` with canonical divisor `K_Y = (K_X)_Y`.

## Main results

* `IsKawamataLogTerminal.restrictAlong_geometricGenericFibre`: the restriction of a klt pair to
  the geometric generic fibre is klt.

## Implementation notes

The varieties live in `Scheme.{0}`, with structure morphisms `sX` and `sU` over `ℂ`, and `π` is a
morphism over `ℂ` (`π ≫ sU = sX`). Projectivity of `π` is Mathlib's
`AlgebraicGeometry.IsProjective` (a closed immersion into `Proj_U (Sym ℰ)` for a quasi-coherent
`𝒪_U`-module `ℰ` of finite type). The geometric generic fibre is `π.geometricGenericFibre ι`,
a scheme over `ℂ` through `pullback.snd`, with `q = pullback.fst`; the restriction `D_Y` is
`DivisorWithCoeffs.restrictAlong q (DivisorWithCoeffs.restrictAlong (π.fiberι η) D)`.

The klt condition `IsKawamataLogTerminal sX n K Δ` fixes the dimension `n` of `X` through the
canonical divisor `K`; with `dim U = b`, the geometric generic fibre has dimension `n - b`.

The facts that the generic fibre is an irreducible Noetherian space with `j` dominant, and that
`Y` is a Noetherian (locally Noetherian, with Noetherian underlying space) normal integral
scheme, of finite type over `ℂ`, with `q` dominant, are taken as instance hypotheses: the
restrictions and the klt condition on `Y` need them in order to be stated, and each holds in this
setting. The algebraicity of `ℂ` over `ι(K')` is `Algebra.IsAlgebraic π.steinField ℂ` for the
algebra structure `ι.toAlgebra`; it makes `Spec ℂ ⟶ Spec K'` flat and formally unramified, so that
`q` is integral and unramified, which is what the restriction of canonical divisors, of
`ℝ`-Cartier divisors and of log resolutions to `Y` uses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

private theorem transformDivisor_apply_of_map_genericPoint_eq {k : Type} [Field k]
    {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian X'] [IsNormal X'] (hX : IsNormalVariety k sX) (f : X' ⟶ X)
    [IsProper f] (hX' : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X')
    {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor X'}
    (h : f E.genericPoint = P.genericPoint) :
    RationalMap.transformDivisor (X := X') f.toRationalMap D P = D E := by
  obtain ⟨E0, h0, -, hD⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hX' hf P
  rw [hD]
  have := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hX'.1 hf h
  have h' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hX'.1 hf h0
  rw [this] at h'
  rw [Option.some.inj h']

private theorem exists_primeDivisor_restrict_geom {X U : Scheme.{0}} [IsIntegral U] (π : X ⟶ U)
    (hK : IsField π.steinField) {L : Type} [Field L] (ι : π.steinField →+* L)
    (hι : letI := ι.toAlgebra; Algebra.IsAlgebraic π.steinField L)
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IrreducibleSpace (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))]
    (Q : Mori.PrimeDivisor (π.geometricGenericFibre ι)) :
    ∃ P : Mori.PrimeDivisor X,
      P.genericPoint = π.fiberι (genericPoint U)
        ((pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
          Q.genericPoint) ∧
      ∀ {R : Type} [Zero R] (D : DivisorWithCoeffs R X),
        (DivisorWithCoeffs.restrictAlong
          (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
          (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) D)).coeff Q =
          D.coeff P := by
  letI : Field π.steinField := hK.toField
  letI : Algebra π.steinField L := ι.toAlgebra
  haveI : Algebra.IsAlgebraic π.steinField L := hι
  obtain ⟨e, he⟩ := MMP.Mori.PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint π
  obtain ⟨P', -, hP'⟩ := MMP.Mori.PrimeDivisor.exists_support_eq_closure_pullback_fst_genericPoint
    (k := π.steinField) (L := L) (π.fiber (genericPoint U)).toSpecΓ Q
  refine ⟨(e P').1, he P' ▸ by rw [hP'], fun D => ?_⟩
  rw [MMP.Mori.DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ hP',
    MMP.Mori.DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ (he P')]

/-- Restriction to the geometric generic fibre commutes with birational push-forward. -/
private theorem transformDivisor_restrict_geom {X X' U : Scheme.{0}} [IsIntegral U]
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] (hX : IsNormalVariety ℂ sX)
    (π : X ⟶ U) (f : X' ⟶ X) [IsProper f] (hX' : IsNormalVariety ℂ (f ≫ sX))
    (hf : IsBirationalMorphism f)
    (hK : IsField π.steinField) (hK' : IsField (f ≫ π).steinField)
    (ι : π.steinField →+* ℂ) (ι' : (f ≫ π).steinField →+* ℂ)
    (hι : letI := ι.toAlgebra; Algebra.IsAlgebraic π.steinField ℂ)
    (hι' : letI := ι'.toAlgebra; Algebra.IsAlgebraic (f ≫ π).steinField ℂ)
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    [TopologicalSpace.NoetherianSpace ((f ≫ π).fiber (genericPoint U))]
    [IrreducibleSpace ((f ≫ π).fiber (genericPoint U))]
    [IsDominant ((f ≫ π).fiberι (genericPoint U))]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IrreducibleSpace (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))]
    [TopologicalSpace.NoetherianSpace ((f ≫ π).geometricGenericFibre ι')]
    [IrreducibleSpace ((f ≫ π).geometricGenericFibre ι')]
    [IsDominant (pullback.fst _ _ :
      (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))]
    {sY : π.geometricGenericFibre ι ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian (π.geometricGenericFibre ι)] [IsNormal (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian ((f ≫ π).geometricGenericFibre ι')]
    [IsNormal ((f ≫ π).geometricGenericFibre ι')]
    (fY : (f ≫ π).geometricGenericFibre ι' ⟶ π.geometricGenericFibre ι) [IsProper fY]
    (hY : IsNormalVariety ℂ sY) (hY' : IsNormalVariety ℂ (fY ≫ sY))
    (hfY : IsBirationalMorphism fY)
    (hcomm : fY ≫ pullback.fst _ _ ≫ π.fiberι (genericPoint U) =
      pullback.fst _ _ ≫ (f ≫ π).fiberι (genericPoint U) ≫ f)
    {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor (X := (f ≫ π).geometricGenericFibre ι') fY.toRationalMap
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong ((f ≫ π).fiberι (genericPoint U)) D)) =
    DivisorWithCoeffs.restrictAlong
      (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
      (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U))
        (RationalMap.transformDivisor (X := X') f.toRationalMap D)) := by
  refine Finsupp.ext fun Q => ?_
  obtain ⟨E, hE, -, hD⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hY' hfY Q
  rw [hD]
  obtain ⟨P, hP, hcP⟩ := exists_primeDivisor_restrict_geom π hK ι hι Q
  obtain ⟨P', hP', hcP'⟩ := exists_primeDivisor_restrict_geom (f ≫ π) hK' ι' hι' E
  have h1 : (DivisorWithCoeffs.restrictAlong
      (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))
      (DivisorWithCoeffs.restrictAlong ((f ≫ π).fiberι (genericPoint U)) D)) E = D P' :=
    hcP' D
  have h2 : (DivisorWithCoeffs.restrictAlong
      (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
      (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U))
        (RationalMap.transformDivisor (X := X') f.toRationalMap D))) Q =
      (RationalMap.transformDivisor (X := X') f.toRationalMap D) P :=
    hcP _
  rw [h1, h2]
  refine (transformDivisor_apply_of_map_genericPoint_eq hX f hX' hf D ?_).symm
  rw [hP, hP', ← hE]
  have := congrArg (fun h : (f ≫ π).geometricGenericFibre ι' ⟶ X => h E.genericPoint) hcomm
  simpa using this.symm

/-- A restricted `ℝ`-Cartier combination, given that each Cartier summand restricts to a Cartier
divisor. -/
private theorem isCartierCombination_restrictAlong_restrictAlong {Y Z W : Scheme.{0}}
    [TopologicalSpace.NoetherianSpace Y] [IrreducibleSpace Y] (q : Y ⟶ Z) [IsDominant q]
    [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W] (p : W ⟶ Y) [IsDominant p]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsLocallyNoetherian W] [IsNormal W]
    (hC : ∀ L : Divisor Z, Divisor.IsCartier L →
      Divisor.IsCartier (DivisorWithCoeffs.restrictAlong p (DivisorWithCoeffs.restrictAlong q L)))
    {D : RDivisor Z} (hD : IsCartierCombination D) :
    IsCartierCombination
      (DivisorWithCoeffs.restrictAlong p (DivisorWithCoeffs.restrictAlong q D)) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  refine ⟨m, r,
    fun i => DivisorWithCoeffs.restrictAlong p (DivisorWithCoeffs.restrictAlong q (L i)),
    fun i => hC _ (hL i), ?_⟩
  change DivisorWithCoeffs.restrictAlong p (DivisorWithCoeffs.restrictAlong q
      (∑ j, r j • Divisor.toRDivisor (L j))) = ∑ j, r j • Divisor.toRDivisor
        (DivisorWithCoeffs.restrictAlong p (DivisorWithCoeffs.restrictAlong q (L j)))
  simp only [DivisorWithCoeffs.restrictAlong_sum, DivisorWithCoeffs.restrictAlong_smul,
    DivisorWithCoeffs.restrictAlong_toRDivisor]

private theorem isCanonicalDivisor_divisorOfForm_pullback_aux
    [PerfectField ℂ] {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]
    [CompactSpace X] (hX : IsNormalVariety ℂ sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{0}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety ℂ (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = divisorOfForm ω := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX)
      hf).symm.trans hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  refine ⟨hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0), ?_⟩
  refine Finsupp.ext fun P => ?_
  obtain ⟨E', hE', hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  change E'.ordForm (pullbackRationalPluriForms sX f ω) = P.ordForm ω
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hf.functionFieldMap_bijective
    hd E' P hE' ω

/-- A klt pair has a projective log resolution with canonical divisor pushing forward to `K` and
crepant boundary with coefficients `< 1`. -/
private theorem exists_crepant_data {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ) :
    ∃ (X' : Scheme.{0}) (_ : IsLocallyNoetherian X') (_ : IsNormal X') (f : X' ⟶ X)
      (K' : Divisor X') (Γ : RDivisor X'),
      IsLogResolution sX Δ f ∧ IsProjectiveMorphism f ∧
      K'.IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := X') f.toRationalMap K' = K ∧
      IsRCartierPullback f (Divisor.toRDivisor K + Δ) (Divisor.toRDivisor K' + Γ) ∧
      ∀ E : Mori.PrimeDivisor X', Γ.coeff E < 1 := by
  classical
  obtain ⟨hlv, hK, hKΔ, -⟩ := id hklt
  have hX : IsNormalVariety ℂ sX := hlv.isNormalVariety
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  obtain ⟨Y, f, hres, hproj⟩ := exists_isLogResolution_isProjectiveMorphism sX hX Δ hlv.isBoundary
  obtain ⟨-, hYvar, hYsm, hfp, hf, -⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hf.isDominant
  have hY : IsNormalVariety ℂ (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_divisorOfForm_pullback_aux hX hω0 hK f hY hf
  obtain ⟨G, hG⟩ := (existsUnique_isRCartierPullback f hKΔ).exists
  have hΓ₀ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) +
        (G - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)))) := by
    simpa only [add_sub_cancel] using hG
  exact ⟨Y, inferInstance, inferInstance, f, _, _, hres, hproj, hKY, hpush, hΓ₀, fun E =>
    hklt.coeff_lt_one_of_isRCartierPullback f hY hf hKY hpush hΓ₀ E⟩

/-- **Klt restricts to the geometric generic fibre.** Let `π : X ⟶ U` be a surjective projective
morphism of projective varieties over `ℂ`, with `U` normal of dimension `b`, `ι : K' →+* ℂ` an
embedding of its Stein field over whose image `ℂ` is algebraic, `Y = π.geometricGenericFibre ι`
with projection `q : Y ⟶ X_η`, and `(X, Δ)` a klt pair with canonical divisor `K` of dimension
`n`. Then `(Y, q^♮ j^♮ Δ)` is a klt pair over `ℂ` with canonical divisor `q^♮ j^♮ K` of dimension
`n - b`. -/
@[mmp "lem_bfd_geometric_generic_fibre_klt"]
public theorem IsKawamataLogTerminal.restrictAlong_geometricGenericFibre
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral U] [IsNormal U]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} [Surjective π] (hπ : AlgebraicGeometry.IsProjective π) (hπs : π ≫ sU = sX)
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (ι : π.steinField →+* ℂ) (hι : letI := ι.toAlgebra; Algebra.IsAlgebraic π.steinField ℂ)
    [IsIntegral (π.geometricGenericFibre ι)] [IsLocallyNoetherian (π.geometricGenericFibre ι)]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IsNormal (π.geometricGenericFibre ι)]
    [LocallyOfFiniteType (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ))]
    [IsDominant (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))]
    {n b : ℕ} (hUdim : topologicalKrullDim U = b)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ) :
    IsKawamataLogTerminal (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ)) (n - b)
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) K))
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) Δ)) := by
  classical
  haveI : IsDominant π := inferInstance
  haveI hpπ : IsProper π := AlgebraicGeometry.IsProjective.isProper hπ
  haveI : LocallyOfFiniteType π := by
    haveI : LocallyOfFiniteType (π ≫ sU) := hπs ▸ ‹LocallyOfFiniteType sX›
    exact locallyOfFiniteType_of_comp π sU
  have hfieldK : IsField π.steinField := (MMP.Scheme.Hom.isField_steinField_and_finite π).1
  obtain ⟨X', hXn1, hXn2, f, K', Γ, hres, hproj, hK', hpush, hΓ, hΓlt⟩ := exists_crepant_data hklt
  obtain ⟨hlv, hK, hKΔ, -⟩ := id hklt
  obtain ⟨-, hX'var, hX'sm, hfpr, hfbir, -⟩ := id hres
  haveI := hfpr
  haveI : IsIntegral X' := hX'var.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hX'var.toLocallyOfFiniteType
  haveI : CompactSpace X' := hX'var.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hfbir.isDominant
  have hX'n : IsNormalVariety ℂ (f ≫ sX) := ⟨hX'var, inferInstance⟩
  have hXn : IsNormalVariety ℂ sX := hlv.isNormalVariety
  have hX'proj := hX.comp_of_isProjectiveMorphism hX'var hproj
  have hfπproj : IsProjective (f ≫ π) :=
    isProjective_comp_of_hasAmpleInvertibleSheaf f π hU.hasAmpleInvertibleSheaf hπ
      ((isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf f
        hX.hasAmpleInvertibleSheaf).2 hproj)
  haveI : IsDominant (f ≫ π) := inferInstance
  haveI : IsProper (f ≫ π) := inferInstance
  haveI : LocallyOfFiniteType (f ≫ π) := inferInstance
  have hfieldK' : IsField (f ≫ π).steinField :=
    (MMP.Scheme.Hom.isField_steinField_and_finite (f ≫ π)).1
  haveI : IsIntegral (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNormal (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isNormal_fiber_genericPoint π
  haveI : IsNoetherian (π.fiber (genericPoint U)) := MMP.Mori.isNoetherian_fiber π (genericPoint U)
  haveI : IsIntegral ((f ≫ π).fiber (genericPoint U)) :=
    MMP.Scheme.Hom.isIntegral_fiber_genericPoint (f ≫ π)
  haveI : IsNormal ((f ≫ π).fiber (genericPoint U)) :=
    MMP.Scheme.Hom.isNormal_fiber_genericPoint (f ≫ π)
  haveI : IsNoetherian ((f ≫ π).fiber (genericPoint U)) :=
    MMP.Mori.isNoetherian_fiber (f ≫ π) (genericPoint U)
  haveI : IsDominant ((f ≫ π).fiberι (genericPoint U)) :=
    isDominant_of_map_genericPoint_eq _
      (MMP.Scheme.Hom.fiberι_genericPoint_eq_and_isIso_stalkMap (f ≫ π)).1
  haveI : TopologicalSpace.NoetherianSpace ((f ≫ π).fiber (genericPoint U)) := inferInstance
  haveI : IrreducibleSpace ((f ≫ π).fiber (genericPoint U)) := inferInstance
  obtain ⟨fη, hfη₁, hfη₂, hfηiso⟩ :
      ∃ fη : (f ≫ π).fiber (genericPoint U) ⟶ π.fiber (genericPoint U),
      fη ≫ π.fiberι (genericPoint U) = (f ≫ π).fiberι (genericPoint U) ≫ f ∧
      fη ≫ π.fiberToSpecResidueField (genericPoint U) =
        (f ≫ π).fiberToSpecResidueField (genericPoint U) ∧ IsIso fη.appTop := by
    refine ⟨pullback.map (f ≫ π) (U.fromSpecResidueField (genericPoint U)) π
      (U.fromSpecResidueField (genericPoint U)) f (𝟙 _) (𝟙 _) (by simp) (by simp),
      pullback.lift_fst _ _ _, ?_, MMP.Scheme.Hom.isIso_appTop_pullbackMap_fiber_genericPoint π f
        hfbir⟩
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  haveI := hfηiso
  obtain ⟨ι', hι'a⟩ : ∃ ι' : (f ≫ π).steinField →+* ℂ, ι'.comp fη.appTop.hom = ι :=
    ⟨ι.comp (CommRingCat.Hom.hom (inv fη.appTop)), RingHom.ext fun x => by
      have := congrArg (fun g => CommRingCat.Hom.hom g x) (IsIso.hom_inv_id fη.appTop)
      simpa using congrArg ι this⟩
  obtain ⟨fY, hfY₁, hfY₂⟩ : ∃ fY : (f ≫ π).geometricGenericFibre ι' ⟶ π.geometricGenericFibre ι,
      fY ≫ pullback.fst _ _ = pullback.fst _ _ ≫ fη ∧ fY ≫ pullback.snd _ _ = pullback.snd _ _ := by
    refine ⟨pullback.map _ _ _ _ fη (𝟙 _) (Spec.map fη.appTop)
      (Scheme.toSpecΓ_naturality fη).symm ?_, pullback.lift_fst _ _ _, ?_⟩
    · rw [← Spec.map_comp, Category.id_comp]
      congr 1
      exact CommRingCat.hom_ext hι'a
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hιrange : Algebra.IsAlgebraic ι.range ℂ :=
    letI : Field π.steinField := hfieldK.toField
    ι.isAlgebraic_range hι
  have hι' : letI := ι'.toAlgebra; Algebra.IsAlgebraic (f ≫ π).steinField ℂ :=
    letI : Field π.steinField := hfieldK.toField
    letI : Field (f ≫ π).steinField := hfieldK'.toField
    RingHom.isAlgebraic_of_comp_eq fη.appTop.hom ι ι' hι'a hι
  have hι'range : Algebra.IsAlgebraic ι'.range ℂ :=
    letI : Field (f ≫ π).steinField := hfieldK'.toField
    ι'.isAlgebraic_range hι'
  haveI hY'var := MMP.Scheme.Hom.isProjectiveVariety_geometricGenericFibre sU (f ≫ π) hfπproj ι'
  haveI : IsNormal ((f ≫ π).geometricGenericFibre ι') :=
    MMP.Scheme.Hom.isNormal_geometricGenericFibre (f ≫ π) ι'
  haveI : IsIntegral ((f ≫ π).geometricGenericFibre ι') := inferInstance
  haveI : LocallyOfFiniteType
      (pullback.snd _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ Spec (.of ℂ)) := inferInstance
  haveI : IsLocallyNoetherian ((f ≫ π).geometricGenericFibre ι') :=
    LocallyOfFiniteType.isLocallyNoetherian
      (pullback.snd _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ Spec (.of ℂ))
  haveI : CompactSpace ((f ≫ π).geometricGenericFibre ι') :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ Spec (.of ℂ))
  haveI : IsNoetherian ((f ≫ π).geometricGenericFibre ι') := {}
  haveI : TopologicalSpace.NoetherianSpace ((f ≫ π).geometricGenericFibre ι') := inferInstance
  haveI : IrreducibleSpace ((f ≫ π).geometricGenericFibre ι') := inferInstance
  haveI : IsDominant (pullback.fst _ _ :
      (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U)) :=
    (f ≫ π).isDominant_geometricGenericFibre_fst hfieldK' ι'
  haveI : IsNoetherian (π.geometricGenericFibre ι) := {}
  haveI : IrreducibleSpace (π.geometricGenericFibre ι) := inferInstance
  have hlogY := IsLogResolution.geometricGenericFibre hres hproj fη hfη₁ hfη₂ ι hιrange ι' hι'a
    fY hfY₁ hfY₂
  obtain ⟨hlogY, hfYproj⟩ := hlogY
  have hKY : Divisor.IsCanonicalDivisor
      (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ)) (n - b)
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) K)) :=
    MMP.Mori.Divisor.IsCanonicalDivisor.restrictAlong_geometricGenericFibre hX hU hπ hπs ι hι
      hUdim hK
  haveI : Surjective f := by
    refine ⟨?_⟩
    have hcl : IsClosed (Set.range f) := (f.isClosedMap).isClosed_range
    have hd : Dense (Set.range f) := IsDominant.denseRange (f := f)
    rw [← Set.range_eq_univ] at *
    exact hd.closure_eq ▸ hcl.closure_eq.symm
  haveI : Surjective (f ≫ π) := inferInstance
  have hKY' : Divisor.IsCanonicalDivisor
      (pullback.snd _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ Spec (.of ℂ)) (n - b)
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong ((f ≫ π).fiberι (genericPoint U)) K')) :=
    MMP.Mori.Divisor.IsCanonicalDivisor.restrictAlong_geometricGenericFibre hX'proj hU hfπproj
      (by rw [Category.assoc, hπs]) ι' hι' hUdim hK'
  obtain ⟨-, hY'var', -, hfYpr, hfYbir, -⟩ := id hlogY
  haveI := hfYpr
  have hYn : IsNormalVariety ℂ
      (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ)) := hlogY.1.isNormalVariety
  have hY'n : IsNormalVariety ℂ (fY ≫ (pullback.snd _ _ : π.geometricGenericFibre ι ⟶
      Spec (.of ℂ))) := ⟨hY'var', inferInstance⟩
  have hcomm : fY ≫ pullback.fst _ _ ≫ π.fiberι (genericPoint U) =
      pullback.fst _ _ ≫ (f ≫ π).fiberι (genericPoint U) ≫ f := by
    rw [← Category.assoc, hfY₁, Category.assoc, hfη₁]
  have hKΔY : IsCartierCombination (Divisor.toRDivisor (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) K)) +
      DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) Δ)) := by
    rw [← DivisorWithCoeffs.restrictAlong_restrictAlong_toRDivisor_add (π.fiberι (genericPoint U))
      (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)) K Δ]
    exact isCartierCombination_restrictAlong_restrictAlong (π.fiberι (genericPoint U))
      (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
      (fun L hL => (MMP.Mori.Divisor.IsCartier.restrictAlong_geometricGenericFibre π ι hιrange
        hL).1) hKΔ
  have hΓY := IsRCartierPullback.restrictAlong_geometricGenericFibre π f ι ι' hιrange hι'range
    fY hcomm hΓ
  rw [DivisorWithCoeffs.restrictAlong_restrictAlong_toRDivisor_add (π.fiberι (genericPoint U))
      (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)) K Δ,
    DivisorWithCoeffs.restrictAlong_restrictAlong_toRDivisor_add ((f ≫ π).fiberι (genericPoint U))
      (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))
      K' Γ] at hΓY
  have hpushY := transformDivisor_restrict_geom hXn π f hX'n hfbir hfieldK hfieldK' ι ι' hι hι'
    fY hYn hY'n hfYbir hcomm K'
  rw [hpush] at hpushY
  have hlt : ∀ P : Mori.PrimeDivisor ((f ≫ π).geometricGenericFibre ι'),
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong ((f ≫ π).fiberι (genericPoint U)) Γ)).coeff P < 1 := by
    intro P
    rw [DivisorWithCoeffs.coeff_restrictAlong]
    split_ifs
    · rw [DivisorWithCoeffs.coeff_restrictAlong]
      split_ifs
      · exact hΓlt _
      · exact zero_lt_one
    · exact zero_lt_one
  haveI : CompactSpace (π.geometricGenericFibre ι) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of ℂ))
  refine hlogY.isKawamataLogTerminal_of_forall_coeff_lt_one hKY hKΔY (K_Y := _)
    (by rw [hfY₂]; exact hKY') hpushY hΓY hlt

end MMP.Flips
