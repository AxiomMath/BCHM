module
public import MMP.AlgebraicGeometry.MMP.Contraction.PicardNumberOneDescent
public import MMP.AlgebraicGeometry.Divisor.Birational.SmallContractionTransport
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepTargetNormalProjective
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.MMP.Contraction.RayContractionExtremal
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep

/-!
# Descent of a divisor trivial on the extremal ray of a step of the minimal model program

Let `φ : X ⤏ Y` be a step of the minimal model program for `K_X + Δ` over `U` (`BCHM.IsMMPStep`),
with extremal ray `R`, contraction `f : X ⟶ Z` and `f_Y : Y ⟶ Z`, and suppose that `(X, Δ₀)` is
Kawamata log terminal for some `ℝ`-divisor `Δ₀`. If `G` is an `ℝ`-Cartier divisor on `X` with
`G · R = 0`, then `G` descends to `Z` up to a real combination of principal divisors, compatibly
with `φ`: there are an `ℝ`-Cartier divisor `G_Z` on `Z`, reals `cᵢ` and rational functions `ψᵢ`
with `G = f^*G_Z + ∑ᵢ cᵢ div_X(ψᵢ)` and `φ_*G = f_Y^*G_Z + ∑ᵢ cᵢ div_Y(ψᵢ)`.

Every curve contracted by `f` has its class in `R`, so `G` is numerically `f`-trivial; as
`ρ(X/Z) = 1` and `-(K_X + Δ)` is `f`-ample, `G` descends
(`Flips.IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor`). For a
divisorial step `φ_*f^* = id` on `ℝ`-Cartier divisors of `Z ≅ Y`; for a flip the formula is
transported across the flip
(`Flips.IsModificationOf.transformDivisor_add_sum_smul_principalDivisor`).

## Main results

* `BCHM.IsMMPStep.exists_isRCartierPullback_add_sum_smul_principalDivisor`

## Implementation notes

The condition `G · R = 0` is given, as in `BCHM.IsMMPStep` and `BCHM.MMPWithScaling`, by a
presentation `G = ∑ⱼ rⱼ Lⱼ` by Cartier divisors with `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) = 0` for every `u ∈ R`;
the presentation also makes `G` `ℝ`-Cartier. The Kawamata log terminal pair `(X, Δ₀)` is taken with
the canonical divisor `K` of `BCHM.IsMMPStep`.

The rational functions `ψᵢ ∈ k(X)^×` are read on `Y` through the birational identifications
`k(X) ≅ k(Z) ≅ k(Y)` given by `f` and `f_Y`: each `ψᵢ` comes with a unit `χᵢ` of `k(Z)` with
`ψᵢ = f^*χᵢ`, and its counterpart on `Y` is `f_Y^*χᵢ` (`Mori.pullbackRationalFunction`). The
pull-backs `f^*G_Z` and `f_Y^*G_Z` are `Flips.IsRCartierPullback`, which carries a presentation of
`G_Z` by Cartier divisors, so `G_Z` is `ℝ`-Cartier.

The varieties are projective over an algebraically closed field `k` of characteristic zero, as in
`Flips.IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor`; [BCHM]
works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- A curve contracted by `f` is contracted by every composite `f ≫ h`. -/
private theorem isContractedBy_comp_aux {k : Type} [Field k] {X Z U : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {C : ProperCurve sX} {f : X ⟶ Z} (h : Z ⟶ U)
    (hC : C.IsContractedBy f) : C.IsContractedBy (f ≫ h) := fun x hx => by
  simp only [Scheme.Hom.comp_base, TopCat.comp_app, hC x hx]

/-- The degree of the class of a contracted curve. -/
private theorem degree_relativeClass_aux {k : Type} [Field k] {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (C : ProperCurve sX)
    (hC : C.IsContractedBy f) :
    RelativeNumericalCurveClasses.degree sX f L (C.relativeClass f hC) = C.degree k L := by
  rw [ProperCurve.relativeClass, RelativeNumericalCurveClasses.degree_relativeNumericalClass]
  exact OneCycle.degree_cycle ℝ L C

/-- A divisor of degree zero against the ray `R` is numerically trivial over the contraction of
`R`. -/
private theorem isNumericallyTrivialOver_of_degree_eq_zero {k : Type} [Field k]
    {X U Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [QuasiCompact sX] {π : X ⟶ U}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U}
    (hf : IsContractionOfExtremalRay k sX sU sZ π R f πZ) {G : RDivisor X}
    (hG : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      G = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R,
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) = 0) :
    IsNumericallyTrivialOver k sX f G := by
  classical
  obtain ⟨m, r, L, hL, hGeq, hdeg⟩ := hG
  refine ⟨⟨m, r, L, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hGeq⟩,
    ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ?_⟩
  intro C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂
  have hCπ : C.IsContractedBy π := hf.comp_eq ▸ isContractedBy_comp_aux πZ hC
  have hCR := (hf.isContractedBy_iff C hCπ).1 hC
  have h0 := hdeg _ hCR
  choose d hd using fun j => exists_isCartierIntersectionNumber (k := k) (sX := sX) C (L j) (hL j)
  have hx : IsRIntersectionNumber k sX G r L C (∑ j, r j * d j) := ⟨hL, d, hGeq, hd, rfl⟩
  have e1 := (IsRIntersectionNumber.eq_and_linear k sX C).1 G r L r₁ L₁ _ _ hx h₁
  have h00 : IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
      C 0 := ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have e2 := (IsRIntersectionNumber.eq_and_linear k sX C).1 0 Fin.elim0 Fin.elim0 r₂ L₂ _ _
    h00 h₂
  rw [← e1, ← e2]
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  haveI := (hL j).isInvertibleModule_divisorialSheaf
  rw [degree_relativeClass_aux (k := k) _ C hCπ, (hd j).eq_degreeOn,
    ProperCurve.degree_divisorialSheaf]

/-- If `φ` composed with an isomorphism `g` is the rational map of `f`, then `φ` is the rational
map of `f ≫ g⁻¹`. -/
private theorem eq_toRationalMap_of_compHom_eq {X Y Z : Scheme.{0}} (φ : X.RationalMap Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsIso g] (h : φ.compHom g = f.toRationalMap) :
    φ = (f ≫ inv g).toRationalMap := by
  have h1 : (φ.compHom g).compHom (inv g) = φ := by
    obtain ⟨φ, rfl⟩ := Scheme.PartialMap.toRationalMap_surjective φ
    rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
    congr 1
    ext <;> simp [Scheme.PartialMap.compHom]
  rw [← h1, h]
  rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.Hom.toPartialMap_compHom]

/-- The pull-back of a Cartier divisor is the pull-back of the corresponding `ℝ`-divisor. -/
private theorem isRCartierPullback_toRDivisor {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {B : Divisor X}
    (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ B.supp}
    {B' : Divisor Y} (h : B.IsPullback f hB B') :
    IsRCartierPullback f (Divisor.toRDivisor B) (Divisor.toRDivisor B') :=
  ⟨1, fun _ => 1, fun _ => B, fun _ => B', fun _ => hBc, by simp, fun _ => ⟨hB, h⟩, by simp⟩

end Aux

/-- Let `φ : X ⤏ Y` be a step of the minimal model program for `K + Δ` over `U` (`IsMMPStep`) with
extremal ray `R`, contraction `f : X ⟶ Z` and `f_Y : Y ⟶ Z`, and let `(X, Δ₀)` be Kawamata log
terminal. If `G = ∑ⱼ rⱼ Lⱼ` is an `ℝ`-Cartier divisor with `G · R = 0`, then there are an
`ℝ`-Cartier divisor `D` on `Z` with pull-backs `G_X = f^*D` and `G_Y = f_Y^*D`, reals `cᵢ` and
units `χᵢ` of `k(Z)`, with `ψᵢ = f^*χᵢ` and `ψYᵢ = f_Y^*χᵢ`, such that `G = G_X + ∑ᵢ cᵢ div_X(ψᵢ)`
and `φ_*G = G_Y + ∑ᵢ cᵢ div_Y(ψYᵢ)`. -/
@[mmp "lem_bcv_scaling_step_descent"]
public theorem IsMMPStep.exists_isRCartierPullback_add_sum_smul_principalDivisor
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X U Z Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (hφ : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) {G : RDivisor X}
    (hG : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      G = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R,
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) = 0) :
    ∃ (D : RDivisor Z) (GX : RDivisor X) (GY : RDivisor Y) (m : ℕ) (c : Fin m → ℝ)
      (χ : Fin m → (RationalFunctions Z)ˣ) (ψ : Fin m → (RationalFunctions X)ˣ)
      (ψY : Fin m → (RationalFunctions Y)ˣ),
      IsRCartierPullback f D GX ∧ IsRCartierPullback fY D GY ∧
        (∀ i, ∃ h, pullbackRationalFunction f (χ i) h = ψ i) ∧
        (∀ i, ∃ h, pullbackRationalFunction fY (χ i) h = ψY i) ∧
        G = GX + ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψ i)) ∧
        RationalMap.transformDivisor φ G =
          GY + ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψY i)) := by
  classical
  have hcont := hφ.isContractionOfExtremalRay
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  obtain ⟨hZn, hZp⟩ := hφ.isNormalVariety_and_isProjectiveVariety_target
  have hπ : IsProjectiveSetting k sX sU π :=
    ⟨inferInstance, inferInstance, hφ.isProjectiveVariety_source, hφ.isProjectiveVariety_base,
      hcont.comp_eq_source⟩
  have hex := hcont.isNegativeExtremalContraction hπ hφ.isLogCanonical hΔ₀ hφ.isNegative
  have hfs : f ≫ sZ = sX := by
    rw [← hcont.comp_eq_target, ← Category.assoc, hcont.comp_eq, hcont.comp_eq_source]
  have hπ' : IsProjectiveSetting k sX sZ f :=
    ⟨inferInstance, inferInstance, hφ.isProjectiveVariety_source, hZp, hfs⟩
  have hN := isNumericallyTrivialOver_of_degree_eq_zero hcont hG
  obtain ⟨D, GX, m, c, ψ, hGX, hGeq⟩ :=
    IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor hπ' hZn
      hex.isContraction hex.relativePicardNumber_eq_one hφ.isLogCanonical hΔ₀
      hex.isRelativelyAntiAmple hN
  haveI : IsIntegral Z := hZn.1.toIsIntegral
  haveI : IsIntegral Y := hφ.isNormalVariety.1.toIsIntegral
  rcases hφ.divisorial_or_flip with ⟨hdiv, hiso, hmod⟩ | hflip
  · have hbf : IsBirationalMorphism f :=
      hdiv.isBirationalContraction.surjective_and_isBirational.2
    haveI : IsDominant f := hbf.isDominant
    haveI : IsProper f := hdiv.isBirationalContraction.isProper
    haveI : IsDominant fY := inferInstance
    set h : X ⟶ Y := f ≫ inv fY with hh
    have hhf : h ≫ fY = f := by rw [hh, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hφ' : φ = h.toRationalMap := eq_toRationalMap_of_compHom_eq φ f fY hmod.2
    have hbh : IsBirationalMorphism h :=
      MMP.Fourfold.TerminalChainComparison.CommonModel.isBirationalMorphism_comp hbf
        (isBirationalMorphism_of_isIso _)
    haveI : IsDominant h := hbh.isDominant
    haveI : IsProper h := inferInstance
    have hhs : h ≫ sY = sX := by
      rw [hh, Category.assoc, ← hφ.comp_eq, IsIso.inv_hom_id_assoc, hfs]
    have hXY : IsNormalVariety k (h ≫ sY) := by rw [hhs]; exact hcont.isNormalVariety_source
    have hDc : IsCartierCombination D := by
      obtain ⟨m', r, L, L', hL, hD, -, -⟩ := hGX
      exact ⟨m', r, L, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hD⟩
    obtain ⟨GY, hGY, -⟩ := existsUnique_isRCartierPullback fY hDc
    have hGYc : IsCartierCombination GY := by
      obtain ⟨m', r, L, L', hL, hD, hpb, hGYeq⟩ := hGY
      exact ⟨m', r, L', fun j => (hpb j).choose_spec.isCartier (hL j),
        by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hGYeq⟩
    obtain ⟨GX', hGX', -⟩ := existsUnique_isRCartierPullback h hGYc
    have hGXeq : GX' = GX := by
      have := IsRCartierPullback.comp hGY hGX'
      rw [hhf] at this
      exact IsRCartierPullback.eq f this hGX
    have hGXh : IsRCartierPullback h GY GX := hGXeq ▸ hGX'
    have hχ : ∀ i, ∃ (χ : (RationalFunctions Z)ˣ)
        (h : ∀ Z' : irreducibleComponents X,
          f (componentGenericPoint X Z') ∉ (principalDivisor χ).supp),
        pullbackRationalFunction f χ h = ψ i :=
      fun i => MMP.Fourfold.exists_pullbackRationalFunction_eq hbf (ψ i)
    choose χ hχB hχψ using hχ
    have hψY : ∀ i, ∃ h', pullbackRationalFunction fY (χ i) h' =
        pullbackRationalFunction fY (χ i)
          (map_componentGenericPoint_notMem_supp_of_isDominant fY _) := fun i => ⟨_, rfl⟩
    have hprinc : ∀ i, RationalMap.transformDivisor (X := X) h.toRationalMap
        (Divisor.toRDivisor (principalDivisor (ψ i))) =
        Divisor.toRDivisor (principalDivisor (pullbackRationalFunction fY (χ i)
          (map_componentGenericPoint_notMem_supp_of_isDominant fY _))) := by
      intro i
      have p1 := isRCartierPullback_toRDivisor
        (Divisor.isCartier_principalDivisor (pullbackRationalFunction fY (χ i)
          (map_componentGenericPoint_notMem_supp_of_isDominant fY _)))
        (Divisor.isPullback_principalDivisor (f := h) (pullbackRationalFunction fY (χ i)
          (map_componentGenericPoint_notMem_supp_of_isDominant fY _))
          (map_componentGenericPoint_notMem_supp_of_isDominant h _))
      have p2 := isRCartierPullback_toRDivisor (Divisor.isCartier_principalDivisor (χ i))
        (Divisor.isPullback_principalDivisor (f := fY) (χ i)
          (map_componentGenericPoint_notMem_supp_of_isDominant fY _))
      have pc := IsRCartierPullback.comp p2 p1
      rw [hhf] at pc
      have p0 := isRCartierPullback_toRDivisor (Divisor.isCartier_principalDivisor (χ i))
        (Divisor.isPullback_principalDivisor (f := f) (χ i) (hχB i))
      rw [hχψ i] at p0
      have := IsRCartierPullback.eq f pc p0
      rw [← this]
      exact MMP.Flips.transformDivisor_of_isRCartierPullback hφ.isNormalVariety hXY hbh p1
    refine ⟨D, GX, GY, m, c, χ, ψ, fun i => pullbackRationalFunction fY (χ i)
      (map_componentGenericPoint_notMem_supp_of_isDominant fY _), hGX, hGY,
      fun i => ⟨hχB i, hχψ i⟩, hψY, hGeq, ?_⟩
    rw [hφ', hGeq, map_add, map_sum,
      MMP.Flips.transformDivisor_of_isRCartierPullback hφ.isNormalVariety hXY hbh hGXh]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ (a : ℝ) (D' : RDivisor X),
        RationalMap.transformDivisor (X := X) h.toRationalMap (a • D') =
          a • RationalMap.transformDivisor (X := X) h.toRationalMap D' := fun a D' =>
      (RationalMap.transformDivisorₗ ℝ h.toRationalMap).map_smul a D'
    rw [hs, hprinc i]
  · have hf := hflip.isFlip.isSmall_source
    have hfY := hflip.isFlip.isSmall
    have hmod := hflip.isFlip.isModificationOf
    have hbf : IsBirationalMorphism f := hf.surjective_and_isBirational.2
    have hbfY : IsBirationalMorphism fY := hfY.surjective_and_isBirational.2
    haveI : IsDominant fY := hbfY.isDominant
    haveI : IsDominant f := hbf.isDominant
    have hχ : ∀ i, ∃ (χ : (RationalFunctions Z)ˣ)
        (h : ∀ Z' : irreducibleComponents X,
          f (componentGenericPoint X Z') ∉ (principalDivisor χ).supp),
        pullbackRationalFunction f χ h = ψ i :=
      fun i => MMP.Fourfold.exists_pullbackRationalFunction_eq hbf (ψ i)
    choose χ hχB hχψ using hχ
    have hDc : IsCartierCombination D := by
      obtain ⟨m', r, L, L', hL, hD, -, -⟩ := hGX
      exact ⟨m', r, L, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hD⟩
    obtain ⟨GY, hGY, -⟩ := existsUnique_isRCartierPullback fY hDc
    have hψY : ∀ i, ∃ h, pullbackRationalFunction fY (χ i) h =
        pullbackRationalFunction fY (χ i)
          (map_componentGenericPoint_notMem_supp_of_isDominant fY _) := fun i => ⟨_, rfl⟩
    refine ⟨D, GX, GY, m, c, χ, ψ, fun i => pullbackRationalFunction fY (χ i)
      (map_componentGenericPoint_notMem_supp_of_isDominant fY _), hGX, hGY,
      fun i => ⟨hχB i, hχψ i⟩, hψY, hGeq, ?_⟩
    rw [hGeq]
    exact IsModificationOf.transformDivisor_add_sum_smul_principalDivisor hf hfY hmod hGX hGY
      Finset.univ c χ ψ _ (fun i => ⟨hχB i, hχψ i⟩) hψY

end MMP.BCHM
