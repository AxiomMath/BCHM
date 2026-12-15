module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.SmoothProperDivisorOver
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.OrderAlongDivisorOver
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IdealSheafOrder
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.LogDiscrepancySmooth
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Resolution.SncComplementResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalImagePushforward
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Positivity.RelativeEffectiveAdjoint
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres
public import MMP.AlgebraicGeometry.Singularities.DivisorOverValuationIso
public import MMP.AlgebraicGeometry.Divisor.OrderFieldExtension
public import MMP.AlgebraicGeometry.Divisor.PullbackOrder

/-!
# The valuative bound for multiplier ideals

Let `X` be a smooth variety over a field `k` of characteristic zero, `D` an `ℝ`-divisor on `X`
and `E = (Y, φ, E)` a divisor over `X` with `Y` smooth and `φ` proper birational. Then the order
of the multiplier ideal `𝒥(X, D)` along `E` satisfies
`ord_E(𝒥(X, D)) ≥ ⌊ord_E(D)⌋ - a(E, X, 0) + 1`.

## Main results

* `Flips.SmoothProperDivisorOver.floor_ord_sub_add_one_le_ordIdealSheaf`: the valuative bound.

## Implementation notes

* The multiplier ideal is recorded, as in `Intersection.IsMultiplierIdeal`, by its sections
  `J U ⊆ K(X)` over the opens `U` of `X`, and `D` by an `ℝ`-Cartier divisor `Dc` with Weil
  `ℝ`-divisor `D`. Its order along `E` is the order `Mori.DivisorOver.ordIdealSheaf` of an ideal
  sheaf `I` of `X` whose ideals on the non-empty affine opens are the sections of `J`; for
  effective `D` such an `I` exists by `Intersection.IsMultiplierIdealOn.exists_idealSheafData`,
  and it is unique.
* [Lazarsfeld2004] assumes `D` effective. The bound holds for every `ℝ`-divisor `D` whose
  multiplier ideal is an ideal sheaf `I` as above, so effectivity is not assumed.
* The log discrepancy `a = a(E, X, 0)` is given by the predicate `Intersection.IsLogDiscrepancy`
  for the forms of degree `n = dim X`. The order `ord_E(𝒥(X, D))` lies in `ℤ ∪ {+∞}` and the
  bound is a real number, so the comparison is made in `WithTop ℝ`.
* [Lazarsfeld2004] works over `ℂ`; here `k` is any field of characteristic zero, where log
  resolutions and common resolutions exist and multiplier ideals do not depend on the log
  resolution.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], §9.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace Proof_lem_ami_valuative_bound

open MMP.Intersection

/-! ### Transfer of a prime divisor along a proper birational morphism -/

/-- The restriction of `μ` over a biregular open is an open immersion on the preimage. -/
private theorem isOpenImmersion_preimage_ι_comp {X' X : Scheme.{u}} (μ : X' ⟶ X) (W : X.Opens)
    [IsIso (μ ∣_ W)] : IsOpenImmersion ((μ ⁻¹ᵁ W).ι ≫ μ) := by
  rw [← morphismRestrict_ι]
  infer_instance

/-- A morphism is surjective onto its biregular open. -/
private theorem exists_eq_of_isIso_morphismRestrict {X' X : Scheme.{u}} (μ : X' ⟶ X)
    (W : X.Opens) [IsIso (μ ∣_ W)] {y : X} (hy : y ∈ W) :
    ∃ a : X', a ∈ μ ⁻¹ᵁ W ∧ μ a = y := by
  let y' : W.toScheme := ⟨y, hy⟩
  have hb : (μ ∣_ W) (inv (μ ∣_ W) y') = y' := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  refine ⟨(μ ⁻¹ᵁ W).ι (inv (μ ∣_ W) y'), (inv (μ ∣_ W) y').2, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hb]
  rfl

/-- The stalk map of `μ` is an isomorphism at the points over a biregular open. -/
private theorem isIso_stalkMap_of_mem_preimage {X' X : Scheme.{u}} (μ : X' ⟶ X)
    (W : X.Opens) [IsIso (μ ∣_ W)] {x : X'} (hx : x ∈ μ ⁻¹ᵁ W) : IsIso (μ.stalkMap x) := by
  have := isOpenImmersion_preimage_ι_comp μ W
  let x' : (μ ⁻¹ᵁ W).toScheme := ⟨x, hx⟩
  have h3 : IsIso (((μ ⁻¹ᵁ W).ι ≫ μ).stalkMap x') :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap _ x'
  rw [Scheme.Hom.stalkMap_comp] at h3
  have h5 : IsIso ((μ ⁻¹ᵁ W).ι.stalkMap x') :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap _ x'
  have h4 : IsIso (μ.stalkMap ((μ ⁻¹ᵁ W).ι x')) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((μ ⁻¹ᵁ W).ι.stalkMap x') h5 h3
  exact h4

/-- The strict transform of a prime divisor through a biregular open. -/
private theorem exists_primeDivisor_genericPoint_of_isIso_morphismRestrict {X' X : Scheme.{u}}
    (μ : X' ⟶ X) (W : X.Opens) [IsIso (μ ∣_ W)] (Γ : MMP.Mori.PrimeDivisor X)
    (hΓ : Γ.genericPoint ∈ W) :
    ∃ Γ' : MMP.Mori.PrimeDivisor X', Γ'.genericPoint ∈ μ ⁻¹ᵁ W ∧
      μ Γ'.genericPoint = Γ.genericPoint := by
  obtain ⟨a, haW, hμa⟩ := exists_eq_of_isIso_morphismRestrict μ W hΓ
  have := isOpenImmersion_preimage_ι_comp μ W
  let x : (μ ⁻¹ᵁ W).toScheme := ⟨a, haW⟩
  have hcoh : Order.coheight a = 1 := by
    have h1 := coheight_eq_of_isOpenImmersion (x := x) ((μ ⁻¹ᵁ W).ι ≫ μ)
    have h2 := coheight_eq_of_isOpenImmersion (x := x) (μ ⁻¹ᵁ W).ι
    change Order.coheight (μ a) = _ at h1
    change Order.coheight a = _ at h2
    rw [h2, ← h1, hμa]
    exact Γ.coheight_genericPoint
  have hg := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne a hcoh
  refine ⟨.ofCoheightOne a hcoh, ?_, ?_⟩
  · change (AlgebraicGeometry.PrimeDivisor.ofCoheightOne a hcoh).genericPoint ∈ _
    rw [hg]
    exact haW
  · change μ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne a hcoh).genericPoint = _
    rw [hg]
    exact hμa

/-- A stalk isomorphism preserves irreducible elements. -/
private theorem irreducible_stalkMap_stalkSpecializes {X' X : Scheme.{u}} (μ : X' ⟶ X) (a : X')
    [IsIso (μ.stalkMap a)] (y : X) (hy : μ a = y) (hsp : μ a ⤳ y)
    (t : X.presheaf.stalk y) (ht : Irreducible t) :
    Irreducible ((μ.stalkMap a).hom ((X.presheaf.stalkSpecializes hsp).hom t)) := by
  subst hy
  have h1 : (X.presheaf.stalkSpecializes hsp) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  rw [h1]
  let e := (asIso (μ.stalkMap a)).commRingCatIsoToRingEquiv
  have : (μ.stalkMap a).hom ((𝟙 _ : X.presheaf.stalk (μ a) ⟶ _).hom t) = e t := rfl
  rw [this]
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr ht

/-- Orders along a prime divisor over a biregular open are computed on the target. -/
private theorem ord_functionFieldMap_of_mem_preimage {X' X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] (μ : X' ⟶ X) [IsDominant μ] (W : X.Opens) [IsIso (μ ∣_ W)]
    (P : MMP.Mori.PrimeDivisor X') (hP : P.genericPoint ∈ μ ⁻¹ᵁ W)
    (Q : MMP.Mori.PrimeDivisor X) (hQ : Q.genericPoint = μ P.genericPoint)
    (g : X.functionField) :
    X'.ord (functionFieldMap μ g) P.genericPoint = X.ord g Q.genericPoint := by
  have := isIso_stalkMap_of_mem_preimage μ W hP
  have hsp : μ P.genericPoint ⤳ Q.genericPoint := hQ ▸ specializes_rfl
  exact μ.ord_functionFieldMap_of_irreducible P Q hsp
    (fun t ht => irreducible_stalkMap_stalkSpecializes μ _ _ hQ.symm hsp t ht) g

/-- **Transfer of a prime divisor.** A proper birational morphism `g : V ⟶ Y` onto a normal
scheme is an isomorphism near the generic point of a prime divisor `P` of `Y`; the prime divisor
`P'` of `V` through the corresponding point has the same orders on `K(Y)`. -/
private theorem exists_primeDivisor_transfer {V Y : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]
    [IsNormal V] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (g : V ⟶ Y) [IsProper g]
    [IsDominant g] (hg : MMP.Mori.IsBirationalMorphism g) (P : MMP.Mori.PrimeDivisor Y) :
    ∃ P' : MMP.Mori.PrimeDivisor V, g P'.genericPoint = P.genericPoint ∧
      IsIso (g.stalkMap P'.genericPoint) ∧
      ∀ t : Y.functionField,
        V.ord (functionFieldMap g t) P'.genericPoint = Y.ord t P.genericPoint := by
  have hξ := MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal g hg
    P.coheight_genericPoint.le
  haveI : IsIso (g ∣_ MMP.Mori.biregularLocus g) := MMP.Mori.isBiregular_biregularLocus g
  obtain ⟨P', hW, hP'⟩ := exists_primeDivisor_genericPoint_of_isIso_morphismRestrict g
    (MMP.Mori.biregularLocus g) P hξ
  exact ⟨P', hP', isIso_stalkMap_of_mem_preimage g _ hW, fun t =>
    ord_functionFieldMap_of_mem_preimage g _ P' hW P hP'.symm t⟩

/-! ### Pull-backs of Cartier divisors and their Weil divisors -/

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant_vb {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

section Pullback

variable {X Y : Scheme.{u}}

/-- Pull-back of Cartier divisors is additive: `f^*(D₁ + D₂) = f^*D₁ + f^*D₂`. -/
private theorem isPullback_add_vb {f : Y ⟶ X} {D₁ D₂ : X.CartierDivisor}
    {D₁' D₂' : Y.CartierDivisor} (h₁ : IsPullback f D₁ D₁') (h₂ : IsPullback f D₂ D₂')
    (hc : PullbackCondition f (D₁ + D₂)) : IsPullback f (D₁ + D₂) (D₁' + D₂') := by
  refine ⟨hc, fun y => ?_⟩
  obtain ⟨a₁, b₁, ⟨g₁, hg₁, hab₁⟩, ha₁, hb₁, g₁', hg₁', h₁'⟩ := h₁.2 y
  obtain ⟨a₂, b₂, ⟨g₂, hg₂, hab₂⟩, ha₂, hb₂, g₂', hg₂', h₂'⟩ := h₂.2 y
  refine ⟨a₁ * a₂, b₁ * b₂, ⟨g₁ * g₂, hg₁.add hg₂, hab₁.mul hab₂⟩, ?_, ?_,
    g₁' * g₂', hg₁'.add hg₂', ?_⟩
  · rw [map_mul]; exact mul_mem ha₁ ha₂
  · rw [map_mul]; exact mul_mem hb₁ hb₂
  · rw [map_mul, map_mul]; exact h₁'.mul h₂'

/-- The pull-back `f^* : Div(X) → Div(Y)` along a morphism of locally Noetherian schemes
satisfying the pull-back condition for every divisor. -/
private noncomputable def pullbackHom_vb [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) :
    X.CartierDivisor →+ Y.CartierDivisor :=
  AddMonoidHom.mk' (fun A => (exists_isPullback (hf A)).choose) fun A B =>
    (exists_isPullback (hf (A + B))).choose_spec.unique
      (isPullback_add_vb (exists_isPullback (hf A)).choose_spec
        (exists_isPullback (hf B)).choose_spec (hf _))

private theorem isPullback_pullbackHom_vb [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) (A : X.CartierDivisor) :
    IsPullback f A (pullbackHom_vb f hf A) :=
  (exists_isPullback (hf A)).choose_spec

/-- The pull-back `f^* : Div_ℝ(X) → Div_ℝ(Y)` of `ℝ`-divisors, `pullbackHom` tensored with `ℝ`. -/
private noncomputable def rPullback_vb [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) :
    RCartierDivisor X →ₗ[ℤ] RCartierDivisor Y :=
  LinearMap.rTensor ℝ (pullbackHom_vb f hf).toIntLinearMap

private theorem rPullback_sum_vb [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) {m : ℕ} (c : Fin m → ℝ)
    (A : Fin m → X.CartierDivisor) :
    rPullback_vb f hf (∑ i, A i ⊗ₜ c i) = ∑ i, pullbackHom_vb f hf (A i) ⊗ₜ c i :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => LinearMap.rTensor_tmul _ _ _ _)

/-- A Weil divisor of a pull-back of `D` relative to any representation is a Weil divisor of
`rPullback f hf D`. -/
private theorem isWeilRDivisorOf_rPullback_vb [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {f : Y ⟶ X} (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) {D : RCartierDivisor X}
    {F : MMP.Mori.RDivisor Y} (h : IsWeilPullback f D F) :
    IsWeilRDivisorOf (rPullback_vb f hf D) F := by
  obtain ⟨m, c, A, D', ⟨hrep, -, A', hrep', hA'⟩, hD'⟩ := h
  have : D' = rPullback_vb f hf D := by
    unfold CartierDivisorWithCoeffs.IsRepresentation at hrep hrep'
    rw [hrep', hrep, rPullback_sum_vb]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(hA' i).unique (isPullback_pullbackHom_vb f hf (A i))]
  rwa [← this]

/-- The Weil divisor of the pull-back of an `ℝ`-divisor along a dominant morphism is unique. -/
private theorem isWeilPullback_unique_vb {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y] (f : Y ⟶ X) [IsDominant f] {D : RCartierDivisor X}
    {F F' : MMP.Mori.RDivisor Y} (h : IsWeilPullback f D F) (h' : IsWeilPullback f D F') :
    F = F' :=
  (isWeilRDivisorOf_rPullback_vb (pullbackCondition_of_isDominant_vb f) h).unique
    (isWeilRDivisorOf_rPullback_vb (pullbackCondition_of_isDominant_vb f) h')

end Pullback

/-! ### Existence of relative canonical divisors -/

section RelativeCanonical

variable {X : Scheme.{u}} {L M : X.Modules}

/-- Two trivializations of `L` and `M` near `p` represent a homomorphism `φ : L ⟶ M` by
functions whose germs at `p` differ by a unit of `𝒪_{X,p}`. -/
private theorem exists_germ_eq_mul_units_vb (φ : L ⟶ M) {U U' : X.Opens} {e : Γ(L, U)}
    {e' : Γ(M, U)} {f : Γ(L, U')} {f' : Γ(M, U')}
    (he : IsTrivializingGenerator L U e) (he' : IsTrivializingGenerator M U e')
    (hf : IsTrivializingGenerator L U' f) (hf' : IsTrivializingGenerator M U' f')
    {r : Γ(X, U)} {s : Γ(X, U')} (hr : φ.app U e = r • e') (hs : φ.app U' f = s • f')
    {p : X} (hp : p ∈ U) (hp' : p ∈ U') :
    ∃ w : (X.presheaf.stalk p)ˣ, X.presheaf.germ U' p hp' s = X.presheaf.germ U p hp r * w := by
  let W : X.Opens := U ⊓ U'
  have hpW : p ∈ W := ⟨hp, hp'⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ U' := homOfLE inf_le_right
  have heW := he.res (inf_le_left : W ≤ U)
  have he'W := he'.res (inf_le_left : W ≤ U)
  have hfW := hf.res (inf_le_right : W ≤ U')
  have hf'W := hf'.res (inf_le_right : W ≤ U')
  obtain ⟨a, ha⟩ := heW.bijective.2 (L.presheaf.map j.op f)
  obtain ⟨b, hb⟩ := hfW.bijective.2 (L.presheaf.map i.op e)
  obtain ⟨a', ha'⟩ := he'W.bijective.2 (M.presheaf.map j.op f')
  obtain ⟨b', hb'⟩ := hf'W.bijective.2 (M.presheaf.map i.op e')
  simp only at ha hb ha' hb'
  have hab' : a' * b' = 1 := by
    apply hf'W.bijective.1
    simp only
    rw [← smul_smul, hb', ha', one_smul]
  have hab : b * a = 1 := by
    apply heW.bijective.1
    simp only
    rw [← smul_smul, ha, hb, one_smul]
  have hnat : ∀ {Y Z : X.Opens} (k : Y ⟶ Z) (m : Γ(L, Z)),
      φ.app Y (L.presheaf.map k.op m) = M.presheaf.map k.op (φ.app Z m) := fun k m =>
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality k.op) m
  have key : a * X.presheaf.map i.op r = X.presheaf.map j.op s * a' := by
    apply he'W.bijective.1
    simp only
    rw [← smul_smul, ← smul_smul, ha', ← Scheme.Modules.map_smul, ← Scheme.Modules.map_smul,
      ← hr, ← hs, ← hnat, ← hnat, ← Scheme.Modules.Hom.app_smul, ha]
  have hu : IsUnit (X.presheaf.germ W p hpW (a * b')) := by
    refine IsUnit.of_mul_eq_one (X.presheaf.germ W p hpW (b * a')) ?_
    rw [← map_mul, show a * b' * (b * a') = (b * a) * (a' * b') by ring, hab, hab', mul_one,
      map_one]
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, ← TopCat.Presheaf.germ_res_apply X.presheaf j p hpW,
    ← TopCat.Presheaf.germ_res_apply X.presheaf i p hpW, ← map_mul]
  congr 1
  calc X.presheaf.map j.op s = X.presheaf.map j.op s * (a' * b') := by rw [hab', mul_one]
    _ = _ := by rw [← mul_assoc, ← key]; ring

/-- A homomorphism `φ` of line bundles is represented near every point by a function. -/
private theorem exists_isTrivializingGenerator_app_eq_smul_vb
    [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule X M] (φ : L ⟶ M) (x : X) :
    ∃ (U : X.Opens) (e : Γ(L, U)) (e' : Γ(M, U)) (r : Γ(X, U)), x ∈ U ∧
      IsTrivializingGenerator L U e ∧ IsTrivializingGenerator M U e' ∧ φ.app U e = r • e' := by
  obtain ⟨U₁, -, e₁, hx₁, he₁⟩ := exists_isTrivializingGenerator L (V := ⊤) (x := x) trivial
  obtain ⟨U, hU, e', hx, he'⟩ := exists_isTrivializingGenerator M hx₁
  obtain ⟨r, hr⟩ := he'.bijective.2 (φ.app U (L.presheaf.map (homOfLE hU).op e₁))
  exact ⟨U, _, e', r, hx, he₁.res hU, he', hr.symm⟩

/-- The divisor of a regular homomorphism of line bundles exists: a regular `φ : L ⟶ M`
between invertible modules on a locally Noetherian scheme has a divisor `div(φ)`. -/
private theorem exists_isDivisorOfHom_vb [IsLocallyNoetherian X]
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M] {φ : L ⟶ M}
    (hφ : IsRegularHom φ) : ∃ D : X.CartierDivisor, IsDivisorOfHom φ D := by
  have hunit : ∀ (U : X.Opens) (e : Γ(L, U)) (e' : Γ(M, U)), IsTrivializingGenerator L U e →
      IsTrivializingGenerator M U e' → ∀ r : Γ(X, U), φ.app U e = r • e' →
        IsUnit (toTotalQuotient U r) := fun U e e' he he' r hr =>
    isUnit_toTotalQuotientSheaf_app X.sheaf U r (hφ U e e' he he' r hr)
  choose U e e' r hx he he' hr using exists_isTrivializingGenerator_app_eq_smul_vb φ
  have hu := fun x => hunit (U x) (e x) (e' x) (he x) (he' x) (r x) (hr x)
  obtain ⟨D, hD⟩ := exists_isLocalEquationOn_of_germ_eq_mul U
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
    (fun x => (hu x).unit) (fun i j p hi hj => by
      obtain ⟨w, hw⟩ := exists_germ_eq_mul_units_vb φ (he i) (he' i) (he j) (he' j) (hr i) (hr j)
        hi hj
      refine ⟨w, ?_⟩
      simp only [IsUnit.unit_spec, germ_toTotalQuotient, hw, map_mul])
  refine ⟨D, hφ, fun x => ⟨U x, hx x, r x, hu x, hD x⟩, fun V f f' hf hf' s hs => ?_⟩
  have hsu := hunit V f f' hf hf' s hs
  refine ⟨hsu, isLocalEquationOn_of_forall_isLocalEquationAt fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := exists_germ_eq_mul_units_vb φ (he p) (he' p) hf hf' (hr p) hs (hx p) hp
  have := (show IsLocalEquationAt D p _ from ⟨U p, hx p, (hu p).unit, hD p, rfl⟩).mul_units w
  simpa only [IsUnit.unit_spec, germ_toTotalQuotient, hw, map_mul] using this

end RelativeCanonical

/-- An integral scheme locally of finite type over a field has finite Krull dimension. -/
private theorem exists_topologicalKrullDim_eq_vb {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsIntegral Y] [LocallyOfFiniteType f] :
    ∃ n : ℕ, topologicalKrullDim Y = n := by
  have h := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k f (genericPoint Y)
  rw [(genericPoint_spec Y).def,
    (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq] at h
  exact ⟨_, h⟩

/-- The relative canonical divisor `K_{V/X}` of a birational morphism of non-singular
varieties exists. -/
private theorem exists_isRelativeCanonicalDivisor_vb {k : Type u} [Field k] {X V : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral V] [MMP.Mori.IsVariety k sX]
    (hX : MMP.Mori.IsSmoothScheme sX) {g : V ⟶ X} [MMP.Mori.IsVariety k (g ≫ sX)]
    (hV : MMP.Mori.IsSmoothScheme (g ≫ sX)) (hg : MMP.Mori.IsBirationalMorphism g) :
    ∃ K : V.CartierDivisor, IsRelativeCanonicalDivisor sX g K := by
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (g ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : LocallyOfFinitePresentation (g ≫ sX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hX
  haveI : Smooth (g ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hV
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_vb (g ≫ sX)
  have hdX : topologicalKrullDim X = topologicalKrullDim V :=
    topologicalKrullDim_eq_of_isBirationalMorphism sX (g ≫ sX) hg
  have := smoothOfRelativeDimension_of_isVariety sX n (hdX.trans hn)
  have := smoothOfRelativeDimension_of_isVariety (g ≫ sX) n hn
  have hiX := Stacks.Discriminant.isInvertible_relativeDifferentialForms sX n
  haveI : Stacks.Ample.IsInvertibleModule V (Scheme.Hom.relativeDifferentialForms (g ≫ sX) n) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (g ≫ sX) n
  haveI : Stacks.Ample.IsInvertibleModule V ((Scheme.Modules.pullback g).obj
      (Scheme.Hom.relativeDifferentialForms sX n)) :=
    @Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback _ _
      g.toLRSHom.toShHom _ hiX
  have hreg := isRegularHom_jacobianSection sX hg n
  obtain ⟨K, hK⟩ := exists_isDivisorOfHom_vb hreg
  exact ⟨K, n, hn, Or.inl ⟨hreg, hK⟩⟩

/-! ### Auxiliary lemmas for the valuative bound -/

/-- Elements of the stalk of an ideal sheaf are fractions of sections of the ideal. -/
private theorem exists_mul_germ_eq_of_mem_stalk_vb {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (x : X) (hx : x ∈ (U : X.Opens)) (s : X.presheaf.stalk x)
    (hs : s ∈ IdealSheafData.stalk I x) :
    ∃ f u : Γ(X, (U : X.Opens)), f ∈ I.ideal U ∧
      IsUnit ((X.presheaf.germ (U : X.Opens) x hx).hom u) ∧
      s * (X.presheaf.germ (U : X.Opens) x hx).hom u =
        (X.presheaf.germ (U : X.Opens) x hx).hom f := by
  rw [IdealSheafData.stalk_eq_map_germ I x U hx] at hs
  have hloc := (U.2).isLocalization_stalk ⟨x, hx⟩
  letI : Algebra Γ(X, (U : X.Opens)) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : (U : X.Opens))
  haveI := hloc
  have hs' : s ∈ Ideal.map (algebraMap Γ(X, (U : X.Opens)) (X.presheaf.stalk x)) (I.ideal U) := by
    rw [TopCat.Presheaf.stalk_open_algebraMap (X := X.toTopCat) X.presheaf
      (U := (U : X.Opens)) ⟨x, hx⟩]
    exact hs
  obtain ⟨⟨⟨f, hf⟩, ⟨u, hu⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    ((U.2).primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x)).mp hs'
  refine ⟨f, u, hf, ?_, ?_⟩
  · have := IsLocalization.map_units (X.presheaf.stalk x)
      (⟨u, hu⟩ : ((U.2).primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
    rwa [TopCat.Presheaf.stalk_open_algebraMap (X := X.toTopCat) X.presheaf
      (U := (U : X.Opens)) ⟨x, hx⟩] at this
  · have := h
    simp only [TopCat.Presheaf.stalk_open_algebraMap (X := X.toTopCat) X.presheaf
      (U := (U : X.Opens)) ⟨x, hx⟩] at this
    exact this

/-- The order of an `ℝ`-divisor along a divisor over `X` is the coefficient of its pull-back. -/
private theorem ord_eq_coeff_of_isRCartierPullback_vb {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] (E : MMP.Mori.DivisorOver k sX)
    [IsLocallyNoetherian E.Y] [IsNormal E.Y]
    {D : MMP.Mori.RDivisor X} {G : MMP.Mori.RDivisor E.Y}
    (hG : MMP.Flips.IsRCartierPullback E.f D G) :
    E.ord D = G.coeff E.E := by
  classical
  haveI := E.isIntegral
  haveI := E.isDominant
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toLocallyOfFiniteType
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  have h : ∃ G : MMP.Mori.RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G := ⟨G, hG⟩
  unfold MMP.Mori.DivisorOver.ord
  rw [dif_pos h, MMP.Flips.IsRCartierPullback.eq E.f h.choose_spec hG]

/-- A composite of birational morphisms of irreducible schemes is birational. -/
private theorem isBirationalMorphism_comp_vb {V X' X : Scheme.{u}} [IrreducibleSpace V]
    [IrreducibleSpace X'] [IrreducibleSpace X] {g : V ⟶ X'} {μ : X' ⟶ X}
    (hg : MMP.Mori.IsBirationalMorphism g) (hμ : MMP.Mori.IsBirationalMorphism μ) :
    MMP.Mori.IsBirationalMorphism (g ≫ μ) := by
  have : Nonempty V := (IrreducibleSpace.isIrreducible_univ V).nonempty.to_subtype.map Subtype.val
  have : Nonempty X' :=
    (IrreducibleSpace.isIrreducible_univ X').nonempty.to_subtype.map Subtype.val
  obtain ⟨Wg, hWgne, hWg⟩ := MMP.Mori.IsBirationalMorphism.exists_isOpenImmersion hg
  obtain ⟨Wμ, hWμne, hWμ⟩ := MMP.Mori.IsBirationalMorphism.exists_isOpenImmersion hμ
  obtain ⟨x₀, hx₀⟩ := hWgne
  obtain ⟨y, ⟨w, rfl⟩, hy⟩ := nonempty_preirreducible_inter
    (Wg.ι ≫ g).isOpenEmbedding.isOpen_range Wμ.isOpen ⟨_, (⟨x₀, hx₀⟩ : Wg.toScheme), rfl⟩ hWμne
  let U : V.Opens := Wg ⊓ g ⁻¹ᵁ Wμ
  have hwU : w.1 ∈ U := ⟨w.2, hy⟩
  have hrange : Set.range (U.ι ≫ g) ⊆ Set.range Wμ.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2.2
  have hfac := IsOpenImmersion.lift_fac Wμ.ι (U.ι ≫ g) hrange
  have : IsOpenImmersion (IsOpenImmersion.lift Wμ.ι (U.ι ≫ g) hrange ≫ Wμ.ι) := by
    rw [hfac, ← Scheme.homOfLE_ι V (inf_le_left : U ≤ Wg), Category.assoc]
    infer_instance
  have : IsOpenImmersion (IsOpenImmersion.lift Wμ.ι (U.ι ≫ g) hrange) :=
    IsOpenImmersion.of_comp _ Wμ.ι
  have hU : IsOpenImmersion (U.ι ≫ g ≫ μ) := by
    rw [← Category.assoc, ← hfac, Category.assoc]
    infer_instance
  let V' : X.Opens := (U.ι ≫ g ≫ μ).opensRange
  have hle : U ≤ (g ≫ μ) ⁻¹ᵁ V' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE (g ≫ μ) U V' ⟨_, hwU⟩
    ⟨_, ⟨⟨w.1, hwU⟩, rfl⟩⟩ hle ?_
  have e : (g ≫ μ).resLE V' U hle = (U.ι ≫ g ≫ μ).isoOpensRange.hom := by
    rw [← cancel_mono V'.ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.isoOpensRange_hom_ι]
  rw [e]
  infer_instance

/-- The valuation of a prime divisor `P'` of `V`, regarded as a valuation of `K(X)` through
`h = g ≫ φ`, is that of a prime divisor `P` of `Y` when the orders of `P'` and `P` agree on
`K(Y)`. -/
private theorem valuationOver_eq_of_ord_eq_vb {X Y V : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian V] [IsNormal V]
    (φ : Y ⟶ X) (g : V ⟶ Y) (h : V ⟶ X) [IsDominant φ] [IsDominant g] [IsDominant h]
    (hh : g ≫ φ = h) (P : MMP.Mori.PrimeDivisor Y) (P' : MMP.Mori.PrimeDivisor V)
    (hord : ∀ t : Y.functionField,
      V.ord (functionFieldMap g t) P'.genericPoint = Y.ord t P.genericPoint) :
    P'.valuationOver h = P.valuationOver φ := by
  ext t
  rw [MMP.Mori.PrimeDivisor.valuationOver_apply, MMP.Mori.PrimeDivisor.valuationOver_apply]
  have hmap : functionFieldMap h t = functionFieldMap g (functionFieldMap φ t) := by
    subst hh
    exact (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply g φ t).symm
  rw [hmap]
  by_cases ht : functionFieldMap φ t = 0
  · rw [ht, map_zero, map_zero, map_zero]
  · have hg : functionFieldMap g (functionFieldMap φ t) ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ (functionFieldMap g).injective]
    rw [MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
      MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ht, hord]

/-- A divisor with simple normal crossing support jointly with another has simple normal
crossing support. -/
private theorem hasSNCSupport_of_joint_vb {X' X : Scheme.{u}}
    [IsLocallyNoetherian X'] {f : X' ⟶ X} {F : MMP.Mori.RDivisor X'} {E : MMP.Mori.Divisor X'}
    (hj : HasJointSNCSupport f ![F, MMP.Mori.Divisor.toRDivisor E]) : HasSNCSupport f F := by
  classical
  refine hj.reducedDivisorOf ?_
  rw [reducedUnion, support_reducedDivisorOf]
  exact Finset.subset_biUnion_of_mem
    (fun j => (![F, MMP.Mori.Divisor.toRDivisor E] j).support) (Finset.mem_univ 0)

end Proof_lem_ami_valuative_bound

namespace MMP.Flips.SmoothProperDivisorOver

open MMP.Intersection (RCartierDivisor IsWeilRDivisorOf IsMultiplierIdeal IsLogDiscrepancy)
open Proof_lem_ami_valuative_bound
open scoped TensorProduct

local notation "IsLogDiscrepancy" => MMP.Intersection.IsLogDiscrepancy

/-- Pull-backs compose: if `g₁ ≫ f = g₂ ≫ μ`, `B` pulls `A` back along `f`, `C` pulls `B` back
along `g₁`, and `A'` pulls `A` back along `μ`, then `C` pulls `A'` back along `g₂`. -/
public theorem isPullback_of_comp_eq_of_isPullback {X X' Y V : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X'] [IsIntegral V]
    [IsLocallyNoetherian V] {f : Y ⟶ X} {g₁ : V ⟶ Y}
    {g₂ : V ⟶ X'} {μ : X' ⟶ X} [IsDominant f] [IsDominant g₁] [IsDominant g₂]
    (hcomm : g₁ ≫ f = g₂ ≫ μ) {A : X.CartierDivisor} {A' : X'.CartierDivisor}
    {B : Y.CartierDivisor} {C : V.CartierDivisor} (hB : MMP.Intersection.IsPullback f A B)
    (hC : MMP.Intersection.IsPullback g₁ B C) (hA' : MMP.Intersection.IsPullback μ A A') :
    MMP.Intersection.IsPullback g₂ A' C := by
  obtain ⟨E₁, hE₁⟩ := MMP.Intersection.exists_isPullback
    (pullbackCondition_of_isDominant_vb (g₁ ≫ f) A)
  have h1 : E₁ = C := hB.comp_eq hC hE₁
  have hE₂ : MMP.Intersection.IsPullback (g₂ ≫ μ) A C := by
    rw [← hcomm, ← h1]
    exact hE₁
  obtain ⟨A'', hA''⟩ := MMP.Intersection.exists_isPullback
    (pullbackCondition_of_isDominant_vb g₂ A')
  have h2 : C = A'' := hA'.comp_eq hA'' hE₂
  rwa [h2]

/-- Let `φ : Y ⟶ X` and `g : V ⟶ Y` be dominant, `Q` a prime divisor of `Y` and `P'` a prime
divisor of `V` with the same orders on `K(Y)`. If the valuation of `P'` along `g ≫ φ` bounds the
image of a section `f = s * u` of `X` (with `u` a unit at `φ(η_Q)`) by `exp c`, then
`-c ≤ ord_Q(s)`. -/
public theorem neg_le_ord_of_valuationOver_le {X Y V : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] (φ : Y ⟶ X) (g : V ⟶ Y) (h : V ⟶ X)
    [IsDominant φ] [IsDominant g] [IsDominant h] (hh : g ≫ φ = h)
    (Q : MMP.Mori.PrimeDivisor Y) (P' : MMP.Mori.PrimeDivisor V)
    (hord : ∀ t : Y.functionField,
      V.ord (functionFieldMap g t) P'.genericPoint = Y.ord t Q.genericPoint)
    {U : X.Opens} [Nonempty U] (hξ : φ Q.genericPoint ∈ U) {f u : Γ(X, U)}
    {s : X.presheaf.stalk (φ Q.genericPoint)}
    (hs0 : algebraMap (X.presheaf.stalk (φ Q.genericPoint)) X.functionField s ≠ 0)
    (hu : IsUnit ((X.presheaf.germ U (φ Q.genericPoint) hξ).hom u))
    (hsu : s * (X.presheaf.germ U (φ Q.genericPoint) hξ).hom u =
      (X.presheaf.germ U (φ Q.genericPoint) hξ).hom f) {c : ℤ}
    (h1 : (P'.valuationOver h) (X.germToFunctionField U f) ≤ WithZero.exp c) :
    -c ≤ Y.ord (functionFieldMap φ
      (algebraMap (X.presheaf.stalk (φ Q.genericPoint)) X.functionField s)) Q.genericPoint := by
  subst hh
  have hgf : X.germToFunctionField U f =
      algebraMap (X.presheaf.stalk (φ Q.genericPoint)) X.functionField s *
        algebraMap (X.presheaf.stalk (φ Q.genericPoint)) X.functionField
          ((X.presheaf.germ U (φ Q.genericPoint) hξ).hom u) := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hξ f, ← hsu, map_mul]
  have hu0 : algebraMap (X.presheaf.stalk (φ Q.genericPoint)) X.functionField
      ((X.presheaf.germ U (φ Q.genericPoint) hξ).hom u) ≠ 0 :=
    (hu.map (algebraMap (X.presheaf.stalk (φ Q.genericPoint)) X.functionField)).ne_zero
  have hgf' : functionFieldMap (g ≫ φ) (X.germToFunctionField U f) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (functionFieldMap (g ≫ φ)).injective, hgf]
    exact mul_ne_zero hs0 hu0
  rw [MMP.Mori.PrimeDivisor.valuationOver_apply,
    MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hgf', WithZero.exp_le_exp] at h1
  have hmap : functionFieldMap (g ≫ φ) (X.germToFunctionField U f) =
      functionFieldMap g (functionFieldMap φ (X.germToFunctionField U f)) :=
    (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply g φ _).symm
  have hord_u := Q.ord_functionFieldMap_algebraMap_unit φ hu.unit
  rw [IsUnit.unit_spec] at hord_u
  rw [hmap, hord, hgf, map_mul, Scheme.ord_mul ((map_ne_zero _).2 hs0) ((map_ne_zero _).2 hu0),
    hord_u, add_zero] at h1
  omega

/-- If every nonzero germ in the stalk of `I` at the centre of `D` has order at least `N`, then
`ord_D(I) ≥ N`. -/
public theorem le_ordIdealSheaf_of_forall_le {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)} (D : MMP.Mori.DivisorOver k sX) (I : X.IdealSheafData)
    (N : ℤ)
    (h : ∀ s : X.presheaf.stalk (D.f D.E.genericPoint),
      s ∈ IdealSheafData.stalk I (D.f D.E.genericPoint) →
      algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField s ≠ 0 →
      (N : WithTop ℤ) ≤ D.orderFunction
        (algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField s)) :
    (N : WithTop ℤ) ≤ D.ordIdealSheaf I := by
  unfold MMP.Mori.DivisorOver.ordIdealSheaf
  haveI : Nonempty (IdealSheafData.stalk I (D.f D.E.genericPoint)) := ⟨⟨0, zero_mem _⟩⟩
  refine le_ciInf fun ⟨s, hs⟩ => ?_
  show _ ≤ D.orderFunction (algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField s)
  by_cases h0 : algebraMap (X.presheaf.stalk (D.f D.E.genericPoint)) X.functionField s = 0
  · simp [MMP.Mori.DivisorOver.orderFunction, h0]
  · exact h s hs h0

/-- A bound `N ≤ T` in `WithTop ℤ` gives the bound `(N : ℝ) ≤ T` in `WithTop ℝ`. -/
public theorem coe_real_le_map_of_coe_le (N : ℤ) {T : WithTop ℤ} (h : (N : WithTop ℤ) ≤ T) :
    (((N : ℝ) : ℝ) : WithTop ℝ) ≤ T.map ((↑) : ℤ → ℝ) := by
  induction T using WithTop.recTopCoe with
  | top => simp
  | coe t =>
    rw [WithTop.map_coe]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast WithTop.coe_le_coe.mp h)

/-- **The valuative bound for multiplier ideals** (Lazarsfeld §9.3). Let `X` be a smooth variety
of dimension `n` over a field `k` of characteristic zero, `D` an `ℝ`-divisor on `X` (the Weil
`ℝ`-divisor of the `ℝ`-Cartier divisor `Dc`) whose multiplier ideal `J = 𝒥(X, D)` is the ideal
sheaf `I`, and `E` a divisor over `X` with log discrepancy `a = a(E, X, 0)`. Then
`ord_E(𝒥(X, D)) ≥ ⌊ord_E(D)⌋ - a + 1`. -/
@[mmp "lem_ami_valuative_bound"]
public theorem floor_ord_sub_add_one_le_ordIdealSheaf {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : MMP.Mori.IsVariety k sX) (hXs : MMP.Mori.IsSmoothScheme sX)
    {n : ℕ} (hn : topologicalKrullDim X = n)
    {Dc : RCartierDivisor X} {D : MMP.Mori.RDivisor X} (hDc : IsWeilRDivisorOf Dc D)
    {J : X.Opens → Set X.functionField} (hJ : IsMultiplierIdeal sX Dc J)
    {I : X.IdealSheafData}
    (hI : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      J U = X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)))
    (E : SmoothProperDivisorOver k sX) {a : ℝ} (ha : IsLogDiscrepancy sX n 0 E.toDivisorOver a) :
    (((⌊E.ord D⌋ : ℝ) - a + 1 : ℝ) : WithTop ℝ) ≤
      (E.toDivisorOver.ordIdealSheaf I).map ((↑) : ℤ → ℝ) := by
  classical
  haveI hXlft : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := ⟨⟩
  haveI : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI hXsm : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hXs
  haveI : IsSmoothVariety k sX := @IsSmoothVariety.mk k _ X sX hX hXsm
  haveI hEsv : IsSmoothVariety k (E.f ≫ sX) := E.isSmoothVariety
  have hYs : MMP.Mori.IsSmoothScheme (E.f ≫ sX) :=
    (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  haveI : IsIntegral E.Y := AlgebraicGeometry.IsVariety.toIsIntegral (E.f ≫ sX)
  haveI : LocallyOfFiniteType (E.f ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian E.Y := LocallyOfFiniteType.isLocallyNoetherian (E.f ≫ sX)
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  haveI : IsNormal E.Y := isNormal_of_smooth_over_field (E.f ≫ sX)
  haveI : IsNoetherian E.Y := ⟨⟩
  haveI : IsDominant E.f := E.isBirationalMorphism.isDominant
  haveI : IsProper E.f := E.isProper
  obtain ⟨X', μ, hlog, hint, hnoe, hnor, hdom, K, wK, F, hK, hwK, hF, hJeq⟩ := hJ
  have hF₀ := hF
  obtain ⟨hproj, hbir, hvar, hsm, F', E₀, hF', hE₀, hjoint⟩ := hlog
  haveI hμp : IsProper μ := isProper_of_isProjectiveMorphism μ hproj
  haveI : LocallyOfFiniteType (μ ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  haveI : IsNoetherian X' := ⟨⟩
  have hFF : F' = F := isWeilPullback_unique_vb μ hF' hF₀
  have hsnc : MMP.Intersection.HasSNCSupport (μ ≫ sX) F := by
    rw [← hFF]
    exact hasSNCSupport_of_joint_vb hjoint
  obtain ⟨m, c, A, D', ⟨hrep, -, A', hrep', hA'⟩, hD'⟩ := hF₀
  obtain ⟨V, g₁, g₂, ⟨-, hvar1, hsm1, hproj1, hb1⟩, hg₂p, hg₂b, hcomm⟩ :=
    MMP.Intersection.exists_isResolution_comp_eq_comp sX E.f μ hYs hsm hproj
      E.isBirationalMorphism hbir
  have hVeq : g₁ ≫ E.f ≫ sX = g₂ ≫ μ ≫ sX := by
    rw [← Category.assoc, hcomm, Category.assoc]
  haveI hvar1' : MMP.Mori.IsVariety k (g₂ ≫ μ ≫ sX) := by rwa [← hVeq]
  have hsm1' : MMP.Mori.IsSmoothScheme (g₂ ≫ μ ≫ sX) := by rwa [← hVeq]
  haveI : IsIntegral V := AlgebraicGeometry.IsVariety.toIsIntegral (f := g₂ ≫ μ ≫ sX)
  haveI : LocallyOfFiniteType (g₂ ≫ μ ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (g₂ ≫ μ ≫ sX)
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (g₂ ≫ μ ≫ sX)
  haveI : IsNoetherian V := ⟨⟩
  haveI : LocallyOfFinitePresentation (g₂ ≫ μ ≫ sX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI hVsmooth : Smooth (g₂ ≫ μ ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hsm1'
  haveI : IsNormal V := isNormal_of_smooth_over_field (g₂ ≫ μ ≫ sX)
  haveI : IsDominant g₁ := hb1.isDominant
  haveI : IsDominant g₂ := hg₂b.isDominant
  haveI : IsProper g₁ := isProper_of_isProjectiveMorphism g₁ hproj1
  obtain ⟨P', hP'g, hP'iso, hP'ord⟩ := exists_primeDivisor_transfer g₁ hb1 E.E
  have hbirE' : MMP.Mori.IsBirationalMorphism (g₂ ≫ μ) := isBirationalMorphism_comp_vb hg₂b hbir
  haveI : IsDominant (g₂ ≫ μ) := hbirE'.isDominant
  haveI : IsProper (g₂ ≫ μ) := inferInstance
  haveI hvarE' : MMP.Mori.IsVariety k ((g₂ ≫ μ) ≫ sX) := by rwa [Category.assoc]
  have hsmE' : MMP.Mori.IsSmoothScheme ((g₂ ≫ μ) ≫ sX) := by rwa [Category.assoc]
  haveI hsvE' : IsSmoothVariety k ((g₂ ≫ μ) ≫ sX) := by
    rw [Category.assoc]; exact @IsSmoothVariety.mk k _ V _ hvar1' hVsmooth
  let E' : SmoothProperDivisorOver k sX :=
    { Y := V
      f := g₂ ≫ μ
      isNormalVariety := ⟨hvarE', inferInstance⟩
      isBirationalMorphism := hbirE'
      E := P'
      isProper := inferInstance
      isSmoothVariety := hsvE' }
  obtain ⟨KV, hKV⟩ := exists_isRelativeCanonicalDivisor_vb (g := g₂ ≫ μ) hXs hsmE' hbirE'
  obtain ⟨wKV, hwKV⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier KV
  have hlogE' := isLogDiscrepancy_zero E' hn hKV hwKV
  have hval : E.toDivisorOver.valuation = E'.toDivisorOver.valuation :=
    (valuationOver_eq_of_ord_eq_vb E.f g₁ (g₂ ≫ μ) hcomm E.E P' hP'ord).symm
  have ha' : a = 1 + (wKV.coeff P' : ℝ) :=
    MMP.Threefold.Bridges.IsLogDiscrepancy.eq_of_valuation_eq ha hlogE' hval
  choose B hB using fun i =>
    MMP.Intersection.exists_isPullback (pullbackCondition_of_isDominant_vb E.f (A i))
  choose C hC using fun i =>
    MMP.Intersection.exists_isPullback (pullbackCondition_of_isDominant_vb g₁ (B i))
  have hAC : ∀ i, MMP.Intersection.IsPullback g₂ (A' i) (C i) := fun i =>
    isPullback_of_comp_eq_of_isPullback hcomm (hB i) (hC i) (hA' i)
  choose wA hwA using fun i => MMP.Intersection.exists_isWeilDivisorOfCartier (A i)
  choose wB hwB using fun i => MMP.Intersection.exists_isWeilDivisorOfCartier (B i)
  choose wC hwC using fun i => MMP.Intersection.exists_isWeilDivisorOfCartier (C i)
  obtain ⟨FV, hFV⟩ : ∃ FV : MMP.Mori.RDivisor V,
      FV = ∑ i, c i • MMP.Mori.Divisor.toRDivisor (wC i) := ⟨_, rfl⟩
  obtain ⟨FY, hFY⟩ : ∃ FY : MMP.Mori.RDivisor E.Y,
      FY = ∑ i, c i • MMP.Mori.Divisor.toRDivisor (wB i) := ⟨_, rfl⟩
  have hFVw : IsWeilRDivisorOf (∑ i, C i ⊗ₜ[ℤ] c i) FV := ⟨m, c, C, wC, rfl, hwC, hFV⟩
  have hFYw : IsWeilRDivisorOf (∑ i, B i ⊗ₜ[ℤ] c i) FY := ⟨m, c, B, wB, rfl, hwB, hFY⟩
  have hFVg2 : MMP.Intersection.IsWeilPullback g₂ D' FV :=
    ⟨m, c, A', ∑ i, C i ⊗ₜ[ℤ] c i,
      ⟨hrep', fun i => pullbackCondition_of_isDominant_vb g₂ (A' i), C, rfl, hAC⟩, hFVw⟩
  have hFVg1 : MMP.Intersection.IsWeilPullback g₁ (∑ i, B i ⊗ₜ[ℤ] c i) FV :=
    ⟨m, c, B, ∑ i, C i ⊗ₜ[ℤ] c i,
      ⟨rfl, fun i => pullbackCondition_of_isDominant_vb g₁ (B i), C, rfl, hC⟩, hFVw⟩
  have hDeq : D = ∑ i, c i • MMP.Mori.Divisor.toRDivisor (wA i) :=
    hDc.unique ⟨m, c, A, wA, hrep, hwA, rfl⟩
  have hordFY : E.ord D = FY.coeff E.E := by
    refine ord_eq_coeff_of_isRCartierPullback_vb E.toDivisorOver ?_
    refine ⟨m, c, wA, wB, fun i =>
      (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 (wA i), hDeq,
      fun i => ?_, hFY⟩
    have hbd := MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp E.f (wA i)
    exact ⟨hbd, MMP.Fourfold.isPullback_of_isWeilDivisorOfCartier E.f (hwA i) (hB i) (hwB i) hbd⟩
  have hcoefFV : FV.coeff P' = FY.coeff E.E := by
    haveI := hP'iso
    exact hFVg1.coeff_eq_of_genericPoint_eq hFYw hP'g.symm
  have hSec := MMP.Intersection.IsRelativeCanonicalDivisor.multiplierIdealSections_sub_roundDown_eq_comp
    hXs hsm hbir hsm1' hg₂b hD' hsnc hK hwK hKV hwKV hFVg2
  subst hJeq
  have hmain : ∀ s : X.presheaf.stalk (E.f E.E.genericPoint),
      s ∈ IdealSheafData.stalk I (E.f E.E.genericPoint) →
      algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField s ≠ 0 →
      ⌊FV.coeff P'⌋ - wKV.coeff P' ≤
        E.Y.ord (functionFieldMap E.f
          (algebraMap (X.presheaf.stalk (E.f E.E.genericPoint)) X.functionField s))
          E.E.genericPoint := by
    intro s hs hs0
    obtain ⟨U₁, hU₁, hξU₁, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := E.f E.E.genericPoint) (U := ⊤) trivial
    obtain ⟨f, u, hf, hu, hsu⟩ :=
      exists_mul_germ_eq_of_mem_stalk_vb I ⟨U₁, hU₁⟩ _ hξU₁ s hs
    haveI : Nonempty U₁ := ⟨⟨_, hξU₁⟩⟩
    have hJf : X.germToFunctionField U₁ f ∈
        MMP.Intersection.multiplierIdealSections μ
          (wK - MMP.Intersection.WeilRDivisor.roundDown F) U₁ := by
      rw [hI ⟨U₁, hU₁⟩]
      exact ⟨f, hf, rfl⟩
    rw [hSec U₁] at hJf
    obtain ⟨-, hP⟩ := hJf
    have hP'U : (P'.support ∩ (g₂ ≫ μ) ⁻¹ᵁ U₁).Nonempty := by
      refine ⟨P'.genericPoint, ?_, ?_⟩
      · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact subset_closure rfl
      · show (g₂ ≫ μ) P'.genericPoint ∈ U₁
        rw [← hcomm]
        show E.f (g₁ P'.genericPoint) ∈ U₁
        rw [hP'g]
        exact hξU₁
    have h1 := hP P' hP'U
    rw [MMP.Mori.DivisorWithCoeffs.coeff_sub, MMP.Intersection.WeilRDivisor.coeff_roundDown] at h1
    have := neg_le_ord_of_valuationOver_le E.f g₁ (g₂ ≫ μ) hcomm E.E P' hP'ord hξU₁ hs0 hu hsu h1
    omega
  have hN : ⌊E.ord D⌋ = ⌊FV.coeff P'⌋ := by rw [hordFY, hcoefFV]
  have hle := le_ordIdealSheaf_of_forall_le E.toDivisorOver I (⌊FV.coeff P'⌋ - wKV.coeff P')
    fun s hs h0 => by
      simp only [MMP.Mori.DivisorOver.orderFunction, h0, if_false]
      exact_mod_cast hmain s hs h0
  have hcast : ((⌊E.ord D⌋ : ℝ) - a + 1) = ((⌊FV.coeff P'⌋ - wKV.coeff P' : ℤ) : ℝ) := by
    rw [ha', hN]
    push_cast
    ring
  rw [hcast]
  exact coe_real_le_map_of_coe_le _ hle

end MMP.Flips.SmoothProperDivisorOver
