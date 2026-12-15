module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSmooth
public import MMP.AlgebraicGeometry.Toroidal.ToricChartEtaleCoordinates
public import MMP.AlgebraicGeometry.Toroidal.ToricChartBoundaryPullback
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.IdealSheafCosupportNonempty
public import MMP.AlgebraicGeometry.Divisor.EtaleLocalMonomialComponents
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSnc
public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction
import all MMP.AlgebraicGeometry.Toroidal.ToricChartBoundaryPullback
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSnc

/-!
# The boundary of the modified base on a toric chart

Let `(B, D_B = ∑_{i ∈ I} D_i)` be a smooth variety with a reduced snc divisor, `A ⊆ ℕ^I` finite and
nonempty, `π_B : B_A → B` the normalized blow-up of the monomial ideal `𝓘_A`, and
`D_{B_A} = π_B⁻¹(D_B)_red`. Let `(q : V → B, b', z, i)` be an snc chart with `n` coordinates,
`u_1, …, u_n` a basis of `ℤ^n` with dual basis `u_1^*, …, u_n^*`, `r ≤ n` with
`τ' = cone(u_1, …, u_r) ⊆ ℝ^n_{≥0}`, `s_l = χ^{u_l^*}` on `X_{τ'}`, `V'' = X_{τ'} ×_{𝔸^n} V` with
projection `y : V'' → X_{τ'}`, and `Q : V'' → B_A` étale with `π_B ∘ Q = q ∘ pr_V`. If `v₀ ∈ V''`
is a closed point at which `s_l ∘ y` vanishes for all `l ≤ r`, then on an affine open neighbourhood
`V''_0` of `v₀` which is a variety, there are pairwise distinct components `E_1, …, E_r` of
`D_{B_A}` through `Q(v₀)` with `Q⁻¹(E_l) ∩ V''_0 = V(s_l ∘ y) ∩ V''_0` and
`Q⁻¹(D_{B_A}) ∩ V''_0 = V(∏_l s_l ∘ y) ∩ V''_0`.

## Main results

* `IsSNCChart.exists_preimage_support_normalizedBlowUp_eq_zeroLocus`: near `v₀`, the
  components `E_l` of `D_{B_A}` pull back to `V(s_l ∘ y)` and `D_{B_A}` to `V(∏_l s_l ∘ y)`.

## Implementation notes

* The components `D_i` are indexed by `I = D_B.support` and `𝓘_A` is
  `monomialIdealSheaf Subtype.val A`. The hypothesis `hI` is the finiteness condition under which
  `normalizedBlowUp` is formed.
* Abramovich and Karu assume that `Σ_A` is smooth, so that `B_A` is smooth. Smoothness of `Σ_A`
  is not assumed here: the proof only uses that `B_A` is normal, which holds for every normalized
  blow-up of a nonzero ideal, and near `Q(V'')` the scheme `B_A` is smooth anyway, `Q` being
  étale from the smooth `V''`.
* `D_{B_A}` is `Mori.preimageDivisor π_B (Supp D_B)`, and `B_A` is a `k`-scheme through
  `π_B ≫ sB`.
* The toric data `u, τ', t, s` and the fibre product `V'' = X_{τ'} ×_{𝔸^n} V` (any pullback
  square, with projections `y` and `pV`) are as in
  `IsSNCChart.exists_etale_affineSpace_appTop_coord_eq`. The condition `τ' ⊆ ℝ^n_{≥0}` is that
  `u_l ∈ ℕ^n` for `l < r`; the indices `l ≤ r` are `Fin r`, embedded in `Fin n` by `Fin.castLE`.
* The two equalities on `V''_0` are stated for the restriction `V''_0 → B_A` of `Q` and the
  restrictions of the sections `s_l ∘ y` to `V''_0`, which is the same as intersecting with
  `V''_0`. The labelling `l ↦ E_l` is an injective map into the components of `D_{B_A}` through
  `Q(v₀)`, as for the labellings in `IsSNCChart`.
* Abramovich and Karu work over `ℂ`; any algebraically closed field `k` is allowed. Closedness of
  the base point of the chart is not needed and is not assumed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace BaseBoundaryAux

/-- Vanishing of the pull-back of a global section at a point is vanishing at its image. -/
private theorem mem_zeroLocus_appTop_iff {Y X : Scheme.{u}} (f : Y ⟶ X) (a : Γ(X, ⊤)) (y : Y) :
    y ∈ Y.zeroLocus {f.appTop a} ↔ f.base y ∈ X.zeroLocus {a} := by
  rw [Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton]
  have := Scheme.preimage_basicOpen f a
  have h2 : (y ∈ f ⁻¹ᵁ X.basicOpen a) ↔ f.base y ∈ X.basicOpen a := Iff.rfl
  rw [this] at h2
  simp only [Set.mem_compl_iff, SetLike.mem_coe]
  exact not_congr h2

/-- Vanishing of pull-backs of the same section at points with the same image. -/
private theorem zeroLocus_iff_of_eq {Y₁ Y₂ T : Scheme.{u}} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T)
    (a : Γ(T, ⊤)) (p₁ : Y₁) (p₂ : Y₂) (h : f₁.base p₁ = f₂.base p₂) :
    p₁ ∈ Y₁.zeroLocus {f₁.appTop a} ↔ p₂ ∈ Y₂.zeroLocus {f₂.appTop a} := by
  rw [mem_zeroLocus_appTop_iff, mem_zeroLocus_appTop_iff, h]

/-- Transport of a pull-back along an equality of morphisms. -/
private theorem isPullback_congr {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f f' : Y ⟶ X} (h : f = f') {B : Divisor X}
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ B.supp}
    {G : Divisor Y} (hp : B.IsPullback f hB G) :
    ∃ hB' : (∀ Z : irreducibleComponents Y, f' (componentGenericPoint Y Z) ∉ B.supp),
      B.IsPullback f' hB' G := by
  subst h
  exact ⟨hB, hp⟩

/-- A nonempty quasi-compact open subscheme of a variety is a variety. -/
private theorem isVariety_comp_of_isOpenImmersion {k : Type u} [Field k] {W' W : Scheme.{u}}
    (ι : W' ⟶ W) [IsOpenImmersion ι] [QuasiCompact ι] (g : W ⟶ Spec (.of k))
    (hg : AlgebraicGeometry.IsVariety k g) (w' : W') : AlgebraicGeometry.IsVariety k (ι ≫ g) := by
  haveI := hg
  haveI : Nonempty W' := ⟨w'⟩
  haveI : IsIntegral W' := isIntegral_of_isOpenImmersion ι
  exact AlgebraicGeometry.IsVariety.mk

/-- A smaller affine open neighbourhood, inside the preimage of a given open of an affine open
of a scheme, is a variety. -/
private theorem exists_affineOpen_isVariety {k : Type u} [Field k] {W : Scheme.{u}}
    (Y' : W.Opens) (hY' : IsAffineOpen Y') (U : Y'.toScheme.Opens) (y : Y'.toScheme)
    (hyU : y ∈ U) (F : W ⟶ Spec (.of k)) (hvar : AlgebraicGeometry.IsVariety k (Y'.ι ≫ F)) :
    ∃ (V₀ : W.Opens) (_ : IsAffineOpen V₀) (_ : Y'.ι.base y ∈ V₀),
      AlgebraicGeometry.IsVariety k (V₀.ι ≫ F) ∧
      ∀ p : V₀, ∃ w ∈ U, Y'.ι.base w = V₀.ι.base p := by
  obtain ⟨Wo, hWo, hyW, hWU⟩ := exists_isAffineOpen_mem_and_subset hyU
  refine ⟨Y'.ι ''ᵁ Wo, hWo.image_of_isOpenImmersion Y'.ι, ⟨y, hyW, rfl⟩, ?_, ?_⟩
  · set V₀ : W.Opens := Y'.ι ''ᵁ Wo with hV₀
    haveI : IsAffine Y'.toScheme := hY'
    have hV₀aff : IsAffineOpen V₀ := hWo.image_of_isOpenImmersion Y'.ι
    haveI : IsAffine V₀.toScheme := hV₀aff
    have hrange : Set.range V₀.ι ⊆ Set.range Y'.ι := by
      rintro _ ⟨p, rfl⟩
      obtain ⟨w, -, hw⟩ := p.2
      exact ⟨w, hw⟩
    set j : V₀.toScheme ⟶ Y'.toScheme := IsOpenImmersion.lift Y'.ι V₀.ι hrange with hj
    have hjf : j ≫ Y'.ι = V₀.ι := IsOpenImmersion.lift_fac _ _ hrange
    haveI : IsOpenImmersion (j ≫ Y'.ι) := by rw [hjf]; infer_instance
    haveI : IsOpenImmersion j := IsOpenImmersion.of_comp j Y'.ι
    haveI : QuasiCompact j := inferInstance
    have : V₀.ι ≫ F = j ≫ Y'.ι ≫ F := by rw [← Category.assoc, hjf]
    rw [this]
    exact isVariety_comp_of_isOpenImmersion j (Y'.ι ≫ F) hvar ⟨Y'.ι.base y, y, hyW, rfl⟩
  · intro p
    obtain ⟨w, hw, hwp⟩ := p.2
    exact ⟨w, hWU hw, hwp⟩

set_option maxHeartbeats 1600000 in
open Classical in
/-- The boundary of a dominant model of the base on a toric chart. -/
private theorem core
    {k : Type u} [Field k] [IsAlgClosed k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Divisor B} (hD : IsSNCPair sB D) [IsLocallyNoetherian B] [IsNormal B] [CompactSpace B]
    (hcartB : ∀ P : Mori.PrimeDivisor B, Divisor.IsCartier (Finsupp.single P 1 : Divisor B))
    {X : Scheme.{u}} (π : X ⟶ B) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [TopologicalSpace.NoetherianSpace X] [IsDominant π] [LocallyOfFiniteType (π ≫ sB)]
    {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V} {n : ℕ}
    {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB D b q b' z i)
    {r : ℕ} (hr : r ≤ n) (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hu : ∀ l : Fin n, (l : ℕ) < r → ∀ j, 0 ≤ u l j)
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hτ' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}))
    (t : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (ht : ∀ j, t j = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = LinearMap.proj j ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp
        intro l hl
        exact_mod_cast hu l hl j⟩)
    (s : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (hs : ∀ l, s l = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = u.dualBasis l ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩)
    {V'' : Scheme.{u}} (y : V'' ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) (pV : V'' ⟶ V)
    (hY : CategoryTheory.IsPullback y pV
      (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        fun j : ULift.{u} (Fin n) ↦ t j.down)
      (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down))
    (Q : V'' ⟶ X) (hQ : Etale Q) (hQπ : Q ≫ π = pV ≫ q)
    {v₀ : V''} (hv₀ : v₀ ∈ closedPoints V'')
    (hyv₀ : ∀ l : Fin r, v₀ ∈ V''.zeroLocus {y.appTop (s (Fin.castLE hr l))}) :
    ∃ (V₀ : V''.Opens) (_ : IsAffineOpen V₀) (_ : v₀ ∈ V₀),
      AlgebraicGeometry.IsVariety k (V₀.ι ≫ Q ≫ π ≫ sB) ∧
      ∃ E : Fin r → {E : Mori.PrimeDivisor X //
          E ∈ (preimageDivisor π D.supp).support ∧ Q.base v₀ ∈ E.support},
        Function.Injective E ∧
        (∀ l : Fin r, (V₀.ι ≫ Q).base ⁻¹' ((E l).1.support : Set _) =
          V₀.toScheme.zeroLocus {(V₀.ι ≫ y).appTop (s (Fin.castLE hr l))}) ∧
        (V₀.ι ≫ Q).base ⁻¹' ((preimageDivisor π D.supp).supp : Set _) =
          V₀.toScheme.zeroLocus {∏ l : Fin r, (V₀.ι ≫ y).appTop (s (Fin.castLE hr l))} := by
  classical
  obtain ⟨Y', hY'aff, hv₀Y', hvarY', hsmY', m, hrm, ee, hee, -, hcoord⟩ :=
    hc.exists_etale_affineSpace_appTop_coord_eq hr u hu τ' hτ' t ht s hs y pV hY v₀
  haveI hyS : Smooth y := MorphismProperty.of_isPullback (P := @Smooth) hY.flip hc.smooth
  haveI : Smooth (Y'.ι ≫ pV ≫ q ≫ sB) := hsmY'
  obtain ⟨hnoeth, hnorm⟩ : IsLocallyNoetherian Y'.toScheme ∧ IsNormal Y'.toScheme := by
    have key : ∀ f : Y'.toScheme ⟶ Spec (.of k), Smooth f →
        IsLocallyNoetherian Y'.toScheme ∧ IsNormal Y'.toScheme := fun f _ =>
      ⟨LocallyOfFiniteType.isLocallyNoetherian f, isNormal_of_smooth_over_field f⟩
    exact key (Y'.ι ≫ pV ≫ q ≫ sB) hsmY'
  haveI := hnoeth
  haveI := hnorm
  haveI : IsAffine Y'.toScheme := hY'aff
  haveI : Etale ee := hee
  haveI : Etale Q := hQ
  have hcomm : ∀ j : Fin n, (Y'.ι ≫ pV).appTop (z j) = (Y'.ι ≫ y).appTop (t j) := by
    intro j
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [appTop_eq_of_isPullback hY (ULift.up j)]
  obtain ⟨φ, hφ, hdiv⟩ :=
    BaseSNCAux.exists_isPullback_single_eq_sum_principalDivisor_of_comm hD hc hr u hu
    τ' hτ' t ht s hs (Y'.ι ≫ y) (Y'.ι ≫ pV) hcomm
  -- exponents
  let a : D.support → Fin r → ℤ := fun α l =>
    ∑ j : Fin n, if (i j).1 = α.1 then u (Fin.castLE hr l) j else 0
  have ha_nonneg : ∀ α l, 0 ≤ a α l := by
    intro α l
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact hu (Fin.castLE hr l) (by simpa using l.isLt) j
    · exact le_rfl
  have ha_i : ∀ j₀ l, a ⟨(i j₀).1, (i j₀).2.1⟩ l = u (Fin.castLE hr l) j₀ := by
    intro j₀ l
    simp only [a]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (hc.injective (Subtype.ext h))
    · simp
  let c : D.support → Fin r → ℕ := fun α l => (a α l).toNat
  have hca : ∀ α l, ((c α l : ℕ) : ℤ) = a α l := fun α l => Int.toNat_of_nonneg (ha_nonneg α l)
  choose hE hpb using fun α : D.support => hdiv α.1 α.2
  have hGeq : ∀ α : D.support, (∑ l : Fin r, (∑ j : Fin n, if (i j).1 = α.1 then
      u (Fin.castLE hr l) j else 0) • principalDivisor (φ l)) =
      ∑ l : Fin r, (c α l : ℤ) • principalDivisor (φ l) := by
    intro α
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hca]
  have hc0 : ∀ l, (fun α : D.support => c α l) ≠ 0 := by
    intro l h
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, u (Fin.castLE hr l) j₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact u.ne_zero (Fin.castLE hr l) (funext hcon)
    have h1 : 0 < u (Fin.castLE hr l) j₀ :=
      lt_of_le_of_ne (hu (Fin.castLE hr l) (by simpa using l.isLt) j₀) (Ne.symm hj₀)
    have h2 := congrFun h ⟨(i j₀).1, (i j₀).2.1⟩
    simp only [Pi.zero_apply, c] at h2
    rw [ha_i] at h2
    omega
  have hcinj : Function.Injective fun l (α : D.support) => c α l := by
    intro l l' h
    have h1 : ∀ j₀, u (Fin.castLE hr l) j₀ = u (Fin.castLE hr l') j₀ := by
      intro j₀
      have h2 := congrFun h ⟨(i j₀).1, (i j₀).2.1⟩
      simp only [c] at h2
      rw [ha_i, ha_i] at h2
      have := hu (Fin.castLE hr l) (by simpa using l.isLt) j₀
      have := hu (Fin.castLE hr l') (by simpa using l'.isLt) j₀
      omega
    have h3 : u (Fin.castLE hr l) = u (Fin.castLE hr l') := funext h1
    exact Fin.castLE_injective hr (u.injective h3)
  obtain ⟨y'pt, hy'pt⟩ : ∃ p : Y'.toScheme, Y'.ι.base p = v₀ := ⟨⟨v₀, hv₀Y'⟩, rfl⟩
  have hgy : (Y'.ι ≫ Q).base y'pt = Q.base v₀ := by rw [← hy'pt]; rfl
  -- the image of the base point is closed
  have hy'closed : IsClosed ({y'pt} : Set Y'.toScheme) := by
    have h1 : IsClosed ({v₀} : Set V'') := mem_closedPoints_iff.1 hv₀
    have h2 := h1.preimage Y'.ι.base.hom.continuous
    convert h2 using 1
    ext p
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl; exact hy'pt
    · intro h; exact Y'.ι.isOpenEmbedding.injective (h.trans hy'pt.symm)
  have hQπ' : Q ≫ π ≫ sB = pV ≫ q ≫ sB := by rw [← Category.assoc, hQπ, Category.assoc]
  haveI : LocallyOfFiniteType (Y'.ι ≫ pV ≫ q ≫ sB) := hvarY'.toLocallyOfFiniteType
  have hcl : IsClosed ({Q.base v₀} : Set X) := by
    have := (closedPoints_of_locallyOfFiniteType_field k).2.2 (Y'.ι ≫ pV ≫ q ≫ sB) (π ≫ sB)
      (Y'.ι ≫ Q) (by rw [Category.assoc, hQπ']) y'pt hy'closed
    rwa [hgy] at this
  -- the divisors `G_α`
  let N := Fintype.card D.support
  let eqv : Fin N ≃ D.support := (Fintype.equivFin D.support).symm
  let C : Fin N → Mori.PrimeDivisor B := fun a => (eqv a).1
  have hgen : ∀ a, ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∉
      DivisorWithCoeffs.supp (Finsupp.single (C a) 1 : Divisor B) := fun a Z =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant π _ Z
  have hCc : ∀ a, Divisor.IsCartier (Finsupp.single (C a) 1 : Divisor B) := fun a => hcartB _
  choose G hG using fun a => (hCc a).exists_isPullback (f := π) (hgen a)
  have hG0 : ∀ a, 0 ≤ G a := fun a =>
    BaseSNCAux.nonneg_of_isPullback (hCc a) (BaseSNCAux.single_nonneg _) (hG a)
  have hGc : ∀ a, Divisor.IsCartier (G a) := fun a => by
    rw [← Divisor.IsPullback.pullback_eq (hCc a) (hG a)]
    exact Divisor.IsCartier.isCartier_pullback (hCc a) π (hgen a)
  have hsupp : ((D.supp : TopologicalSpace.Closeds B) : Set B) = ⋃ a, ((C a).support : Set B) := by
    rw [DivisorWithCoeffs.coe_supp]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨E, hE, hx⟩
      obtain ⟨a, ha⟩ := eqv.surjective ⟨E, hE⟩
      exact ⟨a, by simpa [C, ha] using hx⟩
    · rintro ⟨a, hx⟩
      exact ⟨(eqv a).1, (eqv a).2, hx⟩
  have hpre : preimageDivisor π D.supp = MMP.Intersection.reducedDivisor (∑ a, G a) :=
    BaseSNCAux.preimageDivisor_eq_reducedDivisor hD π G (fun P =>
      (BaseSNCAux.sum_apply_ne_zero_iff π C G hCc hgen hG hG0 P).trans (by rw [hsupp]))
  have hsupport : (preimageDivisor π D.supp).support = (∑ a, G a).support := by
    rw [hpre]
    exact MMP.Intersection.support_reducedDivisorOf _
  have hsuppD : (((preimageDivisor π D.supp).supp : TopologicalSpace.Closeds X) : Set X) =
      (((∑ a, G a).supp : TopologicalSpace.Closeds X) : Set X) := by
    rw [DivisorWithCoeffs.coe_supp, DivisorWithCoeffs.coe_supp, hsupport]
  -- the pull-backs to `Y'`
  have hcompl : (Y'.ι ≫ Q) ≫ π = (Y'.ι ≫ pV) ≫ q := by
    rw [Category.assoc, hQπ, Category.assoc]
  let G'' : D.support → Divisor Y'.toScheme := fun α =>
    ∑ l : Fin r, (c α l : ℤ) • principalDivisor (φ l)
  have hpb' : ∀ α : D.support, ∃ hf : ∀ Z : irreducibleComponents Y'.toScheme,
      ((Y'.ι ≫ Q) ≫ π) (componentGenericPoint Y'.toScheme Z) ∉
        DivisorWithCoeffs.supp (Finsupp.single α.1 1 : Divisor B),
      Divisor.IsPullback ((Y'.ι ≫ Q) ≫ π) (Finsupp.single α.1 1 : Divisor B) hf (G'' α) :=
    fun α => BaseBoundaryAux.isPullback_congr hcompl.symm (by
      have := hpb α
      rw [hGeq α] at this
      exact this)
  choose hf hpbf using hpb'
  have hG_ : ∀ a, ∀ Z : irreducibleComponents Y'.toScheme,
      (Y'.ι ≫ Q) (componentGenericPoint Y'.toScheme Z) ∉ DivisorWithCoeffs.supp (G a) := by
    intro a Z hmem
    have h1 : (Y'.ι ≫ Q) (componentGenericPoint Y'.toScheme Z) ∈
        ((DivisorWithCoeffs.supp (G a) : TopologicalSpace.Closeds X) : Set X) := hmem
    rw [BaseSNCAux.coe_supp_pullback (hCc a) (hG a)] at h1
    apply hf (eqv a) Z
    change π ((Y'.ι ≫ Q) (componentGenericPoint Y'.toScheme Z)) ∈ ((DivisorWithCoeffs.supp
      (Finsupp.single (eqv a).1 1 : Divisor B) : TopologicalSpace.Closeds B) : Set B)
    rw [BaseSNCAux.coe_supp_single]
    exact h1
  have hG'ex : ∀ a, ∃ G' : Divisor Y'.toScheme,
      Divisor.IsPullback (Y'.ι ≫ Q) (G a) (hG_ a) G' := fun a => (hGc a).exists_isPullback (hG_ a)
  choose G' hG'p using hG'ex
  have hG'eq : ∀ a, G' a = G'' (eqv a) := by
    intro a
    have h1 := Divisor.IsPullback.comp (hCc a) (hG a) (hG'p a) (fun Z => hf (eqv a) Z)
    exact Divisor.IsPullback.eq (hCc a) h1 (hpbf (eqv a))
  haveI : Finite (ULift.{u} (Fin m)) := inferInstance
  obtain ⟨U, hy'U, E, hEbij, hEU, hEsupp⟩ :=
    exists_bijective_preimage_support_inter_eq_zeroLocus_inter (k := k) G hGc hG0 (Q.base v₀) hcl
      (Y'.ι ≫ Q) y'pt hgy ee (fun l => ⟨Fin.castLE hrm l⟩)
      (fun l l' h => Fin.castLE_injective hrm (congrArg ULift.down h))
      (fun l => ee.appTop (AffineSpace.coord (Spec (.of k)) ⟨Fin.castLE hrm l⟩)) (fun l => rfl)
      (fun l => by
        beta_reduce
        rw [hcoord l]
        refine (BaseBoundaryAux.zeroLocus_iff_of_eq (Y'.ι ≫ y) y _ y'pt v₀ ?_).2 (hyv₀ l)
        exact congrArg y.base hy'pt)
      (fun α l => c (eqv α) l)
      (fun l h => by
        apply hc0 l
        funext α
        obtain ⟨a, rfl⟩ := eqv.surjective α
        exact congrFun h a)
      (fun l l' h => by
        apply hcinj
        funext α
        obtain ⟨a, rfl⟩ := eqv.surjective α
        exact congrFun h a)
      hG_ G' hG'p φ
      (fun l Z => by
        beta_reduce
        rw [hcoord l]
        exact hφ l Z)
      (fun a => by
        rw [hG'eq a]
        exact BaseSNCAux.isLocalEquation_sum_smul_principalDivisor φ (c (eqv a)))
  obtain ⟨V₀, hV₀aff, hv₀V₀, hvar, hpts⟩ :=
    BaseBoundaryAux.exists_affineOpen_isVariety Y' hY'aff U y'pt hy'U (pV ≫ q ≫ sB) hvarY'
  rw [hy'pt] at hv₀V₀
  have hvar' : AlgebraicGeometry.IsVariety k (V₀.ι ≫ Q ≫ π ≫ sB) := by
    rw [hQπ']; exact hvar
  have hQp : ∀ (p : V₀) (w : Y'.toScheme), Y'.ι.base w = V₀.ι.base p →
      (V₀.ι ≫ Q).base p = (Y'.ι ≫ Q).base w := by
    intro p w hw
    show Q.base (V₀.ι.base p) = Q.base (Y'.ι.base w)
    rw [hw]
  have hyp : ∀ (p : V₀) (w : Y'.toScheme), Y'.ι.base w = V₀.ι.base p →
      y.base (V₀.ι.base p) = y.base (Y'.ι.base w) := by
    intro p w hw
    rw [hw]
  let P : Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤) := ∏ l : Fin r, s (Fin.castLE hr l)
  have e1 : ∀ {W : Scheme.{u}} (f : W ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))),
      ∏ l : Fin r, f.appTop (s (Fin.castLE hr l)) = f.appTop P := fun f =>
    (map_prod (ConcreteCategory.hom f.appTop) (fun l : Fin r => s (Fin.castLE hr l))
      Finset.univ).symm
  refine ⟨V₀, hV₀aff, hv₀V₀, hvar',
    fun l => ⟨(E l).1, by rw [hsupport]; exact (E l).2.1, (E l).2.2⟩,
    fun l l' h => hEbij.1 (Subtype.ext (Subtype.mk.inj h)), ?_, ?_⟩
  · intro l
    ext p
    obtain ⟨w, hwU, hw⟩ := hpts p
    have h1 := Set.ext_iff.mp (hEU l) w
    rw [BaseBoundaryAux.zeroLocus_iff_of_eq (V₀.ι ≫ y) (Y'.ι ≫ y) (s (Fin.castLE hr l)) p w
      (hyp p w hw), ← hcoord l]
    show (V₀.ι ≫ Q).base p ∈ (E l).1.support ↔ _
    rw [hQp p w hw]
    constructor
    · intro h; exact (h1.mp ⟨h, hwU⟩).1
    · intro h; exact (h1.mpr ⟨h, hwU⟩).1
  · ext p
    obtain ⟨w, hwU, hw⟩ := hpts p
    have h1 := Set.ext_iff.mp hEsupp w
    have e2 : ∏ l : Fin r, ee.appTop (AffineSpace.coord (Spec (.of k)) ⟨Fin.castLE hrm l⟩) =
        (Y'.ι ≫ y).appTop P := by
      rw [← e1]
      exact Finset.prod_congr rfl fun l _ => hcoord l
    beta_reduce at h1
    rw [e2] at h1
    rw [e1, BaseBoundaryAux.zeroLocus_iff_of_eq (V₀.ι ≫ y) (Y'.ι ≫ y) P p w (hyp p w hw)]
    show (V₀.ι ≫ Q).base p ∈ (((preimageDivisor π D.supp).supp : TopologicalSpace.Closeds X) :
      Set X) ↔ _
    rw [hsuppD, hQp p w hw]
    constructor
    · intro h; exact (h1.mp ⟨h, hwU⟩).1
    · intro h; exact (h1.mpr ⟨h, hwU⟩).1

end BaseBoundaryAux

open Classical in
/-- **The boundary of the modified base on a toric chart.** Let `(B, D)` be an snc pair over an
algebraically closed field, `A ⊆ ℕ^{D.support}` finite and nonempty, and
`π_B : B_A ⟶ B` the normalized blow-up of `𝓘_A`. Let `(q, b', z, i)` be an snc chart with `n`
coordinates, `u` a basis of `ℤ^n` whose first `r` vectors lie in `ℕ^n`, `τ' = cone(u_l : l < r)`,
`t_j = χ^{e_j^*}` and `s_l = χ^{u_l^*}` on `X_{τ'}`, `V'' = X_{τ'} ×_{𝔸^n} V` with projections `y`
and `pV`, and `Q : V'' ⟶ B_A` étale with `Q ≫ π_B = pV ≫ q`. If `v₀ ∈ V''` is a closed point with
`s_l(y(v₀)) = 0` for `l < r`, then there are an affine open `V₀ ∋ v₀` which is a variety and
pairwise distinct components `E_l`, `l < r`, of `π_B⁻¹(D)_red` through `Q(v₀)` such that on `V₀`
the preimage of `E_l` is `V(s_l ∘ y)` and the preimage of `π_B⁻¹(D)_red` is `V(∏_l s_l ∘ y)`. -/
@[mmp "lem_tsr_ak_upstairs_chart_base_boundary"]
public theorem IsSNCChart.exists_preimage_support_normalizedBlowUp_eq_zeroLocus
    {k : Type u} [Field k] [IsAlgClosed k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Divisor B} (hD : IsSNCPair sB D) (A : Finset (D.support → ℕ)) (hA : A.Nonempty)
    (hI : ∀ U : (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)).Opens,
      IsCompact (U : Set (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A))) →
      (irreducibleComponents U).Finite)
    {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V} {n : ℕ}
    {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB D b q b' z i)
    {r : ℕ} (hr : r ≤ n) (u : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hu : ∀ l : Fin n, (l : ℕ) < r → ∀ j, 0 ≤ u l j)
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hτ' : τ' = _root_.PointedCone.hull ℝ
      ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}))
    (t : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (ht : ∀ j, t j = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = LinearMap.proj j ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp
        intro l hl
        exact_mod_cast hu l hl j⟩)
    (s : Fin n → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))), ⊤))
    (hs : ∀ l, s l = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = u.dualBasis l ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩)
    {V'' : Scheme.{u}} (y : V'' ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))) (pV : V'' ⟶ V)
    (hY : CategoryTheory.IsPullback y pV
      (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        fun j : ULift.{u} (Fin n) ↦ t j.down)
      (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down))
    (Q : V'' ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) (hQ : Etale Q)
    (hQπ : Q ≫ normalizedBlowUp _ hI = pV ≫ q)
    {v₀ : V''} (hv₀ : v₀ ∈ closedPoints V'')
    (hyv₀ : ∀ l : Fin r, v₀ ∈ V''.zeroLocus {y.appTop (s (Fin.castLE hr l))}) :
    ∃ (V₀ : V''.Opens) (_ : IsAffineOpen V₀) (_ : v₀ ∈ V₀),
      AlgebraicGeometry.IsVariety k (V₀.ι ≫ Q ≫ normalizedBlowUp _ hI ≫ sB) ∧
      ∃ E : Fin r → {E : Mori.PrimeDivisor
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) //
          E ∈ (preimageDivisor (normalizedBlowUp _ hI) D.supp).support ∧ Q.base v₀ ∈ E.support},
        Function.Injective E ∧
        (∀ l : Fin r, (V₀.ι ≫ Q).base ⁻¹' ((E l).1.support : Set _) =
          V₀.toScheme.zeroLocus {(V₀.ι ≫ y).appTop (s (Fin.castLE hr l))}) ∧
        (V₀.ι ≫ Q).base ⁻¹'
            ((preimageDivisor (normalizedBlowUp _ hI) D.supp).supp : Set _) =
          V₀.toScheme.zeroLocus {∏ l : Fin r, (V₀.ι ≫ y).appTop (s (Fin.castLE hr l))} := by
  haveI : AlgebraicGeometry.IsVariety k sB := hD.isVariety
  haveI : LocallyOfFiniteType sB := hD.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsIntegral B := hD.isVariety.toIsIntegral
  have hsmB : Smooth sB := (isSmoothScheme_iff sB).mp hD.isSmoothScheme
  haveI := hsmB
  haveI : IsNormal B := isNormal_of_smooth_over_field sB
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  have hne := BaseSNCAux.monomialIdealSheaf_ne_bot
    (Subtype.val : D.support → Mori.PrimeDivisor B) A hA
  obtain ⟨hXvar, hXnormal⟩ := isVariety_normalizedBlowUp_and_isNormal sB _ hne hI
  haveI := hXvar
  haveI := hXnormal
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    hXvar.toIsIntegral
  haveI : LocallyOfFiniteType (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB) :=
    hXvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB)
  haveI : QuasiCompact (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB) :=
    hXvar.toQuasiCompact
  haveI : CompactSpace (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    QuasiCompact.compactSpace_of_compactSpace (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) := {}
  -- dominance of the normalized blow-up
  haveI hiso : IsIso (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ∣_
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A).support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support _ hI
  have hUne := (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top _ hne).1
  haveI : IsDominant (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI) :=
    ⟨BaseSNCAux.denseRange_of_isIso_restrict _
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A).support.compl
      (((monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B)
        A).support.isClosed.isOpen_compl).dense hUne)⟩
  haveI : IsSmoothVariety k sB := (isSmoothVariety_iff k sB).2 ⟨hD.isVariety, hsmB⟩
  have hcartB : ∀ P : Mori.PrimeDivisor B, Divisor.IsCartier (Finsupp.single P 1 : Divisor B) :=
    fun P => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sB).1 _
  exact BaseBoundaryAux.core hD hcartB (normalizedBlowUp _ hI) hc hr u hu τ' hτ' t ht s hs y pV
    hY Q hQ hQπ hv₀ hyv₀

end MMP
