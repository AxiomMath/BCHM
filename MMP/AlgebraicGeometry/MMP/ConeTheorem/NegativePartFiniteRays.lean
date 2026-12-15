module
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.RealConeAmplePart
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeDivisorDegree
public import MMP.AlgebraicGeometry.Intersection.CartierCurveDegree

/-!
# The negative part of the cone is spanned by finitely many extremal rays

Let `π : X ⟶ U` be a morphism of normal complex projective varieties, `(X, A + B)` a log
canonical pair with `A ≥ 0` a `π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, and suppose some pair
`(X, Δ₀)` is Kawamata log terminal. Then there are finitely many `(K_X + A + B)`-negative extremal
rays `R₁, …, R_k` of `NE̅(X/U)`, each spanned by the class of a curve contracted by `π`, such that
`NE̅(X/U) = NE̅(X/U)_{(K_X + A + B) ≥ 0} + R₁ + ⋯ + R_k`.

The cone theorem with an ample part,
`IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple`, gives such a
decomposition with finitely many negative curve classes `[Cⱼ]`. Since `A` is positive on every
nonzero class of `NE̅(X/U)`, the cone is strictly convex; for a family of the `[Cⱼ]` minimal among
those still giving the decomposition, each half-line `ℝ_{≥0} [Cⱼ]` is then an extremal ray.

## Main results

* `IsLogCanonical.exists_isExtremalRay_relativeClosedConeOfCurves_eq_add_hull`: the cone
  `NE̅(X/U)` is the sum of its `(K_X + A + B)`-non-negative part and finitely many
  `(K_X + A + B)`-negative extremal rays spanned by classes of curves contracted by `π`.

## Implementation notes

The varieties are over `ℂ`, in universe `0`, and the pairs `(X, A + B)` and `(X, Δ₀)` share the
canonical divisor `K` of dimension `n`. As in [BCHM], Theorem 3.8.1, the base `U` is normal and
the ample part `A` is effective; without `A ≥ 0` the ample part cannot in general be absorbed into
a Kawamata log terminal boundary.

The pairing of the `ℝ`-Cartier divisor `K_X + A + B` with a class `z ∈ N₁(X/U)` is computed from a
presentation `K_X + A + B = ∑ᵢ rᵢ Lᵢ` by Cartier divisors `Lᵢ` as `∑ᵢ rᵢ (z · 𝒪_X(Lᵢ))`; the
conclusion holds for every presentation, with the same rays. The rays are indexed by a finite type
`ι`; the ray `Rⱼ` is the half-line `{c • [Cⱼ] | c ≥ 0}`, and the sum `R₁ + ⋯ + R_k` is the convex
cone `PointedCone.hull ℝ` spanned by the classes `[Cⱼ]`. Negativity of `K_X + A + B` on `Rⱼ` is
stated on its generator `[Cⱼ]`, which is equivalent since `Rⱼ` is a half-line.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 3.8.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Pointwise

namespace MMP.Flips

open MMP.Mori

section Helpers

/-- Elements of the cone spanned by `g '' J` split off the multiple of `g j`. -/
private theorem exists_add_smul_of_mem_hull {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (g : ι → V) (J : Finset ι) {j : ι} [DecidableEq ι]
    {p : V} (hp : p ∈ PointedCone.hull ℝ (g '' (J : Set ι))) :
    ∃ h ∈ PointedCone.hull ℝ (g '' ((J.erase j : Finset ι) : Set ι)), ∃ a : ℝ, 0 ≤ a ∧
      p = h + a • g j := by
  have hle : PointedCone.hull ℝ (g '' (J : Set ι)) ≤
      PointedCone.hull ℝ (g '' ((J.erase j : Finset ι) : Set ι)) ⊔
        PointedCone.hull ℝ {g j} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    by_cases hlj : l = j
    · subst hlj
      exact (le_sup_right : PointedCone.hull ℝ {g l} ≤ _) (Submodule.subset_span rfl)
    · exact (le_sup_left : PointedCone.hull ℝ (g '' ((J.erase j : Finset ι) : Set ι)) ≤ _)
        (Submodule.subset_span ⟨l, by simp [hlj, hl], rfl⟩)
  obtain ⟨h, hh, z, hz, rfl⟩ := Submodule.mem_sup.mp (hle hp)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨h, hh, a, a.2, rfl⟩

/-- **Minimal generating families of a strictly convex cone.** Let `N` be a convex cone with a
linear form `Θ` positive on `N ∖ 0`, `P ≤ N` a subcone, and `g` a finite family of nonzero
elements of `N` with `N = P + hull (range g)`. Then there is a subfamily `J`, minimal for
inclusion, with `N = P + hull (g '' J)`, and each `ℝ_{≥0} g j`, `j ∈ J`, is an extremal subset
of `N`. -/
private theorem exists_finset_isExtremal_aux {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Finite ι] (N P : PointedCone ℝ V) (hP : P ≤ N) (Θ : V →ₗ[ℝ] ℝ)
    (hΘ : ∀ z ∈ N, z ≠ 0 → 0 < Θ z) (g : ι → V) (hg : ∀ j, g j ∈ N) (hg0 : ∀ j, g j ≠ 0)
    (heq : (N : Set V) = (P : Set V) + (PointedCone.hull ℝ (Set.range g) : Set V)) :
    ∃ J : Finset ι, (N : Set V) =
        (P : Set V) + (PointedCone.hull ℝ (g '' (J : Set ι)) : Set V) ∧
      ∀ j ∈ J, (∀ u ∈ (N : Set V), ∀ v ∈ (N : Set V),
        u + v ∈ {w | ∃ c : ℝ, 0 ≤ c ∧ c • g j = w} →
        u ∈ {w | ∃ c : ℝ, 0 ≤ c ∧ c • g j = w} ∧ v ∈ {w | ∃ c : ℝ, 0 ≤ c ∧ c • g j = w}) := by
  classical
  haveI := Fintype.ofFinite ι
  have hΘnn : ∀ z ∈ N, 0 ≤ Θ z := fun z hz => by
    by_cases h0 : z = 0
    · simp [h0]
    · exact (hΘ z hz h0).le
  have hΘ0 : ∀ z ∈ N, Θ z = 0 → z = 0 := fun z hz h =>
    by_contra fun h0 => (hΘ z hz h0).ne' h
  have hhull : ∀ J : Finset ι, PointedCone.hull ℝ (g '' (J : Set ι)) ≤ N := fun J =>
    Submodule.span_le.mpr (by rintro _ ⟨l, -, rfl⟩; exact hg l)
  let Q : Finset ι → Prop := fun J =>
    (N : Set V) ⊆ (P : Set V) + (PointedCone.hull ℝ (g '' (J : Set ι)) : Set V)
  have hQuniv : Q Finset.univ := by
    intro z hz
    rw [heq] at hz
    simpa using hz
  obtain ⟨J, hJ, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Finset ι)) {J | Q J}
    ⟨_, hQuniv⟩
  refine ⟨J, Set.Subset.antisymm hJ ?_, ?_⟩
  · rintro _ ⟨a, ha, h, hh, rfl⟩
    exact N.add_mem (hP ha) (hhull J hh)
  intro j hj u hu v hv huv
  have hnotQ : ¬ Q (J.erase j) := fun hq => hmin _ hq (Finset.erase_ssubset hj)
  obtain ⟨s, hs, hsuv⟩ := huv
  obtain ⟨fu, hfu, pu, hpu, rfl⟩ := hJ hu
  obtain ⟨fv, hfv, pv, hpv, rfl⟩ := hJ hv
  obtain ⟨hu', hu'm, a, ha, rfl⟩ := exists_add_smul_of_mem_hull g J (j := j) hpu
  obtain ⟨hv', hv'm, b, hb, rfl⟩ := exists_add_smul_of_mem_hull g J (j := j) hpv
  have hHN : PointedCone.hull ℝ (g '' ((J.erase j : Finset ι) : Set ι)) ≤ N := hhull _
  have hgj : Θ (g j) > 0 := hΘ _ (hg j) (hg0 j)
  have hΘfu := hΘnn _ (hP hfu)
  have hΘfv := hΘnn _ (hP hfv)
  have hΘhu := hΘnn _ (hHN hu'm)
  have hΘhv := hΘnn _ (hHN hv'm)
  have hs' : fu + (hu' + a • g j) + (fv + (hv' + b • g j)) = s • g j := hsuv.symm
  by_cases hlt : a + b < s
  · exfalso
    apply hnotQ
    have hpos : 0 < s - (a + b) := sub_pos.mpr hlt
    have e : (s - (a + b)) • g j = (fu + fv) + (hu' + hv') := by
      have : (s - (a + b)) • g j = s • g j - (a • g j + b • g j) := by
        rw [sub_smul, add_smul]
      rw [this, ← hs']
      abel
    have hgmem : g j = (s - (a + b))⁻¹ • (fu + fv) + (s - (a + b))⁻¹ • (hu' + hv') := by
      rw [← smul_add, ← e, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    have hf1 : (s - (a + b))⁻¹ • (fu + fv) ∈ P :=
      P.smul_mem (inv_pos.mpr hpos).le (P.add_mem hfu hfv)
    have hh1 : (s - (a + b))⁻¹ • (hu' + hv') ∈
        PointedCone.hull ℝ (g '' ((J.erase j : Finset ι) : Set ι)) :=
      Submodule.smul_mem _ ⟨_, (inv_pos.mpr hpos).le⟩
        (Submodule.add_mem _ hu'm hv'm)
    intro z hz
    obtain ⟨f, hf, p, hp, rfl⟩ := hJ hz
    obtain ⟨h, hh, c, hc, rfl⟩ := exists_add_smul_of_mem_hull g J (j := j) hp
    refine ⟨f + c • ((s - (a + b))⁻¹ • (fu + fv)), P.add_mem hf (P.smul_mem hc hf1),
      h + c • ((s - (a + b))⁻¹ • (hu' + hv')), Submodule.add_mem _ hh
        (Submodule.smul_mem _ ⟨c, hc⟩ hh1), ?_⟩
    change f + c • ((s - (a + b))⁻¹ • (fu + fv)) + (h + c • ((s - (a + b))⁻¹ • (hu' + hv'))) =
      f + (h + c • g j)
    rw [hgmem]
    simp only [smul_add]
    abel
  · have hlt' := not_lt.mp hlt
    have hΘeq := congrArg Θ hs'
    simp only [map_add, map_smul, smul_eq_mul] at hΘeq
    have hge : 0 ≤ (a + b - s) * Θ (g j) := mul_nonneg (by linarith) hgj.le
    have h1 : Θ fu = 0 := by nlinarith
    have h2 : Θ fv = 0 := by nlinarith
    have h3 : Θ hu' = 0 := by nlinarith
    have h4 : Θ hv' = 0 := by nlinarith
    have e1 := hΘ0 _ (hP hfu) h1
    have e2 := hΘ0 _ (hP hfv) h2
    have e3 := hΘ0 _ (hHN hu'm) h3
    have e4 := hΘ0 _ (hHN hv'm) h4
    subst e1 e2 e3 e4
    exact ⟨⟨a, ha, by simp⟩, ⟨b, hb, by simp⟩⟩

end Helpers

section Main

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- The statement of
`IsLogCanonical.exists_isExtremalRay_relativeClosedConeOfCurves_eq_add_hull`. -/
private theorem exists_isExtremalRay_aux
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : MMP.Mori.IsProjectiveVariety ℂ sX)
    (hU : MMP.Mori.IsProjectiveVariety ℂ sU) (hUn : MMP.Mori.IsNormalVariety ℂ sU)
    (π : X ⟶ U) (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X}
    {A B Δ₀ : RDivisor X} (hΔ : IsLogCanonical sX n K (A + B))
    (hA : IsRelativelyAmple π A) (hA₀ : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → ProperCurve sX)
      (hC : ∀ j, (C j).IsContractedBy π),
      (∀ j, IsExtremalRay ℝ
        (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π))
        {w | ∃ c : ℝ, 0 ≤ c ∧ c • (C j).relativeClass π (hC j) = w}) ∧
      ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ i, (L i).IsCartier),
        Divisor.toRDivisor K + (A + B) = ∑ i, r i • Divisor.toRDivisor (L i) →
        (∀ j, ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf
              ((C j).relativeClass π (hC j))) < 0) ∧
        (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) =
          {z | z ∈ relativeClosedConeOfCurves sX π ∧
            0 ≤ ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf z)} +
          (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass π (hC j)) :
            Set (RelativeNumericalCurveClasses sX π)) := by
  classical
  haveI := hX
  haveI := hU
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  haveI : AlgebraicGeometry.IsVariety ℂ sU := hU.toIsVariety
  have hfp : IsProjective π := hX.isProjective_of_comp_eq hπ
  obtain ⟨ι, hfin, C, hC, -, hdec⟩ :=
    IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_of_isRelativelyAmple hX hU hUn π
      hπ hΔ hA hA₀ hB hΔ₀
  haveI := hfin
  obtain ⟨-, -, hCc, -⟩ := id hΔ
  obtain ⟨m₀, r₀, L₀, hL₀, hKAB₀⟩ := hCc
  have hKAB : Divisor.toRDivisor K + (A + B) = ∑ i, r₀ i • Divisor.toRDivisor (L₀ i) := hKAB₀
  let N : PointedCone ℝ (RelativeNumericalCurveClasses sX π) := relativeClosedConeOfCurves sX π
  let Φ := RelativeNumericalCurveClasses.presentationDegree sX π r₀ L₀ hL₀
  have hind : ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ i, (L i).IsCartier),
      Divisor.toRDivisor K + (A + B) = ∑ i, r i • Divisor.toRDivisor (L i) →
      ∀ z, ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
        RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf z) = Φ z := by
    intro m r L hL hpres z
    have h2 := RelativeNumericalCurveClasses.sum_mul_cartierDegree_eq_of_sum_smul_eq π z r L hL
      r₀ L₀ hL₀ (hpres.symm.trans hKAB)
    refine h2.trans ?_
    simp [Φ, RelativeNumericalCurveClasses.presentationDegree,
      RelativeNumericalCurveClasses.divisorDegree, RelativeNumericalCurveClasses.cartierDegree]
  obtain ⟨n₁, a₁, H₁, hn₁, ha₁, hH₁, hAeq⟩ := hA
  let Θ := RelativeNumericalCurveClasses.presentationDegree sX π a₁ H₁ (fun j => (hH₁ j).1)
  have hΘ : ∀ z ∈ N, z ≠ 0 → 0 < Θ z := by
    intro z hz hz0
    simp only [Θ, RelativeNumericalCurveClasses.presentationDegree, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    haveI : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
    exact Finset.sum_pos (fun j _ => mul_pos (ha₁ j)
      (RelativeNumericalCurveClasses.divisorDegree_pos_of_isRelativelyAmpleCartier sX π sU hfp hπ
        (hH₁ j) z hz hz0)) Finset.univ_nonempty
  let P : PointedCone ℝ (RelativeNumericalCurveClasses sX π) :=
    { carrier := {z | z ∈ N ∧ 0 ≤ Φ z}
      add_mem' := fun {x y} hx hy => ⟨N.add_mem hx.1 hy.1, by
        rw [map_add]; linarith [hx.2, hy.2]⟩
      zero_mem' := ⟨N.zero_mem, by simp⟩
      smul_mem' := fun c z hz => ⟨Submodule.smul_mem N c hz.1, by
        change 0 ≤ Φ ((c : ℝ) • z)
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg c.2 hz.2⟩ }
  have hPN : P ≤ N := fun z hz => hz.1
  let g : ι → RelativeNumericalCurveClasses sX π := fun j => (C j).relativeClass π (hC j)
  have hg : ∀ j, g j ∈ N := fun j => by
    change (C j).relativeClass π (hC j) ∈ relativeClosedConeOfCurves sX π
    rw [← SetLike.mem_coe, coe_relativeClosedConeOfCurves]
    exact subset_closure (relativeClass_mem_relativeConeOfCurves (hC j))
  obtain ⟨hneg, heq⟩ := hdec m₀ r₀ L₀ hL₀ hKAB
  have hΦneg : ∀ j, Φ (g j) < 0 := fun j => by
    rw [← hind m₀ r₀ L₀ hL₀ hKAB]
    exact hneg j
  have hg0 : ∀ j, g j ≠ 0 := fun j h0 => (hΦneg j).ne (by rw [h0, map_zero])
  have heqΦ : (N : Set (RelativeNumericalCurveClasses sX π)) =
      (P : Set (RelativeNumericalCurveClasses sX π)) +
        (PointedCone.hull ℝ (Set.range g) : Set (RelativeNumericalCurveClasses sX π)) := by
    have h := heq
    simp only [hind m₀ r₀ L₀ hL₀ hKAB] at h
    exact h
  obtain ⟨J, hJeq, hJext⟩ := exists_finset_isExtremal_aux N P hPN Θ hΘ g hg hg0 heqΦ
  refine ⟨↥J, inferInstance, fun j => C j.1, fun j => hC j.1, fun j => ?_, ?_⟩
  · refine ⟨⟨?_, ⟨⟨0, le_rfl, zero_smul _ _⟩, ?_⟩, ?_, hJext j.1 j.2⟩, g j.1, hg0 j.1, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact N.smul_mem hc (hg j.1)
    · rintro _ ⟨c, hc, rfl⟩ c' hc'
      exact ⟨c' * c, mul_nonneg hc'.le hc, by rw [mul_smul]⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
      exact ⟨c + c', add_nonneg hc hc', by rw [add_smul]⟩
  · intro m r L hL hpres
    refine ⟨fun j => (hdec m r L hL hpres).1 j.1, ?_⟩
    simp only [hind m r L hL hpres]
    have hr : Set.range (fun j : ↥J => g j.1) = g '' (J : Set ι) := by
      ext x; simp
    rw [hr]
    exact hJeq

end Main

/-- **The negative part of the cone is spanned by finitely many extremal rays.** Let
`π : X ⟶ U` be a morphism of normal complex projective varieties, `(X, A + B)` a log canonical
pair with `A ≥ 0` a `π`-ample `ℝ`-Cartier divisor and `B ≥ 0`, and `(X, Δ₀)` a Kawamata log
terminal pair. Then there are finitely many curves `C j` contracted by `π` such that each
half-line `ℝ_{≥0} [C j]` is an extremal ray of `NE̅(X/U)` and, for every presentation
`K_X + A + B = ∑ᵢ rᵢ Lᵢ` by Cartier divisors, `(K_X + A + B) · [C j] < 0` for every `j` and
`NE̅(X/U)` is the sum of its part where `K_X + A + B` is non-negative and these rays. -/
@[mmp "lem_bcv_scaling_cone_extremal_rays"]
public theorem IsLogCanonical.exists_isExtremalRay_relativeClosedConeOfCurves_eq_add_hull
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : MMP.Mori.IsProjectiveVariety ℂ sX)
    (hU : MMP.Mori.IsProjectiveVariety ℂ sU) (hUn : MMP.Mori.IsNormalVariety ℂ sU)
    (π : X ⟶ U) (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X}
    {A B Δ₀ : RDivisor X} (hΔ : IsLogCanonical sX n K (A + B))
    (hA : IsRelativelyAmple π A) (hA₀ : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → ProperCurve sX)
      (hC : ∀ j, (C j).IsContractedBy π),
      (∀ j, IsExtremalRay ℝ
        (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π))
        {w | ∃ c : ℝ, 0 ≤ c ∧ c • (C j).relativeClass π (hC j) = w}) ∧
      ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ i, (L i).IsCartier),
        Divisor.toRDivisor K + (A + B) = ∑ i, r i • Divisor.toRDivisor (L i) →
        (∀ j, ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf
              ((C j).relativeClass π (hC j))) < 0) ∧
        (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) =
          {z | z ∈ relativeClosedConeOfCurves sX π ∧
            0 ≤ ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sX π (L i).divisorialSheaf z)} +
          (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass π (hC j)) :
            Set (RelativeNumericalCurveClasses sX π)) :=
  exists_isExtremalRay_aux hX hU hUn π hπ hΔ hA hA₀ hB hΔ₀

end MMP.Flips
