module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Toroidal.Vertical
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Normalization.BaseChangeComponentsProjective
public import MMP.AlgebraicGeometry.Toroidal.ReducedFibres.AdaptedVerticalChart
public import MMP.AlgebraicGeometry.Toroidal.ReducedFibres.ChartToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.ReducedFibres.EtaleCoverCharts
public import MMP.AlgebraicGeometry.Toroidal.ReducedFibres.LocalNormalizedBaseChange
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
import all MMP.Analysis.Convex.Fan.WeaklySemistable.VerticalSublattice
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Flat
import all MMP.AlgebraicGeometry.Toroidal.Chart.RayOnAxis
import all MMP.AlgebraicGeometry.Toroidal.RemoveHorizontalDivisors

/-!
# Reduced fibres after a Kummer cover of the base

Let `X` be a normal projective variety over an algebraically closed field `k` of characteristic
zero, `(B, D_B = ∑_{i ∈ I} D_i)` a smooth projective variety with a reduced snc divisor, and
`f : X → B` a projective surjective morphism which is vertical toroidal over `(B, D_B)`. Let
`m_i` be positive integers such that `ord_E(f^* D_i) ∣ m_i` for every prime divisor
`E ⊆ f⁻¹(D_i)` of `X` (for instance the least common multiple of these orders). Let
`p : B' → B` be a finite surjective morphism such that `B'` is smooth, `D_{B'} = p⁻¹(D_B)_red` is
a reduced snc divisor, and `p` is étale-locally the Kummer cover of degrees `m_i` of the
coordinates of `D_B`: at every closed point `b' ∈ B'` there are snc charts `(q, b'', z, i)` of
`(B, D_B)` at `p(b')` and `(q', b''', z', i')` of `(B', D_{B'})` at `b'` with the same number of
coordinates, `i'(j) ⊆ p⁻¹(D_{i(j)})`, and a morphism `r : V' → V` with `q ∘ r = p ∘ q'`,
`r(b''') = b''` and `z ∘ r = [m] ∘ z'`. Then for every connected component `X'_c` of the
normalization `X'` of `X ×_B B'`, the morphism `X'_c → X' → X ×_B B' → B'` is weakly semistable
over `(B', D_{B'})`.

## Main results

* `IsVerticalToroidal.isWeaklySemistable_connectedComponent_normalizationScheme`: every
  connected component of the normalization of `X ×_B B'` is weakly semistable over
  `(B', D_{B'})`.

## Implementation notes

* The base field is an algebraically closed field `k` of characteristic zero in place of `ℂ`.
* Abramovich–Karu take `m_i` to be the least common multiple of the orders `ord_E(f^* D_i)` over
  the prime divisors `E ⊆ f⁻¹(D_i)` (and `m_i = 1` if there is none). The proof only uses that
  every such order divides `m_i`, so the statement is made for any positive common multiples. The
  multiplicities are a function `m` on the prime divisors of `B`; its values off `D_B.support`
  play no role. The order `ord_E(f^* D_i)` is the coefficient of `E` in any pull-back
  `Mori.Divisor.IsPullback` of the prime divisor `D_i`, regarded as `Finsupp.single D_i 1`.
* A vertical toroidal morphism is, for Abramovich–Karu, a dominant morphism from a normal
  variety; the normality of `X` is a hypothesis. Projectivity of `X` and of `B'` over `k` is not
  assumed: it follows from the projectivity of `f` and of `B` and the finiteness of `p`.
* The instances `IsLocallyNoetherian` and `IsNormal` on `X` and `B`, which follow from the
  hypotheses that `X` is a normal variety and `(B, D_B)` is an snc pair, are needed to speak of
  pull-backs of divisors.
* "`B'` is a smooth variety and `D_{B'}` is a reduced snc divisor" is `IsSNCPair` for `B'`
  with structure morphism `p ≫ s_B` and the divisor `Mori.preimageDivisor p D_B.supp`.
* The equation `z ∘ r = [m] ∘ z'` is stated on coordinates: `r^*` sends the `j`-th coordinate
  `z_j` of `V` to `z'_j ^ {m_{i(j)}}`.
* The normalization of `X ×_B B'` is `AlgebraicGeometry.Scheme.normalizationScheme`, formed under
  the finiteness `hY` of the irreducible components of quasi-compact opens. A connected component
  is an open subscheme `Z` whose underlying set is `connectedComponent z` for some point `z`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], Proposition 5.1
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

attribute [local instance] ToroidalChart.addCommGroup

namespace GivenCoverAux

/-! ### Lattice lemmas -/

private lemma exists_D {N : Type} [AddCommGroup N] {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (m : Fin n → ℕ) (hm : ∀ j, 0 < m j) (Nb : Submodule ℤ N)
    (hNb : ∀ x : N, x ∈ Nb ↔ ∀ j, (m j : ℤ) ∣ φ x j) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : N, D • x ∈ Nb := by
  refine ⟨∏ j, m j, Finset.prod_pos fun j _ => hm j, fun x => ?_⟩
  rw [hNb]
  intro j
  rw [map_nsmul]
  simp only [Pi.smul_apply, nsmul_eq_mul]
  refine Dvd.dvd.mul_right ?_ _
  exact_mod_cast Finset.dvd_prod_of_mem m (Finset.mem_univ j)

private lemma salient_comap {N : Type} [AddCommGroup N] (Nb : Submodule ℤ N) (D : ℕ) (hD : 0 < D)
    (hDN : ∀ x : N, D • x ∈ Nb) {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) :
    ((σ.comap (Nb.subtype.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) :
      ConvexCone ℝ (ℝ ⊗[ℤ] Nb)).Salient := by
  intro x hx hx0 hnx
  have hcoe : (Nb.subtype.baseChange ℝ : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) =
      (incEquiv Nb D hD hDN : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) := rfl
  have hx' : Nb.subtype.baseChange ℝ x ∈ σ := hx
  have hnx' : Nb.subtype.baseChange ℝ (-x) ∈ σ := hnx
  rw [map_neg] at hnx'
  refine hσs _ hx' ?_ hnx'
  intro h0
  apply hx0
  rw [hcoe] at h0
  exact (incEquiv Nb D hD hDN).injective (by simpa using h0)

private lemma isRationalPolyhedral_comap {N : Type} [AddCommGroup N] (Nb : Submodule ℤ N) (D : ℕ)
    (hD : 0 < D) (hDN : ∀ x : N, D • x ∈ Nb) {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) :
    PointedCone.IsRationalPolyhedral
      (σ.comap (Nb.subtype.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) := by
  classical
  obtain ⟨S, hS⟩ := hσ
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨S.image (scaleHom Nb D hDN), ?_⟩
  ext x
  have hx : x ∈ σ.comap (Nb.subtype.baseChange ℝ) ↔ (incEquiv Nb D hD hDN) x ∈ σ := Iff.rfl
  rw [hx, hS]
  set f := incEquiv Nb D hD hDN with hf
  have hfw : ∀ s : N, f ((1 : ℝ) ⊗ₜ[ℤ] (scaleHom Nb D hDN s)) = (D : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] s) := by
    intro s
    have h := coe_scaleHom Nb D hDN s
    show Nb.subtype.baseChange ℝ _ = _
    simp [h, ← Nat.cast_smul_eq_nsmul ℝ]
  have hfs : ∀ s : N, f.symm ((1 : ℝ) ⊗ₜ[ℤ] s) =
      (D : ℝ)⁻¹ • ((1 : ℝ) ⊗ₜ[ℤ] (scaleHom Nb D hDN s)) := by
    intro s
    rw [LinearEquiv.symm_apply_eq, map_smul, hfw, smul_smul, inv_mul_cancel₀ hD', one_smul]
  have hDpos : (0 : ℝ) ≤ (D : ℝ)⁻¹ := by positivity
  have hDpos' : (0 : ℝ) ≤ (D : ℝ) := by positivity
  constructor
  · intro h
    have key : ∀ y ∈ PointedCone.hull ℝ ((fun l => (1:ℝ) ⊗ₜ[ℤ] l) '' (S : Set N)),
        f.symm y ∈ PointedCone.hull ℝ ((fun l => (1:ℝ) ⊗ₜ[ℤ] l) ''
          ((S.image (scaleHom Nb D hDN) : Finset Nb) : Set Nb)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, rfl⟩ := hy
        rw [hfs]
        have hmem : (1 : ℝ) ⊗ₜ[ℤ] (scaleHom Nb D hDN s) ∈
            PointedCone.hull ℝ ((fun l => (1:ℝ) ⊗ₜ[ℤ] l) ''
              ((S.image (scaleHom Nb D hDN) : Finset Nb) : Set Nb)) :=
          PointedCone.subset_hull ⟨scaleHom Nb D hDN s, by simpa using ⟨s, hs, rfl⟩, rfl⟩
        exact Submodule.smul_mem _ (⟨(D : ℝ)⁻¹, hDpos⟩ : {c : ℝ // 0 ≤ c}) hmem
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha =>
        have : f.symm (c • a) = c • f.symm a :=
          LinearMap.map_smul_of_tower (f.symm.toLinearMap : ℝ ⊗[ℤ] N →ₗ[ℝ] ℝ ⊗[ℤ] Nb) c a
        rw [this]
        exact Submodule.smul_mem _ c ha
    simpa using key _ h
  · intro h
    have key : ∀ y ∈ PointedCone.hull ℝ ((fun l => (1:ℝ) ⊗ₜ[ℤ] l) ''
          ((S.image (scaleHom Nb D hDN) : Finset Nb) : Set Nb)),
        f y ∈ PointedCone.hull ℝ ((fun l => (1:ℝ) ⊗ₜ[ℤ] l) '' (S : Set N)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (by simpa using ht)
        show f ((1 : ℝ) ⊗ₜ[ℤ] (scaleHom Nb D hDN s)) ∈ _
        rw [hfw]
        exact Submodule.smul_mem _ (⟨(D : ℝ), hDpos'⟩ : {c : ℝ // 0 ≤ c})
          (PointedCone.subset_hull ⟨s, hs, rfl⟩)
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha =>
        have : f (c • a) = c • f a :=
          LinearMap.map_smul_of_tower (f.toLinearMap : ℝ ⊗[ℤ] Nb →ₗ[ℝ] ℝ ⊗[ℤ] N) c a
        rw [this]
        exact Submodule.smul_mem _ c ha
    exact key _ h

/-- The map `φ^♭ = (φ / m)` on the sublattice `N^♭`. -/
private lemma exists_phib {N : Type} [AddCommGroup N] {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (m : Fin n → ℕ) (hm : ∀ j, 0 < m j) (Nb : Submodule ℤ N)
    (hNb : ∀ x : N, x ∈ Nb ↔ ∀ j, (m j : ℤ) ∣ φ x j) :
    ∃ φb : Nb →ₗ[ℤ] (Fin n → ℤ), ∀ (x : Nb) (j : Fin n), (m j : ℤ) * φb x j = φ x j := by
  have hd : ∀ (x : Nb) (j : Fin n), (m j : ℤ) ∣ φ x j := fun x j => (hNb x).1 x.2 j
  refine ⟨{ toFun := fun x j => φ x j / (m j : ℤ)
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro x y
    funext j
    have h1 : φ ((x + y : Nb) : N) j = φ x j + φ y j := by simp
    show φ ((x + y : Nb) : N) j / (m j : ℤ) = φ x j / (m j : ℤ) + φ y j / (m j : ℤ)
    rw [h1]
    exact Int.add_ediv_of_dvd_left (hd x j)
  · intro r x
    funext j
    have h1 : φ ((r • x : Nb) : N) j = r * φ x j := by simp
    show φ ((r • x : Nb) : N) j / (m j : ℤ) = r * (φ x j / (m j : ℤ))
    rw [h1]
    exact Int.mul_ediv_assoc r (hd x j)
  · intro x j
    exact Int.mul_ediv_cancel' (hd x j)

/-- A map to `ℤ^n` hitting a nonzero multiple of each basis vector is surjective over `ℚ`. -/
private lemma surjective_baseChange_rat {N : Type} [AddCommGroup N] {n : ℕ}
    (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : ∀ j : Fin n, ∃ (v : N) (a : ℤ), 0 < a ∧ φ v = Pi.single j a) :
    Function.Surjective (φ.baseChange ℚ) := by
  classical
  have he : ∀ j : Fin n, ∃ u : ℚ ⊗[ℤ] N,
      φ.baseChange ℚ u = (1 : ℚ) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
    intro j
    obtain ⟨v, a, ha, hv⟩ := h j
    refine ⟨(a : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] v), ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have h1 : (Pi.single j a : Fin n → ℤ) = a • (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
      ext i; by_cases hi : i = j <;> simp [Pi.single_apply, hi]
    rw [map_smul, LinearMap.baseChange_tmul, hv, h1, TensorProduct.tmul_smul,
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ ha', one_smul]
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul q t =>
    have ht : t = ∑ j, t j • (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    choose u hu using he
    refine ⟨∑ j, ((t j : ℚ) * q) • u j, ?_⟩
    rw [map_sum]
    conv_rhs => rw [ht, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hu, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [smul_tmul', smul_eq_mul, mul_one, mul_comm]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩

/-! ### Points and schemes -/

/-- A point of a scheme étale over a scheme locally of finite type over a field, lying over a
closed point, is closed. -/
private theorem isClosed_singleton_of_etale' {k : Type u} [Field k] {V B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sB] (q : V ⟶ B) [Etale q] (b : V)
    (hb : IsClosed ({q.base b} : Set B)) : IsClosed ({b} : Set V) := by
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : LocallyOfFiniteType (q ≫ sB) := inferInstance
  haveI := LocallyOfFiniteType.jacobsonSpace (q ≫ sB)
  haveI := LocallyOfFiniteType.jacobsonSpace sB
  have h1 : LocallyOfFiniteType (B.fromSpecResidueField (q.base b)) :=
    isClosed_singleton_iff_locallyOfFiniteType.1 hb
  have h2 : (q.residueFieldMap b).hom.FiniteType :=
    (MMP.Etale.stalkMap_structure q b).2.2.2.1.finiteType
  have h3 : LocallyOfFiniteType (Spec.map (q.residueFieldMap b)) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact h2
  have h4 : LocallyOfFiniteType (V.fromSpecResidueField b ≫ q) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  have := locallyOfFiniteType_of_comp (V.fromSpecResidueField b) q
  exact isClosed_singleton_iff_locallyOfFiniteType.2 this

/-- Transport of an snc chart along an equality of base points. -/
private lemma isSNCChart_congr_point {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b₁ b₂ : B} (h : b₁ = b₂) {V : Scheme.{u}}
    {q : V ⟶ B} {b' : V} {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b₁ ∈ E.support}}
    (hc : IsSNCChart sB D b₁ q b' z i) :
    IsSNCChart sB D b₂ q b' z (fun j => ⟨(i j).1, (i j).2.1, h ▸ (i j).2.2⟩) := by
  subst h
  exact hc

/-- Every point of a normal locally noetherian scheme has an affine integral open neighbourhood
inside any given open neighbourhood. -/
private lemma exists_integral_affine_openImmersion_subset {P : Scheme.{u}} [IsNormal P]
    [IsLocallyNoetherian P] (b : P) (O : Set P) (hO : IsOpen O) (hb : b ∈ O) :
    ∃ (V : Scheme.{u}) (j : V ⟶ P) (v : V), IsOpenImmersion j ∧ IsAffine V ∧ IsIntegral V ∧
      j.base v = b ∧ Set.range j.base ⊆ O := by
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := P)
  set c := ConnectedComponents.mk b with hc
  have hbU : b ∈ (U c : Set P) := by rw [hU]; rfl
  haveI : IsIntegral (U c) := (hUi c).1
  let b' : (U c).toScheme := ⟨b, hbU⟩
  obtain ⟨W, hW, hbW, hWsub⟩ := exists_isAffineOpen_mem_and_subset
    (X := (U c).toScheme) (x := b') (U := (U c).ι ⁻¹ᵁ ⟨O, hO⟩) hb
  haveI : Nonempty W := ⟨⟨b', hbW⟩⟩
  haveI : IsAffine W.toScheme := hW
  refine ⟨W.toScheme, W.ι ≫ (U c).ι, ⟨b', hbW⟩, inferInstance, inferInstance, inferInstance,
    rfl, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact hWsub w.2

private theorem eq_of_specializes_of_isClosed' {T : Type*} [TopologicalSpace T] {a b : T}
    (h : a ⤳ b) (ha : IsClosed ({a} : Set T)) : b = a := by
  have := specializes_iff_mem_closure.mp h
  rwa [ha.closure_eq] at this

private theorem coe_comap_eq' {N : Type} [AddCommGroup N]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (Nb : Submodule ℤ N) :
    ((σ.comap (Nb.subtype.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) :
      Set (ℝ ⊗[ℤ] Nb)) =
      (Nb.subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)) := by
  first | rfl | exact Set.ext fun _ => Iff.rfl | simp

private theorem mapsTo_nb' {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    {m : Fin n → ℕ} (hm : ∀ j, 0 < m j)
    (Nb : Submodule ℤ N) (φb : Nb →ₗ[ℤ] (Fin n → ℤ))
    (hφb : ∀ (x : Nb) (j : Fin n), (m j : ℤ) * φb x j = φ x j) :
    Set.MapsTo (φb.baseChange ℝ) ((Nb.subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} := by
  intro u hu j
  have key : ∀ v,
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (φ.baseChange ℝ (Nb.subtype.baseChange ℝ v)) (1 ⊗ₜ LinearMap.proj j) =
      (m j : ℝ) * pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (φb.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [← hφb]; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm j)).1
    (le_of_le_of_eq (hφσ hu j) (key u))

/-- The base change of an open immersion `j : A ⟶ Y` along `q' : V' ⟶ B'` over `s : Y ⟶ B'`. -/
private theorem isOpenImmersion_pullbackMap {A Y B' V' : Scheme.{u}} (j : A ⟶ Y) [IsOpenImmersion j]
    (s : Y ⟶ B') (q' : V' ⟶ B') :
    IsOpenImmersion (pullback.map (j ≫ s) q' s q' j (𝟙 _) (𝟙 _) (by simp) (by simp)) := by
  have hT : IsPullback (pullback.map (j ≫ s) q' s q' j (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.fst (j ≫ s) q') (pullback.fst s q') j := by
    refine IsPullback.of_right (h₁₂ := pullback.snd s q') (v₁₂ := pullback.fst s q')
      (v₁₃ := q') (h₂₂ := s) ?_ (by simp) (IsPullback.of_hasPullback s q').flip
    have := (IsPullback.of_hasPullback (j ≫ s) q').flip
    simpa using this
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hT.flip inferInstance

private lemma isVariety_of_isAffine' {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsAffine X] [IsIntegral X] [LocallyOfFiniteType s] :
    AlgebraicGeometry.IsVariety k s :=
  (MMP.Mori.isVariety_iff k s).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Restricting the étale charts `p^ν`, `c^ν` to an affine integral neighbourhood of `w^ν` lying
over `Z ×_{B'} V'` and over one summand. -/
private theorem exists_affine_restriction
    {k : Type u} [Field k] {Y B' V' Wν A S : Scheme.{u}} (sB' : B' ⟶ Spec (.of k))
    (s : Y ⟶ B') (q' : V' ⟶ B')
    (Zo : Y.Opens) (x' : Zo)
    (pν : Wν ⟶ pullback s q') [Etale pν]
    {C : Type u} [Nonempty C] (τ : A ⟶ S) (ζ : V' ⟶ S)
    (cν : Wν ⟶ ∐ fun _ : C => pullback τ ζ) [Etale cν]
    (hcomm : pν ≫ pullback.snd s q' = cν ≫ Sigma.desc (fun _ => pullback.snd τ ζ))
    (wν : Wν) (hw1 : (pν ≫ pullback.fst s q').base wν = Zo.ι.base x')
    [IsNormal Wν] [IsLocallyNoetherian Wν]
    [LocallyOfFiniteType (pν ≫ pullback.snd s q' ≫ q' ≫ sB')] :
    ∃ (W : Scheme.{u}) (P : W ⟶ pullback (Zo.ι ≫ s) q') (C0 : W ⟶ pullback τ ζ) (w : W),
      AlgebraicGeometry.IsVariety k (P ≫ pullback.snd (Zo.ι ≫ s) q' ≫ q' ≫ sB') ∧
      Etale P ∧ Etale C0 ∧ C0 ≫ pullback.snd τ ζ = P ≫ pullback.snd (Zo.ι ≫ s) q' ∧
      (P ≫ pullback.fst (Zo.ι ≫ s) q').base w = x' ∧
      (P ≫ pullback.snd (Zo.ι ≫ s) q').base w = (pν ≫ pullback.snd s q').base wν := by
  classical
  have hγ : ∃ γ : C, cν.base wν ∈
      Set.range (Sigma.ι (fun _ : C => pullback τ ζ) γ).base := by
    obtain ⟨γ, y, hy⟩ := (sigmaOpenCover (fun _ : C => pullback τ ζ)).exists_eq (cν.base wν)
    exact ⟨γ, y, hy⟩
  obtain ⟨γ0, y0, hy0'⟩ := hγ
  set ιγ : pullback τ ζ ⟶ ∐ fun _ : C => pullback τ ζ :=
    Sigma.ι (fun _ : C => pullback τ ζ) γ0 with hιγ
  have hO1 : IsOpen ((pν ≫ pullback.fst s q').base ⁻¹' Set.range Zo.ι.base) :=
    Zo.ι.isOpenEmbedding.isOpen_range.preimage (pν ≫ pullback.fst s q').continuous
  have hO2 : IsOpen (cν.base ⁻¹' Set.range ιγ.base) :=
    ιγ.isOpenEmbedding.isOpen_range.preimage cν.continuous
  obtain ⟨W, j, w, hj, hWa, hWi, hjw, hjO⟩ :=
    exists_integral_affine_openImmersion_subset wν _ (hO1.inter hO2)
      ⟨⟨x', hw1.symm⟩, ⟨y0, hy0'⟩⟩
  haveI := hj
  haveI := hWa
  haveI := hWi
  have h1 : Set.range (j ≫ pν ≫ pullback.fst s q').base ⊆ Set.range Zo.ι.base := by
    rintro _ ⟨u, rfl⟩
    exact (hjO ⟨u, rfl⟩).1
  have h2 : Set.range (j ≫ cν).base ⊆ Set.range ιγ.base := by
    rintro _ ⟨u, rfl⟩
    exact (hjO ⟨u, rfl⟩).2
  set a : W ⟶ Zo.toScheme := IsOpenImmersion.lift Zo.ι (j ≫ pν ≫ pullback.fst s q') h1 with ha
  have ha' : a ≫ Zo.ι = j ≫ pν ≫ pullback.fst s q' := IsOpenImmersion.lift_fac _ _ _
  set C0 : W ⟶ pullback τ ζ := IsOpenImmersion.lift ιγ (j ≫ cν) h2 with hC0
  have hC0' : C0 ≫ ιγ = j ≫ cν := IsOpenImmersion.lift_fac _ _ _
  have hcond : a ≫ Zo.ι ≫ s = (j ≫ pν ≫ pullback.snd s q') ≫ q' := by
    rw [← Category.assoc, ha']
    simp [pullback.condition]
  set P : W ⟶ pullback (Zo.ι ≫ s) q' := pullback.lift a (j ≫ pν ≫ pullback.snd s q') hcond
    with hP
  have hPfst : P ≫ pullback.fst (Zo.ι ≫ s) q' = a := by simp [hP]
  have hPsnd : P ≫ pullback.snd (Zo.ι ≫ s) q' = j ≫ pν ≫ pullback.snd s q' := by simp [hP]
  haveI hJ := isOpenImmersion_pullbackMap Zo.ι s q'
  have hPJ : P ≫ pullback.map (Zo.ι ≫ s) q' s q' Zo.ι (𝟙 _) (𝟙 _) (by simp) (by simp) =
      j ≫ pν := by
    apply pullback.hom_ext
    · have hJfst : pullback.map (Zo.ι ≫ s) q' s q' Zo.ι (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
          pullback.fst s q' = pullback.fst (Zo.ι ≫ s) q' ≫ Zo.ι := by simp [pullback.map]
      rw [Category.assoc, hJfst, ← Category.assoc, hPfst, ha', Category.assoc]
    · have hJsnd : pullback.map (Zo.ι ≫ s) q' s q' Zo.ι (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
          pullback.snd s q' = pullback.snd (Zo.ι ≫ s) q' := by simp [pullback.map]
      rw [Category.assoc, hJsnd, hPsnd, Category.assoc]
  have hPe : Etale P :=
    MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) P _ inferInstance
      (by rw [hPJ]; infer_instance)
  have hCe : Etale C0 :=
    MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) C0 ιγ inferInstance
      (by rw [hC0']; infer_instance)
  refine ⟨W, P, C0, w, ?_, hPe, hCe, ?_, ?_, ?_⟩
  · haveI : LocallyOfFiniteType (P ≫ pullback.snd (Zo.ι ≫ s) q' ≫ q' ≫ sB') := by
      rw [← Category.assoc P, hPsnd]
      simp only [Category.assoc]
      infer_instance
    exact isVariety_of_isAffine' _
  · have : C0 ≫ pullback.snd τ ζ = C0 ≫ ιγ ≫ Sigma.desc (fun _ : C => pullback.snd τ ζ) := by
      rw [hιγ, Sigma.ι_desc]
    rw [this, ← Category.assoc, hC0', Category.assoc, ← hcomm, hPsnd]
  · rw [hPfst]
    apply Zo.ι.isOpenEmbedding.injective
    have : Zo.ι.base (a.base w) = (a ≫ Zo.ι).base w := rfl
    rw [this, ha']
    show (pν ≫ pullback.fst s q').base (j.base w) = _
    rw [hjw]; exact hw1
  · rw [hPsnd]
    show (pν ≫ pullback.snd s q').base (j.base w) = _
    rw [hjw]

/-- If `C0 : W ⟶ T0 ×_S V'` is étale and `T0` is flat of finite presentation, the image of `W` in
`B'` through `V'` contains a nonempty open subset which lies in the image of `g`. -/
private theorem exists_open_subset_range_of_flat
    {Zs B' V' W A S : Scheme.{u}} [IsLocallyNoetherian S] (g : Zs ⟶ B') (q' : V' ⟶ B') [Etale q']
    (T0 : A ⟶ S) (hT : Flat T0) (hTl : LocallyOfFiniteType T0) (ζ : V' ⟶ S)
    (P : W ⟶ pullback g q') (C0 : W ⟶ pullback T0 ζ) [Etale C0]
    (hC : C0 ≫ pullback.snd T0 ζ = P ≫ pullback.snd g q') (w : W) :
    ∃ O : Set B', IsOpen O ∧ O.Nonempty ∧ O ⊆ Set.range g.base := by
  haveI := hT
  haveI := hTl
  haveI : LocallyOfFinitePresentation T0 := inferInstance
  haveI : Flat (pullback.snd T0 ζ) := inferInstance
  haveI : LocallyOfFinitePresentation (pullback.snd T0 ζ) := inferInstance
  have h1 : IsOpenMap (pullback.snd T0 ζ).base := Scheme.Hom.isOpenMap_of_flat _
  have h2 : IsOpenMap C0.base := Scheme.Hom.isOpenMap_of_flat _
  have h3 : IsOpenMap q'.base := Scheme.Hom.isOpenMap_of_flat _
  have h4 : IsOpen (Set.range (C0 ≫ pullback.snd T0 ζ).base) := by
    have := (h1.comp h2) Set.univ isOpen_univ
    rwa [Set.image_univ] at this
  refine ⟨q'.base '' Set.range (C0 ≫ pullback.snd T0 ζ).base, h3 _ h4,
    ⟨q'.base ((C0 ≫ pullback.snd T0 ζ).base w), ⟨_, ⟨w, rfl⟩, rfl⟩⟩, ?_⟩
  rintro _ ⟨v, ⟨u, rfl⟩, rfl⟩
  rw [hC]
  refine ⟨(P ≫ pullback.fst g q').base u, ?_⟩
  exact congrArg (fun F => F.base (P.base u)) (pullback.condition (f := g) (g := q'))

/-- A toric morphism composed with an orthant identification is locally of finite type. -/
private theorem lft_toric_comp_homOfVector {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ)) (ρ : Set (ℝ ⊗[ℤ] N))
    (hρ : Set.MapsTo (φ.baseChange ℝ) ρ
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    [Algebra.FiniteType k (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ))]
    (v : ULift.{u} (Fin n) → Γ(Spec (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}))), ⊤)) :
    LocallyOfFiniteType (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
      (fun _ _ => rfl) hρ ≫ AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _))) v) := by
  set T0 := toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
      (fun _ _ => rfl) hρ ≫ AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _))) v with hT0
  suffices h : LocallyOfFiniteType (T0 ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k))) by
    haveI := h
    exact locallyOfFiniteType_of_comp T0 (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k))
  rw [hT0, Category.assoc, AffineSpace.homOfVector_over]
  obtain ⟨Th, hTh⟩ : ∃ Th : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) →ₐ[k] supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ),
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hρ = Spec.map (CommRingCat.ofHom Th.toRingHom) := ⟨_, rfl⟩
  rw [hTh, ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  have : (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})))) ≫ CommRingCat.ofHom Th.toRingHom =
      CommRingCat.ofHom (algebraMap k _) := by
    ext x; simp
  rw [this]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- **The local data at a closed point of a component.** For a closed point `x'` of a clopen `Z`
of the normalization of `X ×_B B'`, the image of `Z` in `B'` contains a nonempty open subset, and,
whenever `D_Z` is a divisor with `Supp D_Z` the preimage of the boundary of `B'`, there is a
toroidal chart of `Z ⟶ B'` at `x'` with respect to `(D_Z, D_{B'})` whose cone is weakly
semistable. -/
private theorem exists_chart_data
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B B' : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian B]
    [IsNormal B] {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} [IsDominant f]
    (hB : IsSNCPair sB DB)
    (hX : IsNormalVariety k (f ≫ sB)) (hf : IsGrothendieckProjective f)
    (hvt : IsVerticalToroidal sB DB f)
    (m : Mori.PrimeDivisor B → ℕ) (hm : ∀ P ∈ DB.support, 0 < m P)
    (hdvd : ∀ P ∈ DB.support, ∀ E : Mori.PrimeDivisor X,
      (E.support : Set X) ⊆ f.base ⁻¹' (P.support : Set B) →
      ∀ (hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉
          DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B))
        (G : Divisor X),
        Divisor.IsPullback f (Finsupp.single P 1 : Divisor B) hD G → G.coeff E ∣ (m P : ℤ))
    (p : B' ⟶ B) [IsFinite p]
    (hB' : IsSNCPair (p ≫ sB) (preimageDivisor p DB.supp))
    (hloc : ∀ b' : B', IsClosed ({b'} : Set B') →
      ∃ (V : Scheme.{u}) (q : V ⟶ B) (b'' : V) (n : ℕ) (z : Fin n → Γ(V, ⊤))
        (i : Fin n → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ p.base b' ∈ E.support})
        (V' : Scheme.{u}) (q' : V' ⟶ B') (b''' : V') (z' : Fin n → Γ(V', ⊤))
        (i' : Fin n → {E : Mori.PrimeDivisor B' //
          E ∈ (preimageDivisor p DB.supp).support ∧ b' ∈ E.support})
        (r : V' ⟶ V),
        IsSNCChart sB DB (p.base b') q b'' z i ∧
        IsSNCChart (p ≫ sB) (preimageDivisor p DB.supp) b' q' b''' z' i' ∧
        (∀ j, (i' j).1.support ⊆ p.base ⁻¹' (i j).1.support) ∧
        r ≫ q = q' ≫ p ∧ r.base b''' = b'' ∧
        ∀ j, r.appTop (z j) = z' j ^ m (i j).1)
    (hY : ∀ U : (pullback f p).Opens, IsCompact (U : Set ↥(pullback f p)) →
      (irreducibleComponents U).Finite)
    (Z : ((pullback f p).normalizationScheme hY).Opens)
    (hZc : IsClosed (Z : Set ((pullback f p).normalizationScheme hY)))
    (x' : Z) (hx' : IsClosed ({x'} : Set Z)) :
    (∃ O : Set B', IsOpen O ∧ O.Nonempty ∧
      O ⊆ Set.range (Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p).base) ∧
    (∀ DX : Divisor Z,
      (DX.supp : Set Z) = (Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p).base ⁻¹'
        ((preimageDivisor p DB.supp).supp : Set B') →
      ∃ c : ToroidalChart (p ≫ sB) (preimageDivisor p DB.supp)
          (Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) DX x',
        letI := c.addCommGroup
        PointedCone.IsWeaklySemistable
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.σ c.φ) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety k (f ≫ sB) := hX.1
  haveI : LocallyOfFiniteType (f ≫ sB) := hXv.toLocallyOfFiniteType
  haveI hfl : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI hB'v : AlgebraicGeometry.IsVariety k (p ≫ sB) := hB'.isVariety
  haveI : LocallyOfFiniteType (p ≫ sB) := hB'v.toLocallyOfFiniteType
  haveI hpl : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p sB
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI hfproper : IsProper f := hf.isProper
  haveI hνfin : IsFinite ((pullback f p).normalization hY) :=
    Scheme.isFinite_normalization
      (isNagataScheme_of_locallyOfFiniteType_over_field k (pullback.fst f p ≫ f ≫ sB)) hY
  haveI hX'n : IsNormal ((pullback f p).normalizationScheme hY) :=
    Scheme.isNormal_normalizationScheme _ hY
  haveI : LocallyOfFiniteType ((pullback f p).normalization hY ≫ pullback.fst f p ≫ f ≫ sB) :=
    inferInstance
  haveI hX'noeth : IsLocallyNoetherian ((pullback f p).normalizationScheme hY) :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((pullback f p).normalization hY ≫ pullback.fst f p ≫ f ≫ sB)
  have hZι : IsClosedMap Z.ι.base := by
    have : Topology.IsClosedEmbedding Z.ι.base :=
      ⟨Z.ι.isOpenEmbedding.isEmbedding, by rw [Scheme.Opens.range_ι]; exact hZc⟩
    exact this.isClosedMap
  haveI : IsProper (pullback.snd f p) := inferInstance
  have hgcl : IsClosedMap
      (Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p).base :=
    (pullback.snd f p).isClosedMap.comp (((pullback f p).normalization hY).isClosedMap.comp hZι)
  obtain ⟨x'', hx''e⟩ : ∃ y : (pullback f p).normalizationScheme hY, y = Z.ι.base x' := ⟨_, rfl⟩
  have hx''c : IsClosed ({x''} : Set _) := by
    have h2 : (Z.ι.base '' {x'} : Set _) = {Z.ι.base x'} := Set.image_singleton
    rw [hx''e, ← h2]
    exact hZι _ hx'
  obtain ⟨b', hb'e⟩ : ∃ y : B',
      y = (Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p).base x' := ⟨_, rfl⟩
  have hb'c : IsClosed ({b'} : Set B') := by
    have h2 : ((Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p).base '' {x'} :
      Set B') = {(Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p).base x'} :=
      Set.image_singleton
    rw [hb'e, ← h2]
    exact hgcl _ hx'
  obtain ⟨c1, c2, c3⟩ := closedPoints_of_locallyOfFiniteType_field k
  obtain ⟨x, hxe⟩ : ∃ y : X,
      y = ((pullback f p).normalization hY ≫ pullback.fst f p).base x'' := ⟨_, rfl⟩
  have hxc : IsClosed ({x} : Set X) := by
    rw [hxe]
    exact c3 ((pullback f p).normalization hY ≫ pullback.fst f p ≫ f ≫ sB) (f ≫ sB)
      ((pullback f p).normalization hY ≫ pullback.fst f p) (Category.assoc _ _ _) _ hx''c
  have hfx : f.base x = p.base b' := by
    rw [hxe, hb'e, hx''e]
    exact congrArg (fun F => F.base (((pullback f p).normalization hY).base (Z.ι.base x')))
      (pullback.condition (f := f) (g := p))
  obtain ⟨V, q, b'', n, z, i, V', q', b''', z', i', r, hc, hc', -, hqr, hrb, hzr⟩ :=
    hloc _ hb'c
  have hcf := isSNCChart_congr_point hfx.symm hc
  obtain ⟨c, e, hn, he, hcq, heb, hcz, hci, hvert, hdv⟩ :=
    IsVerticalToroidal.exists_toroidalChart_isVertical_dvd hB hX hvt m hdvd
      (mem_closedPoints_iff.2 hxc) hcf
  subst hn
  haveI := he
  obtain ⟨V'₂, q'₂, v', z'₂, r₂, hch, hr₂q, hr₂b, hr₂z⟩ :=
    IsSNCChart.exists_isSNCChart_lift_etale hc' p q z r (fun j => m (i j).1) hqr hzr e c.b'
      (heb.trans hrb.symm)
  haveI hcqe : Etale c.q := c.isSNCChart.etale
  have hcb'c : IsClosed ({c.b'} : Set c.V) := by
    refine isClosed_singleton_of_etale' sB c.q c.b' ?_
    rw [c.isSNCChart.base_apply]
    exact c3 (f ≫ sB) sB f rfl x hxc
  haveI : LocallyOfFiniteType (q'₂ ≫ p ≫ sB) := hch.isVariety.toLocallyOfFiniteType
  obtain ⟨v, hv1, hv2⟩ := c2 (q'₂ ≫ p ≫ sB) (closure {v'}) isClosed_closure
    ⟨v', subset_closure rfl⟩
  have hspec : v' ⤳ v := specializes_iff_mem_closure.mpr hv1
  have hq'v : q'₂.base v = b' := by
    have h : q'₂.base v' ⤳ q'₂.base v := hspec.map q'₂.continuous
    rw [hch.base_apply] at h
    exact eq_of_specializes_of_isClosed' h hb'c
  have hr₂v : r₂.base v = c.b' := by
    have h : r₂.base v' ⤳ r₂.base v := hspec.map r₂.continuous
    rw [hr₂b] at h
    exact eq_of_specializes_of_isClosed' h hcb'c
  set mj : Fin c.n → ℕ := fun j => m (i j).1 with hmj
  have hmpos : ∀ j, 0 < mj j := fun j => hm _ (i j).2.1
  set Nb : Submodule ℤ c.N := Submodule.comap c.φ
    (Submodule.pi Set.univ fun j => Ideal.span {(mj j : ℤ)}) with hNbdef
  have hNb : ∀ y : c.N, y ∈ Nb ↔ ∀ j, (mj j : ℤ) ∣ c.φ y j := by
    intro y
    simp [hNbdef, Submodule.mem_comap, Submodule.mem_pi, Ideal.mem_span_singleton]
  obtain ⟨φb, hφb⟩ := exists_phib c.φ mj hmpos Nb hNb
  have hcij : ∀ j, (c.i j).1 = (i j).1 := fun j => by rw [hci j]; rfl
  haveI := c.free
  haveI := c.finite
  haveI := hch.etale
  have hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb)
      (c.σ.comap (Nb.subtype.baseChange ℝ)) φb :=
    PointedCone.IsVertical.isWeaklySemistable_comap_subtype hvert (fun j => (mj j : ℤ))
      (fun j => by exact_mod_cast hmpos j)
      (fun ρ hρ v h1 h2 j a ha => by
        have := hdv ρ v hρ h1 h2 j a ha
        rwa [hcij j] at this) Nb hNb φb hφb
  obtain ⟨D, hD, hDN⟩ := exists_D c.φ mj hmpos Nb hNb
  have hrat := isRationalPolyhedral_comap Nb D hD hDN c.isRationalPolyhedral
  have hsal := salient_comap Nb D hD hDN c.salient
  have hmaps : Set.MapsTo (φb.baseChange ℝ)
      ((c.σ.comap (Nb.subtype.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) :
        Set (ℝ ⊗[ℤ] Nb))
      {u | ∀ j : Fin c.n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} := by
    rw [coe_comap_eq']
    exact mapsTo_nb' c.mapsTo hmpos Nb φb hφb
  have hsurj : Function.Surjective (φb.baseChange ℚ) :=
    surjective_baseChange_rat φb (fun j => by
      obtain ⟨ρ, w, -, -, -, a, ha, hv⟩ := hws.1.2 j
      exact ⟨w, a, ha, hv⟩)
  have hray : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) (w : Nb),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ Nb →ₗ[ℤ] Module.Dual ℤ Nb) ρ
        (c.σ.comap (Nb.subtype.baseChange ℝ)) →
      TensorProduct.mk ℤ ℝ Nb 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] Nb)) =
        Set.range (fun l : ℕ => l • w) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] w} → φb w ≠ 0 := by
    intro ρ w hρ h1 h2
    obtain ⟨j, hj⟩ := hws.2 ρ hρ w h1 h2
    rw [hj]
    intro h
    have := congrFun h j
    simp at this
  have hq'b : q'₂.base v =
      ((pullback f p).normalization hY ≫ pullback.snd f p).base x'' := by
    rw [hq'v, hb'e, hx''e]; rfl
  obtain ⟨Wν, C, hCfin, hCne, pν, cν, wν, hpe, hce, hcomm, hwc, hw1, hw2⟩ :=
    ToroidalChart.exists_etale_normalizationScheme_pullback_sigma hXv c p hB'v hY x'' hx''c
      hxe.symm q'₂ z'₂ hch.smooth r₂ mj hmpos
      (by rw [hcq]; exact hr₂q)
      (fun j => by rw [hcz j]; exact hr₂z j) v hv2 hq'b hr₂v Nb hNb φb hφb
  haveI := hpe
  haveI := hce
  haveI : Nonempty C := hCne
  haveI : Etale (pν ≫ pullback.fst ((pullback f p).normalization hY ≫ pullback.snd f p) q'₂) :=
    inferInstance
  haveI : IsNormal Wν := isNormal_of_etale
    (pν ≫ pullback.fst ((pullback f p).normalization hY ≫ pullback.snd f p) q'₂)
  haveI : LocallyOfFiniteType (pν ≫ pullback.fst ((pullback f p).normalization hY ≫
      pullback.snd f p) q'₂ ≫ ((pullback f p).normalization hY ≫ pullback.fst f p ≫ f ≫ sB)) :=
    inferInstance
  haveI : IsLocallyNoetherian Wν := LocallyOfFiniteType.isLocallyNoetherian
    (pν ≫ pullback.fst ((pullback f p).normalization hY ≫ pullback.snd f p) q'₂ ≫
      ((pullback f p).normalization hY ≫ pullback.fst f p ≫ f ≫ sB))
  haveI : LocallyOfFiniteType (pν ≫ pullback.snd ((pullback f p).normalization hY ≫
      pullback.snd f p) q'₂ ≫ q'₂ ≫ p ≫ sB) := inferInstance
  obtain ⟨W'', P, C0, w'', hvar, hPe, hCe, hC0, hP1, hP2⟩ :=
    exists_affine_restriction (p ≫ sB) ((pullback f p).normalization hY ≫ pullback.snd f p) q'₂
      Z x' pν _ _ cν hcomm wν (hw1.trans hx''e)
  haveI := hPe
  haveI := hCe
  haveI : IsLocallyNoetherian 𝔸(ULift.{u} (Fin c.n); Spec (.of k)) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k))
  haveI hFT := (rayAxis_ring_facts k hrat hsal).1
  have hopen := exists_open_subset_range_of_flat
    (Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) q'₂ _
    (flat_toricMorphism_comp (k := k) hws hrat hsal hmaps)
    (lft_toric_comp_homOfVector _ _ hmaps _) _ P C0 hC0 w''
  have hchv : IsSNCChart (p ≫ sB) (preimageDivisor p DB.supp) b' q'₂ v z'₂ i' :=
    { hch with
      base_apply := hq'v
      mem_zeroLocus := by
        have h1 : v' ∈ (V'₂.zeroLocus (Set.range z'₂) : Set V'₂) := hch.mem_zeroLocus
        exact (Scheme.zeroLocus_isClosed V'₂ _).closure_subset_iff.2
          (Set.singleton_subset_iff.2 h1) hv1 }
  subst hb'e
  refine ⟨hopen, fun DX hDX => ?_⟩
  have hbd := IsSNCChart.preimage_supp_eq_preimage_toricBoundary_support hDX hchv hrat hsal
    hmaps hray P C0 hC0
  exact ⟨⟨V'₂, q'₂, v, c.n, z'₂, i', hchv, Nb, c.σ.comap (Nb.subtype.baseChange ℝ), hrat, hsal,
    φb, hmaps, hsurj, W'', P, hPe, w'', hP1, hP2.trans hw2, hvar, C0, hCe, hC0, hbd⟩, hws⟩

end GivenCoverAux

open GivenCoverAux in
/-- **Reduced fibres after a Kummer cover** (Abramovich–Karu, Proposition 5.1). Let
`f : X ⟶ B` be a projective surjective morphism from a normal variety to a smooth projective
variety with a reduced snc divisor `D_B`, vertical toroidal over `(B, D_B)`, and let `m` be
positive on the components `D_i` of `D_B` with `ord_E(f^* D_i) ∣ m_i` for every prime divisor
`E ⊆ f⁻¹(D_i)`. Let `p : B' ⟶ B` be finite and surjective with `(B', p⁻¹(D_B)_red)` an snc pair,
such that at every closed point `b'` of `B'` there are snc charts `(q, b'', z, i)` of `(B, D_B)` at
`p(b')` and `(q', b''', z', i')` of `(B', p⁻¹(D_B)_red)` at `b'` with `i'(j) ⊆ p⁻¹(i(j))` and a
morphism `r` with `r ≫ q = q' ≫ p`, `r(b''') = b''` and `r^* z_j = z'_j ^ m (i j)`. Then every
connected component `Z` of the normalization of `X ×_B B'` is weakly semistable over
`(B', p⁻¹(D_B)_red)` through `Z ⟶ X ×_B B' ⟶ B'`. -/
@[mmp "prop_tsr_ak_reduced_fibres_given_cover"]
public theorem IsVerticalToroidal.isWeaklySemistable_connectedComponent_normalizationScheme
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B B' : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian B]
    [IsNormal B] {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hB : IsSNCPair sB DB) (hBp : IsGrothendieckProjective sB)
    (hX : IsNormalVariety k (f ≫ sB)) (hf : IsGrothendieckProjective f) [Surjective f]
    (hvt : IsVerticalToroidal sB DB f)
    (m : Mori.PrimeDivisor B → ℕ) (hm : ∀ P ∈ DB.support, 0 < m P)
    (hdvd : ∀ P ∈ DB.support, ∀ E : Mori.PrimeDivisor X,
      (E.support : Set X) ⊆ f.base ⁻¹' (P.support : Set B) →
      ∀ (hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉
          DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B))
        (G : Divisor X),
        Divisor.IsPullback f (Finsupp.single P 1 : Divisor B) hD G → G.coeff E ∣ (m P : ℤ))
    (p : B' ⟶ B) [IsFinite p] [Surjective p]
    (hB' : IsSNCPair (p ≫ sB) (preimageDivisor p DB.supp))
    (hloc : ∀ b' : B', IsClosed ({b'} : Set B') →
      ∃ (V : Scheme.{u}) (q : V ⟶ B) (b'' : V) (n : ℕ) (z : Fin n → Γ(V, ⊤))
        (i : Fin n → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ p.base b' ∈ E.support})
        (V' : Scheme.{u}) (q' : V' ⟶ B') (b''' : V') (z' : Fin n → Γ(V', ⊤))
        (i' : Fin n → {E : Mori.PrimeDivisor B' //
          E ∈ (preimageDivisor p DB.supp).support ∧ b' ∈ E.support})
        (r : V' ⟶ V),
        IsSNCChart sB DB (p.base b') q b'' z i ∧
        IsSNCChart (p ≫ sB) (preimageDivisor p DB.supp) b' q' b''' z' i' ∧
        (∀ j, (i' j).1.support ⊆ p.base ⁻¹' (i j).1.support) ∧
        r ≫ q = q' ≫ p ∧ r.base b''' = b'' ∧
        ∀ j, r.appTop (z j) = z' j ^ m (i j).1)
    (hY : ∀ U : (pullback f p).Opens, IsCompact (U : Set ↥(pullback f p)) →
      (irreducibleComponents U).Finite)
    (Z : ((pullback f p).normalizationScheme hY).Opens)
    (hZ : ∃ z : (pullback f p).normalizationScheme hY,
      (Z : Set ↥((pullback f p).normalizationScheme hY)) = connectedComponent z) :
    IsWeaklySemistable (p ≫ sB) (preimageDivisor p DB.supp)
      (Z.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) := by
  classical
  obtain ⟨z0, hz0⟩ := hZ
  haveI hXv : AlgebraicGeometry.IsVariety k (f ≫ sB) := hX.1
  haveI : LocallyOfFiniteType (f ≫ sB) := hXv.toLocallyOfFiniteType
  haveI hfl : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI hB'v : AlgebraicGeometry.IsVariety k (p ≫ sB) := hB'.isVariety
  haveI : LocallyOfFiniteType (p ≫ sB) := hB'v.toLocallyOfFiniteType
  have hpproj : IsGrothendieckProjective p :=
    Stacks.FiniteMorphismProjective.isProjective_of_isFinite p
  have hB'proj : IsGrothendieckProjective (p ≫ sB) := hpproj.comp hBp
  obtain ⟨U, hU, -, hUvar, -⟩ :=
    connectedComponent_normalization_pullback_isNormal_isVariety_isGrothendieckProjective
      k f p (p ≫ sB) hf hB'v hB'proj hY z0
  have hUZ : U = Z := SetLike.coe_injective (hU.trans hz0.symm)
  subst hUZ
  have hZc : IsClosed (U : Set ((pullback f p).normalizationScheme hY)) := by
    rw [hz0]; exact isClosed_connectedComponent
  have hz0U : z0 ∈ (U : Set ((pullback f p).normalizationScheme hY)) := by
    rw [hz0]; exact mem_connectedComponent
  have hUvar' : AlgebraicGeometry.IsVariety k
      ((U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) ≫ p ≫ sB) := by
    simpa only [Category.assoc] using hUvar
  haveI := hUvar'
  haveI : LocallyOfFiniteType
      ((U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) ≫ p ≫ sB) :=
    hUvar'.toLocallyOfFiniteType
  haveI : IsIntegral U.toScheme := hUvar'.toIsIntegral
  haveI hpl : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p sB
  haveI hfproper : IsProper f := hf.isProper
  haveI hνfin : IsFinite ((pullback f p).normalization hY) :=
    Scheme.isFinite_normalization
      (isNagataScheme_of_locallyOfFiniteType_over_field k (pullback.fst f p ≫ f ≫ sB)) hY
  obtain ⟨c1, c2, c3⟩ := closedPoints_of_locallyOfFiniteType_field k
  obtain ⟨x₀, -, hx₀⟩ := c2
    ((U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) ≫ p ≫ sB) Set.univ isClosed_univ
    ⟨⟨z0, hz0U⟩, trivial⟩
  have hA := exists_chart_data hB hX hf hvt m hm hdvd p hB' hloc hY U hZc x₀ hx₀
  obtain ⟨O, hO, hOne, hOsub⟩ := hA.1
  haveI : IsIntegral B' := hB'v.toIsIntegral
  have hdense : DenseRange (U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p).base :=
    (hO.dense hOne).mono hOsub
  haveI : IsDominant (U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) := ⟨hdense⟩
  have hsupp := supp_preimageDivisor_eq_preimage hB'
    (f := U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p) hUvar'
  unfold IsWeaklySemistable
  intro x' hx'
  obtain ⟨c, hc⟩ := (exists_chart_data hB hX hf hvt m hm hdvd p hB' hloc hY U hZc x'
    (mem_closedPoints_iff.1 hx')).2 _ hsupp
  exact ⟨c, hc⟩

end MMP
