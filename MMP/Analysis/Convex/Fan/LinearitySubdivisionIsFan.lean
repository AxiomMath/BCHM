module
public import MMP.Analysis.Convex.Fan.Defs
public import MMP.Analysis.Convex.RationalCone.FacePerpSalient
public import MMP.Analysis.Convex.RationalCone.FaceTrans
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.Analysis.Convex.Fan.LinearityConeInter
public import MMP.Analysis.Convex.Fan.LinearityConeDifferenceDual

/-!
# The linearity subdivision is a subdivision

Let `σ ⊆ 𝕜 ⊗[R] N` be a salient rational polyhedral cone and `A ⊆ M` a finite nonempty set,
with order function `ψ_A(u) = min_{a ∈ A} ⟨a, u⟩`. The linearity subdivision `Σ_A`, the set of
faces of the linearity cones `σ_a = {u ∈ σ : ⟨a, u⟩ = ψ_A(u)}`, `a ∈ A`, is a fan whose support
is `σ`, that is, a subdivision of `σ`.

Each `σ_a` is a cone, and so are its faces; `σ_a` has finitely many faces, and a face of a face
of `σ_a` is a face of `σ_a`. For `a, b ∈ A`, `b - a` is nonnegative on `σ_a` and
`σ_a ∩ σ_b = σ_a ∩ (b - a)^⊥`, from which two cones of `Σ_A` meet in a common face. Finally,
every `u ∈ σ` lies in `σ_a` for an `a ∈ A` at which the minimum `ψ_A(u)` is attained.

## Main results

* `PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq`: for a salient
  rational polyhedral cone `σ` and a nonempty finite `A ⊆ M`, `linearitySubdivision 𝕜 p σ A hA` is
  a fan (`IsFan p`) whose support is `σ`.

## Implementation notes

A subdivision of `σ` is a fan `S` with `⋃ τ ∈ S, (τ : Set _) = σ`, as in `IsFan`. No
hypothesis relating `A` to the dual cone of `σ` is imposed. The lattice `ℤ` and the reals `ℝ` are
generalized to a commutative ring `R` and a linearly ordered field `𝕜`, and the pairing
`p : M →ₗ[R] N →ₗ[R] R` is arbitrary.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

section Helpers

variable {R 𝕜 M N : Type*} [CommRing R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem pairingBaseChange_flip_tmul_apply (p : M →ₗ[R] N →ₗ[R] R) (m : M)
    (u : 𝕜 ⊗[R] N) :
    pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[R] m) = pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] m) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul c n => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]

private theorem dual_anti_aux (p : M →ₗ[R] N →ₗ[R] R) {s t : Set (𝕜 ⊗[R] N)} (h : t ⊆ s)
    {w : 𝕜 ⊗[R] M} (hw : w ∈ dualConeBaseChange 𝕜 p.flip s) :
    w ∈ dualConeBaseChange 𝕜 p.flip t := by
  rw [_root_.PointedCone.mem_dual] at hw ⊢
  exact fun x hx => hw (h hx)

private theorem linearityCone_props (p : M →ₗ[R] N →ₗ[R] R)
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient) (A : Finset M) (hA : A.Nonempty) {a : M}
    (ha : a ∈ A) {σa : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hcar : (σa : Set (𝕜 ⊗[R] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u}) :
    PointedCone.IsRationalPolyhedral σa ∧ (σa : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient := by
  obtain ⟨σa', h, h1, h2⟩ := PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA ha
  have : σa = σa' := SetLike.coe_injective (hcar.trans h.symm)
  subst this
  exact ⟨h1, h2⟩

private theorem finite_setOf_isExposedFaceOf (p : M →ₗ[R] N →ₗ[R] R)
    {σa : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (hσa : PointedCone.IsRationalPolyhedral σa) :
    {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N) | PointedCone.IsExposedFaceOf p τ σa}.Finite := by
  classical
  obtain ⟨S, rfl⟩ := hσa
  refine (S.powerset.finite_toSet.image
    (fun T : Finset N => _root_.PointedCone.hull 𝕜
      ((fun n => (1 : 𝕜) ⊗ₜ[R] n) '' (T : Set N)))).subset ?_
  rintro τ ⟨w, hw, hτ⟩
  have hgen := PointedCone.hull_image_tmul_inter_perp_eq_hull p (S : Set N) hw
  refine ⟨S.filter (fun n => pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w = 0),
    Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
  apply SetLike.coe_injective
  rw [hτ, hgen]
  simp only [Finset.coe_filter]
  rfl

private theorem isExposedFaceOf_inf_linearityCone (p : M →ₗ[R] N →ₗ[R] R)
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (A : Finset M) (hA : A.Nonempty) {a b : M}
    {σa σb τ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσa : (σa : Set (𝕜 ⊗[R] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u})
    (hσb : (σb : Set (𝕜 ⊗[R] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] b) u = orderFunction 𝕜 p A hA u})
    (hτσa : (τ : Set (𝕜 ⊗[R] N)) ⊆ σa)
    (hd : (1 : 𝕜) ⊗ₜ[R] (b - a) ∈ dualConeBaseChange 𝕜 p.flip (τ : Set (𝕜 ⊗[R] N))) :
    PointedCone.IsExposedFaceOf p (τ ⊓ σb) τ := by
  refine ⟨(1 : 𝕜) ⊗ₜ[R] (b - a), hd, ?_⟩
  have hm := setOf_mem_and_pairingBaseChange_eq_orderFunction_inter p σ A hA a b
  ext u
  simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq,
    pairingBaseChange_flip_tmul_apply]
  constructor
  · rintro ⟨hu, hub⟩
    have hua : u ∈ (σa : Set (𝕜 ⊗[R] N)) := hτσa hu
    rw [hσa] at hua
    have hub' : u ∈ (σb : Set (𝕜 ⊗[R] N)) := hub
    rw [hσb] at hub'
    have : u ∈ {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u}
        ∩ {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] b) u =
          orderFunction 𝕜 p A hA u} := ⟨hua, hub'⟩
    rw [hm] at this
    exact ⟨hu, this.2⟩
  · rintro ⟨hu, h0⟩
    refine ⟨hu, ?_⟩
    have hua : u ∈ (σa : Set (𝕜 ⊗[R] N)) := hτσa hu
    rw [hσa] at hua
    have : u ∈ {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u}
        ∩ {u | pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] (b - a)) u = 0} := ⟨hua, h0⟩
    rw [← hm] at this
    have h2 : u ∈ (σb : Set (𝕜 ⊗[R] N)) := by rw [hσb]; exact this.2
    exact h2

private theorem isExposedFaceOf_inf_left_aux (p : M →ₗ[R] N →ₗ[R] R)
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient) (A : Finset M) (hA : A.Nonempty) {a b : M}
    (ha : a ∈ A) (hb : b ∈ A) {σa σb τ τ' : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσa : (σa : Set (𝕜 ⊗[R] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u})
    (hσb : (σb : Set (𝕜 ⊗[R] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] b) u = orderFunction 𝕜 p A hA u})
    (hτ : PointedCone.IsExposedFaceOf p τ σa) (hτ' : PointedCone.IsExposedFaceOf p τ' σb) :
    PointedCone.IsExposedFaceOf p (τ ⊓ τ') τ := by
  obtain ⟨σar, σas⟩ := linearityCone_props p hσ hσs A hA ha hσa
  obtain ⟨w, hw, hτw⟩ := hτ
  have hτrp := (PointedCone.isRationalPolyhedral_and_salient_of_eq_inter_perp σar σas hw hτw).1
  obtain ⟨w', hw', hτw'⟩ := hτ'
  have hτσa : (τ : Set (𝕜 ⊗[R] N)) ⊆ σa := by
    rw [hτw]
    exact Set.inter_subset_left
  have hd : (1 : 𝕜) ⊗ₜ[R] (b - a) ∈ dualConeBaseChange 𝕜 p.flip (τ : Set (𝕜 ⊗[R] N)) := by
    refine dual_anti_aux p ?_ (one_tmul_sub_mem_dualConeBaseChange_setOf_eq_orderFunction p σ A hA
      a hb)
    rw [← hσa]
    exact hτσa
  have hF := isExposedFaceOf_inf_linearityCone p A hA hσa hσb hτσa hd
  have hw'F := dual_anti_aux p (s := (σb : Set (𝕜 ⊗[R] N)))
    (t := ((τ ⊓ σb : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) : Set (𝕜 ⊗[R] N))) (fun u hu => hu.2) hw'
  have hG : PointedCone.IsExposedFaceOf p (τ ⊓ τ') (τ ⊓ σb) := by
    refine ⟨w', hw'F, ?_⟩
    ext u
    have hu' : u ∈ (τ' : Set (𝕜 ⊗[R] N)) ↔
        u ∈ (σb : Set (𝕜 ⊗[R] N)) ∧ pairingBaseChange 𝕜 p.flip u w' = 0 := by
      rw [hτw']; rfl
    simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq] at hu' ⊢
    rw [hu']
    tauto
  exact PointedCone.IsExposedFaceOf.trans hG hF hτrp

end Helpers

/-- The linearity subdivision of a salient rational polyhedral cone by a finite nonempty set is a
finite set of cones. -/
public theorem PointedCone.IsRationalPolyhedral.finite_linearitySubdivision
    {R 𝕜 M N : Type*} [CommRing R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient)
    (A : Finset M) (hA : A.Nonempty) :
    (linearitySubdivision 𝕜 p σ A hA).Finite := by
  classical
  refine (A.finite_toSet.biUnion (t := fun a => {τ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N) |
    ∃ σa : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N), (σa : Set (𝕜 ⊗[R] N)) =
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u} ∧
        PointedCone.IsExposedFaceOf p τ σa}) fun a ha => ?_).subset ?_
  · obtain ⟨σa0, h0, hrp, -⟩ :=
      PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA ha
    refine (finite_setOf_isExposedFaceOf p hrp).subset ?_
    rintro τ ⟨σa, hcar, hface⟩
    obtain rfl : σa = σa0 := SetLike.coe_injective (hcar.trans h0.symm)
    exact hface
  · rintro τ ⟨a, ha, σa, hcar, hface⟩
    exact Set.mem_biUnion ha ⟨σa, hcar, hface⟩

/-- The linearity subdivision of a salient rational polyhedral cone by a finite nonempty set is a
fan. -/
public theorem PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision
    {R 𝕜 M N : Type*} [CommRing R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient)
    (A : Finset M) (hA : A.Nonempty) :
    IsFan p (linearitySubdivision 𝕜 p σ A hA) := by
  refine ⟨PointedCone.IsRationalPolyhedral.finite_linearitySubdivision p hσ hσs A hA,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro τ ⟨a, ha, σa, hcar, hface⟩
    obtain ⟨hrp, hs⟩ := linearityCone_props p hσ hσs A hA ha hcar
    obtain ⟨w, hw, hτ⟩ := hface
    exact (PointedCone.isRationalPolyhedral_and_salient_of_eq_inter_perp hrp hs hw hτ).1
  · rintro τ ⟨a, ha, σa, hcar, hface⟩
    obtain ⟨hrp, hs⟩ := linearityCone_props p hσ hσs A hA ha hcar
    obtain ⟨w, hw, hτ⟩ := hface
    exact (PointedCone.isRationalPolyhedral_and_salient_of_eq_inter_perp hrp hs hw hτ).2
  · rintro τ ⟨a, ha, σa, hcar, hface⟩ τ' hτ'
    obtain ⟨hrp, -⟩ := linearityCone_props p hσ hσs A hA ha hcar
    exact ⟨a, ha, σa, hcar, PointedCone.IsExposedFaceOf.trans hτ' hface hrp⟩
  · rintro τ ⟨a, ha, σa, hcar, hface⟩ τ' ⟨b, hb, σb, hcarb, hfaceb⟩
    exact isExposedFaceOf_inf_left_aux p hσ hσs A hA ha hb hcar hcarb hface hfaceb
  · rintro τ ⟨a, ha, σa, hcar, hface⟩ τ' ⟨b, hb, σb, hcarb, hfaceb⟩
    rw [inf_comm]
    exact isExposedFaceOf_inf_left_aux p hσ hσs A hA hb ha hcarb hcar hfaceb hface

/-- The cones of the linearity subdivision of a salient rational polyhedral cone `σ` by a finite
nonempty set cover exactly `σ`. -/
public theorem PointedCone.IsRationalPolyhedral.biUnion_linearitySubdivision_eq
    {R 𝕜 M N : Type*} [CommRing R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient)
    (A : Finset M) (hA : A.Nonempty) :
    ⋃ τ ∈ linearitySubdivision 𝕜 p σ A hA, (τ : Set (𝕜 ⊗[R] N)) = σ := by
  classical
  ext u
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨τ, ⟨a, ha, σa, hcar, w, hw, hτ⟩, hu⟩
    have hu' : u ∈ (τ : Set (𝕜 ⊗[R] N)) := hu
    rw [hτ] at hu'
    have hu'' : u ∈ (σa : Set (𝕜 ⊗[R] N)) := hu'.1
    rw [hcar] at hu''
    exact hu''.1
  · intro hu
    obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hA
      (fun a => pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u)
    obtain ⟨σa, hcar, -, -⟩ :=
      PointedCone.IsRationalPolyhedral.exists_linearityCone p hσ hσs A hA ha
    refine ⟨σa, ⟨a, ha, σa, hcar, 0, ?_, ?_⟩, ?_⟩
    · rw [_root_.PointedCone.mem_dual]
      intro x _
      simp
    · ext x
      simp
    · rw [← SetLike.mem_coe, hcar]
      exact ⟨hu, hmin.symm⟩

/-- For a salient rational polyhedral cone `σ ⊆ 𝕜 ⊗[R] N` and a nonempty finite set `A ⊆ M`, the
linearity subdivision `linearitySubdivision 𝕜 p σ A hA` is a fan whose cones cover exactly `σ`. -/
@[mmp "lem_tsr_linearity_subdivision_fan"]
public theorem PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq
    {R 𝕜 M N : Type*} [CommRing R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[R] N)).Salient)
    (A : Finset M) (hA : A.Nonempty) :
    IsFan p (linearitySubdivision 𝕜 p σ A hA) ∧
      ⋃ τ ∈ linearitySubdivision 𝕜 p σ A hA, (τ : Set (𝕜 ⊗[R] N)) = σ :=
  ⟨PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision p hσ hσs A hA,
    PointedCone.IsRationalPolyhedral.biUnion_linearitySubdivision_eq p hσ hσs A hA⟩

end MMP

end
