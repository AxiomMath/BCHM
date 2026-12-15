module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors
public import MMP.AlgebraicGeometry.Divisor.RationalCycleMap
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Variety.SingularLocus
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalImagePushforward

/-!
# Coefficients of pull-backs from a smooth variety are linear in the Weil divisor

Let `X` be a non-singular variety over a field `k` and `μ : Y ⟶ X` a dominant morphism from an
integral locally Noetherian scheme. Let `A`, `B`, `D` be `ℝ`-divisors on `X` and `a, b ∈ ℝ` with
`[D] = a [A] + b [B]` for their Weil `ℝ`-divisors. Since the local rings of `X` are factorial, the
cycle map `Div(X) ⊗ ℝ → WDiv(X) ⊗ ℝ` is injective, so `D = a A + b B`; since `μ` is dominant,
pull-back `μ^* : Div(X) → Div(Y)` is a homomorphism defined everywhere, so
`μ^*D = a μ^*A + b μ^*B`, and reading the coefficient along a prime divisor `E` of `Y` gives
`coeff_E(μ^*D) = a coeff_E(μ^*A) + b coeff_E(μ^*B)`.

## Main results

* `IsWeilPullback.coeff_eq_smul_add_smul_of_isWeilRDivisorOf`: if
  `[D] = a [A] + b [B]` on a non-singular variety `X` and `μ : Y ⟶ X` is dominant, then
  `coeff_E(μ^*D) = a coeff_E(μ^*A) + b coeff_E(μ^*B)` for every prime divisor `E` of `Y`.

## Implementation notes

* The Weil `ℝ`-divisors of `μ^*A`, `μ^*B`, `μ^*D` on `Y` are given by `IsWeilPullback`, each
  relative to a chosen representation of the divisor on `X`; the Weil divisors `[A]`, `[B]`, `[D]`
  on `X` are given by `IsWeilRDivisorOf`.
* In [lazarsfeld2004], `μ` is birational and `Y` is a smooth variety. Here `Y` is only assumed
  integral and locally Noetherian and `μ` only dominant, which a birational morphism is.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory AlgebraicGeometry TensorProduct TopologicalSpace

universe u

namespace MMP.Intersection

open MMP.Mori (RDivisor)

section Aux

private theorem primeDivisorOrderR_tmul {X : Scheme.{u}} [IsLocallyNoetherian X]
    (P : MMP.Mori.PrimeDivisor X) (A : X.CartierDivisor) (r : ℝ) :
    primeDivisorOrderR P (A ⊗ₜ r) = (primeDivisorOrder P A : ℝ) * r :=
  TensorProduct.lift.tmul _ _

private theorem primeDivisorOrderR_coeffSMul {X : Scheme.{u}} [IsLocallyNoetherian X]
    (P : MMP.Mori.PrimeDivisor X) (a : ℝ) (x : RCartierDivisor X) :
    primeDivisorOrderR P (coeffSMul a x) = a * primeDivisorOrderR P x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m s =>
    rw [coeffSMul_tmul, primeDivisorOrderR_tmul, primeDivisorOrderR_tmul]; ring
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]

/-- An integral scheme of finite dimension has pure dimension `n` for some `n : ℕ`. -/
private theorem exists_isPureDimensional_aux {X : Scheme.{u}} [IsIntegral X]
    (h : topologicalKrullDim X ≠ ⊤) : ∃ n : ℕ, IsPureDimensional X n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, topologicalKrullDim X = n := by
    have h0 : topologicalKrullDim X ≠ ⊥ := (Order.krullDim_ne_bot_iff
      (α := TopologicalSpace.IrreducibleCloseds X)).mpr
      ⟨TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint X)⟩
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp h0
    have hd' : d ≠ ⊤ := by rintro rfl; exact h hd.symm
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hd'
    exact ⟨m, by rw [← hd, ← hm]; rfl⟩
  refine ⟨n, fun Z hZ => ?_⟩
  rw [irreducibleComponents_eq_singleton] at hZ
  rw [Set.mem_singleton_iff.mp hZ, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq]
  exact hn

/-- On a non-singular variety of pure dimension `n`, an `ℝ`-divisor all of whose orders along
prime divisors vanish is zero. -/
private theorem eq_zero_of_forall_primeDivisorOrderR {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [MMP.Mori.IsVariety k (X ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [NoetherianSpace X] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {n : ℕ} (hn : IsPureDimensional X n)
    (hsm : MMP.Mori.IsSmoothScheme (X ↘ Spec (.of k))) {D : RCartierDivisor X}
    (h : ∀ P : MMP.Mori.PrimeDivisor X, primeDivisorOrderR P D = 0) : D = 0 := by
  classical
  refine (CartierDivisorWithCoeffs.cycleMap_real_bijective_of_isSmoothScheme hn hsm).1 ?_
  rw [map_zero]
  apply (weilDivisorTensorEquiv ℝ n).injective
  rw [map_zero]
  ext V
  obtain ⟨m, c, A, hrep⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  have hcop : Order.coheight V.1.genericPoint = 1 := (subvarietyDim_add_one_eq_iff k hn V.1).1 V.2
  let P : MMP.Mori.PrimeDivisor X := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcop
  have hPV : primeDivisorSubvariety P = V.1 :=
    Scheme.Subvariety.ext_genericPoint
      (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcop)
  have hP := h P
  unfold CartierDivisorWithCoeffs.IsRepresentation at hrep
  rw [hrep, primeDivisorOrderR_sum] at hP
  rw [hrep, CartierDivisorWithCoeffs.weilDivisorTensorEquiv_cycleMap_sum, Finsupp.zero_apply]
  rw [← hP]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : cycleMap hn (A i) V = primeDivisorOrder P (A i) := by
    rw [cycleMap_apply, orderAlong_eq_iff, ← hPV]
    exact isOrderAlong_primeDivisorOrder (A i) P
  rw [this]

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant_aux {X X' : Scheme.{u}} [IsIntegral X]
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

variable {X Y : Scheme.{u}}

private theorem isPullback_add_aux {f : Y ⟶ X} {D₁ D₂ : X.CartierDivisor}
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

private noncomputable def pullbackHomAux [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) :
    X.CartierDivisor →+ Y.CartierDivisor :=
  AddMonoidHom.mk' (fun A => (exists_isPullback (hf A)).choose) fun A B =>
    (exists_isPullback (hf (A + B))).choose_spec.unique
      (isPullback_add_aux (exists_isPullback (hf A)).choose_spec
        (exists_isPullback (hf B)).choose_spec (hf _))

private theorem isPullback_pullbackHomAux [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) (A : X.CartierDivisor) :
    IsPullback f A (pullbackHomAux f hf A) :=
  (exists_isPullback (hf A)).choose_spec

private noncomputable def rPullbackAux [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) :
    RCartierDivisor X →ₗ[ℤ] RCartierDivisor Y :=
  LinearMap.rTensor ℝ (pullbackHomAux f hf).toIntLinearMap

private theorem rPullbackAux_sum [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) {m : ℕ} (c : Fin m → ℝ)
    (A : Fin m → X.CartierDivisor) :
    rPullbackAux f hf (∑ i, A i ⊗ₜ c i) = ∑ i, pullbackHomAux f hf (A i) ⊗ₜ c i :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => LinearMap.rTensor_tmul _ _ _ _)

private theorem rPullbackAux_coeffSMul [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) (r : ℝ)
    (x : RCartierDivisor X) :
    rPullbackAux f hf (coeffSMul r x) = coeffSMul r (rPullbackAux f hf x) :=
  rTensor_coeffSMul _ r x

private theorem isWeilRDivisorOf_rPullbackAux [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {f : Y ⟶ X} (hf : ∀ A : X.CartierDivisor, PullbackCondition f A) {D : RCartierDivisor X}
    {F : RDivisor Y} (h : IsWeilPullback f D F) : IsWeilRDivisorOf (rPullbackAux f hf D) F := by
  obtain ⟨m, c, A, D', ⟨hrep, -, A', hrep', hA'⟩, hD'⟩ := h
  have : D' = rPullbackAux f hf D := by
    unfold CartierDivisorWithCoeffs.IsRepresentation at hrep hrep'
    rw [hrep', hrep, rPullbackAux_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(hA' i).unique (isPullback_pullbackHomAux f hf (A i))]
  rwa [← this]

end Aux

/-- **Coefficients of pull-backs on a smooth variety are linear** (Lazarsfeld §11.1): on a
non-singular variety `X` over `k`, if the Weil `ℝ`-divisors of `ℝ`-divisors `A`, `B`, `D` satisfy
`[D] = a [A] + b [B]`, then for a dominant morphism `μ : Y ⟶ X` from an integral locally Noetherian
scheme, the Weil divisors `FA`, `FB`, `FD` of the pull-backs satisfy
`coeff_E(FD) = a coeff_E(FA) + b coeff_E(FB)` along every prime divisor `E` of `Y`. -/
@[mmp "lem_ami_asymptotic_directed_pullback_coeff"]
public theorem IsWeilPullback.coeff_eq_smul_add_smul_of_isWeilRDivisorOf
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : MMP.Mori.IsVariety k sX) (hXs : MMP.Mori.IsSmoothScheme sX)
    [IsIntegral Y] [IsLocallyNoetherian Y] {μ : Y ⟶ X} [IsDominant μ]
    {A B D : RCartierDivisor X} {a b : ℝ} {wA wB wD : RDivisor X}
    (hwA : IsWeilRDivisorOf A wA) (hwB : IsWeilRDivisorOf B wB) (hwD : IsWeilRDivisorOf D wD)
    (hw : wD = a • wA + b • wB) {FA FB FD : RDivisor Y}
    (hFA : IsWeilPullback μ A FA) (hFB : IsWeilPullback μ B FB) (hFD : IsWeilPullback μ D FD)
    (E : MMP.Mori.PrimeDivisor Y) :
    FD.coeff E = a * FA.coeff E + b * FB.coeff E := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨sX⟩
  have hXv : MMP.Mori.IsVariety k (X ↘ Spec (.of k)) := hX
  have hXsm : MMP.Mori.IsSmoothScheme (X ↘ Spec (.of k)) := hXs
  have : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType sX›
  have : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral (f := sX)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : IsNoetherian X := {}
  obtain ⟨n, hn⟩ := exists_isPureDimensional_aux
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX)
  have hD : D = coeffSMul a A + coeffSMul b B := by
    have h0 : D - (coeffSMul a A + coeffSMul b B) = 0 := by
      apply eq_zero_of_forall_primeDivisorOrderR hn hXsm
      intro P
      rw [map_sub, map_add, primeDivisorOrderR_coeffSMul, primeDivisorOrderR_coeffSMul,
        ← hwD.coeff_eq_primeDivisorOrderR, ← hwA.coeff_eq_primeDivisorOrderR,
        ← hwB.coeff_eq_primeDivisorOrderR, hw]
      simp [MMP.Mori.DivisorWithCoeffs.coeff_apply]
    exact sub_eq_zero.1 h0
  have hμ := pullbackCondition_of_isDominant_aux μ
  have key : ∀ (G : RCartierDivisor X) (FG : RDivisor Y), IsWeilPullback μ G FG →
      FG.coeff E = primeDivisorOrderR E (rPullbackAux μ hμ G) := fun G FG h =>
    (isWeilRDivisorOf_rPullbackAux hμ h).coeff_eq_primeDivisorOrderR E
  rw [key D FD hFD, key A FA hFA, key B FB hFB, hD, map_add, map_add, rPullbackAux_coeffSMul,
    rPullbackAux_coeffSMul, primeDivisorOrderR_coeffSMul, primeDivisorOrderR_coeffSMul]

end MMP.Intersection
