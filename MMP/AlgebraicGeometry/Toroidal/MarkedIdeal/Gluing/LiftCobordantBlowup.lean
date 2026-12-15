module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
public import MMP.RingTheory.Derivation.Radical
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ControlledTransform
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.SupportTransform
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Coherent
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionAux
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealCoherentAux
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.EulerDerivationLog
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ControlledTransform
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealCoherent
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.Homogenization
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.WeightedSectionIdeal

/-!
# Taylor pairs lift to admissible cobordant blow-ups

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base over a field `k` of characteristic
zero, `(ℐ, a)` a marked ideal on `W` with `a ≥ 1`, and `(ψ, χ, ∂, h, ∂⁻, h⁻)` a Taylor pair for
`(ℐ, a)` (`IsTaylorPair`), with `ψ, χ : W̄ ⟶ W`. Let `σ : W' ⟶ W` be the cobordant blow-up
(`IsCobordantBlowup`) of a centre `J = K^{1/d}` (`IsToroidalCentre`) with `ℐ ⊆ J_a`
(`IsAdmissibleFor`), with exceptional coordinate `s`, and let `σ̄ : W̄' ⟶ W̄` be the cobordant
blow-up of `W̄` along `(ψ^* K)^{1/d}`, with exceptional coordinate `s̄`. Since `ψ^* J_e = χ^* J_e`
for all `e` (`IsTaylorPair.comap_weightedSectionIdeal_eq`), `W̄'` is also the blow-up along
`χ^* K`, and `ψ, χ` induce morphisms `ψ', χ' : W̄' ⟶ W'`. Then `(ψ', χ', s∂, s⁻¹h, s∂⁻, s⁻¹h⁻)`
is a Taylor pair for the controlled transform `(s^{-a} ℐ 𝒪_{W'}, a)`
(`cobordantControlledTransform`).

## Main results

* `IsTaylorPair.lift_isCobordantBlowup`: a Taylor pair for `(ℐ, a)` lifts to a Taylor pair for
  `(s^{-a} ℐ 𝒪_{W'}, a)` on an `a`-admissible cobordant blow-up.

## Implementation notes

* The blow-ups `W'` and `W̄'` are `B`-schemes through `σ ≫ f` and `σ̄ ≫ f_{W̄}`, with boundaries
  `(σ⁻¹(D_W) ∪ V(s))_red` and `(σ̄⁻¹(D_{W̄}) ∪ V(s̄))_red`, written as radicals of ideal sheaves
  as in `IsCobordantBlowup.isLogSmoothOver`. The action of `𝔾ₘ` on `W̄'` is over `Spec k`
  through `σ̄ ≫ ψ ≫ f ≫ s_B`.
* The induced morphisms `ψ', χ'` are given by the conditions `σ ∘ ψ' = ψ ∘ σ̄`, `ψ'^* s = s̄` and
  `σ ∘ χ' = χ ∘ σ̄`, `χ'^* s = s̄`. These determine them: `s̄` is a non-zero-divisor on `W̄'`, and
  a homogeneous section `x = g s^{-e}` of the Rees algebra satisfies `s^e x = σ^* g`.
* The derivation `s∂` of `𝒪_{W'}` relative to `B` is given by its values: it kills `s` and sends
  `σ^* g` to `s · σ^*(∂ g)` on every open. These values determine it, as `s` is a
  non-zero-divisor on `W'`, and such a derivation exists by
  `IsCobordantBlowup.exists_isLogDerivation_transform`. Likewise `s⁻¹h` is the global section
  `h₁` with `s h₁ = σ^* h`. The statement is made for every such choice.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185]
-/

public section

open CategoryTheory AlgebraicGeometry Opposite LaurentPolynomial

universe u

namespace MMP

namespace GluingLiftAux

open Limits MonoidalCategory CartesianMonoidalCategory

/-- A morphism `ψ'` from a cobordant blow-up `σb` of `W₁` along `K.comap g` to the cobordant
blow-up `σ` of `W` along `K`, lying over a smooth `g`, and pulling the exceptional coordinate back
to the exceptional coordinate, exhibits the source as the fibre product `W' ×_W W₁`. -/
private theorem isPullback_of_isCobordantBlowup {k : Type u} [Field k]
    {B W W' W₁ Wb' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : W ⟶ B}
    {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (g : W₁ ⟶ W) [Smooth g]
    {σb : Wb' ⟶ W₁} {sb : Γ(Wb', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σb ≫ g ≫ f ≫ sB))]
    (hσb : IsCobordantBlowup (g ≫ f ≫ sB) (K.comap g) d σb sb)
    {ψ' : Wb' ⟶ W'} (hψ' : ψ' ≫ σ = σb ≫ g) (hψs : ψ'.appTop s = sb) :
    IsPullback ψ' σb σ g := by
  obtain ⟨P, g', σ₁, hpb⟩ : ∃ (P : Scheme.{u}) (g' : P ⟶ W') (σ₁ : P ⟶ W₁),
      IsPullback g' σ₁ σ g := ⟨_, _, _, IsPullback.of_hasPullback σ g⟩
  obtain ⟨inst₁, -, hCB₁, -⟩ := IsCobordantBlowup.of_isPullback_of_smooth (DW := ⊥) hd hσ g hpb
  let a : Wb' ⟶ P := hpb.lift ψ' σb hψ'
  have ha₁ : a ≫ g' = ψ' := hpb.lift_fst _ _ _
  have ha₂ : a ≫ σ₁ = σb := hpb.lift_snd _ _ _
  have hsa : a.appTop (g'.appTop s) = sb := by
    have := congrArg (fun F => F.appTop s) ha₁
    simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at this
    rw [this, hψs]
  letI : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σb ≫ (g ≫ f) ≫ sB)) :=
    ‹ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σb ≫ g ≫ f ≫ sB))›
  haveI : IsIso a := IsCobordantBlowup.isIso_of_comp (p := (g ≫ f) ≫ sB) (K := K.comap g)
    hσb hCB₁ ha₂ hsa
  exact hpb.of_iso (asIso a).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [ha₁])
    (by simp [ha₂]) (by simp) (by simp)

/-- The cobordant blow-up only depends on the centre through its ideals of sections, and its
structure morphism to `Spec k` only through the action. -/
private theorem isCobordantBlowup_congr {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p p' : W ⟶ Spec (.of k)} (hp : p = p') {K K' : W.IdealSheafData} {d : ℕ}
    (hK : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [inst : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    [inst' : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p'))]
    (hinst : HEq inst inst')
    (hσ : IsCobordantBlowup p K d σ s) :
    IsCobordantBlowup p' K' d σ s := by
  subst hp
  obtain rfl := eq_of_heq hinst
  have hA : ∀ U : W.affineOpens, weightedReesAlgebra K d U = weightedReesAlgebra K' d U := by
    intro U
    ext x
    exact forall_congr' fun e => by rw [hK e]
  have hV : ∀ U : W.affineOpens, weightedReesVertexIdeal K d U = weightedReesVertexIdeal K' d U := by
    intro U
    unfold weightedReesVertexIdeal
    rw [hA U]
  refine ⟨hσ.smul_comp, fun U => ?_⟩
  have h := hσ.exists_chart U
  rw [hA U, hV U] at h
  exact h

/-- Variant of `isPullback_of_isCobordantBlowup` for a second smooth morphism `g₂` over the same
base, whose pulled-back centre has the same ideals of sections. -/
private theorem isPullback_of_isCobordantBlowup_of_sections {k : Type u} [Field k]
    {B W W' W₁ Wb' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : W ⟶ B}
    {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (g₁ g₂ : W₁ ⟶ W) [Smooth g₂]
    (hg : g₁ ≫ f = g₂ ≫ f)
    (hK : ∀ e : ℤ, weightedSectionIdeal (K.comap g₁) d e = weightedSectionIdeal (K.comap g₂) d e)
    {σb : Wb' ⟶ W₁} {sb : Γ(Wb', ⊤)}
    [inst : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σb ≫ g₁ ≫ f ≫ sB))]
    (hσb : IsCobordantBlowup (g₁ ≫ f ≫ sB) (K.comap g₁) d σb sb)
    {ψ' : Wb' ⟶ W'} (hψ' : ψ' ≫ σ = σb ≫ g₂) (hψs : ψ'.appTop s = sb) :
    IsPullback ψ' σb σ g₂ := by
  have e : g₁ ≫ f ≫ sB = g₂ ≫ f ≫ sB := by rw [← Category.assoc, hg, Category.assoc]
  letI inst₂ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σb ≫ g₂ ≫ f ≫ sB)) :=
    Eq.rec (motive := fun p _ => ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σb ≫ p))) inst e
  have hσb₂ : IsCobordantBlowup (g₂ ≫ f ≫ sB) (K.comap g₂) d σb sb :=
    isCobordantBlowup_congr e hK (HEq.symm (eqRec_heq (φ := fun p =>
      ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σb ≫ p))) e inst)) hσb
  exact isPullback_of_isCobordantBlowup hd hσ g₂ hσb₂ hψ' hψs

section TaylorAlgebra

open Finset

variable {C : Type*} [CommRing C] [Algebra ℚ C]

private theorem ringInverse_fact (k : ℕ) :
    Ring.inverse (k.factorial : C) = algebraMap ℚ C (1 / (k.factorial : ℚ)) := by
  have h : (k.factorial : C) * algebraMap ℚ C (1 / (k.factorial : ℚ)) = 1 := by
    have : ((k.factorial : ℕ) : C) = algebraMap ℚ C ((k.factorial : ℕ) : ℚ) :=
      (map_natCast (algebraMap ℚ C) _).symm
    rw [this, ← map_mul]
    have : ((k.factorial : ℕ) : ℚ) * (1 / (k.factorial : ℚ)) = 1 := by
      field_simp
    rw [this, map_one]
  have hu : IsUnit (k.factorial : C) := IsUnit.of_mul_eq_one _ h
  calc Ring.inverse (k.factorial : C)
      = Ring.inverse (k.factorial : C) *
        ((k.factorial : C) * algebraMap ℚ C (1 / (k.factorial : ℚ))) := by rw [h, mul_one]
    _ = (Ring.inverse (k.factorial : C) * (k.factorial : C)) *
        algebraMap ℚ C (1 / (k.factorial : ℚ)) := by ring
    _ = _ := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

private theorem inv_fact_mul_choose (i j : ℕ) :
    Ring.inverse ((i + j).factorial : C) * ((i + j).choose i : C) =
      Ring.inverse (i.factorial : C) * Ring.inverse (j.factorial : C) := by
  rw [ringInverse_fact, ringInverse_fact, ringInverse_fact, ← map_natCast (algebraMap ℚ C),
    ← map_mul, ← map_mul]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  have h2 : ((i + j).choose j : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
      ((i + j).factorial : ℚ) := by exact_mod_cast h
  rw [← Nat.choose_symm_add] at h2
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hk : ((i + j).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  linarith

section

variable (θ : C → C) (hadd : ∀ a b, θ (a + b) = θ a + θ b)
  (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a)

include hadd hmul in
private theorem iterate_mul (k : ℕ) (x y : C) :
    θ^[k] (x * y) = ∑ ij ∈ antidiagonal k, (k.choose ij.1 : C) * (θ^[ij.1] x * θ^[ij.2] y) := by
  have h0 : θ 0 = 0 := by
    have := hadd 0 0
    simpa using this
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → C), θ (∑ ij ∈ s, g ij) = ∑ ij ∈ s, θ (g ij) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih' => rw [sum_insert ha, sum_insert ha, hadd, ih']
  have hnat : ∀ (n : ℕ) (a : C), θ ((n : C) * a) = (n : C) * θ a := by
    intro n a
    induction n with
    | zero => simpa using h0
    | succ n ihn => rw [Nat.cast_succ, add_mul, hadd, ihn, one_mul]; ring_nf
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hsum]
    have hc : ∀ ij ∈ antidiagonal k, k.choose ij.2 = k.choose ij.1 := by
      intro ij hij
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      exact Nat.choose_symm_of_eq_add (by omega)
    have h1 : ∀ ij ∈ antidiagonal k, θ ((k.choose ij.1 : C) * (θ^[ij.1] x * θ^[ij.2] y)) =
        (k.choose ij.1 : C) * (θ^[ij.1 + 1] x * θ^[ij.2] y) +
          (k.choose ij.2 : C) * (θ^[ij.1] x * θ^[ij.2 + 1] y) := by
      intro ij hij
      rw [hnat, hmul, hc ij hij, Function.iterate_succ_apply', Function.iterate_succ_apply']
      ring
    rw [sum_congr rfl h1, sum_add_distrib]
    have := sum_antidiagonal_choose_succ_nsmul (M := C)
      (fun i j => θ^[i] x * θ^[j] y) k
    simp only [nsmul_eq_mul] at this
    rw [this, add_comm]
    congr 1
    · apply sum_congr rfl; intro ij hij
      rw [hc ij hij]
    · apply sum_congr rfl; intro ij hij
      rw [hc ij hij]

include hadd in
private theorem iterate_add (k : ℕ) (x y : C) : θ^[k] (x + y) = θ^[k] x + θ^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, hadd]

end

variable (θ : C → C) (h : C)

/-- The truncated Taylor expansion `∑_{k < N} (k!)⁻¹ θ^k(x) h^k`. -/
private noncomputable def tE (N : ℕ) (x : C) : C :=
  ∑ k ∈ range N, Ring.inverse (k.factorial : C) * θ^[k] x * h ^ k

private theorem tE_sub_of_le {M N : ℕ} (hMN : M ≤ N) (x : C) :
    ∃ r, tE θ h N x = tE θ h M x + h ^ M * r := by
  refine ⟨∑ k ∈ Ico M N, Ring.inverse (k.factorial : C) * θ^[k] x * h ^ (k - M), ?_⟩
  unfold tE
  rw [← Finset.sum_range_add_sum_Ico _ hMN, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  have : h ^ k = h ^ M * h ^ (k - M) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

private theorem tE_add (hadd : ∀ a b, θ (a + b) = θ a + θ b) (N : ℕ) (x y : C) :
    tE θ h N (x + y) = tE θ h N x + tE θ h N y := by
  unfold tE
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [iterate_add θ hadd]; ring

private theorem tE_mul (hadd : ∀ a b, θ (a + b) = θ a + θ b)
    (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a) (N : ℕ) (x y : C) :
    ∃ r, tE θ h N (x * y) = tE θ h N x * tE θ h N y + h ^ N * r := by
  classical
  set a : C → ℕ → C := fun z i => Ring.inverse (i.factorial : C) * θ^[i] z with ha
  set F : ℕ × ℕ → C := fun p => a x p.1 * a y p.2 * h ^ (p.1 + p.2) with hF
  have e1 : tE θ h N (x * y) = ∑ k ∈ range N, ∑ p ∈ antidiagonal k, F p := by
    unfold tE
    refine sum_congr rfl fun k _ => ?_
    rw [iterate_mul θ hadd hmul, mul_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨i, j⟩ := p
    have hp' : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hp
    subst hp'
    have := inv_fact_mul_choose (C := C) i j
    simp only [hF, ha]
    calc Ring.inverse ((i + j).factorial : C) *
          (((i + j).choose i : C) * (θ^[i] x * θ^[j] y)) * h ^ (i + j)
        = (Ring.inverse ((i + j).factorial : C) * ((i + j).choose i : C)) *
          (θ^[i] x * θ^[j] y) * h ^ (i + j) := by ring
      _ = _ := by rw [this]; ring
  have e2 : tE θ h N x * tE θ h N y = ∑ p ∈ range N ×ˢ range N, F p := by
    unfold tE
    rw [sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hF, ha]
    rw [pow_add]; ring
  have e3 : ∑ k ∈ range N, ∑ p ∈ antidiagonal k, F p =
      ∑ p ∈ (range N ×ˢ range N).filter (fun p => p.1 + p.2 < N), F p := by
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
      (s := (range N ×ˢ range N).filter (fun p => p.1 + p.2 < N)) (t := range N)
      (fun p hp => by
        rw [mem_filter] at hp
        exact mem_range.2 hp.2)]
    refine sum_congr rfl fun k hk => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal] at hk ⊢
    constructor
    · intro hp; omega
    · intro hp; omega
  refine ⟨-∑ p ∈ (range N ×ˢ range N).filter (fun p => ¬ p.1 + p.2 < N),
    a x p.1 * a y p.2 * h ^ (p.1 + p.2 - N), ?_⟩
  have e4 : ∑ p ∈ (range N ×ˢ range N).filter (fun p => ¬ p.1 + p.2 < N), F p =
      h ^ N * ∑ p ∈ (range N ×ˢ range N).filter (fun p => ¬ p.1 + p.2 < N),
        a x p.1 * a y p.2 * h ^ (p.1 + p.2 - N) := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    have : h ^ (p.1 + p.2) = h ^ N * h ^ (p.1 + p.2 - N) := by
      rw [← pow_add]; congr 1; omega
    simp only [hF]
    rw [this]; ring
  rw [e1, e3, e2, ← sum_filter_add_sum_filter_not (range N ×ˢ range N) (fun p => p.1 + p.2 < N) F,
    e4]
  ring

section Congruence

variable {S : Type*} [CommRing S] (α β : C →+* S) (m : Ideal S)

/-- `α x ≡ β (E_M x) mod mᴹ` for all `M`: the Taylor congruence of `x`. -/
private def TP (x : C) : Prop := ∀ M : ℕ, α x - β (tE θ h M x) ∈ m ^ M

variable {θ h α β m}

private theorem TP_of_exists (hβh : β h ∈ m) {x : C}
    (H : ∀ M : ℕ, ∃ c : ℕ, α x - β (tE θ h (M + c) x) ∈ m ^ M) : TP θ h α β m x := by
  intro M
  obtain ⟨c, hc⟩ := H M
  obtain ⟨r, hr⟩ := tE_sub_of_le θ h (Nat.le_add_right M c) x
  have : α x - β (tE θ h M x) = (α x - β (tE θ h (M + c) x)) + β h ^ M * β r := by
    rw [hr, map_add, map_mul, map_pow]; ring
  rw [this]
  exact Ideal.add_mem _ hc (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hβh M))

private theorem TP_add (hadd : ∀ a b, θ (a + b) = θ a + θ b) {x y : C}
    (hx : TP θ h α β m x) (hy : TP θ h α β m y) : TP θ h α β m (x + y) := by
  intro M
  have : α (x + y) - β (tE θ h M (x + y)) =
      (α x - β (tE θ h M x)) + (α y - β (tE θ h M y)) := by
    rw [tE_add θ h hadd, map_add, map_add]; ring
  rw [this]
  exact Ideal.add_mem _ (hx M) (hy M)

private theorem TP_mul (hβh : β h ∈ m) (hadd : ∀ a b, θ (a + b) = θ a + θ b)
    (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a) {x y : C}
    (hx : TP θ h α β m x) (hy : TP θ h α β m y) : TP θ h α β m (x * y) := by
  intro M
  obtain ⟨r, hr⟩ := tE_mul θ h hadd hmul M x y
  have : α (x * y) - β (tE θ h M (x * y)) =
      α x * (α y - β (tE θ h M y)) + β (tE θ h M y) * (α x - β (tE θ h M x)) -
        β h ^ M * β r := by
    rw [hr, map_add, map_mul, map_mul, map_mul, map_pow]; ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hy M))
    (Ideal.mul_mem_left _ _ (hx M))) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hβh M))

/-- If `a = b c` with `a, b` satisfying the Taylor congruence and `α b` a unit, then `c` does. -/
private theorem TP_of_mul_eq (hβh : β h ∈ m) (hadd : ∀ a b, θ (a + b) = θ a + θ b)
    (hmul : ∀ a b, θ (a * b) = a * θ b + b * θ a) {a b c : C}
    (ha : TP θ h α β m a) (hb : TP θ h α β m b) (hbc : b * c = a) (hu : IsUnit (α b)) :
    TP θ h α β m c := by
  intro M
  obtain ⟨r, hr⟩ := tE_mul θ h hadd hmul M b c
  rw [hbc] at hr
  have e : α a = α b * α c := by rw [← hbc, map_mul]
  have key : α b * (α c - β (tE θ h M c)) =
      (α a - β (tE θ h M a)) - β (tE θ h M c) * (α b - β (tE θ h M b)) +
        β h ^ M * β r := by
    rw [hr, map_add, map_mul, map_mul, map_pow]
    linear_combination (-1 : S) * e
  have hmem : α b * (α c - β (tE θ h M c)) ∈ m ^ M := by
    rw [key]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (ha M) (Ideal.mul_mem_left _ _ (hb M)))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hβh M))
  obtain ⟨u, hu'⟩ := hu
  have : α c - β (tE θ h M c) = ((u⁻¹ : Sˣ) : S) * (α b * (α c - β (tE θ h M c))) := by
    rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hmem

end Congruence

/-- Artin–Rees for an ideal `Y` of a noetherian ring: `mᴺ ∩ Y ⊆ mᴺ⁻ᶜ Y` for `N ≥ c`. -/
private theorem artinRees_aux {R : Type*} [CommRing R] [IsNoetherianRing R] (m Y : Ideal R) :
    ∃ c : ℕ, ∀ N : ℕ, c ≤ N → m ^ N ⊓ Y ≤ m ^ (N - c) * Y := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul m (Y : Submodule R R)
  refine ⟨c, fun N hN => ?_⟩
  have h1 := hc N hN
  have h2 : m ^ N ⊓ Y ≤ m ^ (N - c) • (m ^ c • (⊤ : Submodule R R) ⊓ Y) := by
    rw [← h1]
    intro x hx
    exact ⟨by simpa using hx.1, hx.2⟩
  refine h2.trans ?_
  rw [smul_eq_mul]
  exact Ideal.mul_mono_right inf_le_right

end TaylorAlgebra

set_option warn.classDefReducibility false in
/-- The rings of sections of a scheme over a field of characteristic zero are `ℚ`-algebras. -/
private noncomputable def ratAlgebra {k : Type u} [Field k] [CharZero k] {W' : Scheme.{u}}
    (q : W' ⟶ Spec (.of k)) (P : W'.Opens) : Algebra ℚ Γ(W', P) :=
  (((W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op).hom.comp
    (q.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)).comp (algebraMap ℚ k)).toAlgebra

open Helpers_lem_tzn1_etale_derivations in
/-- A derivation of `W'` with the values of `s∂` is logarithmic along the boundary
`(σ⁻¹(D_W) ∪ V(s))_red` of the blow-up, if `∂` is logarithmic along `D_W` and `W'` is
a scheme over `ℚ` (locally). -/
private theorem isLogDerivation_of_values {W B W' : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}
    (σ : W' ⟶ W) (s : Γ(W', ⊤))
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c}
    (hlog : IsLogDerivation DW D)
    {D₁ : (PresheafOfModulesOfCommRing.unit W'.presheaf).Derivation (σ ≫ f).c}
    (hQ : ∀ P : W'.Opens, Algebra ℚ Γ(W', P))
    (hD₁ : ∀ V' : W'.Opens,
      D₁.d (X := op V') (W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s) = 0 ∧
      ∀ (U : W.Opens) (hUV : V' ≤ σ ⁻¹ᵁ U) (g : Γ(W, U)),
        D₁.d (X := op V') (σ.appLE U V' hUV g) =
          W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s *
            σ.appLE U V' hUV (D.d (X := op U) g)) :
    IsLogDerivation (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical D₁ := by
  refine EulerLogAux.global_log D₁ _ ?_
  intro x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := σ x) (U := ⊤)
    trivial
  obtain ⟨P, hP, hxP, hPle⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := σ ⁻¹ᵁ U) hxU
  have hPU : P ≤ σ ⁻¹ᵁ U := hPle
  refine ⟨⟨P, hP⟩, hxP, fun r hr => ?_⟩
  have hid : ∀ V : W'.affineOpens,
      ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).ideal V =
        ((DW.comap σ).ideal V ⊓
          (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).ideal V).radical :=
    fun V => by rw [Scheme.IdealSheafData.radical_ideal]; rfl
  rw [hid, Stacks.IdealSheaf.ideal_comap_appLE DW σ ⟨U, hU⟩ ⟨P, hP⟩ hPU,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton] at hr ⊢
  letI := hQ P
  have hJ0 : ∀ z ∈ Ideal.map (σ.appLE U P hPU).hom (DW.ideal ⟨U, hU⟩),
      derAt D₁ P z ∈ Ideal.map (σ.appLE U P hPU).hom (DW.ideal ⟨U, hU⟩) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [show derAt D₁ P (σ.appLE U P hPU a) =
        W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op s * σ.appLE U P hPU (D.d (X := op U) a) from
        (hD₁ P).2 U hPU a]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hlog ⟨U, hU⟩ a ha))
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
    | smul c x hxm hx =>
      change derAt D₁ P (c * x) ∈ _
      rw [(derAt D₁ P).leibniz]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hx) (Ideal.mul_mem_right _ _ hxm)
  have hS : ∀ z ∈ Ideal.span {W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op s},
      derAt D₁ P z ∈ Ideal.span {W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op s} := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [(derAt D₁ P).leibniz, smul_eq_mul, smul_eq_mul]
    have h0 : derAt D₁ P (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op s) = 0 := (hD₁ P).1
    rw [h0, mul_zero, zero_add]
    exact Ideal.mem_span_singleton'.2 ⟨derAt D₁ P c, mul_comm _ _⟩
  exact MMP.Derivation.map_mem_radical (derAt D₁ P) _
    (fun z hz => Ideal.mem_inf.2 ⟨hJ0 z (Ideal.mem_inf.1 hz).1, hS z (Ideal.mem_inf.1 hz).2⟩) hr

section LogGen

open Helpers_lem_tzn1_mk_derivative_ideal_coherent Helpers_lem_tzn1_etale_derivations

variable {W B : Scheme.{u}}

/-- A logarithmic derivation over `W₁` restricts to every smaller open `A'`, compatibly with
the action on sections. -/
private theorem exists_restrict_der (f : W ⟶ B) {W₁ A' : W.Opens} (hle : A' ≤ W₁) (D : Der f W₁)
    (DWi : W.IdealSheafData) (hD : IsLogDerivation (DWi.comap W₁.ι) D) :
    ∃ D' : Der f A', IsLogDerivation (DWi.comap A'.ι) D' ∧
      ∀ (V : W.Opens) (hV : V ≤ A') (g : Γ(W, V)),
        act D' V hV g = act D V (hV.trans hle) g := by
  let j : A'.toScheme ⟶ W₁.toScheme := W.homOfLE hle
  obtain ⟨D'', hD'', -⟩ := Etale.existsUnique_derivation_extension j (W₁.ι ≫ f) D
  have hlog'' := Etale.derivation_d_mem_ideal_comap j (W₁.ι ≫ f) D (DWi.comap W₁.ι) hD D'' hD''
  have claim : ∀ (ι' : A'.toScheme ⟶ W) (g' : A'.toScheme ⟶ B) (hι : j ≫ W₁.ι = ι')
      (hg : j ≫ W₁.ι ≫ f = g'),
      ∃ D' : (PresheafOfModulesOfCommRing.unit A'.toScheme.presheaf).Derivation g'.c,
        IsLogDerivation (DWi.comap ι') D' ∧
        ∀ (V : W.Opens) (hV : V ≤ W₁) (g : Γ(W, V)),
          D'.d (X := op (ι' ⁻¹ᵁ V)) (ι'.app V g) = ι'.app V (act D V hV g) := by
    intro ι' g' hι hg
    subst hι hg
    refine ⟨D'', ?_, ?_⟩
    · rw [Scheme.IdealSheafData.comap_comp]
      exact hlog''
    · intro V hV g
      have h1 := hD'' (W₁.ι ⁻¹ᵁ V) (W₁.ι.app V g)
      have h2 := app_act D V hV g
      show D''.d (X := op (j ⁻¹ᵁ (W₁.ι ⁻¹ᵁ V))) (j.app _ (W₁.ι.app V g)) =
        j.app _ (W₁.ι.app V (act D V hV g))
      rw [h1, h2]
      rfl
  obtain ⟨D', hlog, hS⟩ := claim A'.ι (A'.ι ≫ f) (by simp [j]) (by simp [j])
  refine ⟨D', hlog, fun V hV g => ?_⟩
  apply app_injective A' V hV
  rw [app_act]
  exact hS V (hV.trans hle) g

private theorem top_le_preimage (A : W.Opens) : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A :=
  fun x _ => x.2

private theorem appLE_top_eq (A : W.Opens) (y : Γ(W, A)) (h : ⊤ ≤ A.ι ⁻¹ᵁ A) :
    A.ι.appLE A ⊤ h y = A.topIso.inv y := by
  rw [Scheme.Opens.topIso_inv]
  simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app, CommRingCat.comp_apply,
    Scheme.Opens.toScheme_presheaf_map]
  erw [← W.presheaf.map_comp]
  rfl

private theorem topIso_inv_eq (A : W.Opens) (y : Γ(W, A)) :
    A.topIso.inv y = A.toScheme.presheaf.map (homOfLE (top_le_preimage A)).op (A.ι.app A y) :=
  (appLE_top_eq A y (top_le_preimage A)).symm

/-- The action of a derivation on `Γ(W, W₀)` is the derivation of the ring of global sections of
`W₀`. -/
private theorem act_self {f : W ⟶ B} {A : W.Opens} (δ : Der f A) (a : Γ(W, A)) :
    act δ A le_rfl a = A.topIso.hom (δ.d (X := op ⊤) (A.topIso.inv a)) := by
  have key : A.topIso.inv (act δ A le_rfl a) = δ.d (X := op ⊤) (A.topIso.inv a) := by
    rw [topIso_inv_eq, topIso_inv_eq, app_act]
    exact (δ.d_map (homOfLE (top_le_preimage A)).op (A.ι.app A a)).symm
  rw [← key]
  exact (Iso.inv_hom_id_apply _ _).symm

/-- A relation between derivations holding on the global sections of an affine open `A` holds on
all sections over affine opens of `A`, since restriction is étale. -/
private theorem act_eq_sum_aff {f : W ⟶ B} {A : W.Opens} (hA : IsAffineOpen A) {n : ℕ}
    (δ : Der f A) (δs : Fin n → Der f A) (c : Fin n → Γ(W, A))
    (hc : ∀ a, act δ A le_rfl a = ∑ l, c l * act (δs l) A le_rfl a)
    {V : W.Opens} (hV : IsAffineOpen V) (hVA : V ≤ A) (g : Γ(W, V)) :
    act δ V hVA g = ∑ l, rs hVA (c l) * act (δs l) V hVA g := by
  let D₂ : Γ(W, V) →+ Γ(W, V) := AddMonoidHom.mk'
    (fun x => ∑ l, rs hVA (c l) * act (δs l) V hVA x) (fun x y => by
      simp only [act_add, mul_add, Finset.sum_add_distrib])
  have h := eq_of_etale (resMap hVA) (RingHom.id _) (etale_res hA hV hVA)
    (actHom δ V hVA) D₂ (fun x y => act_mul δ hVA x y) (fun x y => by
      show ∑ l, rs hVA (c l) * act (δs l) V hVA (x * y) =
        x * ∑ l, rs hVA (c l) * act (δs l) V hVA y + y * ∑ l, rs hVA (c l) * act (δs l) V hVA x
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [act_mul]
      ring)
    (fun a => by
      show act δ V hVA (rs hVA a) = ∑ l, rs hVA (c l) * act (δs l) V hVA (rs hVA a)
      rw [show rs hVA a = resMap hVA a from rfl, act_res δ le_rfl hVA a, hc, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, act_res (δs l) le_rfl hVA a])
  exact DFunLike.congr_fun h g

private theorem act_eq_sum {f : W ⟶ B} {A : W.Opens} (hA : IsAffineOpen A) {n : ℕ}
    (δ : Der f A) (δs : Fin n → Der f A) (c : Fin n → Γ(W, A))
    (hc : ∀ a, act δ A le_rfl a = ∑ l, c l * act (δs l) A le_rfl a)
    {V : W.Opens} (hVA : V ≤ A) (g : Γ(W, V)) :
    act δ V hVA g = ∑ l, rs hVA (c l) * act (δs l) V hVA g := by
  apply ext_of_local
  intro x hx
  obtain ⟨V', hV', hxV', hV'le⟩ := exists_affine_nhd W hx
  refine ⟨V', hV'le, hxV', ?_⟩
  have e1 := act_res δ hVA hV'le g
  have e2 : ∀ l, resMap hV'le (act (δs l) V hVA g) = act (δs l) V' (hV'le.trans hVA) (rs hV'le g) :=
    fun l => (act_res (δs l) hVA hV'le g).symm
  show resMap hV'le (act δ V hVA g) = resMap hV'le (∑ l, rs hVA (c l) * act (δs l) V hVA g)
  rw [show resMap hV'le (act δ V hVA g) = rs hV'le (act δ V hVA g) from rfl, ← e1,
    act_eq_sum_aff hA δ δs c hc hV' (hV'le.trans hVA), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, rs_comp, e2]

/-- A derivation over `A`, as a `ℤ`-derivation of the ring of sections `Γ(W, A)`. -/
private noncomputable def ringDer {f : W ⟶ B} {A : W.Opens} (δ : Der f A) :
    Derivation ℤ Γ(W, A) Γ(W, A) :=
  Derivation.mk' (AddMonoidHom.mk' (act δ A le_rfl) (act_add δ le_rfl)).toIntLinearMap
    (fun a b => by
      show act δ A le_rfl (a * b) = a • act δ A le_rfl b + b • act δ A le_rfl a
      rw [act_mul, smul_eq_mul, smul_eq_mul])

private theorem ringDer_apply {f : W ⟶ B} {A : W.Opens} (δ : Der f A) (a : Γ(W, A)) :
    ringDer δ a = act δ A le_rfl a := rfl

variable {k : Type u} [Field k] {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Finitely many logarithmic derivations over an affine open generate all of them, at the level
of the ring of sections. -/
private theorem exists_generators (hW : IsLogSmoothOver sB DB f DW) (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) :
    ∃ (n : ℕ) (δs : Fin n → Der f A.1), (∀ l, IsLogDerivation (DW.comap A.1.ι) (δs l)) ∧
      ∀ δ : Der f A.1, IsLogDerivation (DW.comap A.1.ι) δ →
        ∃ c : Fin n → Γ(W, A.1), ∀ a, act δ A.1 le_rfl a = ∑ l, c l * act (δs l) A.1 le_rfl a := by
  obtain ⟨hfin, -⟩ := hW.logDerivations_coherent R A hA
  let S : Set (Derivation ℤ Γ(W, A.1) Γ(W, A.1)) :=
    {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
        (A.1.ι ≫ f).c,
      IsLogDerivation (DW.comap A.1.ι) δ ∧
        ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}
  obtain ⟨t, htS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (Module.Finite.iff_fg.1 hfin)
  have hch : ∀ d : t, ∃ δ : Der f A.1, IsLogDerivation (DW.comap A.1.ι) δ ∧
      ∀ a, d.1 a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a)) := fun d => htS d.2
  choose δt hlog hval using hch
  refine ⟨t.card, fun l => δt ⟨_, (t.equivFin.symm l).2⟩, fun l => hlog _, ?_⟩
  intro δ hδ
  have hmem : ringDer δ ∈ Submodule.span Γ(W, A.1) (t : Set (Derivation ℤ Γ(W, A.1) Γ(W, A.1))) := by
    rw [← hspan]
    refine Submodule.subset_span ⟨δ, hδ, fun a => ?_⟩
    rw [ringDer_apply, act_self]
  obtain ⟨cf, hcf⟩ := Submodule.mem_span_finset.1 hmem
  refine ⟨fun l => cf (t.equivFin.symm l).1, fun a => ?_⟩
  have h1 : (∑ i ∈ t, cf i • i) a = ∑ i ∈ t, cf i * i a := by
    have := map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := Γ(W, A.1)) (M := Γ(W, A.1)))
      (fun i => cf i • i) t
    have h2 := congrFun this a
    simpa [Finset.sum_apply] using h2
  have h3 : act δ A.1 le_rfl a = ∑ i ∈ t, cf i * i a := by
    rw [← h1, hcf.2]
    rfl
  rw [h3, ← Finset.sum_coe_sort t (fun i => cf i * i a),
    ← Equiv.sum_comp t.equivFin.symm (fun i : t => cf i.1 * i.1 a)]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [hval, act_self]

private theorem image_preimage_le (W₀ V : W.Opens) : W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ V) ≤ V := by
  rintro _ ⟨z, hz, rfl⟩
  exact hz

/-- Quasi-coherence of logarithmic derivations, in terms of the action on sections. -/
private theorem exists_pow_smul_act (hW : IsLogSmoothOver sB DB f DW) {A : W.Opens}
    (hA : IsAffineOpen A) (h : Γ(W, A)) (δ' : Der f (W.basicOpen h))
    (hδ' : IsLogDerivation (DW.comap (W.basicOpen h).ι) δ') :
    ∃ (n : ℕ) (δ : Der f A), IsLogDerivation (DW.comap A.ι) δ ∧
      ∀ (V : W.Opens) (hV : V ≤ W.basicOpen h) (g : Γ(W, V)),
        rs (hV.trans (W.basicOpen_le h)) h ^ n * act δ' V hV g =
          act δ V (hV.trans (W.basicOpen_le h)) g := by
  obtain ⟨n, δ, hδ, hrel⟩ := hW.exists_pow_smul_eq_restrict_logDerivation hA h δ' hδ'
  refine ⟨n, δ, hδ, fun V hV g => ?_⟩
  have hVA : V ≤ A := hV.trans (W.basicOpen_le h)
  have hP₀V := image_preimage_le (W.basicOpen h) V
  have hVP₀ := le_image_preimage (W₀ := W.basicOpen h) hV
  have hP₁V := image_preimage_le A V
  have hVP₁ := le_image_preimage (W₀ := A) hVA
  have h₀ : (W.basicOpen h).ι ''ᵁ ((W.basicOpen h).ι ⁻¹ᵁ V) ≤ A := hP₀V.trans hVA
  have h₁ : (W.basicOpen h).ι ''ᵁ ((W.basicOpen h).ι ⁻¹ᵁ V) ≤ A.ι ''ᵁ (A.ι ⁻¹ᵁ V) :=
    hP₀V.trans hVP₁
  have key := hrel ((W.basicOpen h).ι ⁻¹ᵁ V) (A.ι ⁻¹ᵁ V) h₀ h₁ (rs hP₁V g)
  have e1 := appIso_inv_dd δ' ((W.basicOpen h).ι ⁻¹ᵁ V)
    (((W.basicOpen h).ι.appIso ((W.basicOpen h).ι ⁻¹ᵁ V)).hom (rs h₁ (rs hP₁V g)))
  rw [Iso.hom_inv_id_apply] at e1
  have e2 := appIso_inv_dd δ (A.ι ⁻¹ᵁ V) ((A.ι.appIso (A.ι ⁻¹ᵁ V)).hom (rs hP₁V g))
  rw [Iso.hom_inv_id_apply] at e2
  have key' : rs h₀ h ^ n * ((W.basicOpen h).ι.appIso ((W.basicOpen h).ι ⁻¹ᵁ V)).inv
        (dd δ' ((W.basicOpen h).ι ⁻¹ᵁ V)
          (((W.basicOpen h).ι.appIso ((W.basicOpen h).ι ⁻¹ᵁ V)).hom (rs h₁ (rs hP₁V g)))) =
      rs h₁ ((A.ι.appIso (A.ι ⁻¹ᵁ V)).inv
        (dd δ (A.ι ⁻¹ᵁ V) ((A.ι.appIso (A.ι ⁻¹ᵁ V)).hom (rs hP₁V g)))) := key
  rw [e1, e2, rs_comp, act_res δ' hV hP₀V, ← rs_comp hP₁V h₁, act_res δ hVA hP₁V,
    rs_comp] at key'
  have key2 := congrArg (rs hVP₀) key'
  rw [map_mul, map_pow, rs_comp, rs_comp, rs_self] at key2
  refine key2.trans ?_
  show rs hVP₀ (rs h₁ (rs hP₁V (act δ V hVA g))) = _
  rw [rs_comp, rs_comp, rs_self]

/-- The sheaf of logarithmic derivations of a log smooth scheme is locally of finite type, in the
form of local generators used for derivative ideals. -/
private theorem exists_local_generators (hW : IsLogSmoothOver sB DB f DW) (w : W) :
    ∃ (W₀ : W.Opens) (_ : w ∈ W₀) (n : ℕ) (δ : Fin n → Der f W₀),
      (∀ l, δ l ∈ (Set.univ : Set (Der f W₀)) ∧ IsLogDerivation (DW.comap W₀.ι) (δ l)) ∧
      ∀ (W₁ : W.Opens), ∀ D ∈ (Set.univ : Set (Der f W₁)),
        IsLogDerivation (DW.comap W₁.ι) D →
        ∀ x ∈ W₀ ⊓ W₁, ∃ (V : W.Opens) (_ : x ∈ V) (hV : V ≤ W₀ ⊓ W₁) (h : Fin n → Γ(W, V)),
          ∀ (V' : W.Opens) (hV' : V' ≤ V) (g : Γ(W, V')),
            act D V' (hV'.trans (hV.trans inf_le_right)) g =
              ∑ l, rs hV' (h l) * act (δ l) V' (hV'.trans (hV.trans inf_le_left)) g := by
  obtain ⟨R, hwR, -⟩ := exists_aff (f.base w) ⊤ trivial
  obtain ⟨A, hwA, hAle⟩ := exists_aff w (f ⁻¹ᵁ R.1) hwR
  obtain ⟨n, δs, hlog, hgen⟩ := exists_generators hW R A hAle
  refine ⟨A.1, hwA, n, δs, fun l => ⟨Set.mem_univ _, hlog l⟩, ?_⟩
  intro W₁ D _ hD x hx
  obtain ⟨h, hhle, hxh⟩ := A.2.exists_basicOpen_le (V := A.1 ⊓ W₁) ⟨x, hx⟩ hx.1
  have hBW₁ : W.basicOpen h ≤ W₁ := hhle.trans inf_le_right
  obtain ⟨D', hD'log, hD'act⟩ := exists_restrict_der f hBW₁ D DW hD
  obtain ⟨m, δ, hδlog, hrel⟩ := exists_pow_smul_act hW A.2 h D' hD'log
  obtain ⟨c, hc⟩ := hgen δ hδlog
  have hU : IsUnit (rs (W.basicOpen_le h) h) :=
    RingedSpace.isUnit_res_basicOpen W.toRingedSpace h
  obtain ⟨v, hv⟩ := hU.exists_left_inv
  refine ⟨W.basicOpen h, hxh, hhle,
    fun l => v ^ m * rs (W.basicOpen_le h) (c l), ?_⟩
  intro V' hV' g
  have hV'A : V' ≤ A.1 := hV'.trans (W.basicOpen_le h)
  have h1 := hrel V' hV' g
  have h3 := act_eq_sum A.2 δ δs c hc hV'A g
  have e : rs hV' v * rs hV'A h = 1 := by
    have h4 : rs hV' v * rs hV' (rs (W.basicOpen_le h) h) = 1 := by
      rw [← map_mul, hv, map_one]
    rwa [rs_comp] at h4
  rw [← hD'act V' hV' g]
  calc act D' V' hV' g
      = (rs hV' v * rs hV'A h) ^ m * act D' V' hV' g := by
        rw [e, one_pow, one_mul]
    _ = rs hV' v ^ m * (rs hV'A h ^ m * act D' V' hV' g) := by
        rw [mul_pow, mul_assoc]
    _ = _ := by
        rw [h1, h3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_pow, rs_comp]
        ring

end LogGen

section MemLog

open Helpers_lem_tzn1_mk_derivative_ideal_coherent Helpers_lem_tzn1_etale_derivations

private theorem appLE_restrict {W W' : Scheme.{u}} (σ : W' ⟶ W) (U : W.Opens) (V : W'.Opens)
    (hV : V ≤ σ ⁻¹ᵁ U) (h : Γ(W, ⊤)) :
    σ.appLE U V hV (W.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op h) =
      W'.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ.appTop h) := by
  have := Scheme.Hom.map_appLE σ (U := U) (U' := ⊤) (V := V) (e := hV)
  have h1 := congrArg (fun φ => φ.hom h) (this (homOfLE (le_top : U ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1
  refine h1.trans ?_
  rfl

private theorem mem_pullback_ideal {W W' : Scheme.{u}} {T : W.IdealSheafData} (σ : W' ⟶ W)
    {h : Γ(W, ⊤)}
    (hh : ∀ V : W.affineOpens, W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op h ∈ T.ideal V)
    (V : W'.affineOpens) :
    W'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (σ.appTop h) ∈ (T.comap σ).ideal V := by
  refine mem_of_local V _ _ fun y hy => ?_
  obtain ⟨U, hyU, -⟩ := exists_aff (σ.base y) ⊤ trivial
  obtain ⟨V₁, hyV₁, hV₁⟩ := exists_aff y (V.1 ⊓ σ ⁻¹ᵁ U.1) ⟨hy, hyU⟩
  have hV₁V : V₁.1 ≤ V.1 := hV₁.trans inf_le_left
  have hV₁U : V₁.1 ≤ σ ⁻¹ᵁ U.1 := hV₁.trans inf_le_right
  refine ⟨V₁, hV₁V, hyV₁, ?_⟩
  rw [show Ideal.map (rs hV₁V) ((T.comap σ).ideal V) = (T.comap σ).ideal V₁ from
    Scheme.IdealSheafData.map_ideal _ hV₁V, Stacks.IdealSheaf.ideal_comap_appLE T σ U V₁ hV₁U]
  rw [rs_comp]
  have h2 := appLE_restrict σ U.1 V₁.1 hV₁U h
  convert Ideal.mem_map_of_mem (Scheme.Hom.appLE σ U.1 V₁.1 hV₁U).hom (hh U) using 1
  exact h2.symm

/-- A global section `h₁` of `W'` with `s h₁ = σ^* h`, for `h` a global section of the derivative
ideal `𝒟^{(≤ a-1)}(ℐ)`, is a global section of the derivative ideal of the transform. -/
private theorem mem_logDerivativeIdeal_transform {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (hI : IsAdmissibleFor K d 𝔞.I 𝔞.m) {h : Γ(W, ⊤)} {h₁ : Γ(W', ⊤)}
    (hh₁ : s * h₁ = σ.appTop h)
    (hh : ∀ V : W.affineOpens, W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op h ∈
      (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal V) (V : W'.affineOpens) :
    W'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op h₁ ∈
      (logDerivativeIdeal (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical (𝔞.m - 1)
        (cobordantControlledTransform σ s 𝔞.I 𝔞.m)).ideal V := by
  have hFT : CbFlemAux.FT f DW (fun _ => Set.univ) := fun y => exists_local_generators hW y
  have h4 : cobordantControlledTransform σ s (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I)
        (𝔞.m - (𝔞.m - 1)) ≤
      logDerivativeIdeal (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical (𝔞.m - 1)
        (cobordantControlledTransform σ s 𝔞.I 𝔞.m)
        (transformedDerivations f DW σ s fun _ => Set.univ) := by
    rw [logDerivativeIdeal_eq]
    exact le_sInf fun J' hJ' => CbFlemAux.ge_global hW hK hσ hI (fun _ => Set.univ) hFT
      (Nat.sub_le _ _) J' hJ' le_rfl
  have h5 := h4.trans
    (CbFlemAux.logDerivativeIdeal_mono _ _ _ le_rfl fun _ => Set.subset_univ _)
  refine Scheme.IdealSheafData.le_def.1 h5 V ?_
  rw [show 𝔞.m - (𝔞.m - 1) = 1 by omega]
  show _ ∈ (Resolution.idealColon _
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))).ideal V
  rw [CbFlemAux.mem_idealColon_iff, pow_one, ← map_mul, hh₁]
  exact mem_pullback_ideal σ hh V

end MemLog

section ReesCore

variable {C R S S' : Type*} [CommRing C] [CommRing R] [CommRing S] [CommRing S']
  [Algebra ℚ C] [Algebra ℚ R]

private theorem iterate_scale_zero (σs : C →+* R) (θ : C → C) (θ' : R → R) (s : R)
    (hmul' : ∀ a b, θ' (a * b) = a * θ' b + b * θ' a) (hθ's : θ' s = 0)
    (hθ'σ : ∀ c, θ' (σs c) = s * σs (θ c)) (e : ℕ) (x : R) (g : C) (hx : s ^ e * x = σs g)
    (k : ℕ) : s ^ e * θ'^[k] x = s ^ k * σs (θ^[k] g) := by
  have hpow : ∀ n : ℕ, θ' (s ^ n) = 0 := by
    intro n
    induction n with
    | zero => simpa using (by
        have := hmul' 1 1
        simp at this
        exact this : θ' 1 = 0)
    | succ n ih => rw [pow_succ, hmul', ih, hθ's]; ring
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : θ' (s ^ e * θ'^[k] x) = s ^ e * θ' (θ'^[k] x) := by
      rw [hmul', hpow e]; ring
    have h2 : θ' (s ^ k * σs (θ^[k] g)) = s ^ k * (s * σs (θ (θ^[k] g))) := by
      rw [hmul', hpow k, hθ'σ]; ring
    rw [← h1, ih, h2]
    ring

private theorem tE_scale (σs : C →+* R) (θ : C → C) (θ' : R → R) (h : C) (s h₁ : R)
    (hmul' : ∀ a b, θ' (a * b) = a * θ' b + b * θ' a) (hθ's : θ' s = 0)
    (hθ'σ : ∀ c, θ' (σs c) = s * σs (θ c)) (hh₁ : s * h₁ = σs h) (e : ℕ) (x : R) (g : C)
    (hx : s ^ e * x = σs g) (N : ℕ) : s ^ e * tE θ' h₁ N x = σs (tE θ h N g) := by
  unfold tE
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinv : σs (Ring.inverse (k.factorial : C)) = Ring.inverse (k.factorial : R) := by
    rw [ringInverse_fact, ringInverse_fact]
    have : σs.comp (algebraMap ℚ C) = algebraMap ℚ R := RingHom.ext_rat _ _
    exact RingHom.congr_fun this _
  have key := iterate_scale_zero σs θ θ' s hmul' hθ's hθ'σ e x g hx k
  simp only [map_mul, map_pow]
  rw [← hh₁, hinv, mul_pow]
  calc s ^ e * (Ring.inverse (k.factorial : R) * θ'^[k] x * h₁ ^ k)
      = Ring.inverse (k.factorial : R) * (s ^ e * θ'^[k] x) * h₁ ^ k := by ring
    _ = _ := by rw [key]; ring

/-- The core computation of the lifted Taylor congruence for a homogeneous element `x = g s^{-e}`
of the Rees algebra: by Artin–Rees, the Taylor congruence on `W̄` for the elements `g` of the
ideal of sections `J_e` descends to the congruence for `x`. -/
private theorem rees_core [IsNoetherianRing S]
    (σs : C →+* R) (θ : C → C) (θ' : R → R) (h : C) (s h₁ : R)
    (hmul' : ∀ a b, θ' (a * b) = a * θ' b + b * θ' a) (hθ's : θ' s = 0)
    (hθ'σ : ∀ c, θ' (σs c) = s * σs (θ c)) (hh₁ : s * h₁ = σs h)
    (α β : C →+* S) (m : Ideal S) (α' β' : R →+* S') (ρ : S →+* S') (m' : Ideal S')
    (hαρ : ∀ c, α' (σs c) = ρ (α c)) (hβρ : ∀ c, β' (σs c) = ρ (β c))
    (hs : α' s = β' s) (hsnzd : α' s ∈ nonZeroDivisors S') (hρm : ∀ y ∈ m, ρ y ∈ m')
    (hTP : ∀ (c : C) (N : ℕ), α c - β (tE θ h N c) ∈ m ^ N)
    (J : Ideal C) (hJE : ∀ g ∈ J, ∀ N, tE θ h N g ∈ J)
    (hαJ : ∀ g ∈ J, α g ∈ Ideal.span (β '' (J : Set C)))
    (e : ℕ) (hJx : ∀ g ∈ J, ∃ x₀ : R, s ^ e * x₀ = σs g) :
    ∃ c : ℕ, ∀ (x : R) (g : C), g ∈ J → s ^ e * x = σs g → ∀ M : ℕ,
      α' x - β' (tE θ' h₁ (M + c) x) ∈ m' ^ M := by
  obtain ⟨c, hc⟩ := artinRees_aux m (Ideal.span (β '' (J : Set C)))
  refine ⟨c, fun x g hg hx M => ?_⟩
  have hδ : α g - β (tE θ h (M + c) g) ∈ m ^ (M + c) ⊓ Ideal.span (β '' (J : Set C)) :=
    ⟨hTP g _, Ideal.sub_mem _ (hαJ g hg) (Ideal.subset_span ⟨_, hJE g hg _, rfl⟩)⟩
  have h1 := hc (M + c) (Nat.le_add_left c M) hδ
  rw [Nat.add_sub_cancel] at h1
  have h3 : ρ (α g - β (tE θ h (M + c) g)) ∈ m' ^ M * Ideal.span {α' s ^ e} := by
    have := Ideal.mem_map_of_mem ρ h1
    rw [Ideal.map_mul] at this
    refine Ideal.mul_mono ?_ ?_ this
    · rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun y hy => hρm y hy) M
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨g0, hg0, rfl⟩, rfl⟩
      obtain ⟨x₀, hx₀⟩ := hJx g0 hg0
      refine Ideal.mem_span_singleton'.2 ⟨β' x₀, ?_⟩
      rw [← hβρ, ← hx₀, map_mul, map_pow, ← hs]
      ring
  obtain ⟨z, hz, hzeq⟩ := Ideal.mem_mul_span_singleton.1 h3
  have e1 : α' s ^ e * α' x = ρ (α g) := by
    rw [← hαρ, ← hx, map_mul, map_pow]
  have e2 : α' s ^ e * β' (tE θ' h₁ (M + c) x) = ρ (β (tE θ h (M + c) g)) := by
    rw [← hβρ, ← tE_scale σs θ θ' h s h₁ hmul' hθ's hθ'σ hh₁ e x g hx, map_mul, map_pow, hs]
  have hnz : α' s ^ e ∈ nonZeroDivisors S' := pow_mem hsnzd e
  have : (α' x - β' (tE θ' h₁ (M + c) x) - z) * α' s ^ e = 0 := by
    rw [sub_mul, sub_mul, hzeq, map_sub]
    linear_combination e1 - e2
  have := (mem_nonZeroDivisors_iff.1 hnz).2 _ this
  rw [sub_eq_zero.1 this]
  exact hz

end ReesCore

section ClosedPts

/-- A closed point of an étale cover of a log smooth `B`-scheme `W'` is carried by any morphism
over `B` to a closed point: the chart of `W'` is of finite type over `k`. -/
private theorem isClosed_image_of_chart {k : Type u} [Field k] {B W' Wb Wb' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {g' : W' ⟶ B} {D' : W'.IdealSheafData}
    (hW' : IsLogSmoothOver sB DB g' D') (ψ' : Wb' ⟶ W') [Etale ψ'] (T : Wb' ⟶ Wb) (t : Wb ⟶ B)
    (hT : T ≫ t = ψ' ≫ g') {q' : Wb'} (hq' : IsClosed ({q'} : Set Wb')) :
    IsClosed ({T.base q'} : Set Wb) := by
  obtain ⟨c⟩ := hW'.nonempty_toroidalChartOverBase (ψ'.base q')
  obtain ⟨u₀, hu₀⟩ := c.mem_range
  haveI := GluingTaylorAux.chart_comp_lft c
  haveI : LocallyOfFiniteType (pullback.fst c.φ ψ' ≫ c.φ ≫ g' ≫ sB) := by
    haveI : Etale (pullback.fst c.φ ψ') := inferInstance
    infer_instance
  obtain ⟨z₀, hz₀1, hz₀2⟩ := Scheme.Pullback.exists_preimage_pullback u₀ q' hu₀
  have hZ : IsClosed ((pullback.snd c.φ ψ').base ⁻¹' {q'}) :=
    hq'.preimage (pullback.snd c.φ ψ').continuous
  obtain ⟨z, hzZ, hzc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1
    (pullback.fst c.φ ψ' ≫ c.φ ≫ g' ≫ sB) _ hZ ⟨z₀, hz₀2⟩
  have e : (pullback.snd c.φ ψ' ≫ T) ≫ t ≫ sB = pullback.fst c.φ ψ' ≫ c.φ ≫ g' ≫ sB := by
    have hc := pullback.condition (f := c.φ) (g := ψ')
    have h1 : pullback.snd c.φ ψ' ≫ T ≫ t ≫ sB = pullback.snd c.φ ψ' ≫ ψ' ≫ g' ≫ sB := by
      rw [← Category.assoc T t sB, hT, Category.assoc]
    rw [Category.assoc, h1, ← Category.assoc (pullback.snd c.φ ψ') ψ', ← hc, Category.assoc]
  haveI : LocallyOfFiniteType ((pullback.snd c.φ ψ' ≫ T) ≫ t ≫ sB) := by
    rw [e]; infer_instance
  have h := GluingTaylorAux.isClosed_singleton_image (t ≫ sB) (pullback.snd c.φ ψ' ≫ T) z hzc
  have hz : (pullback.snd c.φ ψ').base z = q' := hzZ
  have h' : IsClosed ({T.base ((pullback.snd c.φ ψ').base z)} : Set Wb) := h
  rw [hz] at h'
  exact h'

end ClosedPts

section OpenImmersionChart

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (j : X ⟶ Spec (.of A)) [IsOpenImmersion j]

/-- The global section of `X` given by `a ∈ A`. -/
private noncomputable abbrev secOf (a : A) : Γ(X, ⊤) :=
  j.appTop ((Scheme.ΓSpecIso (.of A)).inv a)

private theorem preimage_basicOpen_secOf (a : A) :
    j ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a) = X.basicOpen (secOf j a) := by
  exact Scheme.preimage_basicOpen j _

private theorem exists_fraction_aux (f : Γ(Spec (.of A), ⊤))
    (hc : (Spec (.of A)).basicOpen f ≤ j.opensRange)
    (g : Γ(X, j ⁻¹ᵁ (Spec (.of A)).basicOpen f)) :
    ∃ (r : Γ(Spec (.of A), ⊤)) (n : ℕ),
      X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (Spec (.of A)).basicOpen f ≤ ⊤)).op
        (j.appTop f) ^ n * g =
      X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (Spec (.of A)).basicOpen f ≤ ⊤)).op (j.appTop r) := by
  haveI : IsIso (j.app ((Spec (.of A)).basicOpen f)) := j.isIso_app _ hc
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.app ((Spec (.of A)).basicOpen f))).2 g
  haveI := (isAffineOpen_top (Spec (.of A))).isLocalization_basicOpen f
  obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers f) y
  refine ⟨r, n, ?_⟩
  have nat : ∀ t : Γ(Spec (.of A), ⊤), (j.app ((Spec (.of A)).basicOpen f)).hom
      ((Spec (.of A)).presheaf.map (homOfLE (le_top : (Spec (.of A)).basicOpen f ≤ ⊤)).op t) =
      X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (Spec (.of A)).basicOpen f ≤ ⊤)).op
        (j.appTop t) := by
    intro t
    exact congrArg (fun φ => φ.hom t)
      (j.naturality (homOfLE (le_top : (Spec (.of A)).basicOpen f ≤ ⊤)).op)
  have h1 := congrArg (j.app ((Spec (.of A)).basicOpen f)).hom hr
  simp only [map_mul, map_pow] at h1
  rw [← nat, ← nat, mul_comm]
  exact h1

/-- Sections over `j⁻¹(D(c))` are fractions of elements of `A`. -/
private theorem exists_fraction (c : A)
    (hc : (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv c) ≤ j.opensRange)
    (g : Γ(X, j ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv c))) :
    ∃ (a : A) (n : ℕ),
      X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (Spec (.of A)).basicOpen
        ((Scheme.ΓSpecIso (.of A)).inv c) ≤ ⊤)).op (secOf j c) ^ n * g =
      X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (Spec (.of A)).basicOpen
        ((Scheme.ΓSpecIso (.of A)).inv c) ≤ ⊤)).op (secOf j a) := by
  obtain ⟨r, n, h⟩ := exists_fraction_aux j _ hc g
  refine ⟨(Scheme.ΓSpecIso (.of A)).hom r, n, ?_⟩
  simp only [secOf, Iso.hom_inv_id_apply]
  exact h

/-- Points of `X` are separated by the sections coming from `A`. -/
private theorem eq_of_forall_mem_basicOpen {x₁ x₂ : X}
    (h : ∀ a : A, x₁ ∈ X.basicOpen (secOf j a) ↔ x₂ ∈ X.basicOpen (secOf j a)) : x₁ = x₂ := by
  have hbo : ∀ (a : A) (x : X), x ∈ X.basicOpen (secOf j a) ↔ a ∉ (j.base x).asIdeal := by
    intro a x
    rw [← preimage_basicOpen_secOf j a]
    show j.base x ∈ (Spec (.of A)).basicOpen _ ↔ _
    rw [basicOpen_eq_of_affine]
    rfl
  have : j.base x₁ = j.base x₂ := PrimeSpectrum.ext (Ideal.ext fun a => by
    have := h a
    rw [hbo, hbo] at this
    tauto)
  exact j.isOpenEmbedding.injective this

private theorem mem_basicOpen_secOf (a : A) (x : X) :
    x ∈ X.basicOpen (secOf j a) ↔ a ∉ (j.base x).asIdeal := by
  rw [← preimage_basicOpen_secOf j a]
  show j.base x ∈ (Spec (.of A)).basicOpen _ ↔ _
  rw [basicOpen_eq_of_affine]
  rfl

/-- Basic neighbourhoods inside the image of the chart. -/
private theorem exists_basic_nhd {x : X} {N : X.Opens} (hx : x ∈ N) :
    ∃ c : A, x ∈ X.basicOpen (secOf j c) ∧ X.basicOpen (secOf j c) ≤ N ∧
      (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv c) ≤ j.opensRange := by
  have hopen : IsOpen (j.base '' (N : Set X)) := j.isOpenEmbedding.isOpenMap _ N.isOpen
  obtain ⟨_, ⟨c, rfl⟩, hxc, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show j.base x ∈ j.base '' (N : Set X) from ⟨x, hx, rfl⟩) hopen
  have hxc' : c ∉ (j.base x).asIdeal := hxc
  refine ⟨c, (mem_basicOpen_secOf j c x).2 hxc', fun y hy => ?_, ?_⟩
  · have hy' : c ∉ (j.base y).asIdeal := (mem_basicOpen_secOf j c y).1 hy
    obtain ⟨y', hy'N, hyy'⟩ := hsub hy'
    rwa [← j.isOpenEmbedding.injective hyy']
  · rw [basicOpen_eq_of_affine]
    intro p hp
    obtain ⟨y', -, hyy'⟩ := hsub hp
    exact ⟨y', hyy'⟩

/-- Sections over an open `U = X_c` are fractions. -/
private theorem exists_fraction' (c : A)
    (hc : (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv c) ≤ j.opensRange)
    (U : X.Opens) (hU : U = X.basicOpen (secOf j c)) (g : Γ(X, U)) :
    ∃ (a : A) (n : ℕ), X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (secOf j c) ^ n * g =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (secOf j a) := by
  have hU' : U = j ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv c) :=
    hU.trans (preimage_basicOpen_secOf j c).symm
  subst hU'
  exact exists_fraction j c hc g

end OpenImmersionChart

section Bridge

variable {A : Type u} [CommRing A] {W' : Scheme.{u}} (P : W'.Opens)
  (j : P.toScheme ⟶ Spec (.of A)) [IsOpenImmersion j]

/-- The section of `W'` over `P` given by `a ∈ A`. -/
private noncomputable abbrev secW (a : A) : Γ(W', P) := P.topIso.hom (secOf j a)

private theorem preimage_basicOpen_secW (a : A) :
    P.ι ⁻¹ᵁ W'.basicOpen (secW P j a) = P.toScheme.basicOpen (secOf j a) := by
  rw [Scheme.preimage_basicOpen]
  have h1 := topIso_inv_eq P (secW P j a)
  rw [secW, Iso.hom_inv_id_apply] at h1
  have h2 : P.toScheme.basicOpen (secOf j a) = P.toScheme.basicOpen
      (P.toScheme.presheaf.map (homOfLE (top_le_preimage P)).op (P.ι.app P (secW P j a))) :=
    congrArg P.toScheme.basicOpen h1
  rw [h2, Scheme.basicOpen_res]
  simp only [top_inf_eq]

private theorem ι_app_res_secW {P' : W'.Opens} (h : P' ≤ P) (a : A) :
    P.ι.app P' (W'.presheaf.map (homOfLE h).op (secW P j a)) =
      P.toScheme.presheaf.map (homOfLE (le_top : P.ι ⁻¹ᵁ P' ≤ ⊤)).op (secOf j a) := by
  have h1 := topIso_inv_eq P (secW P j a)
  rw [secW, Iso.hom_inv_id_apply] at h1
  have h2 := congrArg (fun φ => φ.hom (secW P j a)) (P.ι.naturality (homOfLE h).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  refine h2.trans ?_
  conv_rhs => rw [h1]
  have h3 : ∀ z : Γ(P.toScheme, P.ι ⁻¹ᵁ P),
      (P.toScheme.presheaf.map (homOfLE (le_top : P.ι ⁻¹ᵁ P' ≤ ⊤)).op).hom
        ((P.toScheme.presheaf.map (homOfLE (top_le_preimage P)).op).hom z) =
      (P.toScheme.presheaf.map ((TopologicalSpace.Opens.map P.ι.base).map (homOfLE h)).op).hom z := by
    intro z
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  exact (h3 _).symm

/-- Sections of `W'` over `D(c) ⊆ P` are fractions of sections coming from `A`. -/
private theorem exists_fraction_W (c : A)
    (hc : (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv c) ≤ j.opensRange)
    (g : Γ(W', W'.basicOpen (secW P j c))) :
    ∃ (a : A) (n : ℕ),
      W'.presheaf.map (homOfLE (W'.basicOpen_le (secW P j c))).op (secW P j c) ^ n * g =
      W'.presheaf.map (homOfLE (W'.basicOpen_le (secW P j c))).op (secW P j a) := by
  have hle : W'.basicOpen (secW P j c) ≤ P := W'.basicOpen_le (secW P j c)
  haveI : IsIso (P.ι.app (W'.basicOpen (secW P j c))) :=
    P.ι.isIso_app _ (by rwa [Scheme.Opens.opensRange_ι])
  obtain ⟨a, n, h⟩ := exists_fraction' j c hc (P.ι ⁻¹ᵁ W'.basicOpen (secW P j c))
    (preimage_basicOpen_secW P j c) (P.ι.app _ g)
  refine ⟨a, n, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (P.ι.app (W'.basicOpen (secW P j c)))).1
  rw [map_mul, map_pow, ι_app_res_secW P j hle c, ι_app_res_secW P j hle a]
  exact h

private theorem secW_pow (a : A) (n : ℕ) : secW P j (a ^ n) = secW P j a ^ n := by
  simp only [secW, secOf, map_pow]

private theorem mem_basicOpen_secW (a : A) {x : W'} (hx : x ∈ P) :
    x ∈ W'.basicOpen (secW P j a) ↔ a ∉ (j.base ⟨x, hx⟩).asIdeal := by
  have h : (⟨x, hx⟩ : P.toScheme) ∈ P.ι ⁻¹ᵁ W'.basicOpen (secW P j a) ↔
      x ∈ W'.basicOpen (secW P j a) := Iff.rfl
  rw [← h, preimage_basicOpen_secW]
  exact mem_basicOpen_secOf j a _

private theorem eq_of_forall_mem_basicOpen_W {x₁ x₂ : W'} (h₁ : x₁ ∈ P) (h₂ : x₂ ∈ P)
    (h : ∀ a : A, x₁ ∈ W'.basicOpen (secW P j a) ↔ x₂ ∈ W'.basicOpen (secW P j a)) : x₁ = x₂ := by
  have := eq_of_forall_mem_basicOpen j (x₁ := ⟨x₁, h₁⟩) (x₂ := ⟨x₂, h₂⟩) fun a =>
    (mem_basicOpen_secOf j a (⟨x₁, h₁⟩ : P.toScheme)).trans
      ((mem_basicOpen_secW P j a h₁).symm.trans ((h a).trans
        ((mem_basicOpen_secW P j a h₂).trans (mem_basicOpen_secOf j a (⟨x₂, h₂⟩ : P.toScheme)).symm)))
  exact congrArg Subtype.val this

private theorem exists_basic_nhd_W {x : W'} (hx : x ∈ P) {N : W'.Opens} (hxN : x ∈ N) :
    ∃ c : A, x ∈ W'.basicOpen (secW P j c) ∧ W'.basicOpen (secW P j c) ≤ N ∧
      (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv c) ≤ j.opensRange := by
  obtain ⟨c, h1, h2, h3⟩ := exists_basic_nhd j (x := ⟨x, hx⟩) (N := P.ι ⁻¹ᵁ N) hxN
  refine ⟨c, ?_, fun y hy => ?_, h3⟩
  · rw [mem_basicOpen_secW P j c hx]
    exact (mem_basicOpen_secOf j c _).1 h1
  · have hyP : y ∈ P := W'.basicOpen_le (secW P j c) hy
    have h4 : (⟨y, hyP⟩ : P.toScheme) ∈ P.ι ⁻¹ᵁ W'.basicOpen (secW P j c) := hy
    rw [preimage_basicOpen_secW] at h4
    exact h2 h4

end Bridge

section GermMaps

/-- The ring map `Γ(Y, U) → 𝒪_{X, x}` given by pulling back along `φ` and taking the germ. -/
private noncomputable def gHom {X Y : Scheme.{u}} (φ : X ⟶ Y) (U : Y.Opens) (x : X)
    (hx : x ∈ φ ⁻¹ᵁ U) : Γ(Y, U) →+* X.presheaf.stalk x :=
  (X.presheaf.germ (φ ⁻¹ᵁ U) x hx).hom.comp (φ.app U).hom

private theorem gHom_apply {X Y : Scheme.{u}} (φ : X ⟶ Y) (U : Y.Opens) (x : X)
    (hx : x ∈ φ ⁻¹ᵁ U) (y : Γ(Y, U)) :
    gHom φ U x hx y = X.presheaf.germ (φ ⁻¹ᵁ U) x hx (φ.app U y) := rfl

/-- `gHom` is compatible with restriction to smaller opens. -/
private theorem gHom_res {X Y : Scheme.{u}} (φ : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (x : X)
    (hx : x ∈ φ ⁻¹ᵁ V) (y : Γ(Y, U)) :
    gHom φ V x hx (Y.presheaf.map (homOfLE h).op y) = gHom φ U x (φ.preimage_mono h hx) y := by
  rw [gHom_apply, gHom_apply]
  have := congrArg (fun t => t.hom y) (φ.naturality (homOfLE h).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  rw [this]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private theorem germ_app_congr {X Y : Scheme.{u}} {Z₁ Z₂ : X ⟶ Y} (h : Z₁ = Z₂) (U : Y.Opens)
    (x : X) (h₁ : x ∈ Z₁ ⁻¹ᵁ U) (h₂ : x ∈ Z₂ ⁻¹ᵁ U) (c : Γ(Y, U)) :
    X.presheaf.germ (Z₁ ⁻¹ᵁ U) x h₁ (Z₁.app U c) = X.presheaf.germ (Z₂ ⁻¹ᵁ U) x h₂ (Z₂.app U c) := by
  subst h; rfl

/-- Compatibility of `gHom` with a commutative square `φ' ≫ σ = σb ≫ φ`. -/
private theorem gHom_comm {W W' Wb Wb' : Scheme.{u}} (σ : W' ⟶ W) (σb : Wb' ⟶ Wb) (φ : Wb ⟶ W)
    (φ' : Wb' ⟶ W') (hcomm : φ' ≫ σ = σb ≫ φ) (U : W.Opens) (q' : Wb')
    (hq : q' ∈ φ' ⁻¹ᵁ (σ ⁻¹ᵁ U)) (hq2 : σb.base q' ∈ φ ⁻¹ᵁ U) (c : Γ(W, U)) :
    gHom φ' (σ ⁻¹ᵁ U) q' hq (σ.app U c) = σb.stalkMap q' (gHom φ U (σb.base q') hq2 c) := by
  rw [gHom_apply, gHom_apply]
  have e1 : (σb.stalkMap q').hom (Wb.presheaf.germ (φ ⁻¹ᵁ U) (σb.base q') hq2 (φ.app U c)) =
      Wb'.presheaf.germ (σb ⁻¹ᵁ φ ⁻¹ᵁ U) q' hq2 (σb.app (φ ⁻¹ᵁ U) (φ.app U c)) :=
    Scheme.Hom.germ_stalkMap_apply σb (φ ⁻¹ᵁ U) q' hq2 _
  rw [e1]
  have e2 := germ_app_congr hcomm U q' hq hq2 c
  have c1 : (φ' ≫ σ).app U c = φ'.app (σ ⁻¹ᵁ U) (σ.app U c) := by
    rw [Scheme.Hom.comp_app]; rfl
  have c2 : (σb ≫ φ).app U c = σb.app (φ ⁻¹ᵁ U) (φ.app U c) := by
    rw [Scheme.Hom.comp_app]; rfl
  rw [c1, c2] at e2
  exact e2

end GermMaps

section StageE

variable {C R S S' : Type*} [CommRing C] [CommRing R] [CommRing S] [CommRing S']
  [Algebra ℚ C] [Algebra ℚ R]

private theorem iterate_zero_arg (θ' : R → R) (hadd' : ∀ a b, θ' (a + b) = θ' a + θ' b) (k : ℕ) :
    θ'^[k] (0 : R) = 0 := by
  have h0 : θ' 0 = 0 := by have := hadd' 0 0; simpa using this
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h0]

private theorem tE_zero_arg (θ' : R → R) (h₁ : R) (hadd' : ∀ a b, θ' (a + b) = θ' a + θ' b)
    (N : ℕ) : tE θ' h₁ N (0 : R) = 0 := by
  simp [tE, iterate_zero_arg θ' hadd']

private theorem tE_of_kill (θ' : R → R) (h₁ s : R) (hadd' : ∀ a b, θ' (a + b) = θ' a + θ' b)
    (hθ's : θ' s = 0) {N : ℕ} (hN : 1 ≤ N) : tE θ' h₁ N s = s := by
  have hit : ∀ k : ℕ, θ'^[k + 1] s = 0 := by
    intro k
    rw [Function.iterate_succ_apply, hθ's, iterate_zero_arg θ' hadd']
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  unfold tE
  rw [Finset.sum_range_succ']
  simp [hit]

private theorem tp_zero (θ' : R → R) (h₁ : R) (hadd' : ∀ a b, θ' (a + b) = θ' a + θ' b)
    (α' β' : R →+* S') (m' : Ideal S') : TP θ' h₁ α' β' m' (0 : R) := by
  intro N
  rw [tE_zero_arg θ' h₁ hadd', map_zero, map_zero, sub_zero]
  exact Ideal.zero_mem _

private theorem tp_sigma (σs : C →+* R) (θ : C → C) (θ' : R → R) (h : C) (s h₁ : R)
    (hmul' : ∀ a b, θ' (a * b) = a * θ' b + b * θ' a) (hθ's : θ' s = 0)
    (hθ'σ : ∀ c, θ' (σs c) = s * σs (θ c)) (hh₁ : s * h₁ = σs h)
    (α β : C →+* S) (m : Ideal S) (α' β' : R →+* S') (ρ : S →+* S') (m' : Ideal S')
    (hαρ : ∀ c, α' (σs c) = ρ (α c)) (hβρ : ∀ c, β' (σs c) = ρ (β c))
    (hρm : ∀ y ∈ m, ρ y ∈ m') (hTP : ∀ (c : C) (N : ℕ), α c - β (tE θ h N c) ∈ m ^ N) (c : C) :
    TP θ' h₁ α' β' m' (σs c) := by
  intro N
  have hρpow : Ideal.map ρ (m ^ N) ≤ m' ^ N := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hρm) N
  have := tE_scale σs θ θ' h s h₁ hmul' hθ's hθ'σ hh₁ 0 (σs c) c (by simp) N
  rw [pow_zero, one_mul] at this
  rw [this, hαρ, hβρ, ← map_sub]
  exact hρpow (Ideal.mem_map_of_mem ρ (hTP c N))

private theorem tp_kill (θ' : R → R) (h₁ s : R) (hadd' : ∀ a b, θ' (a + b) = θ' a + θ' b)
    (hθ's : θ' s = 0) (α' β' : R →+* S') (m' : Ideal S') (hs : α' s = β' s) :
    TP θ' h₁ α' β' m' s := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [tE_of_kill θ' h₁ s hadd' hθ's hN, hs, sub_self]
    exact Ideal.zero_mem _

/-- The Taylor congruence for all elements of the Rees algebra. -/
private theorem tp_rees [IsNoetherianRing S]
    (Jid : ℤ → Ideal C) (Rees : Submodule C C[T;T⁻¹])
    (hRees : ∀ y : C[T;T⁻¹], y ∈ Rees ↔ ∀ e : ℤ, y.coeff (-e) ∈ Jid e)
    (hT1 : (T 1 : C[T;T⁻¹]) ∈ Algebra.adjoin C (Rees : Set C[T;T⁻¹]))
    (κ : Algebra.adjoin C (Rees : Set C[T;T⁻¹]) →+* R)
    (σs : C →+* R) (hκalg : ∀ c : C, κ (algebraMap C _ c) = σs c)
    (θ : C → C) (θ' : R → R) (h : C) (s h₁ : R)
    (hadd' : ∀ a b, θ' (a + b) = θ' a + θ' b)
    (hmul' : ∀ a b, θ' (a * b) = a * θ' b + b * θ' a) (hθ's : θ' s = 0)
    (hθ'σ : ∀ c, θ' (σs c) = s * σs (θ c)) (hh₁ : s * h₁ = σs h)
    (α β : C →+* S) (m : Ideal S) (α' β' : R →+* S') (ρ : S →+* S') (m' : Ideal S')
    (hαρ : ∀ c, α' (σs c) = ρ (α c)) (hβρ : ∀ c, β' (σs c) = ρ (β c))
    (hs : α' s = β' s) (hsnzd : α' s ∈ nonZeroDivisors S') (hρm : ∀ y ∈ m, ρ y ∈ m')
    (hβh₁ : β' h₁ ∈ m') (hTP : ∀ (c : C) (N : ℕ), α c - β (tE θ h N c) ∈ m ^ N)
    (hκT : κ ⟨T 1, hT1⟩ = s)
    (hJE : ∀ (e : ℤ), ∀ g ∈ Jid e, ∀ N, tE θ h N g ∈ Jid e)
    (hαJ : ∀ (e : ℤ), ∀ g ∈ Jid e, α g ∈ Ideal.span (β '' (Jid e : Set C))) :
    ∀ a : Algebra.adjoin C (Rees : Set C[T;T⁻¹]), TP θ' h₁ α' β' m' (κ a) := by
  have hσ' : ∀ c, TP θ' h₁ α' β' m' (σs c) := fun c =>
    tp_sigma σs θ θ' h s h₁ hmul' hθ's hθ'σ hh₁ α β m α' β' ρ m' hαρ hβρ hρm hTP c
  have hsT : TP θ' h₁ α' β' m' s := tp_kill θ' h₁ s hadd' hθ's α' β' m' hs
  have hspow : ∀ (c : C) (n : ℕ), TP θ' h₁ α' β' m' (σs c * s ^ n) := by
    intro c n
    induction n with
    | zero => simpa using hσ' c
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact TP_mul hβh₁ hadd' hmul' ih hsT
  have hhom : ∀ (e : ℤ) (g : C), g ∈ Jid e →
      (LaurentPolynomial.C g * T (-e) : C[T;T⁻¹]) ∈ Algebra.adjoin C (Rees : Set C[T;T⁻¹]) := by
    intro e g hg
    apply Algebra.subset_adjoin
    rw [SetLike.mem_coe, hRees]
    intro e'
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    show (AddMonoidAlgebra.single (-e) g).coeff (-e') ∈ Jid e'
    rw [EulerLogAux.coeff_single']
    split_ifs with hee
    · have : e' = e := by omega
      rw [this]; exact hg
    · exact Ideal.zero_mem _
  have hTn : ∀ n : ℕ, (T 1 : C[T;T⁻¹]) ^ n = T (n : ℤ) := by
    intro n; rw [LaurentPolynomial.T_pow]; simp
  have hxrel : ∀ (n : ℕ) (g0 : C) (hg0 : g0 ∈ Jid (n : ℤ)),
      s ^ n * κ ⟨LaurentPolynomial.C g0 * T (-(n : ℤ)), hhom _ g0 hg0⟩ = σs g0 := by
    intro n g0 hg0
    have e1 : (⟨T 1, hT1⟩ : Algebra.adjoin C (Rees : Set C[T;T⁻¹])) ^ n *
        ⟨LaurentPolynomial.C g0 * T (-(n : ℤ)), hhom _ g0 hg0⟩ = algebraMap C _ g0 := by
      apply Subtype.ext
      show (T 1 : C[T;T⁻¹]) ^ n * (LaurentPolynomial.C g0 * T (-(n : ℤ))) =
        LaurentPolynomial.C g0
      rw [hTn]
      calc (T (n : ℤ) : C[T;T⁻¹]) * (LaurentPolynomial.C g0 * T (-(n : ℤ)))
          = LaurentPolynomial.C g0 * (T (n : ℤ) * T (-(n : ℤ))) := by ring
        _ = LaurentPolynomial.C g0 := by
          rw [← LaurentPolynomial.T_add]; simp
    have := congrArg κ e1
    rw [map_mul, map_pow, hκT, hκalg] at this
    exact this
  have hTPhom : ∀ (e : ℤ) (g : C) (hg : g ∈ Jid e),
      TP θ' h₁ α' β' m' (κ ⟨LaurentPolynomial.C g * T (-e), hhom e g hg⟩) := by
    intro e g hg
    rcases le_or_gt 0 e with he | he
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
      obtain ⟨c, hc⟩ := rees_core σs θ θ' h s h₁ hmul' hθ's hθ'σ hh₁ α β m α' β' ρ m' hαρ hβρ hs
        hsnzd hρm hTP (Jid n) (hJE n) (hαJ n) n (fun g0 hg0 => ⟨_, hxrel n g0 hg0⟩)
      exact TP_of_exists hβh₁ (fun M => ⟨c, hc _ g hg (hxrel n g hg) M⟩)
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, -e = (n : ℤ) := ⟨(-e).toNat, by omega⟩
      have e2 : (⟨LaurentPolynomial.C g * T (-e), hhom e g hg⟩ :
          Algebra.adjoin C (Rees : Set C[T;T⁻¹])) =
          algebraMap C _ g * (⟨T 1, hT1⟩ : Algebra.adjoin C (Rees : Set C[T;T⁻¹])) ^ n := by
        apply Subtype.ext
        show LaurentPolynomial.C g * T (-e) = LaurentPolynomial.C g * T 1 ^ n
        rw [hTn, hn]
      rw [e2, map_mul, map_pow, hκT, hκalg]
      exact hspow g n
  have hQ : ∀ y : C[T;T⁻¹], y ∈ Rees → ∃ hz : y ∈ Algebra.adjoin C (Rees : Set C[T;T⁻¹]),
      TP θ' h₁ α' β' m' (κ ⟨y, hz⟩) := by
    intro y hy
    have hcoef : ∀ n : ℤ, y.coeff n ∈ Jid (-n) := fun n => by
      have := (hRees y).1 hy (-n); simpa using this
    have hsum : y = ∑ n ∈ y.coeff.support, LaurentPolynomial.C (y.coeff n) * T n := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single y]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [LaurentPolynomial.single_eq_C_mul_T]
    have key : ∀ z : C[T;T⁻¹], z = ∑ n ∈ y.coeff.support, LaurentPolynomial.C (y.coeff n) * T n →
        ∃ hz : z ∈ Algebra.adjoin C (Rees : Set C[T;T⁻¹]), TP θ' h₁ α' β' m' (κ ⟨z, hz⟩) := by
      intro z hzeq
      subst hzeq
      refine Finset.sum_induction _
        (fun z : C[T;T⁻¹] => ∃ hz : z ∈ Algebra.adjoin C (Rees : Set C[T;T⁻¹]),
          TP θ' h₁ α' β' m' (κ ⟨z, hz⟩)) ?_ ?_ ?_
      · rintro a b ⟨ha, hta⟩ ⟨hb, htb⟩
        refine ⟨add_mem ha hb, ?_⟩
        have : (⟨a + b, add_mem ha hb⟩ : Algebra.adjoin C (Rees : Set C[T;T⁻¹])) =
            ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add]
        exact TP_add hadd' hta htb
      · exact ⟨zero_mem _, by
          have : (⟨0, zero_mem _⟩ : Algebra.adjoin C (Rees : Set C[T;T⁻¹])) = 0 := rfl
          rw [this, map_zero]
          exact tp_zero θ' h₁ hadd' α' β' m'⟩
      · intro n _
        have hg : y.coeff n ∈ Jid (-n) := hcoef n
        have e3 : (⟨LaurentPolynomial.C (y.coeff n) * T (-(-n)), hhom (-n) _ hg⟩ :
            Algebra.adjoin C (Rees : Set C[T;T⁻¹])) =
            ⟨LaurentPolynomial.C (y.coeff n) * T n, by simpa using hhom (-n) _ hg⟩ := by
          apply Subtype.ext; simp
        refine ⟨by simpa using hhom (-n) _ hg, ?_⟩
        have := hTPhom (-n) _ hg
        rw [e3] at this
        exact this
    exact key y hsum
  intro a
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem y hy => exact (hQ y hy).choose_spec
  | algebraMap c =>
    have : (⟨algebraMap C C[T;T⁻¹] c, Subalgebra.algebraMap_mem _ c⟩ :
        Algebra.adjoin C (Rees : Set C[T;T⁻¹])) = algebraMap C _ c := rfl
    rw [this, hκalg]
    exact hσ' c
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, add_mem hx hy⟩ : Algebra.adjoin C (Rees : Set C[T;T⁻¹])) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add]
    exact TP_add hadd' ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, mul_mem hx hy⟩ : Algebra.adjoin C (Rees : Set C[T;T⁻¹])) =
        ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul]
    exact TP_mul hβh₁ hadd' hmul' ihx ihy

private theorem tE_one (θ : C → C) (h x : C) : tE θ h 1 x = x := by
  simp [tE]

private theorem tp_sub_mem {θ : C → C} {h : C} {α β : C →+* S'} {m : Ideal S'} {x : C}
    (hx : TP θ h α β m x) : α x - β x ∈ m := by
  have := hx 1
  rwa [tE_one, pow_one] at this

private theorem iterate_map_ring (ρ : C →+* R) (θ : C → C) (θ' : R → R)
    (hθ : ∀ y, θ' (ρ y) = ρ (θ y)) (k : ℕ) (x : C) : θ'^[k] (ρ x) = ρ (θ^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hθ, ih]

private theorem tE_map_ring (ρ : C →+* R) (θ : C → C) (θ' : R → R) (h : C)
    (hθ : ∀ y, θ' (ρ y) = ρ (θ y)) (N : ℕ) (x : C) :
    tE θ' (ρ h) N (ρ x) = ρ (tE θ h N x) := by
  unfold tE
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinv : ρ (Ring.inverse (k.factorial : C)) = Ring.inverse (k.factorial : R) := by
    rw [ringInverse_fact, ringInverse_fact]
    have : ρ.comp (algebraMap ℚ C) = algebraMap ℚ R := RingHom.ext_rat _ _
    exact RingHom.congr_fun this _
  rw [map_mul, map_mul, map_pow, hinv, iterate_map_ring ρ θ θ' hθ]

private theorem tp_of_map (ρ : C →+* R) (θ : C → C) (θ' : R → R) (h : C)
    (hθ : ∀ y, θ' (ρ y) = ρ (θ y)) (α β : C →+* S') (α₂ β₂ : R →+* S')
    (hα : ∀ y, α₂ (ρ y) = α y) (hβ : ∀ y, β₂ (ρ y) = β y) (m : Ideal S') (x : C)
    (hx : TP θ h α β m x) : TP θ' (ρ h) α₂ β₂ m (ρ x) := by
  intro N
  rw [tE_map_ring ρ θ θ' h hθ N x, hα, hβ]
  exact hx N

end StageE

section StalkAux

private theorem nzd_localization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] {x : R} (hx : x ∈ nonZeroDivisors R) :
    algebraMap R S x ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff]
  have key : ∀ y : S, algebraMap R S x * y = 0 → y = 0 := by
    intro y hy
    obtain ⟨⟨a, m⟩, hay⟩ := IsLocalization.surj M y
    have h1 : algebraMap R S (x * a) = 0 := by
      have : y * algebraMap R S (m : R) = algebraMap R S a := hay
      rw [map_mul, ← this]
      linear_combination (algebraMap R S (m : R)) * hy
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff M S _).1 h1
    have h2 : (c : R) * a = 0 := (mem_nonZeroDivisors_iff.1 hx).1 _ (by rw [← hc]; ring)
    have h3 : algebraMap R S a = 0 :=
      (IsLocalization.map_eq_zero_iff M S _).2 ⟨c, h2⟩
    have h4 : y * algebraMap R S (m : R) = 0 := by
      have : y * algebraMap R S (m : R) = algebraMap R S a := hay
      rw [this, h3]
    exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units S m)).1 h4
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

private theorem nzd_stalk {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) {x : X}
    (hx : x ∈ V) {t : Γ(X, V)} (ht : t ∈ nonZeroDivisors Γ(X, V)) :
    X.presheaf.germ V x hx t ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  exact nzd_localization (S := X.presheaf.stalk x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl ht

open Helpers_lem_tzn1_mk_derivative_ideal_coherent in
private theorem germ_top_nzd {X : Scheme.{u}} {sb : Γ(X, ⊤)}
    (hsb : ∀ V : X.affineOpens, X.presheaf.map (homOfLE (le_top : (V : X.Opens) ≤ ⊤)).op sb ∈
      nonZeroDivisors Γ(X, V)) (x : X) :
    X.presheaf.germ ⊤ x trivial sb ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  obtain ⟨V, hxV, -⟩ := exists_aff x ⊤ trivial
  have := nzd_stalk V.2 hxV (hsb V)
  rwa [TopCat.Presheaf.germ_res_apply] at this

private theorem germ_mem_maximalIdeal {X : Scheme.{u}} (T : X.IdealSheafData) {x : X}
    (hx : x ∈ T.support) (V : X.affineOpens) (hxV : x ∈ V.1) {r : Γ(X, V.1)}
    (hr : r ∈ T.ideal V) :
    X.presheaf.germ V.1 x hxV r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have h1 : IdealSheafData.stalk T x ≠ ⊤ := fun h =>
    (GluingTaylorAux.stalk_eq_top_iff_notMem_support T x).1 h hx
  rw [IdealSheafData.stalk_eq_map_germ T x V hxV] at h1
  exact IsLocalRing.le_maximalIdeal h1 (Ideal.mem_map_of_mem _ hr)

open Helpers_lem_tzn1_mk_derivative_ideal_coherent in
/-- The images of an ideal of sections under the two pull-backs generate the same ideal of the
stalk, if the two pull-backs of the ideal sheaf agree. -/
private theorem germ_mem_span_of_comap_eq {W Wb : Scheme.{u}} (J : W.IdealSheafData)
    (φ₁ φ₂ : Wb ⟶ W) (hsec : J.comap φ₁ = J.comap φ₂) (U : W.affineOpens) (q : Wb)
    (h₁ : q ∈ φ₁ ⁻¹ᵁ U.1) (h₂ : q ∈ φ₂ ⁻¹ᵁ U.1) {g : Γ(W, U.1)} (hg : g ∈ J.ideal U) :
    gHom φ₂ U.1 q h₂ g ∈ Ideal.span (gHom φ₁ U.1 q h₁ '' (J.ideal U : Set Γ(W, U.1))) := by
  obtain ⟨P, hqP, hPle⟩ := exists_aff q (φ₁ ⁻¹ᵁ U.1 ⊓ φ₂ ⁻¹ᵁ U.1) ⟨h₁, h₂⟩
  have hP₁ : P.1 ≤ φ₁ ⁻¹ᵁ U.1 := hPle.trans inf_le_left
  have hP₂ : P.1 ≤ φ₂ ⁻¹ᵁ U.1 := hPle.trans inf_le_right
  have e₂ : φ₂.appLE U.1 P.1 hP₂ g ∈ (J.comap φ₂).ideal P := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE J φ₂ U P hP₂]
    exact Ideal.mem_map_of_mem _ hg
  rw [← hsec, Stacks.IdealSheaf.ideal_comap_appLE J φ₁ U P hP₁] at e₂
  have e₃ := Ideal.mem_map_of_mem (Wb.presheaf.germ P.1 q hqP).hom e₂
  rw [Ideal.map_map] at e₃
  have hrel : ∀ (φ : Wb ⟶ W) (hP : P.1 ≤ φ ⁻¹ᵁ U.1) (hq : q ∈ φ ⁻¹ᵁ U.1) (y : Γ(W, U.1)),
      (Wb.presheaf.germ P.1 q hqP).hom (φ.appLE U.1 P.1 hP y) = gHom φ U.1 q hq y := by
    intro φ hP hq y
    rw [gHom_apply]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have e₄ : (Wb.presheaf.germ P.1 q hqP).hom.comp (φ₁.appLE U.1 P.1 hP₁).hom =
      gHom φ₁ U.1 q h₁ := RingHom.ext fun y => hrel φ₁ hP₁ h₁ y
  rw [e₄] at e₃
  rw [← hrel φ₂ hP₂ h₂ g]
  exact e₃

private theorem isUnit_iff_of_sub_mem {S : Type*} [CommRing S] [IsLocalRing S] {a b : S}
    (h : a - b ∈ IsLocalRing.maximalIdeal S) : IsUnit a ↔ IsUnit b := by
  have hna : ∀ x : S, x ∈ IsLocalRing.maximalIdeal S ↔ ¬ IsUnit x := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [← not_iff_not, ← hna, ← hna]
  constructor
  · intro ha
    have := Ideal.sub_mem _ ha h
    simpa using this
  · intro hb
    have := Ideal.add_mem _ h hb
    simpa using this

/-- A point lies in the basic open of a section iff the pull-back of the section is a unit in the
stalk. -/
private theorem mem_basicOpen_iff_isUnit_gHom {X Y : Scheme.{u}} (φ : X ⟶ Y) (V : Y.Opens)
    (t : Γ(Y, V)) (q : X) (hq : q ∈ φ ⁻¹ᵁ V) :
    φ.base q ∈ Y.basicOpen t ↔ IsUnit (gHom φ V q hq t) := by
  rw [Y.mem_basicOpen t (φ.base q) hq, gHom_apply,
    ← Scheme.Hom.germ_stalkMap_apply φ V q hq t]
  exact (isUnit_map_iff (φ.stalkMap q).hom _).symm

private theorem stalkMap_mem_maximalIdeal {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X)
    {y : Y.presheaf.stalk (g.base x)}
    (hy : y ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (g.base x))) :
    g.stalkMap x y ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
  exact fun hu => hy (IsLocalHom.map_nonunit y hu)

private theorem appLE_self_apply {W W' : Scheme.{u}} (σ : W' ⟶ W) (U : W.Opens) (c : Γ(W, U)) :
    σ.appLE U (σ ⁻¹ᵁ U) le_rfl c = σ.app U c := by
  simp [Scheme.Hom.appLE]

end StalkAux

section StageG

variable {W' Wb' : Scheme.{u}} [inst : ∀ V : W'.Opens, Algebra ℚ Γ(W', V)]

/-- The Taylor congruence for the sections of the Rees algebra gives that for all sections over
an open neighbourhood, by localization. -/
private theorem tp_extend {B' : Scheme.{u}} {g' : W' ⟶ B'} {A : Type u} [CommRing A]
    (D₁ : (PresheafOfModulesOfCommRing.unit W'.presheaf).Derivation g'.c) (h₁ : Γ(W', ⊤))
    (φ₁' φ₂' : Wb' ⟶ W') (q' : Wb') (hpoints : φ₂'.base q' = φ₁'.base q')
    (P : W'.Opens) (j : P.toScheme ⟶ Spec (.of A)) [IsOpenImmersion j]
    (hqq₁ : q' ∈ φ₁' ⁻¹ᵁ P) (hqq₂ : q' ∈ φ₂' ⁻¹ᵁ P)
    (hβh₁ : gHom φ₁' P q' hqq₁ (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op h₁) ∈
      IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q'))
    (hTPA : ∀ a : A, TP (⇑(D₁.d (X := op P))) (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op h₁)
      (gHom φ₂' P q' hqq₂) (gHom φ₁' P q' hqq₁)
      (IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q')) (secW P j a))
    (U' : W'.Opens) (hψ : q' ∈ φ₁' ⁻¹ᵁ U') (hχ : q' ∈ φ₂' ⁻¹ᵁ U') (g : Γ(W', U')) (N : ℕ) :
    gHom φ₂' U' q' hχ g - gHom φ₁' U' q' hψ (tE (⇑(D₁.d (X := op U')))
      (W'.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op h₁) N g) ∈
      IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q') ^ N := by
  obtain ⟨c, hcx, hcU, hcR⟩ := exists_basic_nhd_W P j hqq₁ (N := U') hψ
  have hPcP : W'.basicOpen (secW P j c) ≤ P := W'.basicOpen_le _
  have hq₁c : q' ∈ φ₁' ⁻¹ᵁ W'.basicOpen (secW P j c) := hcx
  have hq₂c : q' ∈ φ₂' ⁻¹ᵁ W'.basicOpen (secW P j c) := by
    show φ₂'.base q' ∈ W'.basicOpen (secW P j c)
    rw [hpoints]; exact hcx
  obtain ⟨a, n, hfrac⟩ := exists_fraction_W P j c hcR
    (W'.presheaf.map (homOfLE hcU).op g)
  let ρc : Γ(W', P) →+* Γ(W', W'.basicOpen (secW P j c)) :=
    (W'.presheaf.map (homOfLE hPcP).op).hom
  have hθc : ∀ y, D₁.d (X := op (W'.basicOpen (secW P j c))) (ρc y) =
      ρc (D₁.d (X := op P) y) := fun y => D₁.d_map (homOfLE hPcP).op y
  have hh : ρc (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op h₁) =
      W'.presheaf.map (homOfLE (le_top : W'.basicOpen (secW P j c) ≤ ⊤)).op h₁ :=
    Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs_comp (le_top : P ≤ ⊤) hPcP h₁
  have hres : ∀ y, TP (⇑(D₁.d (X := op P)))
      (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op h₁)
      (gHom φ₂' P q' hqq₂) (gHom φ₁' P q' hqq₁)
      (IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q')) y →
      TP (⇑(D₁.d (X := op (W'.basicOpen (secW P j c)))))
        (W'.presheaf.map (homOfLE (le_top : W'.basicOpen (secW P j c) ≤ ⊤)).op h₁)
        (gHom φ₂' (W'.basicOpen (secW P j c)) q' hq₂c)
        (gHom φ₁' (W'.basicOpen (secW P j c)) q' hq₁c)
        (IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q')) (ρc y) := by
    intro y hy
    have := tp_of_map ρc (⇑(D₁.d (X := op P))) (⇑(D₁.d (X := op (W'.basicOpen (secW P j c)))))
      (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op h₁) hθc
      (gHom φ₂' P q' hqq₂) (gHom φ₁' P q' hqq₁)
      (gHom φ₂' (W'.basicOpen (secW P j c)) q' hq₂c)
      (gHom φ₁' (W'.basicOpen (secW P j c)) q' hq₁c)
      (fun y => gHom_res φ₂' hPcP q' hq₂c y) (fun y => gHom_res φ₁' hPcP q' hq₁c y) _ y hy
    rwa [hh] at this
  have hpowTP := hres _ (hTPA (c ^ n))
  rw [secW_pow, map_pow] at hpowTP
  have hTPa := hres _ (hTPA a)
  have hβhc : gHom φ₁' (W'.basicOpen (secW P j c)) q' hq₁c
      (W'.presheaf.map (homOfLE (le_top : W'.basicOpen (secW P j c) ≤ ⊤)).op h₁) ∈
      IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q') := by
    have := gHom_res φ₁' hPcP q' hq₁c (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op h₁)
    have h2 : gHom φ₁' (W'.basicOpen (secW P j c)) q' hq₁c
        (ρc (W'.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op h₁)) = _ := this
    rw [hh] at h2
    rw [h2]
    exact hβh₁
  have hunit : IsUnit (gHom φ₂' (W'.basicOpen (secW P j c)) q' hq₂c
      (ρc (secW P j c) ^ n)) := by
    rw [map_pow]
    refine IsUnit.pow _ ?_
    rw [show gHom φ₂' (W'.basicOpen (secW P j c)) q' hq₂c (ρc (secW P j c)) =
      gHom φ₂' P q' hqq₂ (secW P j c) from gHom_res φ₂' hPcP q' hq₂c _]
    exact (mem_basicOpen_iff_isUnit_gHom φ₂' P (secW P j c) q' hqq₂).1 (by rw [hpoints]; exact hcx)
  have hĝ := TP_of_mul_eq hβhc
    (fun a b => map_add (D₁.d (X := op (W'.basicOpen (secW P j c)))) a b)
    (fun a b => D₁.d_mul (X := op (W'.basicOpen (secW P j c))) a b)
    hTPa hpowTP hfrac hunit
  have key := hĝ N
  let ρU : Γ(W', U') →+* Γ(W', W'.basicOpen (secW P j c)) :=
    (W'.presheaf.map (homOfLE hcU).op).hom
  have hθU : ∀ y, D₁.d (X := op (W'.basicOpen (secW P j c))) (ρU y) =
      ρU (D₁.d (X := op U') y) := fun y => D₁.d_map (homOfLE hcU).op y
  have hhU : ρU (W'.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op h₁) =
      W'.presheaf.map (homOfLE (le_top : W'.basicOpen (secW P j c) ≤ ⊤)).op h₁ :=
    Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs_comp (le_top : U' ≤ ⊤) hcU h₁
  have e1 := tE_map_ring ρU (⇑(D₁.d (X := op U')))
    (⇑(D₁.d (X := op (W'.basicOpen (secW P j c)))))
    (W'.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op h₁) hθU N g
  rw [hhU] at e1
  have e2 : gHom φ₂' (W'.basicOpen (secW P j c)) q' hq₂c (ρU g) = gHom φ₂' U' q' hχ g :=
    gHom_res φ₂' hcU q' hq₂c g
  have e3 : gHom φ₁' (W'.basicOpen (secW P j c)) q' hq₁c (ρU (tE (⇑(D₁.d (X := op U')))
      (W'.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op h₁) N g)) =
      gHom φ₁' U' q' hψ (tE (⇑(D₁.d (X := op U')))
      (W'.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op h₁) N g) :=
    gHom_res φ₁' hcU q' hq₁c _
  rw [← e2, ← e3, ← e1]
  exact key

end StageG

section StageF

/-- **The Taylor congruence on the blow-up**, for one of the two quadruples. -/
private theorem taylor_lift_core {k : Type u} [Field k] [CharZero k]
    {B W Wb W' Wb' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {fb : Wb ⟶ B}
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) {φ₁ φ₂ : Wb ⟶ W} [Etale φ₁]
    (hφ₁f : φ₁ ≫ f = fb) (hφ₂f : φ₂ ≫ f = fb)
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h : Γ(W, ⊤)}
    (hlog : IsLogDerivation DW D)
    (hh : ∀ V : W.affineOpens, W.presheaf.map (homOfLE (le_top : (V : W.Opens) ≤ ⊤)).op h ∈
      (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal V)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d)
    (hKa : IsAdmissibleFor K d 𝔞.I 𝔞.m)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {σb : Wb' ⟶ Wb} {sb : Γ(Wb', ⊤)} {φ₁' φ₂' : Wb' ⟶ W'} [Etale φ₁']
    (hφ₁' : φ₁' ≫ σ = σb ≫ φ₁) (hs₁ : φ₁'.appTop s = sb)
    (hφ₂' : φ₂' ≫ σ = σb ≫ φ₂) (hs₂ : φ₂'.appTop s = sb)
    (hsb : ∀ V : Wb'.affineOpens,
      Wb'.presheaf.map (homOfLE (le_top : (V : Wb'.Opens) ≤ ⊤)).op sb ∈
        nonZeroDivisors Γ(Wb', V))
    (hsec : ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₁ = (weightedSectionIdeal K d e).comap φ₂)
    (hTW : ∀ q : Wb, IsClosed ({q} : Set Wb) → φ₁.base q ∈ 𝔞.logSupport f DW →
      φ₂.base q = φ₁.base q ∧
        ∀ (U : W.Opens) (hψ : q ∈ φ₁ ⁻¹ᵁ U) (hχ : q ∈ φ₂ ⁻¹ᵁ U) (g : Γ(W, U)) (N : ℕ),
          Wb.presheaf.germ (φ₂ ⁻¹ᵁ U) q hχ (φ₂.app U g) -
              Wb.presheaf.germ (φ₁ ⁻¹ᵁ U) q hψ (φ₁.app U (∑ k ∈ Finset.range N,
                Ring.inverse (k.factorial : Γ(W, U)) * (D.d (X := op U))^[k] g *
                  W.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op h ^ k)) ∈
            IsLocalRing.maximalIdeal (Wb.presheaf.stalk q) ^ N)
    {D₁ : (PresheafOfModulesOfCommRing.unit W'.presheaf).Derivation (σ ≫ f).c} {h₁ : Γ(W', ⊤)}
    (hD₁ : ∀ V' : W'.Opens,
      D₁.d (X := op V') (W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s) = 0 ∧
      ∀ (U : W.Opens) (hUV : V' ≤ σ ⁻¹ᵁ U) (g : Γ(W, U)),
        D₁.d (X := op V') (σ.appLE U V' hUV g) =
          W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s *
            σ.appLE U V' hUV (D.d (X := op U) g))
    (hh₁ : s * h₁ = σ.appTop h)
    (hh₁mem : ∀ V : W'.affineOpens, W'.presheaf.map (homOfLE (le_top : (V : W'.Opens) ≤ ⊤)).op h₁ ∈
      (logDerivativeIdeal (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical (𝔞.m - 1)
        (cobordantControlledTransform σ s 𝔞.I 𝔞.m)).ideal V) :
    ∀ q : Wb', IsClosed ({q} : Set Wb') →
      φ₁'.base q ∈ MarkedIdeal.logSupport (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
        ⟨cobordantControlledTransform σ s 𝔞.I 𝔞.m, 𝔞.m⟩ →
      φ₂'.base q = φ₁'.base q ∧
        ∀ (U : W'.Opens) (hψ : q ∈ φ₁' ⁻¹ᵁ U) (hχ : q ∈ φ₂' ⁻¹ᵁ U) (g : Γ(W', U)) (N : ℕ),
          Wb'.presheaf.germ (φ₂' ⁻¹ᵁ U) q hχ (φ₂'.app U g) -
              Wb'.presheaf.germ (φ₁' ⁻¹ᵁ U) q hψ (φ₁'.app U (∑ k ∈ Finset.range N,
                Ring.inverse (k.factorial : Γ(W', U)) * (D₁.d (X := op U))^[k] g *
                  W'.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op h₁ ^ k)) ∈
            IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q) ^ N := by
  intro q' hq' hsupp'
  have hW' : IsLogSmoothOver sB DB (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical :=
    hσ.isLogSmoothOver hW hK
  have hcl : IsClosed ({σb.base q'} : Set Wb) :=
    isClosed_image_of_chart hW' φ₁' σb fb (by
      rw [← hφ₁f, ← Category.assoc, ← hφ₁', Category.assoc]) hq'
  have hcomm₁ : φ₁.base (σb.base q') = σ.base (φ₁'.base q') := by
    have := congrArg (fun t => t.base q') hφ₁'
    exact this.symm
  have hcomm₂ : φ₂.base (σb.base q') = σ.base (φ₂'.base q') := by
    have := congrArg (fun t => t.base q') hφ₂'
    exact this.symm
  have hsupp : φ₁.base (σb.base q') ∈ 𝔞.logSupport f DW := by
    rw [hcomm₁]
    exact hσ.logSupport_cobordantControlledTransform_subset hW hK hKa hsupp'
  obtain ⟨hpt, hcong⟩ := hTW (σb.base q') hcl hsupp
  have hσpt : σ.base (φ₂'.base q') = σ.base (φ₁'.base q') := by
    rw [← hcomm₂, ← hcomm₁, hpt]
  obtain ⟨R₀, hqR₀, -⟩ := exists_aff (f.base (φ₁.base (σb.base q'))) ⊤ trivial
  obtain ⟨U, hqU, hUle⟩ := exists_aff (φ₁.base (σb.base q')) (f ⁻¹ᵁ R₀.1) hqR₀
  obtain ⟨j, hj, -, hcomm, ⟨x0, hx0, hxs⟩, -⟩ := hσ.exists_chart U
  haveI := hj
  have hq₁ : σb.base q' ∈ φ₁ ⁻¹ᵁ U.1 := hqU
  have hq₂ : σb.base q' ∈ φ₂ ⁻¹ᵁ U.1 := by
    show φ₂.base (σb.base q') ∈ U.1
    rw [hpt]; exact hqU
  have hqq₁ : q' ∈ φ₁' ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := by
    show σ.base (φ₁'.base q') ∈ U.1
    rw [← hcomm₁]; exact hqU
  have hqq₂ : q' ∈ φ₂' ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := by
    show σ.base (φ₂'.base q') ∈ U.1
    rw [hσpt, ← hcomm₁]; exact hqU
  letI : Algebra ℚ Γ(W, U.1) := ratAlgebra (f ≫ sB) U.1
  letI : Algebra ℚ Γ(W', σ ⁻¹ᵁ U.1) := ratAlgebra ((σ ≫ f) ≫ sB) (σ ⁻¹ᵁ U.1)
  haveI hnoeth : IsLocallyNoetherian Wb :=
    (GluingTaylorAux.isLocallyNoetherian_jacobson_of_etale hW φ₁).1
  haveI : IsNoetherianRing (Wb.presheaf.stalk (σb.base q')) := inferInstance
  have hT1 : (T 1 : Γ(W, U.1)[T;T⁻¹]) ∈ Algebra.adjoin Γ(W, U.1)
      (weightedReesAlgebra K d U : Set Γ(W, U.1)[T;T⁻¹]) := hx0 ▸ x0.2
  have hκT : CbDerivExtAux.chartMap σ U j (σ ⁻¹ᵁ U.1) le_rfl ⟨T 1, hT1⟩ =
      W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s := by
    have h0 := CbDerivExtAux.chartMap_sx σ U j x0 s hxs (σ ⁻¹ᵁ U.1) le_rfl
    have h1 : (⟨T 1, hT1⟩ : Algebra.adjoin Γ(W, U.1)
        (weightedReesAlgebra K d U : Set Γ(W, U.1)[T;T⁻¹])) = x0 := Subtype.ext hx0.symm
    rw [h1, h0]
  have hh₁R : W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s *
      W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op h₁ =
      σ.appLE U.1 (σ ⁻¹ᵁ U.1) le_rfl (W.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op h) := by
    rw [appLE_restrict σ U.1 (σ ⁻¹ᵁ U.1) le_rfl h, ← map_mul, hh₁]
  have hgs : ∀ (φ : Wb' ⟶ W') (hφ : φ.appTop s = sb) (hq : q' ∈ φ ⁻¹ᵁ (σ ⁻¹ᵁ U.1)),
      gHom φ (σ ⁻¹ᵁ U.1) q' hq (W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s) =
        Wb'.presheaf.germ ⊤ q' trivial sb := by
    intro φ hφ hq
    rw [gHom_res φ le_top q' hq s, gHom_apply]
    exact congrArg (Wb'.presheaf.germ _ q' _) (hφ ▸ rfl)
  have hloc : ∀ (ρ : Wb.presheaf.stalk (σb.base q') →+* Wb'.presheaf.stalk q')
      (_ : ρ = (σb.stalkMap q').hom) (y : Wb.presheaf.stalk (σb.base q')),
      y ∈ IsLocalRing.maximalIdeal (Wb.presheaf.stalk (σb.base q')) →
        ρ y ∈ IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q') := by
    intro ρ hρ y hy
    subst hρ
    exact stalkMap_mem_maximalIdeal σb q' hy
  have hβh₁ : gHom φ₁' (σ ⁻¹ᵁ U.1) q' hqq₁
      (W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op h₁) ∈
      IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q') := by
    obtain ⟨V, hx₁V, hVP⟩ := exists_aff (φ₁'.base q') (σ ⁻¹ᵁ U.1) hqq₁
    have hsuppT : φ₁'.base q' ∈ (logDerivativeIdeal (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical (𝔞.m - 1)
        (cobordantControlledTransform σ s 𝔞.I 𝔞.m)).support := by
      have := setOf_le_logOrder_eq_support (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
        (cobordantControlledTransform σ s 𝔞.I 𝔞.m) ha
      exact (Set.ext_iff.1 this _).1 hsupp'
    have hqV : q' ∈ φ₁' ⁻¹ᵁ V.1 := hx₁V
    have h2 : W'.presheaf.map (homOfLE hVP).op
        (W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op h₁) =
        W'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op h₁ :=
      Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs_comp (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤) hVP h₁
    rw [← gHom_res φ₁' hVP q' hqV, h2, gHom_apply,
      ← Scheme.Hom.germ_stalkMap_apply φ₁' V.1 q' hqV]
    exact stalkMap_mem_maximalIdeal φ₁' q'
      (germ_mem_maximalIdeal _ hsuppT V hx₁V (hh₁mem V))
  have hTPA := tp_rees (C := Γ(W, U.1)) (R := Γ(W', σ ⁻¹ᵁ U.1))
    (S := Wb.presheaf.stalk (σb.base q')) (S' := Wb'.presheaf.stalk q')
    (fun e => (weightedSectionIdeal K d e).ideal U) (weightedReesAlgebra K d U) (fun y => Iff.rfl)
    hT1 (CbDerivExtAux.chartMap σ U j (σ ⁻¹ᵁ U.1) le_rfl)
    (σ.appLE U.1 (σ ⁻¹ᵁ U.1) le_rfl).hom
    (fun c => CbDerivExtAux.chartMap_alg σ U j hcomm (σ ⁻¹ᵁ U.1) le_rfl c)
    ⇑(D.d (X := op U.1)) ⇑(D₁.d (X := op (σ ⁻¹ᵁ U.1)))
    (W.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op h)
    (W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s)
    (W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op h₁)
    (fun a b => map_add (D₁.d (X := op (σ ⁻¹ᵁ U.1))) a b)
    (fun a b => D₁.d_mul (X := op (σ ⁻¹ᵁ U.1)) a b)
    (hD₁ (σ ⁻¹ᵁ U.1)).1 (fun c => (hD₁ (σ ⁻¹ᵁ U.1)).2 U.1 le_rfl c) hh₁R
    (gHom φ₂ U.1 (σb.base q') hq₂) (gHom φ₁ U.1 (σb.base q') hq₁)
    (IsLocalRing.maximalIdeal (Wb.presheaf.stalk (σb.base q')))
    (gHom φ₂' (σ ⁻¹ᵁ U.1) q' hqq₂) (gHom φ₁' (σ ⁻¹ᵁ U.1) q' hqq₁) (σb.stalkMap q').hom
    (IsLocalRing.maximalIdeal (Wb'.presheaf.stalk q'))
    (fun c => by
      show gHom φ₂' (σ ⁻¹ᵁ U.1) q' hqq₂ (σ.appLE U.1 (σ ⁻¹ᵁ U.1) le_rfl c) = _
      rw [appLE_self_apply σ U.1 c]
      exact gHom_comm σ σb φ₂ φ₂' hφ₂' U.1 q' hqq₂ hq₂ c)
    (fun c => by
      show gHom φ₁' (σ ⁻¹ᵁ U.1) q' hqq₁ (σ.appLE U.1 (σ ⁻¹ᵁ U.1) le_rfl c) = _
      rw [appLE_self_apply σ U.1 c]
      exact gHom_comm σ σb φ₁ φ₁' hφ₁' U.1 q' hqq₁ hq₁ c)
    ((hgs φ₂' hs₂ hqq₂).trans (hgs φ₁' hs₁ hqq₁).symm)
    (by rw [hgs φ₂' hs₂ hqq₂]; exact germ_top_nzd hsb q')
    (hloc _ rfl)
    hβh₁
    (fun c N => hcong U.1 hq₁ hq₂ c N)
    hκT
    (fun e g hg N => GluingCentresAux.taylor_stable_at hW hK ha hKa hlog hh U ⟨R₀, hUle⟩ N e g hg)
    (fun e g hg => germ_mem_span_of_comap_eq (weightedSectionIdeal K d e) φ₁ φ₂ (hsec e) U
      (σb.base q') hq₁ hq₂ hg)
  have hκ : ∀ a, CbDerivExtAux.chartMap σ U j (σ ⁻¹ᵁ U.1) le_rfl a =
      secW (σ ⁻¹ᵁ U.1) j a := by
    intro a
    rw [CbDerivExtAux.chartMap_apply]
    exact Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs_self _ _
  have hpoints : φ₂'.base q' = φ₁'.base q' := by
    refine eq_of_forall_mem_basicOpen_W (σ ⁻¹ᵁ U.1) j hqq₂ hqq₁ (fun a => ?_)
    rw [mem_basicOpen_iff_isUnit_gHom φ₂' _ _ q' hqq₂,
      mem_basicOpen_iff_isUnit_gHom φ₁' _ _ q' hqq₁]
    have h1 := tp_sub_mem (hTPA a)
    rw [hκ a] at h1
    exact isUnit_iff_of_sub_mem h1
  refine ⟨hpoints, ?_⟩
  intro U' hψ hχ g N
  letI instFam : ∀ V : W'.Opens, Algebra ℚ Γ(W', V) := fun V => ratAlgebra ((σ ≫ f) ≫ sB) V
  exact tp_extend D₁ h₁ φ₁' φ₂' q' hpoints (σ ⁻¹ᵁ U.1) j hqq₁ hqq₂ hβh₁
    (fun a => by rw [← hκ a]; exact hTPA a) U' hψ hχ g N

end StageF

/-- The exceptional coordinate of a cobordant blow-up is a non-zero-divisor on every affine
open. -/
private theorem exceptional_nzd {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (V : W'.affineOpens) :
    W'.presheaf.map (homOfLE (le_top : (V : W'.Opens) ≤ ⊤)).op s ∈ nonZeroDivisors Γ(W', V) := by
  have h0 := hσ.appLE_mem_nonZeroDivisors (𝟙 W' : W' ⟶ W') V
  have e : (𝟙 W' : W' ⟶ W').appLE ⊤ V.1 (fun x _ => trivial) s =
      W'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op s := by
    simp [Scheme.Hom.appLE]
  rwa [e] at h0

end GluingLiftAux

/-- **Taylor pairs lift to admissible cobordant blow-ups.** Let `(ψ, χ, ∂, h, ∂⁻, h⁻)` be a
Taylor pair for a marked ideal `(ℐ, a)`, `a ≥ 1`, on a log smooth `B`-scheme `(W, D_W, f)`, let
`σ : W' ⟶ W` be the cobordant blow-up of a centre `K^{1/d}` with `ℐ ⊆ J_a(K, d)` and exceptional
coordinate `s`, and `σ̄ : W̄' ⟶ W̄` the cobordant blow-up of `W̄` along `(ψ^* K)^{1/d}` with
exceptional coordinate `s̄`. If `ψ', χ' : W̄' ⟶ W'` lie over `ψ, χ` and pull `s` back to `s̄`, and
`∂₁, ∂₁⁻` are the derivations `s∂, s∂⁻` of `W'` and `h₁ = s⁻¹h`, `h₁⁻ = s⁻¹h⁻`, then
`(ψ', χ', ∂₁, h₁, ∂₁⁻, h₁⁻)` is a Taylor pair for `(s^{-a} ℐ 𝒪_{W'}, a)`. -/
@[mmp "lem_tzn1_mk_gluing_lift"]
public theorem IsTaylorPair.lift_isCobordantBlowup {k : Type u} [Field k] [CharZero k]
    {B W Wb : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCBase sB DB)
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {fb : Wb ⟶ B}
    {DWb : Wb.IdealSheafData} {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) {ψ χ : Wb ⟶ W}
    {D D' : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h h' : Γ(W, ⊤)}
    (hT : IsTaylorPair f DW fb DWb 𝔞 ψ χ D h D' h') {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) (hKa : IsAdmissibleFor K d 𝔞.I 𝔞.m)
    {W' : Scheme.{u}} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {Wb' : Scheme.{u}} {σb : Wb' ⟶ Wb} {sb : Γ(Wb', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σb ≫ ψ ≫ f ≫ sB))]
    (hσb : IsCobordantBlowup (ψ ≫ f ≫ sB) (K.comap ψ) d σb sb)
    {ψ' χ' : Wb' ⟶ W'} (hψ' : ψ' ≫ σ = σb ≫ ψ) (hψs : ψ'.appTop s = sb)
    (hχ' : χ' ≫ σ = σb ≫ χ) (hχs : χ'.appTop s = sb)
    {D₁ D₁' : (PresheafOfModulesOfCommRing.unit W'.presheaf).Derivation (σ ≫ f).c}
    (hD₁ : ∀ V' : W'.Opens,
      D₁.d (X := op V') (W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s) = 0 ∧
      ∀ (U : W.Opens) (hUV : V' ≤ σ ⁻¹ᵁ U) (g : Γ(W, U)),
        D₁.d (X := op V') (σ.appLE U V' hUV g) =
          W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s *
            σ.appLE U V' hUV (D.d (X := op U) g))
    (hD₁' : ∀ V' : W'.Opens,
      D₁'.d (X := op V') (W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s) = 0 ∧
      ∀ (U : W.Opens) (hUV : V' ≤ σ ⁻¹ᵁ U) (g : Γ(W, U)),
        D₁'.d (X := op V') (σ.appLE U V' hUV g) =
          W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s *
            σ.appLE U V' hUV (D'.d (X := op U) g))
    {h₁ h₁' : Γ(W', ⊤)} (hh₁ : s * h₁ = σ.appTop h) (hh₁' : s * h₁' = σ.appTop h') :
    IsTaylorPair (σ ≫ f) (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
      (σb ≫ fb) (DWb.comap σb ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sb})).radical
      ⟨cobordantControlledTransform σ s 𝔞.I 𝔞.m, 𝔞.m⟩ ψ' χ' D₁ h₁ D₁' h₁' := by
  haveI := hT.etale_left
  haveI := hT.etale_right
  have hd : 0 < d := hK.pos
  have hsec : ∀ e : ℤ, weightedSectionIdeal (K.comap ψ) d e = weightedSectionIdeal (K.comap χ) d e :=
    fun e => by
      rw [weightedSectionIdeal_comap_of_smooth ψ K hd e, weightedSectionIdeal_comap_of_smooth χ K hd e,
        IsTaylorPair.comap_weightedSectionIdeal_eq hB hW ha hT hK hKa e]
  have hfχ : ψ ≫ f = χ ≫ f := hT.comp_left.trans hT.comp_right.symm
  have hpbψ : IsPullback ψ' σb σ ψ :=
    GluingLiftAux.isPullback_of_isCobordantBlowup hd hσ ψ hσb hψ' hψs
  have hpbχ : IsPullback χ' σb σ χ :=
    GluingLiftAux.isPullback_of_isCobordantBlowup_of_sections hd hσ ψ χ hfχ hsec hσb hχ' hχs
  obtain ⟨-, -, -, hbdψ⟩ := IsCobordantBlowup.of_isPullback_of_smooth (DW := DW) hd hσ ψ hpbψ
  obtain ⟨-, -, -, hbdχ⟩ := IsCobordantBlowup.of_isPullback_of_smooth (DW := DW) hd hσ χ hpbχ
  rw [hψs, hT.radical_comap_left] at hbdψ
  rw [hχs, hT.radical_comap_right] at hbdχ
  refine ⟨MorphismProperty.of_isPullback hpbψ.flip hT.etale_left,
    MorphismProperty.of_isPullback hpbχ.flip hT.etale_right, ?_, ?_, hbdψ.symm, hbdχ.symm,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hT.comp_left, ← Category.assoc, hψ', Category.assoc]
  · rw [← hT.comp_right, ← Category.assoc, hχ', Category.assoc]
  · exact GluingLiftAux.isLogDerivation_of_values σ s hT.isLogDerivation
      (GluingLiftAux.ratAlgebra ((σ ≫ f) ≫ sB)) hD₁
  · exact GluingLiftAux.isLogDerivation_of_values σ s hT.isLogDerivation'
      (GluingLiftAux.ratAlgebra ((σ ≫ f) ≫ sB)) hD₁'
  · exact GluingLiftAux.mem_logDerivativeIdeal_transform hW hK hσ ha hKa hh₁
      hT.mem_logDerivativeIdeal
  · exact GluingLiftAux.mem_logDerivativeIdeal_transform hW hK hσ ha hKa hh₁'
      hT.mem_logDerivativeIdeal'
  · haveI : Etale ψ' := MorphismProperty.of_isPullback hpbψ.flip hT.etale_left
    exact GluingLiftAux.taylor_lift_core hW ha hT.comp_left hT.comp_right hT.isLogDerivation
      hT.mem_logDerivativeIdeal hK hKa hσ hψ' hψs hχ' hχs (GluingLiftAux.exceptional_nzd hσb)
      (fun e => IsTaylorPair.comap_weightedSectionIdeal_eq hB hW ha hT hK hKa e) hT.taylor hD₁ hh₁
      (GluingLiftAux.mem_logDerivativeIdeal_transform hW hK hσ ha hKa hh₁
        hT.mem_logDerivativeIdeal)
  · haveI : Etale χ' := MorphismProperty.of_isPullback hpbχ.flip hT.etale_right
    exact GluingLiftAux.taylor_lift_core hW ha hT.comp_right hT.comp_left hT.isLogDerivation'
      hT.mem_logDerivativeIdeal' hK hKa hσ hχ' hχs hψ' hψs (GluingLiftAux.exceptional_nzd hσb)
      (fun e => (IsTaylorPair.comap_weightedSectionIdeal_eq hB hW ha hT hK hKa e).symm)
      hT.taylor_symm hD₁' hh₁'
      (GluingLiftAux.mem_logDerivativeIdeal_transform hW hK hσ ha hKa hh₁'
        hT.mem_logDerivativeIdeal')

end MMP

end
