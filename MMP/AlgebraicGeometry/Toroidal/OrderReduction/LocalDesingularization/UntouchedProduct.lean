module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.UntouchedOpen
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.UntouchedTorusBundle

/-!
# The untouched opens of a cobordant sequence are trivial torus bundles

Let `k` be a field, `B` a scheme over `k` with structure morphism `s_B : B ⟶ Spec k`, and
`S : W_n → ⋯ → W_0 = W` a cobordant sequence (`CobordantSequence`) on the log smooth `B`-scheme
`(W, D_W, f)`, with blow-ups `σ_{i+1} : W_{i+1} → W_i`, composite
`π_n = σ_1 ∘ ⋯ ∘ σ_n : W_n → W_0`, tori `T_n = 𝔾ₘ^n`, exceptional coordinates
`s_1, …, s_n ∈ 𝒪(W_n)` and untouched open `O_n ⊆ W_n` (`CobordantSequence.untouchedOpen`).
Then there are an open subset `S_n ⊆ W_0` and an isomorphism `O_n ≅ S_n × T_n` under which
`π_n|_{O_n}` is the first projection, `T_n` acts by translation on the second factor, the
exceptional coordinate `s_j` is the inverse of the `j`-th coordinate of `T_n`, and the boundary
`D_{W_n} ∩ O_n` is `(D_{W_0} ∩ S_n) × T_n`.

## Main results

* `CobordantSequence.exists_isOpenImmersion_untouchedOpen_tensor`: the trivialisation of the
  untouched open of a cobordant sequence as a torus bundle over an open subset of the base.

## Implementation notes

* The statement is made for the last stage `W_n` of the sequence `S`; the statement for the
  stage `W_i`, `i ≤ n`, is the statement for the truncation of `S` at `W_i`, itself a cobordant
  sequence.
* The isomorphism `O_n ≅ S_n × T_n` is recorded as an open immersion `j : S_n × T_n ⟶ W_n` with
  image `O_n`, so that the action of `T_n` on `W_n` need not be restricted to `O_n`. The product
  is the tensor product in the cartesian monoidal category `Over (Spec k)`, the open `S_n` lying
  over `Spec k` through `f ≫ s_B`.
* "`π_n` is the first projection" is `j ≫ π_n = pr_1 ≫ ι_{S_n}`, where `pr_1` is the first
  projection and `ι_{S_n} : S_n ⟶ W_0` the inclusion, and translation on the second factor is the
  action `(t, (x, t')) ↦ (x, t t')`.
* The coordinates `c_j : T_n ⟶ 𝔾ₘ` of `T_n = (⋯(1 × 𝔾ₘ) × ⋯) × 𝔾ₘ` are defined by recursion
  on `n`: the last coordinate of `T_{n+1} = T_n × 𝔾ₘ` is the second projection, the others are
  those of `T_n` composed with the first projection. This matches the indexing of the exceptional
  coordinates, which appends the exceptional coordinate of `σ_{n+1}` last. The coordinate of
  `𝔾ₘ = Spec k[λ, λ⁻¹]` is `λ`, so "`s_j` is the inverse of the `j`-th coordinate" is
  `j^* s_j = c_j^* λ⁻¹`.
* "`D_{W_n} ∩ O_n = (D_{W_0} ∩ S_n) × T_n`" is the equality of ideal sheaves
  `j^* D_{W_n} = (ι_{S_n} ∘ pr_1)^* D_{W_0}` on `S_n × T_n`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

attribute [local instance] Hom.monoid

section Smoothness

private theorem smooth_laurent_alg (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private theorem smooth_gm_hom (k : Type u) [Field k] : Smooth (Gm k).hom := by
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  haveI := smooth_laurent_alg k
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

private theorem smooth_fst_left {S : Scheme.{u}} (A B : Over S) [Smooth B.hom] :
    Smooth (fst A B).left :=
  MorphismProperty.of_isPullback (P := @Smooth) (isPullback_tensor A B).flip ‹_›

private theorem smooth_torus_hom (k : Type u) [Field k] (n : ℕ) :
    Smooth (torus k n).X.hom := by
  induction n with
  | zero =>
    show Smooth (𝟙 (Spec (CommRingCat.of k)))
    infer_instance
  | succ n ih =>
    haveI := smooth_gm_hom k
    haveI := ih
    have h : (torus k (n + 1)).X.hom = (fst (torus k n).X (Gm k)).left ≫ (torus k n).X.hom :=
      (Over.w (fst (torus k n).X (Gm k))).symm
    rw [h]
    haveI := smooth_fst_left (torus k n).X (Gm k)
    infer_instance

end Smoothness

section Divisor

open CategoryTheory.Limits in
/-- If `D` is a reduced closed subscheme and `g` is smooth, then the scheme-theoretic preimage
`g⁻¹(D)` is again reduced. -/
private theorem radical_comap_eq_comap_of_smooth' {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (g : X ⟶ Y) [Smooth g] [IsReduced I.subscheme] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

private theorem support_inf' {X : Scheme.{u}} (P Q : X.IdealSheafData) :
    (P ⊓ Q).support = P.support ⊔ Q.support := by
  refine le_antisymm ?_ (sup_le (Scheme.IdealSheafData.support_antitone inf_le_left)
    (Scheme.IdealSheafData.support_antitone inf_le_right))
  rw [← Scheme.IdealSheafData.support_mul]
  refine Scheme.IdealSheafData.support_antitone ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf]
  exact Ideal.mul_le_inf

private theorem mem_support_comap' {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ (I.comap f).support ↔ f x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

/-- A section whose pullback is a unit does not vanish at any point of the image. -/
private theorem apply_not_mem_support_ofIdealTop_span {P X' : Scheme.{u}} (j : P ⟶ X')
    (s : Γ(X', ⊤)) (hs : IsUnit (j.appTop s)) (y : P) :
    j y ∉ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support := by
  intro h
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop,
    Scheme.mem_zeroLocus_iff] at h
  apply h s (Ideal.subset_span rfl)
  have h1 := Scheme.preimage_basicOpen j s
  have h2 : P.basicOpen (j.appTop s) = ⊤ := Scheme.basicOpen_of_isUnit P hs
  have h3 : y ∈ j ⁻¹ᵁ X'.basicOpen s := by
    rw [h1]
    show y ∈ P.basicOpen (j.appTop s)
    rw [h2]; trivial
  exact h3

/-- Pulling back the boundary `(A ∩ V(s))_red` of a blow-up along an open immersion on which `s`
is a unit gives the radical of the pullback of `A`. -/
private theorem comap_radical_inf_ofIdealTop_span {P X' : Scheme.{u}} (j : P ⟶ X')
    [IsOpenImmersion j] (A : X'.IdealSheafData) (s : Γ(X', ⊤)) (hs : IsUnit (j.appTop s)) :
    ((A ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap j =
      (A.comap j).radical := by
  have hLrad : (((A ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap j).radical
      = ((A ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap j := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.radical_ideal]
    exact ((Ideal.radical_isRadical _).comap _).radical
  have hsupp : (((A ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap j).support
      = (A.comap j).support := by
    refine TopologicalSpace.Closeds.ext (Set.ext fun y => ?_)
    show y ∈ (((A ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap j).support
      ↔ y ∈ (A.comap j).support
    rw [mem_support_comap', mem_support_comap', Scheme.IdealSheafData.support_radical,
      support_inf']
    have := apply_not_mem_support_ofIdealTop_span j s hs y
    constructor
    · intro h
      rcases h with h | h
      · exact h
      · exact absurd h this
    · intro h
      exact Or.inl h
  calc _ = (((A ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap j).radical :=
        hLrad.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
        (((A ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap j).support :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal (A.comap j).support := by rw [hsupp]
    _ = (A.comap j).radical := Scheme.IdealSheafData.vanishingIdeal_support

end Divisor

section Extension

variable {k : Type u} [Field k] {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} {σ : X' ⟶ X}
  {s : Γ(X', ⊤)} {Wo : X.Opens}

/-- **The extension of the torus bundle over the blow-up, with the exceptional coordinate.** If
`j₀ : U' × T ⟶ X` is an equivariant open immersion landing in `Wo = X ∖ V(K)`, then the
trivialisation `σ⁻¹ Wo = Wo × 𝔾ₘ` of the blow-up gives an equivariant open immersion
`U' × (T × 𝔾ₘ) ⟶ X'` over `j₀`, for which the exceptional coordinate `s` is the inverse of the
coordinate of `𝔾ₘ`. -/
private theorem exists_extension' (O : OffCentre σ Wo p s)
    {Tg U' : Over (Spec (.of k))} [MonObj Tg]
    (act : ModObj Tg (Over.mk p)) (act' : ModObj (Tg ⊗ Gm k) (Over.mk (σ ≫ p)))
    (σO : Over.mk (σ ≫ p) ⟶ Over.mk p) (hσO : σO.left = σ)
    (hσ : act'.smul ≫ σO = (fst Tg (Gm k) ⊗ₘ σO) ≫ act.smul)
    (hs : act'.smul.left.appTop s =
      (fst (Tg ⊗ Gm k) (Over.mk (σ ≫ p)) ≫ snd Tg (Gm k)).left.appTop (cInv k) *
        (snd (Tg ⊗ Gm k) (Over.mk (σ ≫ p))).left.appTop s)
    (j₀ : U' ⊗ Tg ⟶ Over.mk p) [IsOpenImmersion j₀.left]
    (a₀ : (U' ⊗ Tg).left ⟶ Wo.toScheme) (ha₀ : a₀ ≫ Wo.ι = j₀.left)
    (hj₀ : ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ U' ⊗ Tg),
      lift z (y ≫ j₀) ≫ act.smul = lift (y ≫ fst U' Tg) (z * (y ≫ snd U' Tg)) ≫ j₀) :
    ∃ j' : U' ⊗ (Tg ⊗ Gm k) ⟶ Over.mk (σ ≫ p),
      IsOpenImmersion j'.left ∧
      Set.range j'.left.base = σ.base ⁻¹' Set.range j₀.left.base ∧
      j'.left ≫ σ = ((U' ◁ fst Tg (Gm k)) ≫ j₀).left ∧
      j'.left.appTop s * (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k) = 1 ∧
      ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg ⊗ Gm k) (y : Z ⟶ U' ⊗ (Tg ⊗ Gm k)),
        lift z (y ≫ j') ≫ act'.smul =
          lift (y ≫ fst U' (Tg ⊗ Gm k)) (z * (y ≫ snd U' (Tg ⊗ Gm k))) ≫ j' := by
  haveI : IsOpenImmersion a₀ := by
    haveI : IsOpenImmersion (a₀ ≫ Wo.ι) := by rw [ha₀]; infer_instance
    exact IsOpenImmersion.of_comp a₀ Wo.ι
  have ha₀' : a₀ ≫ Wo.ι ≫ p = (U' ⊗ Tg).hom := by
    rw [← Category.assoc, ha₀]; exact Over.w j₀
  have hJ : (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι) ≫ (Over.mk (σ ≫ p)).hom =
      ((U' ⊗ Tg) ⊗ Gm k).hom := by
    show _ ≫ σ ≫ p = _
    rw [← Category.assoc, O.pairT_σ (U' ⊗ Tg) a₀ ha₀', Category.assoc, Category.assoc, ha₀']
    exact Over.w (fst (U' ⊗ Tg) (Gm k))
  let Jp : (U' ⊗ Tg) ⊗ Gm k ⟶ Over.mk (σ ≫ p) :=
    Over.homMk (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι) hJ
  have hJp : Jp.left = O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι := rfl
  have hJσ : Jp ≫ σO = fst (U' ⊗ Tg) (Gm k) ≫ j₀ := by
    ext
    show Jp.left ≫ σO.left = (fst (U' ⊗ Tg) (Gm k)).left ≫ j₀.left
    rw [hσO, hJp, O.pairT_σ, ← ha₀]
  have hJs : Jp.left.appTop s * (snd (U' ⊗ Tg) (Gm k)).left.appTop (tGm k) = 1 :=
    O.pairT_s (U' ⊗ Tg) a₀ ha₀'
  let j' : U' ⊗ (Tg ⊗ Gm k) ⟶ Over.mk (σ ≫ p) := (α_ U' Tg (Gm k)).inv ≫ Jp
  have hj'σ : j' ≫ σO = (U' ◁ fst Tg (Gm k)) ≫ j₀ := by
    show (α_ U' Tg (Gm k)).inv ≫ Jp ≫ σO = _
    rw [hJσ, ← Category.assoc, assoc_inv_fst]
  have hj's : j'.left.appTop s *
      (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k) = 1 := by
    have e1 : j'.left.appTop s = (α_ U' Tg (Gm k)).inv.left.appTop (Jp.left.appTop s) :=
      appTop_comp_over' (α_ U' Tg (Gm k)).inv Jp s
    have e2 : (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k) =
        (α_ U' Tg (Gm k)).inv.left.appTop ((snd (U' ⊗ Tg) (Gm k)).left.appTop (tGm k)) := by
      rw [← assoc_inv_snd]
      exact appTop_comp_over' (α_ U' Tg (Gm k)).inv (snd (U' ⊗ Tg) (Gm k)) (tGm k)
    rw [e1, e2, ← map_mul, hJs, map_one]
  haveI : IsIso (α_ U' Tg (Gm k)).inv.left := inferInstance
  haveI := O.isOpenImmersion_pairT (U' ⊗ Tg) a₀ ha₀'
  refine ⟨j', ?_, ?_, ?_, hj's, ?_⟩
  · show IsOpenImmersion
      ((α_ U' Tg (Gm k)).inv.left ≫ (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι))
    infer_instance
  · show Set.range ((α_ U' Tg (Gm k)).inv.left ≫
      (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι)).base = _
    rw [range_comp_of_isIso, O.range_pairT, ha₀]
  · have := congrArg Over.Hom.left hj'σ
    rw [Over.comp_left, hσO] at this
    exact this
  · intro Z z y
    set Zh : Z ⟶ U' ⊗ (Tg ⊗ Gm k) :=
      lift (y ≫ fst U' (Tg ⊗ Gm k)) (z * (y ≫ snd U' (Tg ⊗ Gm k))) with hZh
    let Pj : Z ⟶ Over.mk p := (Zh ≫ (U' ◁ fst Tg (Gm k))) ≫ j₀
    let b : Z.left ⟶ Wo.toScheme := (Zh ≫ (U' ◁ fst Tg (Gm k))).left ≫ a₀
    let qO : Z ⟶ Gm k := Zh ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)
    have hPjL : Pj.left = b ≫ Wo.ι := by
      show ((Zh ≫ (U' ◁ fst Tg (Gm k))) ≫ j₀).left = _
      rw [Over.comp_left, ← ha₀, Category.assoc]
    have hb : b ≫ Wo.ι ≫ p = Z.hom := by
      rw [← Category.assoc, ← hPjL]
      exact Over.w Pj
    have hq : qO.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = Z.hom :=
      Over.w qO
    have hPj : Zh ≫ (U' ◁ fst Tg (Gm k)) =
        lift ((y ≫ (U' ◁ fst Tg (Gm k))) ≫ fst U' Tg)
          ((z ≫ fst Tg (Gm k)) * ((y ≫ (U' ◁ fst Tg (Gm k))) ≫ snd U' Tg)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hZh]
      · simp [hZh, mul_comp_fst_aux']
    have hL : (lift z (y ≫ j') ≫ act'.smul) ≫ σO = Pj := by
      rw [smul_comp_sigma act act' σO hσ z (y ≫ j'), Category.assoc y j' σO, hj'σ,
        ← Category.assoc y (U' ◁ fst Tg (Gm k)) j₀,
        hj₀ (z ≫ fst Tg (Gm k)) (y ≫ (U' ◁ fst Tg (Gm k)))]
      show _ = (Zh ≫ U' ◁ fst Tg (Gm k)) ≫ j₀
      rw [hPj]
    have hR : (Zh ≫ j') ≫ σO = Pj := by
      rw [Category.assoc, hj'σ, ← Category.assoc]
    have hσL : ∀ F : Z ⟶ Over.mk (σ ≫ p), F ≫ σO = Pj → F.left ≫ σ = b ≫ Wo.ι := by
      intro F hF
      have := congrArg Over.Hom.left hF
      rw [Over.comp_left, hσO, hPjL] at this
      exact this
    have hqO : qO = (z ≫ snd Tg (Gm k)) * (y ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)) := by
      show Zh ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k) = _
      rw [← Category.assoc, hZh, lift_snd, mul_comp_snd_aux', Category.assoc]
    have hy : (y ≫ j').left.appTop s *
        (y ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k) = 1 := by
      rw [appTop_comp_over' y j', appTop_comp_over' y (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)),
        ← map_mul, hj's, map_one]
    have hLs : (lift z (y ≫ j') ≫ act'.smul).left.appTop s * qO.left.appTop (tGm k) = 1 := by
      rw [smul_appTop_s act' s hs z (y ≫ j'), hqO, gm_mul_appTop]
      have h1 := gm_cInv_mul (z ≫ snd Tg (Gm k))
      calc _ = ((z ≫ snd Tg (Gm k)).left.appTop (cInv k) *
            (z ≫ snd Tg (Gm k)).left.appTop (tGm k)) *
            ((y ≫ j').left.appTop s *
              (y ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k)) := by ring
        _ = 1 := by rw [h1, hy, one_mul]
    have hRs : (Zh ≫ j').left.appTop s * qO.left.appTop (tGm k) = 1 := by
      rw [appTop_comp_over' Zh j' s,
        show qO.left.appTop (tGm k) = Zh.left.appTop
          ((snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k)) from
          appTop_comp_over' Zh (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)) _,
        ← map_mul, hj's, map_one]
    exact Over.OverMorphism.ext (O.ext_of b qO.left hq hb (hσL _ hL) hLs (hσL _ hR) hRs)

end Extension

section Snoc

variable {k : Type u} [Field k]

private theorem smooth_tensor_gm_hom (Tg : Over (Spec (.of k))) [Smooth Tg.hom] :
    Smooth (Tg ⊗ Gm k).hom := by
  haveI := smooth_gm_hom k
  have h : (Tg ⊗ Gm k).hom = (fst Tg (Gm k)).left ≫ Tg.hom := (Over.w (fst Tg (Gm k))).symm
  rw [h]
  haveI := smooth_fst_left Tg (Gm k)
  infer_instance

/-- Over a point of the untouched open, a point lies over `Un ∖ π(V)` exactly when it is not in
`V`, provided `V` is stable under the torus. -/
private lemma mem_diff_image_iff {W X P : Scheme.{u}} (Un : W.Opens) (π : X ⟶ W)
    (fp : P ⟶ Un.toScheme) (jp : P ⟶ X) (sec : Un.toScheme ⟶ P)
    (hj2 : Set.range jp.base = π.base ⁻¹' (Un : Set W)) (hj3 : jp ≫ π = fp ≫ Un.ι)
    (V : Set X)
    (hV : ∀ y : P, jp.base y ∈ V ↔ jp.base (sec.base (fp.base y)) ∈ V)
    (x : X) (hx : π.base x ∈ (Un : Set W)) :
    π.base x ∈ (Un : Set W) \ π.base '' V ↔ x ∉ V := by
  have hπ : ∀ y, π.base (jp.base y) = Un.ι.base (fp.base y) := fun y =>
    congrArg (fun F => F.base y) hj3
  constructor
  · rintro ⟨-, hnot⟩ hxV
    exact hnot ⟨x, hxV, rfl⟩
  · intro hxV
    refine ⟨hx, ?_⟩
    rintro ⟨v, hvV, hv⟩
    have hvU : v ∈ Set.range jp.base := by
      rw [hj2]; show π.base v ∈ (Un : Set W); rw [hv]; exact hx
    have hxU : x ∈ Set.range jp.base := by rw [hj2]; exact hx
    obtain ⟨y', rfl⟩ := hvU
    obtain ⟨y, rfl⟩ := hxU
    rw [hπ, hπ] at hv
    have : fp.base y' = fp.base y := Un.ι.isOpenEmbedding.injective hv
    apply hxV
    rw [hV y, ← this]
    exact (hV y').1 hvV

variable {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : W ⟶ B}

/-- The inductive step: extension of the torus bundle over the untouched open along a blow-up,
together with the exceptional coordinates and the boundary. -/
private theorem main_snoc' {DW : W.IdealSheafData} (hred : IsReduced DW.subscheme)
    {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} {Tg : Over (Spec (.of k))}
    [MonObj Tg] [Smooth Tg.hom] (π : X ⟶ W) (Un : W.Opens) (act : ModObj Tg (Over.mk p))
    (j : uOver sB f Un ⊗ Tg ⟶ Over.mk p)
    (hj1 : IsOpenImmersion j.left)
    (hj2 : Set.range j.left.base = π.base ⁻¹' (Un : Set W))
    (hj3 : j.left ≫ π = (fst (uOver sB f Un) Tg).left ≫ Un.ι)
    (hj4 : ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ uOver sB f Un ⊗ Tg),
      lift z (y ≫ j) ≫ act.smul = lift (y ≫ fst _ _) (z * (y ≫ snd _ _)) ≫ j)
    {m : ℕ} (s₀ : Fin m → Γ(X, ⊤)) (c₀ : Fin m → (Tg ⟶ Gm k))
    (hj5 : ∀ i, j.left.appTop (s₀ i) =
      (snd (uOver sB f Un) Tg ≫ c₀ i).left.appTop (cInv k))
    (DX : X.IdealSheafData)
    (hj6 : DX.comap j.left = DW.comap ((fst (uOver sB f Un) Tg).left ≫ Un.ι))
    (K : X.IdealSheafData) (hK : K.comap act.smul.left = K.comap (snd Tg (Over.mk p)).left)
    {σ : X' ⟶ X} {s : Γ(X', ⊤)} (O : OffCentre σ K.support.compl p s)
    (act' : ModObj (Tg ⊗ Gm k) (Over.mk (σ ≫ p)))
    (σO : Over.mk (σ ≫ p) ⟶ Over.mk p) (hσO : σO.left = σ)
    (hσ : act'.smul ≫ σO = (fst Tg (Gm k) ⊗ₘ σO) ≫ act.smul)
    (hs : act'.smul.left.appTop s =
      (fst (Tg ⊗ Gm k) (Over.mk (σ ≫ p)) ≫ snd Tg (Gm k)).left.appTop (cInv k) *
        (snd (Tg ⊗ Gm k) (Over.mk (σ ≫ p))).left.appTop s) :
    ∃ Un' : W.Opens, (Un' : Set W) = (Un : Set W) \ π.base '' (K.support : Set X) ∧
      ∃ j' : uOver sB f Un' ⊗ (Tg ⊗ Gm k) ⟶ Over.mk (σ ≫ p),
        IsOpenImmersion j'.left ∧
        Set.range j'.left.base = (σ ≫ π).base ⁻¹' (Un' : Set W) ∧
        j'.left ≫ (σ ≫ π) = (fst (uOver sB f Un') (Tg ⊗ Gm k)).left ≫ Un'.ι ∧
        (∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg ⊗ Gm k)
          (y : Z ⟶ uOver sB f Un' ⊗ (Tg ⊗ Gm k)),
          lift z (y ≫ j') ≫ act'.smul =
            lift (y ≫ fst _ _) (z * (y ≫ snd _ _)) ≫ j') ∧
        (∀ i : Fin (m + 1),
          j'.left.appTop (Fin.snoc (α := fun _ ↦ Γ(X', ⊤)) (fun i ↦ σ.appTop (s₀ i)) s i) =
            (snd (uOver sB f Un') (Tg ⊗ Gm k) ≫
              Fin.lastCases (motive := fun _ ↦ (Tg ⊗ Gm k ⟶ Gm k)) (snd Tg (Gm k))
                (fun i ↦ fst Tg (Gm k) ≫ c₀ i) i).left.appTop (cInv k)) ∧
        ((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap
            j'.left =
          DW.comap ((fst (uOver sB f Un') (Tg ⊗ Gm k)).left ≫ Un'.ι) := by
  have hsec : (secU Tg (uOver sB f Un)).left ≫ (fst (uOver sB f Un) Tg).left = 𝟙 _ := by
    have := congrArg Over.Hom.left (secU_fst (Tg := Tg) (U := uOver sB f Un))
    simpa using this
  have hV := mem_support_iff_sec act j hj4 K hK
  have hdiff := diff_image_eq Un π (fst (uOver sB f Un) Tg).left j.left
    (secU Tg (uOver sB f Un)).left hsec hj2 hj3 (K.support : Set X) hV
  have hZc : IsClosed {u : Un.toScheme |
      j.left.base ((secU Tg (uOver sB f Un)).left.base u) ∈ (K.support : Set X)} :=
    K.support.isClosed.preimage ((secU Tg (uOver sB f Un)).left ≫ j.left).continuous
  have hU : IsOpen ((Un : Set W) \ π.base '' (K.support : Set X)) := by
    rw [hdiff]; exact Un.ι.isOpenEmbedding.isOpenMap _ hZc.isOpen_compl
  let Un' : W.Opens := ⟨(Un : Set W) \ π.base '' (K.support : Set X), hU⟩
  refine ⟨Un', rfl, ?_⟩
  have hUn'Un : (Un' : Set W) ⊆ Un := Set.diff_subset
  have hrange : Set.range Un'.ι.base ⊆ Set.range Un.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hUn'Un
  let ιe : Un'.toScheme ⟶ Un.toScheme := IsOpenImmersion.lift Un.ι Un'.ι hrange
  have hιe : ιe ≫ Un.ι = Un'.ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion ιe := by
    haveI : IsOpenImmersion (ιe ≫ Un.ι) := by rw [hιe]; infer_instance
    exact IsOpenImmersion.of_comp ιe Un.ι
  let ιeO : uOver sB f Un' ⟶ uOver sB f Un := Over.homMk ιe (by
    show ιe ≫ Un.ι ≫ f ≫ sB = Un'.ι ≫ f ≫ sB
    rw [← Category.assoc, hιe])
  haveI : IsOpenImmersion ιeO.left := inferInstanceAs (IsOpenImmersion ιe)
  haveI := isOpenImmersion_whiskerRight ιeO Tg
  let j₀ : uOver sB f Un' ⊗ Tg ⟶ Over.mk p := (ιeO ▷ Tg) ≫ j
  haveI : IsOpenImmersion j₀.left := by
    show IsOpenImmersion ((ιeO ▷ Tg).left ≫ j.left)
    infer_instance
  have hj₀eq : j₀.left = (ιeO ▷ Tg).left ≫ j.left := rfl
  have hfst : (ιeO ▷ Tg).left ≫ (fst (uOver sB f Un) Tg).left =
      (fst (uOver sB f Un') Tg).left ≫ ιe :=
    congrArg Over.Hom.left (whiskerRight_fst ιeO Tg)
  have hmemι : ∀ (U : W.Opens) (z : U.toScheme), U.ι.base z ∈ (U : Set W) := fun U z => by
    rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩
  have hπj : ∀ y'', π.base (j.left.base y'') =
      Un.ι.base ((fst (uOver sB f Un) Tg).left.base y'') :=
    fun y'' => congrArg (fun F => F.base y'') hj3
  have e1 : ∀ y, (fst (uOver sB f Un) Tg).left.base ((ιeO ▷ Tg).left.base y) =
      ιe.base ((fst (uOver sB f Un') Tg).left.base y) :=
    fun y => congrArg (fun F => F.base y) hfst
  have e2 : ∀ v, Un.ι.base (ιe.base v) = Un'.ι.base v :=
    fun v => congrArg (fun F => F.base v) hιe
  have hj₀range : Set.range j₀.left.base = π.base ⁻¹' (Un' : Set W) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      show π.base (j.left.base ((ιeO ▷ Tg).left.base y)) ∈ (Un' : Set W)
      rw [hπj, e1, e2]
      exact hmemι Un' _
    · intro hx
      have hxUn : π.base x ∈ (Un : Set W) := hUn'Un hx
      have hx' : x ∈ Set.range j.left.base := by rw [hj2]; exact hxUn
      obtain ⟨y'', rfl⟩ := hx'
      have hx2 : Un.ι.base ((fst (uOver sB f Un) Tg).left.base y'') ∈ Set.range Un'.ι.base := by
        rw [Scheme.Opens.range_ι, ← hπj]; exact hx
      obtain ⟨v, hv⟩ := hx2
      have hv' : ιe.base v = (fst (uOver sB f Un) Tg).left.base y'' :=
        Un.ι.isOpenEmbedding.injective ((e2 v).trans hv)
      obtain ⟨y, hy1, -⟩ := Scheme.exists_preimage_of_isPullback
        (isPullback_whiskerRight_left ιeO Tg) y'' v hv'.symm
      exact ⟨y, by
        show j.left.base ((ιeO ▷ Tg).left.base y) = _
        rw [hy1]⟩
  have hnot : ∀ y : (uOver sB f Un' ⊗ Tg).left, j₀.left.base y ∉ (K.support : Set X) := by
    intro y hy
    have h1 := (hV ((ιeO ▷ Tg).left.base y)).1 hy
    have h2 : Un'.ι.base ((fst (uOver sB f Un') Tg).left.base y) ∈ (Un' : Set W) := hmemι Un' _
    have h3 : (Un' : Set W) = Un.ι.base '' {u : Un.toScheme |
        j.left.base ((secU Tg (uOver sB f Un)).left.base u) ∈ (K.support : Set X)}ᶜ := hdiff
    rw [h3] at h2
    obtain ⟨u, hu, hu2⟩ := h2
    have : u = ιe.base ((fst (uOver sB f Un') Tg).left.base y) :=
      Un.ι.isOpenEmbedding.injective (hu2.trans (e2 _).symm)
    apply hu
    rw [this]
    have h1' : j.left.base ((secU Tg (uOver sB f Un)).left.base
        ((fst (uOver sB f Un) Tg).left.base ((ιeO ▷ Tg).left.base y))) ∈ (K.support : Set X) := h1
    rw [e1] at h1'
    exact h1'
  let Wo : X.Opens := K.support.compl
  have hsub : Set.range j₀.left.base ⊆ Set.range Wo.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hnot y
  let a₀ : (uOver sB f Un' ⊗ Tg).left ⟶ Wo.toScheme :=
    IsOpenImmersion.lift Wo.ι j₀.left hsub
  have ha₀ : a₀ ≫ Wo.ι = j₀.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨j', hj'1, hj'2, hj'3, hj's, hj'4⟩ := exists_extension' O act act' σO hσO hσ hs j₀ a₀ ha₀
    (fun z y => restrict_equivariant act ιeO j hj4 z y)
  have hj'3' : j'.left ≫ σ = (uOver sB f Un' ◁ fst Tg (Gm k)).left ≫ (ιeO ▷ Tg).left ≫ j.left := hj'3
  have hfl : (uOver sB f Un' ◁ fst Tg (Gm k)).left ≫ (fst (uOver sB f Un') Tg).left =
      (fst (uOver sB f Un') (Tg ⊗ Gm k)).left :=
    congrArg Over.Hom.left (whiskerLeft_fst (uOver sB f Un') (fst Tg (Gm k)))
  refine ⟨j', hj'1, ?_, ?_, hj'4, ?_, ?_⟩
  · rw [hj'2, hj₀range]; rfl
  · have hj₀π : j₀.left ≫ π = (fst (uOver sB f Un') Tg).left ≫ Un'.ι := by
      rw [hj₀eq, Category.assoc, hj3, ← Category.assoc (ιeO ▷ Tg).left, hfst, Category.assoc,
        hιe]
    rw [← Category.assoc, hj'3, Over.comp_left, Category.assoc, hj₀π, ← Category.assoc, hfl]
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.lastCases_last]
      have h1 := gm_cInv_mul (snd (uOver sB f Un') (Tg ⊗ Gm k) ≫ snd Tg (Gm k))
      calc j'.left.appTop s
          = j'.left.appTop s * ((snd (uOver sB f Un') (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop
              (cInv k) * (snd (uOver sB f Un') (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop
              (tGm k)) := by rw [h1, mul_one]
        _ = (j'.left.appTop s * (snd (uOver sB f Un') (Tg ⊗ Gm k) ≫
              snd Tg (Gm k)).left.appTop (tGm k)) *
              (snd (uOver sB f Un') (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (cInv k) := by ring
        _ = _ := by rw [hj's, one_mul]
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.lastCases_castSucc]
      have e3 : j'.left.appTop (σ.appTop (s₀ i)) = (j'.left ≫ σ).appTop (s₀ i) := by
        rw [Scheme.Hom.comp_appTop]; rfl
      have hmor : (uOver sB f Un' ◁ fst Tg (Gm k)) ≫ (ιeO ▷ Tg) ≫
          snd (uOver sB f Un) Tg ≫ c₀ i =
          snd (uOver sB f Un') (Tg ⊗ Gm k) ≫ fst Tg (Gm k) ≫ c₀ i := by
        simp
      rw [e3, hj'3', ← hmor]
      have e4 : (uOver sB f Un' ◁ fst Tg (Gm k)).left.appTop
          ((ιeO ▷ Tg).left.appTop (j.left.appTop (s₀ i))) =
          ((uOver sB f Un' ◁ fst Tg (Gm k)) ≫ (ιeO ▷ Tg) ≫
            snd (uOver sB f Un) Tg ≫ c₀ i).left.appTop (cInv k) := by
        rw [appTop_comp_over', appTop_comp_over', hj5 i]
      rw [← e4]
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      rfl
  · have hsu : IsUnit (j'.left.appTop s) := IsUnit.of_mul_eq_one _ hj's
    have hcomp : (uOver sB f Un' ◁ fst Tg (Gm k)).left ≫ (ιeO ▷ Tg).left ≫
        (fst (uOver sB f Un) Tg).left ≫ Un.ι =
        (fst (uOver sB f Un') (Tg ⊗ Gm k)).left ≫ Un'.ι := by
      rw [← Category.assoc (ιeO ▷ Tg).left, hfst, Category.assoc, hιe, ← Category.assoc, hfl]
    have hjσ : DX.comap (j'.left ≫ σ) =
        DW.comap ((fst (uOver sB f Un') (Tg ⊗ Gm k)).left ≫ Un'.ι) := by
      have hj6' := hj6
      simp only [Scheme.IdealSheafData.comap_comp] at hj6'
      rw [← hcomp, hj'3']
      simp only [Scheme.IdealSheafData.comap_comp]
      rw [hj6']
    refine (comap_radical_inf_ofIdealTop_span (X' := X') j'.left (DX.comap σ) s hsu).trans ?_
    rw [← Scheme.IdealSheafData.comap_comp, hjσ]
    haveI := smooth_tensor_gm_hom (k := k) Tg
    haveI : Smooth ((fst (uOver sB f Un') (Tg ⊗ Gm k)).left ≫ Un'.ι) := by
      haveI := smooth_fst_left (uOver sB f Un') (Tg ⊗ Gm k)
      infer_instance
    exact radical_comap_eq_comap_of_smooth' DW _

end Snoc

section Final

variable {k : Type u} [Field k]

/-- The coordinates `T_n ⟶ 𝔾ₘ` of the torus `T_n`. -/
private noncomputable abbrev coordOf (k : Type u) [Field k] (n : ℕ) :
    Fin n → ((torus k n).X ⟶ Gm k) :=
  Nat.rec (motive := fun m ↦ Fin m → ((torus k m).X ⟶ Gm k))
    Fin.elim0
    (fun m ih ↦ Fin.lastCases (motive := fun _ ↦ ((torus k (m + 1)).X ⟶ Gm k))
      (snd (torus k m).X (Gm k))
      (fun i ↦ fst (torus k m).X (Gm k) ≫ ih i)) n

private theorem isReduced_of_seq {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsReduced DW.subscheme := by
  induction S with
  | nil hW => exact hW.isReduced
  | snoc S K d hK a b σ s act' c d' e g h ih => exact ih

variable {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
  {DW : W.IdealSheafData}

/-- The statement proved by induction on the cobordant sequence. -/
private theorem main' (hred : IsReduced DW.subscheme)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∃ Un : W.Opens, ∃ j : uOver sB f Un ⊗ (torus k n).X ⟶ Over.mk (fX ≫ sB),
      IsOpenImmersion j.left ∧
      Set.range j.left.base = (piOf S).base ⁻¹' (Un : Set W) ∧
      (S.untouchedOpen : Set X) = (piOf S).base ⁻¹' (Un : Set W) ∧
      j.left ≫ piOf S = (fst (uOver sB f Un) (torus k n).X).left ≫ Un.ι ∧
      (∀ {Z : Over (Spec (.of k))} (z : Z ⟶ (torus k n).X)
        (y : Z ⟶ uOver sB f Un ⊗ (torus k n).X),
        lift z (y ≫ j) ≫ act.smul = lift (y ≫ fst _ _) (z * (y ≫ snd _ _)) ≫ j) ∧
      (∀ i : Fin n, j.left.appTop (s i) =
        (snd (uOver sB f Un) (torus k n).X ≫ coordOf k n i).left.appTop (cInv k)) ∧
      DX.comap j.left = DW.comap ((fst (uOver sB f Un) (torus k n).X).left ≫ Un.ι) := by
  induction S with
  | nil hW =>
    obtain ⟨j, h1, h2, h3, h4⟩ := main_nil (sB := sB) (f := f) ⊤
      (TopologicalSpace.Opens.coe_top) _ rfl
    refine ⟨⊤, j, h1, h2, rfl, h3, h4, fun i ↦ i.elim0, ?_⟩
    have h3' : j.left = (fst (uOver sB f ⊤) (𝟙_ (Over (Spec (.of k))))).left ≫ (⊤ : W.Opens).ι := by
      simpa using h3
    show DW.comap j.left = DW.comap ((fst (uOver sB f ⊤) (𝟙_ (Over (Spec (.of k))))).left ≫
      (⊤ : W.Opens).ι)
    rw [h3']
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsi X' σ s act' hcb smul_comp_σ smul_s hX'
      hact' ih =>
    obtain ⟨Un, j, hj1, hj2, hO, hj3, hj4, hj5, hj6⟩ := ih
    have hcb' := hcb
    obtain ⟨inst, -, hcb''⟩ := hcb'
    letI := inst
    have hd : 0 < d := hK.pos
    obtain ⟨e, he1, he2, -⟩ := hcb''.exists_iso_pullback_off_support hd DX
    obtain ⟨O⟩ := nonempty_offCentre (p := fX ≫ sB) e he1 he2
    let σO : Over.mk (σ ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ rfl
    have hσ : act'.smul ≫ σO = (fst (torus k n).X (Gm k) ⊗ₘ σO) ≫ act.smul :=
      Over.OverMorphism.ext smul_comp_σ
    haveI : Smooth (torus k n).X.hom := smooth_torus_hom k n
    obtain ⟨Un', hUn', j', hj'1, hj'2, hj'3, hj'4, hj'5, hj'6⟩ :=
      main_snoc' hred (piOf S) Un act j hj1 hj2 hj3 hj4 s₀ (coordOf k n) hj5 DX hj6 K comap_K
        O act' σO rfl hσ smul_s
    refine ⟨Un', j', hj'1, hj'2, ?_, hj'3, hj'4, hj'5, hj'6⟩
    ext x'
    have hOx : ∀ x, x ∈ (S.untouchedOpen : Set X) ↔ (piOf S).base x ∈ (Un : Set W) :=
      fun x ↦ by rw [hO]; rfl
    have hcx : ∀ x, x ∈ K.support.compl ↔ x ∉ K.support := fun x ↦ Iff.rfl
    have hV := mem_support_iff_sec act j hj4 K comap_K
    have hmem := mem_diff_image_iff Un (piOf S) (fst (uOver sB f Un) (torus k n).X).left j.left
      (secU (torus k n).X (uOver sB f Un)).left hj2 hj3 (K.support : Set X) hV
    show σ.base x' ∈ ((S.untouchedOpen ⊓ K.support.compl : X.Opens) : Set X) ↔
      (σ ≫ piOf S).base x' ∈ (Un' : Set W)
    rw [hUn']
    have e : (σ ≫ piOf S).base x' = (piOf S).base (σ.base x') := rfl
    rw [e]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := (hOx _).1 h1
      exact (hmem _ h1').2 ((hcx _).1 h2)
    · intro h
      have h1' : (piOf S).base (σ.base x') ∈ (Un : Set W) := h.1
      exact ⟨(hOx _).2 h1', (hcx _).2 ((hmem _ h1').1 h)⟩

end Final

/-- **The untouched open of a cobordant sequence is a trivial torus bundle.** Let `S` be a
cobordant sequence of length `n` on `(W, D_W, f)` ending at `(W_n, D_{W_n}, f_n) = (X, D_X, f_X)`,
with the action `act` of `T_n` on `X`, exceptional coordinates `s`, composite of blow-ups
`π : X ⟶ W` and untouched open `O_n`. Then there are an open `S_n ⊆ W` and an open immersion
`j : S_n × T_n ⟶ X` over `Spec k` with image `O_n` such that `j ≫ π = pr_1 ≫ ι_{S_n}`, `j` is
equivariant for the action of `T_n` on `S_n × T_n` by translation on the second factor, the
pullback along `j` of the `m`-th exceptional coordinate is the inverse of the `m`-th coordinate of
`T_n`, and `j^* D_X = (ι_{S_n} ∘ pr_1)^* D_W`. -/
@[mmp "lem_tzn1_al_local_desingularization_untouched_product"]
public theorem CobordantSequence.exists_isOpenImmersion_untouchedOpen_tensor {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    let Gm : Over (Spec (.of k)) := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))
    let Tn : Mon (Over (Spec (.of k))) := Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk Gm) n
    -- the coordinates `T_n ⟶ 𝔾ₘ`
    let coord : Fin n → (Tn.X ⟶ Gm) :=
      Nat.rec (motive := fun m ↦ Fin m →
          ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk Gm) m).X ⟶ Gm))
        Fin.elim0
        (fun m ih ↦ Fin.lastCases
          (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk Gm) m).X Gm)
          (fun i ↦ fst (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk Gm) m).X Gm ≫ ih i)) n
    -- the composite of the blow-ups `π : W_n ⟶ W_0`
    let π : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    ∃ Sn : W.Opens,
      let U : Over (Spec (.of k)) := Over.mk (Sn.ι ≫ f ≫ sB)
      ∃ j : U ⊗ Tn.X ⟶ Over.mk (fX ≫ sB),
        IsOpenImmersion j.left ∧
        Set.range j.left.base = (S.untouchedOpen : Set X) ∧
        j.left ≫ π = (fst U Tn.X).left ≫ Sn.ι ∧
        Tn.X ◁ j ≫ act.smul =
          lift (snd Tn.X (U ⊗ Tn.X) ≫ fst U Tn.X) (Tn.X ◁ snd U Tn.X ≫ Tn.mon.mul) ≫ j ∧
        (∀ m : Fin n, j.left.appTop (s m) =
          (snd U Tn.X ≫ coord m).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) ∧
        DX.comap j.left = DW.comap ((fst U Tn.X).left ≫ Sn.ι) := by
  intro Gm Tn coord π
  obtain ⟨Un, j, h1, h2, hO, h3, h4, h5, h6⟩ := main' (isReduced_of_seq S) S
  refine ⟨Un, ?_⟩
  intro U
  letI := act
  exact ⟨j, h1, h2.trans hO.symm, h3, (equivariant_iff j).2 h4, h5, h6⟩

end MMP

end
