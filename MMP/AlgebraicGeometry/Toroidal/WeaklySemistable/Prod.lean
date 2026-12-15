module
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPairProd
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrechartCriterion
public import MMP.AlgebraicGeometry.Toric.Product
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Prod
public import MMP.AlgebraicGeometry.Pullbacks.FiberPoints

/-!
# Products of weakly semistable morphisms

Let `(B₁, D₁ = ∑_{i ∈ I₁} D_{1,i})` and `(B₂, D₂ = ∑_{i ∈ I₂} D_{2,i})` be snc pairs over an
algebraically closed field `k`, and `f_a : X_a → B_a` weakly semistable over `(B_a, D_a)` for
`a = 1, 2`, with `X_a` a variety. Then `f₁ × f₂ : X₁ ×_k X₂ → B₁ ×_k B₂` is weakly semistable
over the product snc pair `(B₁ ×_k B₂, ∑_{i ∈ I₁} D_{1,i} × B₂ + ∑_{i ∈ I₂} B₁ × D_{2,i})`
of `IsSNCPair.prod`.

## Main results

* `IsWeaklySemistable.prod`: the product of two weakly semistable morphisms is weakly
  semistable over the product snc pair.

## Implementation notes

* Abramovich–Karu work over `ℂ`; here `k` is any algebraically closed field. Algebraic closedness
  makes the closed points of `X₁ ×_k X₂` the pairs of closed points, and makes the products of
  varieties varieties.
* The products are the fibre products `CategoryTheory.Limits.pullback` over `Spec k`, with
  structure morphism `B₁ ×_k B₂ ⟶ B₁ ⟶ Spec k`, as in `IsSNCPair.prod`; the morphism
  `f₁ × f₂` is `CategoryTheory.Limits.pullback.map`.
* The component `D × B₂` of the product divisor, for a component `D` of `D₁`, is the prime
  divisor whose ideal sheaf is the pull-back `Scheme.IdealSheafData.comap` of that of `D` along
  the first projection, and likewise for `B₁ × D`. As in `IsSNCPair.prod`, the assignments
  `E₁`, `E₂` are arbitrary functions constrained only on the supports of `D₁` and `D₂`; the
  statement holds for every such choice, and `IsSNCPair.prod` shows that one exists.
* Abramovich–Karu define a weakly semistable morphism as a morphism from a normal variety. Only the
  variety structure of `X_a` is used, so the hypotheses ask that `X_a` be a variety
  (`AlgebraicGeometry.IsVariety`).
* The proof assembles, at every closed point of `X₁ ×_k X₂`, a weakly semistable prechart from
  weakly semistable toroidal charts of the two factors, and applies
  `isWeaklySemistable_of_forall_weaklySemistablePrechart`. The product of the charts has
  the lattice `N₁ × N₂`, the cone `σ₁ × σ₂`, and the coordinates indexed by `Fin (n₁ + n₂)`;
  the isomorphism `X_{σ₁ × σ₂} ≅ X_{σ₁} ×_k X_{σ₂}` comes from
  `exists_algEquiv_tensorProduct_supportedSubalgebra_prodBaseChange`, transported to the
  lattice `Module.Dual ℤ (N₁ × N₂)`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

section PullbackProd

/-- A product of two cartesian squares over `S` is cartesian. -/
private lemma isPullback_pullbackMap {S X₁ X₂ V₁ V₂ B₁ B₂ P₁ P₂ : Scheme.{u}}
    {f₁ : P₁ ⟶ X₁} {g₁ : P₁ ⟶ V₁} {u₁ : X₁ ⟶ B₁} {w₁ : V₁ ⟶ B₁}
    {f₂ : P₂ ⟶ X₂} {g₂ : P₂ ⟶ V₂} {u₂ : X₂ ⟶ B₂} {w₂ : V₂ ⟶ B₂}
    (h₁ : IsPullback f₁ g₁ u₁ w₁) (h₂ : IsPullback f₂ g₂ u₂ w₂)
    (xs₁ : X₁ ⟶ S) (xs₂ : X₂ ⟶ S) (vs₁ : V₁ ⟶ S) (vs₂ : V₂ ⟶ S) (bs₁ : B₁ ⟶ S) (bs₂ : B₂ ⟶ S)
    (hx₁ : u₁ ≫ bs₁ = xs₁) (hx₂ : u₂ ≫ bs₂ = xs₂)
    (hv₁ : w₁ ≫ bs₁ = vs₁) (hv₂ : w₂ ≫ bs₂ = vs₂) :
    IsPullback
      (pullback.map (f₁ ≫ xs₁) (f₂ ≫ xs₂) xs₁ xs₂ f₁ f₂ (𝟙 S) (by simp) (by simp))
      (pullback.map (f₁ ≫ xs₁) (f₂ ≫ xs₂) vs₁ vs₂ g₁ g₂ (𝟙 S)
        (by rw [Category.comp_id, ← hx₁, ← hv₁, ← Category.assoc, ← Category.assoc, h₁.w])
        (by rw [Category.comp_id, ← hx₂, ← hv₂, ← Category.assoc, ← Category.assoc, h₂.w]))
      (pullback.map xs₁ xs₂ bs₁ bs₂ u₁ u₂ (𝟙 S) (by rw [Category.comp_id, hx₁])
        (by rw [Category.comp_id, hx₂]))
      (pullback.map vs₁ vs₂ bs₁ bs₂ w₁ w₂ (𝟙 S) (by rw [Category.comp_id, hv₁])
        (by rw [Category.comp_id, hv₂])) := by
  have hw : pullback.map (f₁ ≫ xs₁) (f₂ ≫ xs₂) xs₁ xs₂ f₁ f₂ (𝟙 S) (by simp) (by simp) ≫
      pullback.map xs₁ xs₂ bs₁ bs₂ u₁ u₂ (𝟙 S) (by rw [Category.comp_id, hx₁])
        (by rw [Category.comp_id, hx₂]) =
      pullback.map (f₁ ≫ xs₁) (f₂ ≫ xs₂) vs₁ vs₂ g₁ g₂ (𝟙 S)
        (by rw [Category.comp_id, ← hx₁, ← hv₁, ← Category.assoc, ← Category.assoc, h₁.w])
        (by rw [Category.comp_id, ← hx₂, ← hv₂, ← Category.assoc, ← Category.assoc, h₂.w]) ≫
      pullback.map vs₁ vs₂ bs₁ bs₂ w₁ w₂ (𝟙 S) (by rw [Category.comp_id, hv₁])
        (by rw [Category.comp_id, hv₂]) := by
    apply pullback.hom_ext <;> simp [h₁.w, h₂.w]
  refine ⟨⟨hw⟩, ⟨PullbackCone.isLimitAux' _ (fun s => ?_)⟩⟩
  have c₁ : (s.fst ≫ pullback.fst _ _) ≫ u₁ = (s.snd ≫ pullback.fst _ _) ≫ w₁ := by
    have := congrArg (fun t => t ≫ pullback.fst bs₁ bs₂) s.condition
    simpa using this
  have c₂ : (s.fst ≫ pullback.snd _ _) ≫ u₂ = (s.snd ≫ pullback.snd _ _) ≫ w₂ := by
    have := congrArg (fun t => t ≫ pullback.snd bs₁ bs₂) s.condition
    simpa using this
  let a₁ := h₁.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.fst _ _) c₁
  let a₂ := h₂.lift (s.fst ≫ pullback.snd _ _) (s.snd ≫ pullback.snd _ _) c₂
  have ha : a₁ ≫ f₁ ≫ xs₁ = a₂ ≫ f₂ ≫ xs₂ := by
    simp only [a₁, a₂, IsPullback.lift_fst_assoc]
    rw [Category.assoc, pullback.condition, Category.assoc]
  refine ⟨pullback.lift a₁ a₂ ha, ?_, ?_, ?_⟩
  · apply pullback.hom_ext <;> simp [a₁, a₂]
  · apply pullback.hom_ext <;> simp [a₁, a₂]
  · intro m hm1 hm2
    simp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
    refine pullback.hom_ext (f := f₁ ≫ xs₁) (g := f₂ ≫ xs₂) (k := m)
      (l := pullback.lift a₁ a₂ ha) ?_ ?_
    · simp only [pullback.lift_fst]
      apply h₁.hom_ext
      · simp only [a₁, IsPullback.lift_fst]
        have := congrArg (fun t => t ≫ pullback.fst xs₁ xs₂) hm1
        simpa using this
      · simp only [a₁, IsPullback.lift_snd]
        have := congrArg (fun t => t ≫ pullback.fst vs₁ vs₂) hm2
        simpa using this
    · simp only [pullback.lift_snd]
      apply h₂.hom_ext
      · simp only [a₂, IsPullback.lift_fst]
        have := congrArg (fun t => t ≫ pullback.snd xs₁ xs₂) hm1
        simpa using this
      · simp only [a₂, IsPullback.lift_snd]
        have := congrArg (fun t => t ≫ pullback.snd vs₁ vs₂) hm2
        simpa using this

end PullbackProd

section AffineProd

variable {S : Scheme.{u}} {ι₁ ι₂ ι : Type u} (ε : ι₁ ⊕ ι₂ ≃ ι)

private lemma comp_appTop_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

/-- The comparison `𝔸(ι₁; S) ×_S 𝔸(ι₂; S) ⟶ 𝔸(ι; S)` for a bijection `ι₁ ⊕ ι₂ ≃ ι`. -/
private noncomputable def affineSpaceProdHom :
    pullback (𝔸(ι₁; S) ↘ S) (𝔸(ι₂; S) ↘ S) ⟶ 𝔸(ι; S) :=
  AffineSpace.homOfVector (pullback.fst _ _ ≫ 𝔸(ι₁; S) ↘ S) fun j =>
    Sum.elim (fun a => (pullback.fst (𝔸(ι₁; S) ↘ S) (𝔸(ι₂; S) ↘ S)).appTop (AffineSpace.coord S a))
      (fun b => (pullback.snd (𝔸(ι₁; S) ↘ S) (𝔸(ι₂; S) ↘ S)).appTop (AffineSpace.coord S b))
      (ε.symm j)

private noncomputable def affineSpaceProdInv :
    𝔸(ι; S) ⟶ pullback (𝔸(ι₁; S) ↘ S) (𝔸(ι₂; S) ↘ S) :=
  pullback.lift
    (AffineSpace.homOfVector (𝔸(ι; S) ↘ S) fun a => AffineSpace.coord S (ε (Sum.inl a)))
    (AffineSpace.homOfVector (𝔸(ι; S) ↘ S) fun b => AffineSpace.coord S (ε (Sum.inr b)))
    (by simp)

private lemma affineSpaceProdHom_appTop_coord (j : ι) :
    (affineSpaceProdHom (S := S) (ι₁ := ι₁) (ι₂ := ι₂) ε).appTop (AffineSpace.coord S j) =
    Sum.elim
      (fun a => (pullback.fst (𝔸(ι₁; S) ↘ S) (𝔸(ι₂; S) ↘ S)).appTop (AffineSpace.coord S a))
      (fun b => (pullback.snd (𝔸(ι₁; S) ↘ S) (𝔸(ι₂; S) ↘ S)).appTop (AffineSpace.coord S b))
      (ε.symm j) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private lemma affineSpaceProdHom_over :
    affineSpaceProdHom (S := S) (ι₁ := ι₁) (ι₂ := ι₂) ε ≫ 𝔸(ι; S) ↘ S =
      pullback.fst _ _ ≫ 𝔸(ι₁; S) ↘ S := by
  simp [affineSpaceProdHom]

private lemma map_affineSpaceProdHom {T₁ T₂ : Scheme.{u}} (t₁ : T₁ ⟶ S) (t₂ : T₂ ⟶ S)
    (a₁ : T₁ ⟶ 𝔸(ι₁; S)) (a₂ : T₂ ⟶ 𝔸(ι₂; S)) (h₁ : a₁ ≫ 𝔸(ι₁; S) ↘ S = t₁)
    (h₂ : a₂ ≫ 𝔸(ι₂; S) ↘ S = t₂) :
    pullback.map t₁ t₂ (𝔸(ι₁; S) ↘ S) (𝔸(ι₂; S) ↘ S) a₁ a₂ (𝟙 S) (by simp [h₁])
        (by simp [h₂]) ≫ affineSpaceProdHom (ι := ι) ε =
    AffineSpace.homOfVector (pullback.fst t₁ t₂ ≫ t₁) fun j =>
      Sum.elim (fun a => (pullback.fst t₁ t₂).appTop (a₁.appTop (AffineSpace.coord S a)))
        (fun b => (pullback.snd t₁ t₂).appTop (a₂.appTop (AffineSpace.coord S b))) (ε.symm j) := by
  apply AffineSpace.hom_ext
  · simp [affineSpaceProdHom_over, h₁]
  · intro j
    rw [AffineSpace.homOfVector_appTop_coord, comp_appTop_apply, affineSpaceProdHom_appTop_coord]
    rcases ε.symm j with a | b
    · simp only [Sum.elim_inl]
      rw [← comp_appTop_apply, pullback.lift_fst, comp_appTop_apply]
    · simp only [Sum.elim_inr]
      rw [← comp_appTop_apply, pullback.lift_snd, comp_appTop_apply]

private instance : IsIso (affineSpaceProdHom (S := S) (ι₁ := ι₁) (ι₂ := ι₂) ε) := by
  refine ⟨affineSpaceProdInv ε, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply AffineSpace.hom_ext
      · simp [affineSpaceProdInv, affineSpaceProdHom]
      · intro a
        simp only [Category.assoc, comp_appTop_apply, affineSpaceProdInv, pullback.lift_fst,
          Category.id_comp, AffineSpace.homOfVector_appTop_coord, affineSpaceProdHom_appTop_coord,
          Equiv.symm_apply_apply, Sum.elim_inl]
    · apply AffineSpace.hom_ext
      · simp [affineSpaceProdInv, affineSpaceProdHom, pullback.condition]
      · intro a
        simp only [Category.assoc, comp_appTop_apply, affineSpaceProdInv, pullback.lift_snd,
          Category.id_comp, AffineSpace.homOfVector_appTop_coord, affineSpaceProdHom_appTop_coord,
          Equiv.symm_apply_apply, Sum.elim_inr]
  · apply AffineSpace.hom_ext
    · simp [affineSpaceProdInv, affineSpaceProdHom]
    · intro j
      simp only [Category.id_comp, Category.assoc, comp_appTop_apply,
        affineSpaceProdHom_appTop_coord]
      rcases h : ε.symm j with a | b
      · simp only [Sum.elim_inl]
        rw [← comp_appTop_apply, affineSpaceProdInv, pullback.lift_fst,
          AffineSpace.homOfVector_appTop_coord, ← ε.apply_symm_apply j, h]
        rfl
      · simp only [Sum.elim_inr]
        rw [← comp_appTop_apply, affineSpaceProdInv, pullback.lift_snd,
          AffineSpace.homOfVector_appTop_coord, ← ε.apply_symm_apply j, h]
        rfl

end AffineProd

/-- The bijection `{1..n₁} ⊕ {1..n₂} ≃ {1..n₁+n₂}` on the lifted coordinate sets. -/
private def affineEquiv (n₁ n₂ : ℕ) :
    ULift.{u} (Fin n₁) ⊕ ULift.{u} (Fin n₂) ≃ ULift.{u} (Fin (n₁ + n₂)) :=
  (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans (finSumFinEquiv.trans Equiv.ulift.symm)

private lemma affineEquiv_inl (n₁ n₂ : ℕ) (a : ULift.{u} (Fin n₁)) :
    affineEquiv n₁ n₂ (Sum.inl a) = ULift.up (Fin.castAdd n₂ a.down) := by
  simp [affineEquiv]

private lemma affineEquiv_inr (n₁ n₂ : ℕ) (b : ULift.{u} (Fin n₂)) :
    affineEquiv n₁ n₂ (Sum.inr b) = ULift.up (Fin.natAdd n₁ b.down) := by
  simp [affineEquiv]

section ProdDivisor

open Classical in
private lemma sum_single_apply {α β : Type*} (S : Finset β) (f : β → α) (T : α) :
    (∑ E ∈ S, Finsupp.single (f E) (1 : ℤ)) T = ∑ E ∈ S, if f E = T then 1 else 0 := by
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finsupp.single_apply]

open Classical in
private lemma sum_ite_nonneg {α β : Type*} (S : Finset β) (f : β → α) (T : α) :
    0 ≤ ∑ E ∈ S, if f E = T then (1 : ℤ) else 0 :=
  Finset.sum_nonneg fun E _ => by split_ifs <;> simp

open Classical in
private lemma one_le_sum_ite {α β : Type*} (S : Finset β) (f : β → α) {E : β} (hE : E ∈ S) :
    1 ≤ ∑ E' ∈ S, if f E' = f E then (1 : ℤ) else 0 := by
  calc (1 : ℤ) = if f E = f E then 1 else 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun E' => if f E' = f E then (1 : ℤ) else 0)
      (fun E' _ => by split_ifs <;> simp) hE

open Classical in
private lemma two_le_sum_ite {α β : Type*} (S : Finset β) (f : β → α) {E E' : β} (hE : E ∈ S)
    (hE' : E' ∈ S) (hne : E ≠ E') (h : f E = f E') :
    2 ≤ ∑ F ∈ S, if f F = f E then (1 : ℤ) else 0 := by
  calc (2 : ℤ) = ∑ F ∈ ({E, E'} : Finset β), if f F = f E then (1 : ℤ) else 0 := by
        rw [Finset.sum_pair hne]; simp [h]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
      (fun _ _ _ => by split_ifs <;> simp)

variable {B₁ B₂ B : Scheme.{u}}

/-- The divisor `∑ E₁ E + ∑ E₂ E` of a product of two divisors. -/
private noncomputable def prodDivisor (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B) : Divisor B :=
  (∑ E ∈ D₁.support, Finsupp.single (E₁ E) 1) + ∑ E ∈ D₂.support, Finsupp.single (E₂ E) 1

open Classical in
private lemma prodDivisor_apply (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B) (T : Mori.PrimeDivisor B) :
    prodDivisor D₁ D₂ E₁ E₂ T = (∑ E ∈ D₁.support, if E₁ E = T then 1 else 0) +
      ∑ E ∈ D₂.support, if E₂ E = T then 1 else 0 := by
  unfold prodDivisor
  rw [Finsupp.add_apply, sum_single_apply, sum_single_apply]

private lemma prodDivisor_mem_support_left (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B) {E : Mori.PrimeDivisor B₁}
    (hE : E ∈ D₁.support) : E₁ E ∈ (prodDivisor D₁ D₂ E₁ E₂).support := by
  classical
  rw [Finsupp.mem_support_iff, prodDivisor_apply]
  have h1 := one_le_sum_ite D₁.support E₁ hE
  have h2 := sum_ite_nonneg D₂.support E₂ (E₁ E)
  omega

private lemma prodDivisor_mem_support_right (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B) {E : Mori.PrimeDivisor B₂}
    (hE : E ∈ D₂.support) : E₂ E ∈ (prodDivisor D₁ D₂ E₁ E₂).support := by
  classical
  rw [Finsupp.mem_support_iff, prodDivisor_apply]
  have h1 := one_le_sum_ite D₂.support E₂ hE
  have h2 := sum_ite_nonneg D₁.support E₁ (E₂ E)
  omega

private lemma prodDivisor_mem_support_iff (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B) (T : Mori.PrimeDivisor B) :
    T ∈ (prodDivisor D₁ D₂ E₁ E₂).support ↔
      (∃ E ∈ D₁.support, E₁ E = T) ∨ ∃ E ∈ D₂.support, E₂ E = T := by
  classical
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    rw [Finsupp.mem_support_iff, prodDivisor_apply] at h
    apply h
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro E hE; simp [hcon.2 E hE]
    · intro E hE; simp [hcon.1 E hE]
  · rintro (⟨E, hE, rfl⟩ | ⟨E, hE, rfl⟩)
    exacts [prodDivisor_mem_support_left D₁ D₂ E₁ E₂ hE, prodDivisor_mem_support_right D₁ D₂ E₁ E₂ hE]

private lemma prodDivisor_left_injOn (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B)
    (hred : ∀ T, prodDivisor D₁ D₂ E₁ E₂ T = 0 ∨ prodDivisor D₁ D₂ E₁ E₂ T = 1)
    {E E' : Mori.PrimeDivisor B₁} (hE : E ∈ D₁.support) (hE' : E' ∈ D₁.support)
    (h : E₁ E = E₁ E') : E = E' := by
  classical
  by_contra hne
  have h1 := two_le_sum_ite D₁.support E₁ hE hE' hne h
  have h2 := sum_ite_nonneg D₂.support E₂ (E₁ E)
  have := hred (E₁ E)
  rw [prodDivisor_apply] at this
  omega

private lemma prodDivisor_right_injOn (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B)
    (hred : ∀ T, prodDivisor D₁ D₂ E₁ E₂ T = 0 ∨ prodDivisor D₁ D₂ E₁ E₂ T = 1)
    {E E' : Mori.PrimeDivisor B₂} (hE : E ∈ D₂.support) (hE' : E' ∈ D₂.support)
    (h : E₂ E = E₂ E') : E = E' := by
  classical
  by_contra hne
  have h1 := two_le_sum_ite D₂.support E₂ hE hE' hne h
  have h2 := sum_ite_nonneg D₁.support E₁ (E₂ E)
  have := hred (E₂ E)
  rw [prodDivisor_apply] at this
  omega

private lemma prodDivisor_left_ne_right (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B)
    (hred : ∀ T, prodDivisor D₁ D₂ E₁ E₂ T = 0 ∨ prodDivisor D₁ D₂ E₁ E₂ T = 1)
    {E : Mori.PrimeDivisor B₁} {E' : Mori.PrimeDivisor B₂} (hE : E ∈ D₁.support)
    (hE' : E' ∈ D₂.support) : E₁ E ≠ E₂ E' := by
  classical
  intro h
  have h1 := one_le_sum_ite D₁.support E₁ hE
  have h2 := one_le_sum_ite D₂.support E₂ hE'
  rw [← h] at h2
  have := hred (E₁ E)
  rw [prodDivisor_apply] at this
  omega

private lemma mem_supp_prodDivisor_iff (D₁ : Divisor B₁) (D₂ : Divisor B₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor B)
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor B) (x : B) :
    x ∈ (prodDivisor D₁ D₂ E₁ E₂).supp ↔
      (∃ E ∈ D₁.support, x ∈ (E₁ E).support) ∨ ∃ E ∈ D₂.support, x ∈ (E₂ E).support := by
  rw [Mori.DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨T, hT, hxT⟩
    obtain ⟨E, hE, rfl⟩ | ⟨E, hE, rfl⟩ :=
      (prodDivisor_mem_support_iff D₁ D₂ E₁ E₂ T).mp (Finsupp.mem_support_iff.mpr hT)
    exacts [Or.inl ⟨E, hE, hxT⟩, Or.inr ⟨E, hE, hxT⟩]
  · rintro (⟨E, hE, hx⟩ | ⟨E, hE, hx⟩)
    · exact ⟨E₁ E, Finsupp.mem_support_iff.mp (prodDivisor_mem_support_left D₁ D₂ E₁ E₂ hE), hx⟩
    · exact ⟨E₂ E, Finsupp.mem_support_iff.mp (prodDivisor_mem_support_right D₁ D₂ E₁ E₂ hE), hx⟩

private lemma primeDivisor_ext {X : Scheme.{u}} {T T' : Mori.PrimeDivisor X}
    (h : T.idealSheaf = T'.idealSheaf) : T = T' := by
  cases T
  cases T'
  simpa only [AlgebraicGeometry.PrimeDivisor.mk.injEq] using h

/-- Every coefficient of the product divisor `prodDivisor D₁ D₂ E₁ E₂` is `0` or `1`. -/
private lemma prodDivisor_reduced {k : Type u} [Field k] [IsAlgClosed k]
    {B₁ B₂ : Scheme.{u}} {s₁ : B₁ ⟶ Spec (.of k)} {s₂ : B₂ ⟶ Spec (.of k)}
    {D₁ : Divisor B₁} {D₂ : Divisor B₂} (h₁ : IsSNCPair s₁ D₁) (h₂ : IsSNCPair s₂ D₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor (pullback s₁ s₂))
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor (pullback s₁ s₂))
    (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
    (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂)) :
    ∀ T, prodDivisor D₁ D₂ E₁ E₂ T = 0 ∨ prodDivisor D₁ D₂ E₁ E₂ T = 1 := by
  obtain ⟨E₁', E₂', hE₁', hE₂', hsnc⟩ := IsSNCPair.prod h₁ h₂
  have e1 : ∀ E ∈ D₁.support, E₁ E = E₁' E := fun E hE =>
    primeDivisor_ext ((hE₁ E hE).trans (hE₁' E hE).symm)
  have e2 : ∀ E ∈ D₂.support, E₂ E = E₂' E := fun E hE =>
    primeDivisor_ext ((hE₂ E hE).trans (hE₂' E hE).symm)
  have : prodDivisor D₁ D₂ E₁ E₂ = (∑ E ∈ D₁.support, Finsupp.single (E₁' E) 1) +
      ∑ E ∈ D₂.support, Finsupp.single (E₂' E) 1 := by
    unfold prodDivisor
    congr 1
    · exact Finset.sum_congr rfl fun E hE => by rw [e1 E hE]
    · exact Finset.sum_congr rfl fun E hE => by rw [e2 E hE]
  intro T
  rw [this]
  exact hsnc.isSNCDivisor.1 T

end ProdDivisor

section ProdCoords

variable {S V₁ V₂ : Scheme.{u}} (t₁ : V₁ ⟶ S) (t₂ : V₂ ⟶ S) {n₁ n₂ : ℕ}

/-- The coordinates `(z₁ ∘ pr₁, z₂ ∘ pr₂)` on `V₁ ×_S V₂`, indexed by `Fin (n₁ + n₂)`. -/
private noncomputable def prodCoord (z₁ : Fin n₁ → Γ(V₁, ⊤)) (z₂ : Fin n₂ → Γ(V₂, ⊤)) :
    Fin (n₁ + n₂) → Γ(pullback t₁ t₂, ⊤) :=
  Fin.append (fun i => (pullback.fst t₁ t₂).appTop (z₁ i))
    (fun i => (pullback.snd t₁ t₂).appTop (z₂ i))

private lemma prodCoord_castAdd (z₁ : Fin n₁ → Γ(V₁, ⊤)) (z₂ : Fin n₂ → Γ(V₂, ⊤)) (i : Fin n₁) :
    prodCoord t₁ t₂ z₁ z₂ (Fin.castAdd n₂ i) = (pullback.fst t₁ t₂).appTop (z₁ i) := by
  simp [prodCoord]

private lemma prodCoord_natAdd (z₁ : Fin n₁ → Γ(V₁, ⊤)) (z₂ : Fin n₂ → Γ(V₂, ⊤)) (i : Fin n₂) :
    prodCoord t₁ t₂ z₁ z₂ (Fin.natAdd n₁ i) = (pullback.snd t₁ t₂).appTop (z₂ i) := by
  simp [prodCoord]

private lemma prod_prodCoord (z₁ : Fin n₁ → Γ(V₁, ⊤)) (z₂ : Fin n₂ → Γ(V₂, ⊤)) :
    ∏ j, prodCoord t₁ t₂ z₁ z₂ j =
      (pullback.fst t₁ t₂).appTop (∏ j, z₁ j) * (pullback.snd t₁ t₂).appTop (∏ j, z₂ j) := by
  rw [Fin.prod_univ_add, map_prod, map_prod]
  simp only [prodCoord_castAdd, prodCoord_natAdd]

private lemma mem_basicOpen_appTop {X Y : Scheme.{u}} (g : X ⟶ Y) (r : Γ(Y, ⊤)) (x : X) :
    x ∈ X.basicOpen (g.appTop r) ↔ g.base x ∈ Y.basicOpen r := by
  have := Scheme.preimage_basicOpen g r
  have h2 : x ∈ g ⁻¹ᵁ Y.basicOpen r ↔ g.base x ∈ Y.basicOpen r := Iff.rfl
  rw [this] at h2
  exact h2

private lemma preimage_zeroLocus_singleton {X Y : Scheme.{u}} (g : X ⟶ Y) (r : Γ(Y, ⊤)) :
    g.base ⁻¹' Y.zeroLocus {r} = X.zeroLocus {g.appTop r} := by
  rw [Scheme.preimage_zeroLocus, Set.image_singleton]
  rfl

private lemma zeroLocus_singleton_mul {X : Scheme.{u}} (a b : Γ(X, ⊤)) :
    X.zeroLocus {a * b} = X.zeroLocus {a} ∪ X.zeroLocus {b} := by
  rw [Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton,
    Scheme.basicOpen_mul]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe, TopologicalSpace.Opens.coe_inf,
    Set.mem_inter_iff, not_and_or]

/-- The union of the preimages of `V(a₁)` and `V(a₂)` in `V₁ ×_S V₂` is
`V(a₁ ∘ pr₁ · a₂ ∘ pr₂)`. -/
private lemma preimage_zeroLocus_prod (a₁ : Γ(V₁, ⊤)) (a₂ : Γ(V₂, ⊤)) :
    (pullback.fst t₁ t₂).base ⁻¹' V₁.zeroLocus {a₁} ∪ (pullback.snd t₁ t₂).base ⁻¹'
        V₂.zeroLocus {a₂} =
      (pullback t₁ t₂).zeroLocus
        {(pullback.fst t₁ t₂).appTop a₁ * (pullback.snd t₁ t₂).appTop a₂} := by
  rw [zeroLocus_singleton_mul, preimage_zeroLocus_singleton, preimage_zeroLocus_singleton]

private lemma mem_zeroLocus_prodCoord (z₁ : Fin n₁ → Γ(V₁, ⊤)) (z₂ : Fin n₂ → Γ(V₂, ⊤))
    (y : ↥(pullback t₁ t₂)) (h₁ : (pullback.fst t₁ t₂).base y ∈ V₁.zeroLocus (Set.range z₁))
    (h₂ : (pullback.snd t₁ t₂).base y ∈ V₂.zeroLocus (Set.range z₂)) :
    y ∈ (pullback t₁ t₂).zeroLocus (Set.range (prodCoord t₁ t₂ z₁ z₂)) := by
  rw [Scheme.mem_zeroLocus_iff] at h₁ h₂ ⊢
  rintro _ ⟨j, rfl⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [prodCoord_castAdd, mem_basicOpen_appTop]
    exact h₁ _ ⟨i, rfl⟩
  · rw [prodCoord_natAdd, mem_basicOpen_appTop]
    exact h₂ _ ⟨i, rfl⟩

end ProdCoords

section IdealSheafAffine

private lemma ideal_top_ofIdealTop {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩ = I := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

private lemma le_iff_ideal_top {X : Scheme.{u}} [IsAffine X] (I L : X.IdealSheafData) :
    I ≤ L ↔ I.ideal ⟨⊤, isAffineOpen_top X⟩ ≤ L.ideal ⟨⊤, isAffineOpen_top X⟩ := by
  have := map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := X)) (a := I) (b := L)
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_apply] at this
  exact this.symm

private lemma ker_ideal_top {Z Y : Scheme.{u}} [IsAffine Y] (h : Z ⟶ Y) [QuasiCompact h] :
    h.ker.ideal ⟨⊤, isAffineOpen_top Y⟩ = RingHom.ker h.appTop.hom := by
  rw [Scheme.Hom.ker_apply]
  rfl

/-- The scheme-theoretic preimage of the closed subscheme `V(a)` of an affine scheme under a
morphism of affine schemes `g` is `V(g^# a)`. -/
private lemma comap_ofIdealTop_span {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (g : X ⟶ Y)
    (a : Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap g =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {g.appTop a}) := by
  set J := Scheme.IdealSheafData.ofIdealTop (Ideal.span {a}) with hJ
  set K := Scheme.IdealSheafData.ofIdealTop (Ideal.span {g.appTop a}) with hK
  have hJtop : J.ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.span {a} := ideal_top_ofIdealTop _
  have hKtop : K.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {g.appTop a} :=
    ideal_top_ofIdealTop _
  have haJ : J.subschemeι.appTop a = 0 := by
    have : a ∈ J.subschemeι.ker.ideal ⟨⊤, isAffineOpen_top Y⟩ := by
      rw [Scheme.IdealSheafData.ker_subschemeι, hJtop]; exact Ideal.mem_span_singleton_self a
    rw [ker_ideal_top] at this
    exact this
  have hgK : K.subschemeι.appTop (g.appTop a) = 0 := by
    have : g.appTop a ∈ K.subschemeι.ker.ideal ⟨⊤, isAffineOpen_top X⟩ := by
      rw [Scheme.IdealSheafData.ker_subschemeι, hKtop]; exact Ideal.mem_span_singleton_self _
    rw [ker_ideal_top] at this
    exact this
  apply le_antisymm
  · have h1 : J ≤ K.map g := by
      rw [le_iff_ideal_top, hJtop, Ideal.span_le, Set.singleton_subset_iff]
      show a ∈ ((K.subschemeι ≫ g).ker.ideal ⟨⊤, isAffineOpen_top Y⟩ : Set _)
      rw [SetLike.mem_coe, ker_ideal_top, RingHom.mem_ker, Scheme.Hom.comp_appTop]
      exact hgK
    exact (Scheme.IdealSheafData.comap_mono g h1).trans (Scheme.IdealSheafData.comap_map_le K g)
  · rw [le_iff_ideal_top, hKtop, Ideal.span_le, Set.singleton_subset_iff]
    show g.appTop a ∈ (((pullback.fst g J.subschemeι).ker).ideal
      ⟨⊤, isAffineOpen_top X⟩ : Set _)
    rw [SetLike.mem_coe, ker_ideal_top, RingHom.mem_ker]
    rw [← comp_appTop_apply, pullback.condition, comp_appTop_apply, haJ, map_zero]

end IdealSheafAffine

section ProdChart

variable {k : Type u} [Field k] {B₁ B₂ : Scheme.{u}} {s₁ : B₁ ⟶ Spec (.of k)}
  {s₂ : B₂ ⟶ Spec (.of k)} {D₁ : Divisor B₁} {D₂ : Divisor B₂}
  {E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor (pullback s₁ s₂)}
  {E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor (pullback s₁ s₂)}
  (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
  (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂))

include hE₁ in
private lemma support_prodComponent_left {E : Mori.PrimeDivisor B₁} (hE : E ∈ D₁.support) :
    (E₁ E).support = (pullback.fst s₁ s₂).base ⁻¹' E.support := by
  unfold AlgebraicGeometry.PrimeDivisor.support
  rw [hE₁ E hE, Scheme.IdealSheafData.support_comap]
  rfl

include hE₂ in
private lemma support_prodComponent_right {E : Mori.PrimeDivisor B₂} (hE : E ∈ D₂.support) :
    (E₂ E).support = (pullback.snd s₁ s₂).base ⁻¹' E.support := by
  unfold AlgebraicGeometry.PrimeDivisor.support
  rw [hE₂ E hE, Scheme.IdealSheafData.support_comap]
  rfl

include hE₁ hE₂ in
/-- The support of the product divisor is the union of the preimages of the supports. -/
private lemma mem_supp_prodDivisor_iff' (x : ↥(pullback s₁ s₂)) :
    x ∈ (prodDivisor D₁ D₂ E₁ E₂).supp ↔
      (pullback.fst s₁ s₂).base x ∈ D₁.supp ∨ (pullback.snd s₁ s₂).base x ∈ D₂.supp := by
  rw [mem_supp_prodDivisor_iff]
  constructor
  · rintro (⟨E, hE, hx⟩ | ⟨E, hE, hx⟩)
    · rw [support_prodComponent_left hE₁ hE] at hx
      exact Or.inl (Mori.DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, Finsupp.mem_support_iff.mp hE, hx⟩)
    · rw [support_prodComponent_right hE₂ hE] at hx
      exact Or.inr (Mori.DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, Finsupp.mem_support_iff.mp hE, hx⟩)
  · rintro (h | h)
    · obtain ⟨E, hE, hx⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp h
      exact Or.inl ⟨E, Finsupp.mem_support_iff.mpr hE,
        by rw [support_prodComponent_left hE₁ (Finsupp.mem_support_iff.mpr hE)]; exact hx⟩
    · obtain ⟨E, hE, hx⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp h
      exact Or.inr ⟨E, Finsupp.mem_support_iff.mpr hE,
        by rw [support_prodComponent_right hE₂ (Finsupp.mem_support_iff.mpr hE)]; exact hx⟩

end ProdChart

section ProdSNC

variable {k : Type u} [Field k] {B₁ B₂ : Scheme.{u}} {s₁ : B₁ ⟶ Spec (.of k)}
  {s₂ : B₂ ⟶ Spec (.of k)} {V₁ V₂ : Scheme.{u}} (q₁ : V₁ ⟶ B₁) (q₂ : V₂ ⟶ B₂)

/-- The morphism `q₁ × q₂ : V₁ ×_k V₂ ⟶ B₁ ×_k B₂`. -/
private noncomputable def prodQ : pullback (q₁ ≫ s₁) (q₂ ≫ s₂) ⟶ pullback s₁ s₂ :=
  pullback.map (q₁ ≫ s₁) (q₂ ≫ s₂) s₁ s₂ q₁ q₂ (𝟙 _) (by simp) (by simp)

private lemma prodQ_fst : prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂ ≫ pullback.fst s₁ s₂ =
    pullback.fst _ _ ≫ q₁ := by
  simp [prodQ]

private lemma prodQ_snd : prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂ ≫ pullback.snd s₁ s₂ =
    pullback.snd _ _ ≫ q₂ := by
  simp [prodQ]

private lemma prodQ_struct : prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂ ≫ pullback.fst s₁ s₂ ≫ s₁ =
    pullback.fst _ _ ≫ q₁ ≫ s₁ := by
  rw [← Category.assoc, prodQ_fst, Category.assoc]

variable (s₁ s₂) {n₁ n₂ : ℕ} (z₁ : Fin n₁ → Γ(V₁, ⊤)) (z₂ : Fin n₂ → Γ(V₂, ⊤))

private lemma prodQ_homOfVector :
    pullback.map (q₁ ≫ s₁) (q₂ ≫ s₂) (𝔸(ULift.{u} (Fin n₁); Spec (.of k)) ↘ Spec (.of k))
        (𝔸(ULift.{u} (Fin n₂); Spec (.of k)) ↘ Spec (.of k))
        (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down)
        (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down) (𝟙 _)
        (by simp) (by simp) ≫ affineSpaceProdHom (affineEquiv n₁ n₂) =
      AffineSpace.homOfVector (prodQ q₁ q₂ ≫ pullback.fst s₁ s₂ ≫ s₁)
        fun j : ULift.{u} (Fin (n₁ + n₂)) => prodCoord (q₁ ≫ s₁) (q₂ ≫ s₂) z₁ z₂ j.down := by
  rw [map_affineSpaceProdHom (affineEquiv n₁ n₂) _ _ _ _ (AffineSpace.homOfVector_over _ _)
    (AffineSpace.homOfVector_over _ _), prodQ_struct]
  congr 1
  funext j
  obtain ⟨(a | b), rfl⟩ := (affineEquiv n₁ n₂).surjective j
  · rw [Equiv.symm_apply_apply, Sum.elim_inl, affineEquiv_inl, AffineSpace.homOfVector_appTop_coord,
      prodCoord_castAdd]
  · rw [Equiv.symm_apply_apply, Sum.elim_inr, affineEquiv_inr, AffineSpace.homOfVector_appTop_coord,
      prodCoord_natAdd]

end ProdSNC

section ProdLabel

variable {k : Type u} [Field k] {B₁ B₂ : Scheme.{u}} {s₁ : B₁ ⟶ Spec (.of k)}
  {s₂ : B₂ ⟶ Spec (.of k)} {D₁ : Divisor B₁} {D₂ : Divisor B₂}
  {E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor (pullback s₁ s₂)}
  {E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor (pullback s₁ s₂)}

/-- The labelling of the product snc chart. -/
private noncomputable def prodLabel
    (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
    (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂))
    {b : ↥(pullback s₁ s₂)} {b₁ : B₁} {b₂ : B₂} (hb₁ : (pullback.fst s₁ s₂).base b = b₁)
    (hb₂ : (pullback.snd s₁ s₂).base b = b₂) {n₁ n₂ : ℕ}
    (i₁ : Fin n₁ → {E : Mori.PrimeDivisor B₁ // E ∈ D₁.support ∧ b₁ ∈ E.support})
    (i₂ : Fin n₂ → {E : Mori.PrimeDivisor B₂ // E ∈ D₂.support ∧ b₂ ∈ E.support}) :
    Fin (n₁ + n₂) → {E : Mori.PrimeDivisor (pullback s₁ s₂) //
      E ∈ (prodDivisor D₁ D₂ E₁ E₂).support ∧ b ∈ E.support} :=
  Fin.append
    (fun j => ⟨E₁ (i₁ j).1, prodDivisor_mem_support_left D₁ D₂ E₁ E₂ (i₁ j).2.1, by
      have := support_prodComponent_left hE₁ (i₁ j).2.1
      show b ∈ (E₁ (i₁ j).1).support
      rw [this, Set.mem_preimage, hb₁]
      exact (i₁ j).2.2⟩)
    (fun j => ⟨E₂ (i₂ j).1, prodDivisor_mem_support_right D₁ D₂ E₁ E₂ (i₂ j).2.1, by
      have := support_prodComponent_right hE₂ (i₂ j).2.1
      show b ∈ (E₂ (i₂ j).1).support
      rw [this, Set.mem_preimage, hb₂]
      exact (i₂ j).2.2⟩)

private lemma prodLabel_castAdd
    (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
    (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂))
    {b : ↥(pullback s₁ s₂)} {b₁ : B₁} {b₂ : B₂} (hb₁ : (pullback.fst s₁ s₂).base b = b₁)
    (hb₂ : (pullback.snd s₁ s₂).base b = b₂) {n₁ n₂ : ℕ}
    (i₁ : Fin n₁ → {E : Mori.PrimeDivisor B₁ // E ∈ D₁.support ∧ b₁ ∈ E.support})
    (i₂ : Fin n₂ → {E : Mori.PrimeDivisor B₂ // E ∈ D₂.support ∧ b₂ ∈ E.support}) (j : Fin n₁) :
    (prodLabel hE₁ hE₂ hb₁ hb₂ i₁ i₂ (Fin.castAdd n₂ j)).1 = E₁ (i₁ j).1 := by
  simp [prodLabel]

private lemma prodLabel_natAdd
    (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
    (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂))
    {b : ↥(pullback s₁ s₂)} {b₁ : B₁} {b₂ : B₂} (hb₁ : (pullback.fst s₁ s₂).base b = b₁)
    (hb₂ : (pullback.snd s₁ s₂).base b = b₂) {n₁ n₂ : ℕ}
    (i₁ : Fin n₁ → {E : Mori.PrimeDivisor B₁ // E ∈ D₁.support ∧ b₁ ∈ E.support})
    (i₂ : Fin n₂ → {E : Mori.PrimeDivisor B₂ // E ∈ D₂.support ∧ b₂ ∈ E.support}) (j : Fin n₂) :
    (prodLabel hE₁ hE₂ hb₁ hb₂ i₁ i₂ (Fin.natAdd n₁ j)).1 = E₂ (i₂ j).1 := by
  simp [prodLabel]

end ProdLabel

section ProdSNCChart

variable {k : Type u} [Field k] [IsAlgClosed k] {B₁ B₂ : Scheme.{u}} {s₁ : B₁ ⟶ Spec (.of k)}
  {s₂ : B₂ ⟶ Spec (.of k)} {D₁ : Divisor B₁} {D₂ : Divisor B₂}
  {E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor (pullback s₁ s₂)}
  {E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor (pullback s₁ s₂)}

/-- The product of two snc charts is an snc chart of the product snc pair. -/
private lemma isSNCChart_prod
    (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
    (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂))
    (hred : ∀ T, prodDivisor D₁ D₂ E₁ E₂ T = 0 ∨ prodDivisor D₁ D₂ E₁ E₂ T = 1)
    {V₁ V₂ : Scheme.{u}} {q₁ : V₁ ⟶ B₁} {q₂ : V₂ ⟶ B₂} {b₁' : V₁} {b₂' : V₂} {n₁ n₂ : ℕ}
    {z₁ : Fin n₁ → Γ(V₁, ⊤)} {z₂ : Fin n₂ → Γ(V₂, ⊤)}
    {b : ↥(pullback s₁ s₂)} {b₁ : B₁} {b₂ : B₂} (hb₁ : (pullback.fst s₁ s₂).base b = b₁)
    (hb₂ : (pullback.snd s₁ s₂).base b = b₂)
    {i₁ : Fin n₁ → {E : Mori.PrimeDivisor B₁ // E ∈ D₁.support ∧ b₁ ∈ E.support}}
    {i₂ : Fin n₂ → {E : Mori.PrimeDivisor B₂ // E ∈ D₂.support ∧ b₂ ∈ E.support}}
    (c₁ : IsSNCChart s₁ D₁ b₁ q₁ b₁' z₁ i₁) (c₂ : IsSNCChart s₂ D₂ b₂ q₂ b₂' z₂ i₂)
    (b' : ↥(pullback (q₁ ≫ s₁) (q₂ ≫ s₂)))
    (hb'₁ : (pullback.fst (q₁ ≫ s₁) (q₂ ≫ s₂)).base b' = b₁')
    (hb'₂ : (pullback.snd (q₁ ≫ s₁) (q₂ ≫ s₂)).base b' = b₂')
    (hqb : (prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂).base b' = b) :
    IsSNCChart (pullback.fst s₁ s₂ ≫ s₁) (prodDivisor D₁ D₂ E₁ E₂) b
      (prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂) b' (prodCoord (q₁ ≫ s₁) (q₂ ≫ s₂) z₁ z₂)
      (prodLabel hE₁ hE₂ hb₁ hb₂ i₁ i₂) := by
  haveI := c₁.isAffine
  haveI := c₂.isAffine
  haveI := c₁.etale
  haveI := c₂.etale
  haveI := c₁.isVariety
  haveI := c₂.isVariety
  refine ⟨inferInstance, ?_, ?_, hqb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prodQ_struct]
    exact isVariety_pullback_of_isAlgClosed k (q₁ ≫ s₁) (q₂ ≫ s₂)
  · exact MorphismProperty.pullbackMap (P := @Etale) c₁.etale c₂.etale rfl rfl
  · rw [← prodQ_homOfVector s₁ s₂ q₁ q₂ z₁ z₂]
    have hm := MorphismProperty.pullbackMap (P := @Smooth) c₁.smooth c₂.smooth
      (AffineSpace.homOfVector_over _ _).symm (AffineSpace.homOfVector_over _ _).symm
    haveI := hm
    infer_instance
  · exact mem_zeroLocus_prodCoord _ _ z₁ z₂ b' (hb'₁ ▸ c₁.mem_zeroLocus) (hb'₂ ▸ c₂.mem_zeroLocus)
  · intro j j' h
    have h' := congrArg Subtype.val h
    clear h
    induction j using Fin.addCases with
    | left a =>
      induction j' using Fin.addCases with
      | left a' =>
        rw [prodLabel_castAdd, prodLabel_castAdd] at h'
        have h1 := prodDivisor_left_injOn D₁ D₂ E₁ E₂ hred (i₁ a).2.1 (i₁ a').2.1 h'
        exact congrArg _ (c₁.injective (Subtype.ext h1))
      | right a' =>
        rw [prodLabel_castAdd, prodLabel_natAdd] at h'
        exact absurd h' (prodDivisor_left_ne_right D₁ D₂ E₁ E₂ hred (i₁ a).2.1 (i₂ a').2.1)
    | right a =>
      induction j' using Fin.addCases with
      | left a' =>
        rw [prodLabel_natAdd, prodLabel_castAdd] at h'
        exact absurd h'.symm (prodDivisor_left_ne_right D₁ D₂ E₁ E₂ hred (i₁ a').2.1 (i₂ a).2.1)
      | right a' =>
        rw [prodLabel_natAdd, prodLabel_natAdd] at h'
        have h1 := prodDivisor_right_injOn D₁ D₂ E₁ E₂ hred (i₂ a).2.1 (i₂ a').2.1 h'
        exact congrArg _ (c₂.injective (Subtype.ext h1))
  · intro j
    induction j using Fin.addCases with
    | left a =>
      rw [prodLabel_castAdd, hE₁ _ (i₁ a).2.1, prodCoord_castAdd,
        ← Scheme.IdealSheafData.comap_comp, prodQ_fst, Scheme.IdealSheafData.comap_comp,
        c₁.comap_idealSheaf a]
      exact comap_ofIdealTop_span _ _
    | right a =>
      rw [prodLabel_natAdd, hE₂ _ (i₂ a).2.1, prodCoord_natAdd,
        ← Scheme.IdealSheafData.comap_comp, prodQ_snd, Scheme.IdealSheafData.comap_comp,
        c₂.comap_idealSheaf a]
      exact comap_ofIdealTop_span _ _
  · have hfst : ∀ y, (pullback.fst s₁ s₂).base ((prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂).base y) =
        q₁.base ((pullback.fst (q₁ ≫ s₁) (q₂ ≫ s₂)).base y) := fun y =>
      congrArg (fun φ => φ.base y) (prodQ_fst (s₁ := s₁) (s₂ := s₂) q₁ q₂)
    have hsnd : ∀ y, (pullback.snd s₁ s₂).base ((prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂).base y) =
        q₂.base ((pullback.snd (q₁ ≫ s₁) (q₂ ≫ s₂)).base y) := fun y =>
      congrArg (fun φ => φ.base y) (prodQ_snd (s₁ := s₁) (s₂ := s₂) q₁ q₂)
    rw [prod_prodCoord, ← preimage_zeroLocus_prod, ← c₁.preimage_supp, ← c₂.preimage_supp]
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_union]
    rw [mem_supp_prodDivisor_iff' hE₁ hE₂, hfst, hsnd]

end ProdSNCChart

section MonoidAlgebraCongr

open TensorProduct

variable {k M M' : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid M']

private lemma domCongr_mem_supportedSubalgebra (E : M ≃+ M') {S : AddSubmonoid M}
    {S' : AddSubmonoid M'} (h : ∀ m ∈ S, E m ∈ S') {x : AddMonoidAlgebra k M}
    (hx : x ∈ supportedSubalgebra k S) :
    AddMonoidAlgebra.domCongr k k E x ∈ supportedSubalgebra k S' := by
  have hx' : x ∈ AddMonoidAlgebra.supported k k (S : Set M) := hx
  rw [AddMonoidAlgebra.supported_eq_span_single] at hx'
  show _ ∈ AddMonoidAlgebra.supported k k (S' : Set M')
  rw [AddMonoidAlgebra.supported_eq_span_single]
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    rw [AddMonoidAlgebra.domCongr_single]
    exact Submodule.subset_span ⟨E m, h m hm, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- A bijection of monoids carrying `S` onto `S'` induces an isomorphism of the subalgebras
`k[S] ≃ k[S']` of the monoid algebras. -/
private noncomputable def supportedSubalgebraCongr (E : M ≃+ M') {S : AddSubmonoid M}
    {S' : AddSubmonoid M'} (h : ∀ m, E m ∈ S' ↔ m ∈ S) :
    supportedSubalgebra k S ≃ₐ[k] supportedSubalgebra k S' :=
  AlgEquiv.ofBijective
    (((AddMonoidAlgebra.domCongr k k E).toAlgHom.comp (supportedSubalgebra k S).val).codRestrict
      (supportedSubalgebra k S') fun x => domCongr_mem_supportedSubalgebra E
        (fun m hm => (h m).2 hm) x.2)
    (by
      refine ⟨fun x y hxy => Subtype.ext
        ((AddMonoidAlgebra.domCongr k k E).injective (congrArg Subtype.val hxy)), fun y => ?_⟩
      refine ⟨⟨(AddMonoidAlgebra.domCongr k k E).symm y.1,
        domCongr_mem_supportedSubalgebra E.symm (fun m' hm' => ?_) y.2⟩, ?_⟩
      · exact (h _).1 (by simpa using hm')
      · apply Subtype.ext
        show AddMonoidAlgebra.domCongr k k E (AddMonoidAlgebra.domCongr k k E.symm y.1) = y.1
        rw [← AddMonoidAlgebra.domCongr_symm]
        exact (AddMonoidAlgebra.domCongr k k E).apply_symm_apply _)

/-- The character `χ^m ∈ k[S]` of an element `m ∈ S`. -/
private noncomputable def chi (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (S : AddSubmonoid M) (m : M) (hm : m ∈ S) : supportedSubalgebra k S :=
  ⟨AddMonoidAlgebra.single m (1 : k), by
    classical
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)⟩

private lemma coe_chi (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]
    (S : AddSubmonoid M) (m : M) (hm : m ∈ S) :
    ((chi k S m hm : supportedSubalgebra k S) : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.single m (1 : k) := rfl

end MonoidAlgebraCongr

section ToricProd

open TensorProduct

private lemma pairing_id_prod {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    (m : Module.Dual ℤ (N₁ × N₂)) (u : ℝ ⊗[ℤ] (N₁ × N₂)) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _).flip u (1 ⊗ₜ m) =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _).flip
        (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).1 (1 ⊗ₜ (m ∘ₗ LinearMap.inl ℤ N₁ N₂)) +
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _).flip
        (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).2 (1 ⊗ₜ (m ∘ₗ LinearMap.inr ℤ N₁ N₂)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a n =>
    obtain ⟨n₁, n₂⟩ := n
    have : m (n₁, n₂) = m (n₁, 0) + m (0, n₂) := by
      rw [← map_add]; simp
    simp [Algebra.smul_def, this]
    ring
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, hx, hy]; ring

/-- `m` lies in the monoid of the product cone `σ₁ × σ₂` iff `m ∘ inl` and `m ∘ inr` lie in the
monoids of `σ₁` and `σ₂`. -/
private lemma mem_toricMonoid_prod_iff {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)) (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂))
    (m : Module.Dual ℤ (N₁ × N₂)) :
    m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
        (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂))) ↔
      m ∘ₗ LinearMap.inl ℤ N₁ N₂ ∈ toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁)) ∧
      m ∘ₗ LinearMap.inr ℤ N₁ N₂ ∈ toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _) (σ₂ : Set (ℝ ⊗[ℤ] N₂)) := by
  change (∀ u ∈ (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂))),
      0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _).flip u
          ((1:ℝ) ⊗ₜ m)) ↔
    (∀ u ∈ (σ₁ : Set _), 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _).flip u
        ((1:ℝ) ⊗ₜ (m ∘ₗ LinearMap.inl ℤ N₁ N₂))) ∧
    (∀ u ∈ (σ₂ : Set _), 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _).flip u
        ((1:ℝ) ⊗ₜ (m ∘ₗ LinearMap.inr ℤ N₁ N₂)))
  simp only [pairing_id_prod]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have := h ((TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂).symm (u, 0)) (by simp [hu])
      simpa using this
    · have := h ((TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂).symm (0, u)) (by simp [hu])
      simpa using this
  · rintro ⟨h1, h2⟩ u hu
    exact add_nonneg (h1 _ hu.1) (h2 _ hu.2)

/-- `k[P_{σ₁}] ⊗ k[P_{σ₂}] ≃ k[P_{σ₁ × σ₂}]` for the lattices `Module.Dual ℤ N₁`,
`Module.Dual ℤ N₂` and `Module.Dual ℤ (N₁ × N₂)`, sending `χ^{m₁} ⊗ χ^{m₂}` to `χ^{(m₁, m₂)}`. -/
private theorem exists_algEquiv_toric_prod (k : Type u) [Field k] {N₁ N₂ : Type}
    [AddCommGroup N₁] [AddCommGroup N₂] (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁))
    (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂)) :
    ∃ e : supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _)
          (σ₁ : Set (ℝ ⊗[ℤ] N₁))) ⊗[k]
        supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _)
          (σ₂ : Set (ℝ ⊗[ℤ] N₂))) ≃ₐ[k]
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
          (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂)))),
      ∀ (m₁ : Module.Dual ℤ N₁) (hm₁ : m₁ ∈ toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁)))
        (m₂ : Module.Dual ℤ N₂) (hm₂ : m₂ ∈ toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _) (σ₂ : Set (ℝ ⊗[ℤ] N₂))),
        ((e (chi k _ m₁ hm₁ ⊗ₜ[k] chi k _ m₂ hm₂) : supportedSubalgebra k _) :
            AddMonoidAlgebra k (Module.Dual ℤ (N₁ × N₂))) =
          AddMonoidAlgebra.single (Module.dualProdDualEquivDual ℤ N₁ N₂ (m₁, m₂)) (1 : k) := by
  obtain ⟨e₀, he₀⟩ := exists_algEquiv_tensorProduct_supportedSubalgebra_prodBaseChange (k := k)
    (R := ℤ) (𝕜 := ℝ) (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _)
    (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _) σ₁ σ₂
  have hS : ∀ m, (Module.dualProdDualEquivDual ℤ N₁ N₂).toAddEquiv m ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
      (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂))) ↔ m ∈ toricMonoid ℝ
      ((LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _).compl₁₂ (LinearMap.fst ℤ _ _)
        (LinearMap.fst ℤ N₁ N₂) +
       (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _).compl₁₂ (LinearMap.snd ℤ _ _)
        (LinearMap.snd ℤ N₁ N₂))
      (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂))) := by
    intro m
    rw [toricMonoid_prodBaseChange, AddSubmonoid.mem_prod, mem_toricMonoid_prod_iff]
    have h1 : (Module.dualProdDualEquivDual ℤ N₁ N₂).toAddEquiv m ∘ₗ LinearMap.inl ℤ N₁ N₂ =
        m.1 := by ext x; simp
    have h2 : (Module.dualProdDualEquivDual ℤ N₁ N₂).toAddEquiv m ∘ₗ LinearMap.inr ℤ N₁ N₂ =
        m.2 := by ext x; simp
    rw [h1, h2]
  refine ⟨e₀.trans (supportedSubalgebraCongr (k := k)
    (Module.dualProdDualEquivDual ℤ N₁ N₂).toAddEquiv hS), fun m₁ hm₁ m₂ hm₂ => ?_⟩
  have this : ((e₀ (chi k _ m₁ hm₁ ⊗ₜ[k] chi k _ m₂ hm₂) : supportedSubalgebra k _) :
      AddMonoidAlgebra k (Module.Dual ℤ N₁ × Module.Dual ℤ N₂)) =
      AddMonoidAlgebra.single (m₁, m₂) (1 : k) := he₀ m₁ hm₁ m₂ hm₂
  rw [AlgEquiv.trans_apply]
  show AddMonoidAlgebra.domCongr k k (Module.dualProdDualEquivDual ℤ N₁ N₂).toAddEquiv
    (e₀ (chi k _ m₁ hm₁ ⊗ₜ[k] chi k _ m₂ hm₂) : AddMonoidAlgebra k _) = _
  rw [this]
  exact AddMonoidAlgebra.domCongr_single (R := k) (A := k) _ _ _

end ToricProd

section ToricScheme

open TensorProduct

private lemma appTop_Spec_map_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (y : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv y) = (Scheme.ΓSpecIso S).inv (f y) := by
  have := Scheme.ΓSpecIso_inv_naturality f
  exact (ConcreteCategory.congr_hom this y).symm

/-- The pairing of `φ_ℝ u` with `m'` is the pairing of `u` with `φ^* m'`. -/
private lemma pairing_dualMap {N N' : Type} [AddCommGroup N] [AddCommGroup N'] (φ : N →ₗ[ℤ] N')
    (m' : Module.Dual ℤ N') (u : ℝ ⊗[ℤ] N) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] _).flip u (1 ⊗ₜ φ.dualMap m') =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] _).flip (φ.baseChange ℝ u)
        (1 ⊗ₜ m') := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a n => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma dualMap_proj_mem {N : Type} [AddCommGroup N] {n : ℕ}
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) (j : Fin n) :
    φ.dualMap (LinearMap.proj j) ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] _) (σ : Set (ℝ ⊗[ℤ] N)) := by
  intro u hu
  change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] _).flip u
    (1 ⊗ₜ φ.dualMap (LinearMap.proj j))
  rw [pairing_dualMap]
  exact hmaps hu j

/-- The morphism `X_σ ⟶ X_{ℝ^n_{≥0}} ≅ 𝔸^n` of a chart. -/
private noncomputable def toricToAffine (k : Type u) [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] _) (σ : Set (ℝ ⊗[ℤ] N)) ⟶
      𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩)

/-- The structure morphism `X_σ ⟶ Spec k`. -/
private noncomputable abbrev toricStruct (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] _) (σ : Set (ℝ ⊗[ℤ] N)) ⟶
      Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k _))

private lemma toricToAffine_over (k : Type u) [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ)) hmaps :
    toricToAffine k σ φ hmaps ≫ 𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k) =
      toricStruct k σ := by
  unfold toricToAffine toricStruct toricMorphism
  rw [Category.assoc, AffineSpace.homOfVector_over, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
  simp

private lemma toricToAffine_appTop_coord (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    {n : ℕ} (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ)) hmaps
    (j : ULift.{u} (Fin n)) :
    (toricToAffine k σ φ hmaps).appTop (AffineSpace.coord (Spec (.of k)) j) =
      (Scheme.ΓSpecIso _).inv
        (chi k _ (φ.dualMap (LinearMap.proj j.down)) (dualMap_proj_mem σ φ hmaps j.down)) := by
  unfold toricToAffine
  rw [comp_appTop_apply, AffineSpace.homOfVector_appTop_coord]
  unfold toricMorphism
  rw [appTop_Spec_map_ΓSpecIso_inv]
  congr 1
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.mapDomainAlgHom]

end ToricScheme

section ProdPhi

open TensorProduct

variable {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂] {n₁ n₂ : ℕ}

/-- The homomorphism `φ₁ ⊕ φ₂ : N₁ × N₂ → ℤ^{n₁ + n₂}`. -/
private noncomputable def prodPhi (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)) (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ)) :
    N₁ × N₂ →ₗ[ℤ] (Fin (n₁ + n₂) → ℤ) :=
  (LinearEquiv.funCongrLeft ℤ ℤ (finSumFinEquiv (m := n₁) (n := n₂)).symm).toLinearMap ∘ₗ
    ((LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) ℤ ℤ).symm.toLinearMap ∘ₗ
      φ₁.prodMap φ₂)

private lemma prodPhi_apply_castAdd (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)) (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ))
    (a : N₁) (b : N₂) (i : Fin n₁) :
    prodPhi φ₁ φ₂ (a, b) (Fin.castAdd n₂ i) = φ₁ a i := by
  simp [prodPhi, LinearEquiv.funCongrLeft]

private lemma prodPhi_apply_natAdd (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)) (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ))
    (a : N₁) (b : N₂) (i : Fin n₂) :
    prodPhi φ₁ φ₂ (a, b) (Fin.natAdd n₁ i) = φ₂ b i := by
  simp [prodPhi, LinearEquiv.funCongrLeft]

private lemma prodPhi_dualMap_castAdd (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ))
    (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ)) (i : Fin n₁) :
    (prodPhi φ₁ φ₂).dualMap (LinearMap.proj (Fin.castAdd n₂ i)) =
      Module.dualProdDualEquivDual ℤ N₁ N₂ (φ₁.dualMap (LinearMap.proj i), 0) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, b⟩ := x
  simp [prodPhi_apply_castAdd]

private lemma prodPhi_dualMap_natAdd (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ))
    (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ)) (i : Fin n₂) :
    (prodPhi φ₁ φ₂).dualMap (LinearMap.proj (Fin.natAdd n₁ i)) =
      Module.dualProdDualEquivDual ℤ N₁ N₂ (0, φ₂.dualMap (LinearMap.proj i)) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, b⟩ := x
  simp [prodPhi_apply_natAdd]

private lemma prodPhi_mapsTo (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁))
    (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂))
    (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)) (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ))
    (h₁ : Set.MapsTo (φ₁.baseChange ℝ) (σ₁ : Set (ℝ ⊗[ℤ] N₁))
      {u | ∀ j : Fin n₁, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n₁ → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n₁ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (h₂ : Set.MapsTo (φ₂.baseChange ℝ) (σ₂ : Set (ℝ ⊗[ℤ] N₂))
      {u | ∀ j : Fin n₂, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n₂ → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n₂ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    Set.MapsTo ((prodPhi φ₁ φ₂).baseChange ℝ)
      ((PointedCone.prodBaseChange σ₁ σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N₁ × N₂))) :
        Set (ℝ ⊗[ℤ] (N₁ × N₂)))
      {u | ∀ j : Fin (n₁ + n₂), 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin (n₁ + n₂) → ℤ) →ₗ[ℤ]
          Module.Dual ℤ (Fin (n₁ + n₂) → ℤ)).flip u (1 ⊗ₜ LinearMap.proj j)} := by
  intro u hu j
  have hmem : ∀ j, (prodPhi φ₁ φ₂).dualMap (LinearMap.proj j) ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
      (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂))) := by
    intro j
    rw [mem_toricMonoid_prod_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have e1 : (prodPhi φ₁ φ₂).dualMap (LinearMap.proj (Fin.castAdd n₂ i)) ∘ₗ
          LinearMap.inl ℤ N₁ N₂ = φ₁.dualMap (LinearMap.proj i) := by
        rw [prodPhi_dualMap_castAdd]; ext x; simp
      have e2 : (prodPhi φ₁ φ₂).dualMap (LinearMap.proj (Fin.castAdd n₂ i)) ∘ₗ
          LinearMap.inr ℤ N₁ N₂ = 0 := by
        rw [prodPhi_dualMap_castAdd]; ext x; simp
      rw [e1, e2]
      exact ⟨dualMap_proj_mem σ₁ φ₁ h₁ i, zero_mem _⟩
    · have e1 : (prodPhi φ₁ φ₂).dualMap (LinearMap.proj (Fin.natAdd n₁ i)) ∘ₗ
          LinearMap.inl ℤ N₁ N₂ = 0 := by
        rw [prodPhi_dualMap_natAdd]; ext x; simp
      have e2 : (prodPhi φ₁ φ₂).dualMap (LinearMap.proj (Fin.natAdd n₁ i)) ∘ₗ
          LinearMap.inr ℤ N₁ N₂ = φ₂.dualMap (LinearMap.proj i) := by
        rw [prodPhi_dualMap_natAdd]; ext x; simp
      rw [e1, e2]
      exact ⟨zero_mem _, dualMap_proj_mem σ₂ φ₂ h₂ i⟩
  have := hmem j hu
  change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _).flip u
    (1 ⊗ₜ (prodPhi φ₁ φ₂).dualMap (LinearMap.proj j)) at this
  rwa [pairing_dualMap] at this

end ProdPhi

section SpecTensor

open TensorProduct

variable {k : Type u} [CommRing k] {R₁ R₂ R : Type u} [CommRing R₁] [CommRing R₂] [CommRing R]
  [Algebra k R₁] [Algebra k R₂] [Algebra k R]

/-- The isomorphism `Spec R ⟶ Spec R₁ ×_{Spec k} Spec R₂` induced by `R₁ ⊗[k] R₂ ≃ₐ[k] R`. -/
private noncomputable def specTensorHom (e : R₁ ⊗[k] R₂ ≃ₐ[k] R) :
    Spec (.of R) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k R₁)))
      (Spec.map (CommRingCat.ofHom (algebraMap k R₂))) :=
  Spec.map (CommRingCat.ofHom (e : R₁ ⊗[k] R₂ →+* R)) ≫ (pullbackSpecIso k R₁ R₂).inv

private lemma specTensorHom_fst_appTop (e : R₁ ⊗[k] R₂ ≃ₐ[k] R) (y : R₁) :
    (specTensorHom e ≫ pullback.fst _ _).appTop ((Scheme.ΓSpecIso (.of R₁)).inv y) =
      (Scheme.ΓSpecIso (.of R)).inv (e (y ⊗ₜ[k] 1)) := by
  unfold specTensorHom
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  exact appTop_Spec_map_ΓSpecIso_inv _ _

private lemma specTensorHom_snd_appTop (e : R₁ ⊗[k] R₂ ≃ₐ[k] R) (y : R₂) :
    (specTensorHom e ≫ pullback.snd _ _).appTop ((Scheme.ΓSpecIso (.of R₂)).inv y) =
      (Scheme.ΓSpecIso (.of R)).inv (e (1 ⊗ₜ[k] y)) := by
  unfold specTensorHom
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  exact appTop_Spec_map_ΓSpecIso_inv _ _

private lemma specTensorHom_appTop_fst (e : R₁ ⊗[k] R₂ ≃ₐ[k] R) (y : R₁) :
    (specTensorHom e).appTop ((pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap k R₂)))).appTop
      ((Scheme.ΓSpecIso (.of R₁)).inv y)) =
      (Scheme.ΓSpecIso (.of R)).inv (e (y ⊗ₜ[k] 1)) := by
  rw [← comp_appTop_apply]
  exact specTensorHom_fst_appTop e y

private lemma specTensorHom_appTop_snd (e : R₁ ⊗[k] R₂ ≃ₐ[k] R) (y : R₂) :
    (specTensorHom e).appTop ((pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k R₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap k R₂)))).appTop
      ((Scheme.ΓSpecIso (.of R₂)).inv y)) =
      (Scheme.ΓSpecIso (.of R)).inv (e (1 ⊗ₜ[k] y)) := by
  rw [← comp_appTop_apply]
  exact specTensorHom_snd_appTop e y

private lemma specTensorHom_fst_struct (e : R₁ ⊗[k] R₂ ≃ₐ[k] R) :
    specTensorHom e ≫ pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  unfold specTensorHom
  rw [Category.assoc, pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
  have : (algebraMap k R₁) c ⊗ₜ[k] (1 : R₂) = algebraMap k (R₁ ⊗[k] R₂) c := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change e ((algebraMap k R₁) c ⊗ₜ[k] (1 : R₂)) = _
  rw [this, AlgEquiv.commutes]

private instance isIso_specTensorHom (e : R₁ ⊗[k] R₂ ≃ₐ[k] R) : IsIso (specTensorHom e) := by
  have : IsIso (CommRingCat.ofHom (e : R₁ ⊗[k] R₂ →+* R)) :=
    (RingEquiv.toCommRingCatIso (e : R₁ ⊗[k] R₂ ≃+* R)).isIso_hom
  unfold specTensorHom
  infer_instance

end SpecTensor

section ProdCompat

open TensorProduct

private lemma pullbackMap_appTop_fst {T₁ T₂ B₁ B₂ S : Scheme.{u}} (t₁ : T₁ ⟶ S) (t₂ : T₂ ⟶ S)
    (b₁ : B₁ ⟶ S) (b₂ : B₂ ⟶ S) (a₁ : T₁ ⟶ B₁) (a₂ : T₂ ⟶ B₂) (h₁ h₂)
    (y : Γ(B₁, ⊤)) :
    (pullback.map t₁ t₂ b₁ b₂ a₁ a₂ (𝟙 S) h₁ h₂).appTop ((pullback.fst b₁ b₂).appTop y) =
      (pullback.fst t₁ t₂).appTop (a₁.appTop y) := by
  rw [← comp_appTop_apply, pullback.lift_fst, comp_appTop_apply]

private lemma pullbackMap_appTop_snd {T₁ T₂ B₁ B₂ S : Scheme.{u}} (t₁ : T₁ ⟶ S) (t₂ : T₂ ⟶ S)
    (b₁ : B₁ ⟶ S) (b₂ : B₂ ⟶ S) (a₁ : T₁ ⟶ B₁) (a₂ : T₂ ⟶ B₂) (h₁ h₂)
    (y : Γ(B₂, ⊤)) :
    (pullback.map t₁ t₂ b₁ b₂ a₁ a₂ (𝟙 S) h₁ h₂).appTop ((pullback.snd b₁ b₂).appTop y) =
      (pullback.snd t₁ t₂).appTop (a₂.appTop y) := by
  rw [← comp_appTop_apply, pullback.lift_snd, comp_appTop_apply]

variable (k : Type u) [Field k] {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
  {n₁ n₂ : ℕ}

set_option maxHeartbeats 800000 in
private lemma prod_toricToAffine (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁))
    (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂))
    (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)) (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ)) h₁ h₂
    (e : supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _)
          (σ₁ : Set (ℝ ⊗[ℤ] N₁))) ⊗[k]
        supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _)
          (σ₂ : Set (ℝ ⊗[ℤ] N₂))) ≃ₐ[k]
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
          (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂)))))
    (he : ∀ (m₁ : Module.Dual ℤ N₁) (hm₁ : m₁ ∈ toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁)))
        (m₂ : Module.Dual ℤ N₂) (hm₂ : m₂ ∈ toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _) (σ₂ : Set (ℝ ⊗[ℤ] N₂))),
        ((e (chi k _ m₁ hm₁ ⊗ₜ[k] chi k _ m₂ hm₂) : supportedSubalgebra k _) :
            AddMonoidAlgebra k (Module.Dual ℤ (N₁ × N₂))) =
          AddMonoidAlgebra.single (Module.dualProdDualEquivDual ℤ N₁ N₂ (m₁, m₂)) (1 : k)) :
    specTensorHom e ≫ pullback.map (toricStruct k σ₁) (toricStruct k σ₂)
        (𝔸(ULift.{u} (Fin n₁); Spec (.of k)) ↘ Spec (.of k))
        (𝔸(ULift.{u} (Fin n₂); Spec (.of k)) ↘ Spec (.of k))
        (toricToAffine k σ₁ φ₁ h₁) (toricToAffine k σ₂ φ₂ h₂) (𝟙 _)
        (by rw [Category.comp_id, toricToAffine_over]) (by rw [Category.comp_id, toricToAffine_over])
      ≫ affineSpaceProdHom (affineEquiv n₁ n₂) =
    toricToAffine k (PointedCone.prodBaseChange σ₁ σ₂) (prodPhi φ₁ φ₂)
      (prodPhi_mapsTo σ₁ σ₂ φ₁ φ₂ h₁ h₂) := by
  apply AffineSpace.hom_ext
  · simp only [Category.assoc, affineSpaceProdHom_over, pullback.lift_fst_assoc,
      toricToAffine_over, specTensorHom_fst_struct]
  · intro j
    have hone : (1 : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _) (σ₂ : Set (ℝ ⊗[ℤ] N₂)))) =
        chi k _ 0 (zero_mem _) :=
      Subtype.ext AddMonoidAlgebra.one_def
    have hone' : (1 : supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁)))) =
        chi k _ 0 (zero_mem _) :=
      Subtype.ext AddMonoidAlgebra.one_def
    obtain ⟨(a | b), rfl⟩ := (affineEquiv n₁ n₂).surjective j
    · have hε : (affineEquiv n₁ n₂).symm (affineEquiv n₁ n₂ (Sum.inl a)) = Sum.inl a :=
        Equiv.symm_apply_apply _ _
      rw [comp_appTop_apply, comp_appTop_apply, affineSpaceProdHom_appTop_coord, hε]
      simp only [Sum.elim_inl]
      have key := pullbackMap_appTop_fst (toricStruct k σ₁) (toricStruct k σ₂)
        (𝔸(ULift.{u} (Fin n₁); Spec (.of k)) ↘ Spec (.of k))
        (𝔸(ULift.{u} (Fin n₂); Spec (.of k)) ↘ Spec (.of k))
        (toricToAffine k σ₁ φ₁ h₁) (toricToAffine k σ₂ φ₂ h₂)
        (by rw [Category.comp_id, toricToAffine_over]) (by rw [Category.comp_id, toricToAffine_over])
        (AffineSpace.coord (Spec (.of k)) a)
      simp only [key, toricToAffine_appTop_coord, affineEquiv_inl]
      refine (specTensorHom_appTop_fst e _).trans ?_
      refine congrArg (⇑(ConcreteCategory.hom (Scheme.ΓSpecIso _).inv)) ?_
      apply Subtype.ext
      rw [hone]
      have := he (φ₁.dualMap (LinearMap.proj a.down))
        (dualMap_proj_mem σ₁ φ₁ h₁ a.down) 0 (zero_mem _)
      rw [this, coe_chi, prodPhi_dualMap_castAdd]
    · have hε : (affineEquiv n₁ n₂).symm (affineEquiv n₁ n₂ (Sum.inr b)) = Sum.inr b :=
        Equiv.symm_apply_apply _ _
      rw [comp_appTop_apply, comp_appTop_apply, affineSpaceProdHom_appTop_coord, hε]
      simp only [Sum.elim_inr]
      have key := pullbackMap_appTop_snd (toricStruct k σ₁) (toricStruct k σ₂)
        (𝔸(ULift.{u} (Fin n₁); Spec (.of k)) ↘ Spec (.of k))
        (𝔸(ULift.{u} (Fin n₂); Spec (.of k)) ↘ Spec (.of k))
        (toricToAffine k σ₁ φ₁ h₁) (toricToAffine k σ₂ φ₂ h₂)
        (by rw [Category.comp_id, toricToAffine_over]) (by rw [Category.comp_id, toricToAffine_over])
        (AffineSpace.coord (Spec (.of k)) b)
      simp only [key, toricToAffine_appTop_coord, affineEquiv_inr]
      refine (specTensorHom_appTop_snd e _).trans ?_
      refine congrArg (⇑(ConcreteCategory.hom (Scheme.ΓSpecIso _).inv)) ?_
      apply Subtype.ext
      rw [hone']
      have := he 0 (zero_mem _) (φ₂.dualMap (LinearMap.proj b.down))
        (dualMap_proj_mem σ₂ φ₂ h₂ b.down)
      rw [this, coe_chi, prodPhi_dualMap_natAdd]

end ProdCompat

section ProdCone

open TensorProduct

private lemma pairing_comp_equiv {M M' N : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ) (E : M' ≃ₗ[ℤ] M)
    (hp : ∀ m', p' m' = p (E m')) (u : ℝ ⊗[ℤ] N) (m : ℝ ⊗[ℤ] M') :
    pairingBaseChange ℝ p'.flip u m =
      pairingBaseChange ℝ p.flip u (E.toLinearMap.baseChange ℝ m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul b n => simp [hp]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma isExposedFaceOf_of_equiv {M M' N : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ) (E : M' ≃ₗ[ℤ] M)
    (hp : ∀ m', p' m' = p (E m')) (ρ σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    PointedCone.IsExposedFaceOf p' ρ σ → PointedCone.IsExposedFaceOf p ρ σ := by
  rintro ⟨m, hm, hρ⟩
  refine ⟨E.toLinearMap.baseChange ℝ m, ?_, ?_⟩
  · rw [PointedCone.mem_dual] at hm ⊢
    intro u hu
    have := hm hu
    rwa [pairing_comp_equiv p p' E hp] at this
  · rw [hρ]
    ext u
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, pairing_comp_equiv p p' E hp]

private lemma isRayOf_iff_of_equiv {M M' N : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ) (E : M' ≃ₗ[ℤ] M)
    (hp : ∀ m', p' m' = p (E m')) (ρ σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    PointedCone.IsRayOf p' ρ σ ↔ PointedCone.IsRayOf p ρ σ := by
  have hp' : ∀ m, p m = p' (E.symm m) := fun m => by simp [hp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨isExposedFaceOf_of_equiv p p' E hp ρ σ h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨isExposedFaceOf_of_equiv p' p E.symm hp' ρ σ h1, h2⟩

private lemma isWeaklySemistable_of_equiv {M M' N ι : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [DecidableEq ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (p' : M' →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (E : M' ≃ₗ[ℤ] M) (hp : ∀ m', p' m' = p (E m')) {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (h : PointedCone.IsWeaklySemistable p' σ φ) :
    PointedCone.IsWeaklySemistable p σ φ := by
  have hr := fun ρ => isRayOf_iff_of_equiv p p' E hp ρ σ
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun ρ hρ v hlat hhull => h1 ρ ((hr ρ).2 hρ) v hlat hhull, fun j => ?_⟩,
    fun ρ hρ v hlat hhull => h3 ρ ((hr ρ).2 hρ) v hlat hhull⟩
  obtain ⟨ρ, v, hρ, rest⟩ := h2 j
  exact ⟨ρ, v, (hr ρ).1 hρ, rest⟩

private lemma isWeaklySemistable_reindex {M N ι ι' : Type} [AddCommGroup M] [AddCommGroup N]
    [DecidableEq ι] [DecidableEq ι'] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (ε : ι ≃ ι')
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (ι → ℤ)}
    (h : PointedCone.IsWeaklySemistable p σ φ) :
    PointedCone.IsWeaklySemistable p σ
      ((LinearEquiv.funCongrLeft ℤ ℤ ε.symm).toLinearMap ∘ₗ φ) := by
  have key : ∀ (j : ι) (m : ℤ), (LinearEquiv.funCongrLeft ℤ ℤ ε.symm) (Pi.single j m) =
      Pi.single (ε j) m := by
    intro j m
    funext i
    simp [LinearEquiv.funCongrLeft, Pi.single_apply, Equiv.symm_apply_eq]
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun ρ hρ v hlat hhull => ?_, fun j' => ?_⟩, fun ρ hρ v hlat hhull => ?_⟩
  · obtain ⟨j, m, hm, hv⟩ := h1 ρ hρ v hlat hhull
    exact ⟨ε j, m, hm, by simp [hv, key]⟩
  · obtain ⟨ρ, v, hρ, hlat, hhull, m, hm, hv⟩ := h2 (ε.symm j')
    exact ⟨ρ, v, hρ, hlat, hhull, m, hm, by simp [hv, key]⟩
  · obtain ⟨j, hj⟩ := h3 ρ hρ v hlat hhull
    exact ⟨ε j, by simp [hj, key]⟩

private lemma prodBaseChange_mem_iff' {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)) (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂))
    (u : ℝ ⊗[ℤ] (N₁ × N₂)) :
    u ∈ PointedCone.prodBaseChange σ₁ σ₂ ↔
      (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).1 ∈ σ₁ ∧
        (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).2 ∈ σ₂ :=
  Iff.rfl

private lemma prodBaseChange_tmul_mem_iff' {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)) (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂))
    (a : N₁) (b : N₂) :
    (1 : ℝ) ⊗ₜ[ℤ] (a, b) ∈ PointedCone.prodBaseChange σ₁ σ₂ ↔
      (1 : ℝ) ⊗ₜ[ℤ] a ∈ σ₁ ∧ (1 : ℝ) ⊗ₜ[ℤ] b ∈ σ₂ := by
  rw [prodBaseChange_mem_iff']
  simp

/-- A product of cones generated by `G₁` and `G₂` is generated by `G₁ × {0} ∪ {0} × G₂`. -/
private lemma prodBaseChange_eq_hull' {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂)}
    (G₁ : Set N₁) (G₂ : Set N₂)
    (h₁ : σ₁ = _root_.PointedCone.hull ℝ ((fun g => (1 : ℝ) ⊗ₜ[ℤ] g) '' G₁))
    (h₂ : σ₂ = _root_.PointedCone.hull ℝ ((fun g => (1 : ℝ) ⊗ₜ[ℤ] g) '' G₂)) :
    PointedCone.prodBaseChange σ₁ σ₂ = _root_.PointedCone.hull ℝ
      ((fun g : N₁ × N₂ => (1 : ℝ) ⊗ₜ[ℤ] g) ''
        ((fun a => (a, (0 : N₂))) '' G₁ ∪ (fun b => ((0 : N₁), b)) '' G₂)) := by
  apply le_antisymm
  · intro u hu
    rw [prodBaseChange_mem_iff'] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have e : u = (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂).symm
          ((TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).1, 0) +
        (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂).symm
          (0, (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).2) := by
      rw [← map_add]; simp
    rw [e]
    refine add_mem ?_ ?_
    · generalize (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).1 = x at hu1
      rw [h₁] at hu1
      induction hu1 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        refine _root_.PointedCone.subset_hull ⟨(g, 0), Or.inl ⟨g, hg, rfl⟩, ?_⟩
        apply (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂).injective
        simp
      | zero =>
        have : ((0 : ℝ ⊗[ℤ] N₁), (0 : ℝ ⊗[ℤ] N₂)) = 0 := rfl
        rw [this, map_zero]; exact zero_mem _
      | add x y _ _ hx hy =>
        have : ((x + y, (0 : ℝ ⊗[ℤ] N₂))) = (x, 0) + (y, 0) := by simp
        rw [this, map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        have : (((c • x : ℝ ⊗[ℤ] N₁), (0 : ℝ ⊗[ℤ] N₂))) =
            (c : ℝ) • ((x, 0) : (ℝ ⊗[ℤ] N₁) × (ℝ ⊗[ℤ] N₂)) :=
          Prod.ext rfl (smul_zero (c : ℝ)).symm
        rw [this, map_smul]; exact Submodule.smul_mem _ c hx
    · generalize (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂ u).2 = x at hu2
      rw [h₂] at hu2
      induction hu2 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        refine _root_.PointedCone.subset_hull ⟨(0, g), Or.inr ⟨g, hg, rfl⟩, ?_⟩
        apply (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂).injective
        simp
      | zero =>
        have : ((0 : ℝ ⊗[ℤ] N₁), (0 : ℝ ⊗[ℤ] N₂)) = 0 := rfl
        rw [this, map_zero]; exact zero_mem _
      | add x y _ _ hx hy =>
        have : (((0 : ℝ ⊗[ℤ] N₁), x + y)) = (0, x) + (0, y) := by simp
        rw [this, map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        have : (((0 : ℝ ⊗[ℤ] N₁), (c • x : ℝ ⊗[ℤ] N₂))) =
            (c : ℝ) • (((0 : ℝ ⊗[ℤ] N₁), x) : (ℝ ⊗[ℤ] N₁) × (ℝ ⊗[ℤ] N₂)) :=
          Prod.ext (smul_zero (c : ℝ)).symm rfl
        rw [this, map_smul]; exact Submodule.smul_mem _ c hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
    · show _ ∈ PointedCone.prodBaseChange σ₁ σ₂
      rw [prodBaseChange_tmul_mem_iff']
      refine ⟨?_, by simp⟩
      rw [h₁]; exact _root_.PointedCone.subset_hull ⟨a, ha, rfl⟩
    · show _ ∈ PointedCone.prodBaseChange σ₁ σ₂
      rw [prodBaseChange_tmul_mem_iff']
      refine ⟨by simp, ?_⟩
      rw [h₂]; exact _root_.PointedCone.subset_hull ⟨b, hb, rfl⟩

private lemma isRationalPolyhedral_prod {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂)}
    (hσ₁ : PointedCone.IsRationalPolyhedral σ₁) (hσ₂ : PointedCone.IsRationalPolyhedral σ₂) :
    PointedCone.IsRationalPolyhedral (PointedCone.prodBaseChange σ₁ σ₂) := by
  classical
  obtain ⟨S₁, hS₁⟩ := hσ₁
  obtain ⟨S₂, hS₂⟩ := hσ₂
  refine ⟨S₁.image (fun a => (a, (0 : N₂))) ∪ S₂.image (fun b => ((0 : N₁), b)), ?_⟩
  rw [prodBaseChange_eq_hull' (S₁ : Set N₁) (S₂ : Set N₂) hS₁ hS₂]
  simp [Finset.coe_union, Finset.coe_image]

private lemma salient_prod {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂)}
    (hσ₁s : (σ₁ : ConvexCone ℝ (ℝ ⊗[ℤ] N₁)).Salient)
    (hσ₂s : (σ₂ : ConvexCone ℝ (ℝ ⊗[ℤ] N₂)).Salient) :
    ((PointedCone.prodBaseChange σ₁ σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (N₁ × N₂))) :
      ConvexCone ℝ (ℝ ⊗[ℤ] (N₁ × N₂))).Salient := by
  intro x hx hx0 hneg
  have hx' : x ∈ PointedCone.prodBaseChange σ₁ σ₂ := hx
  have hneg' : -x ∈ PointedCone.prodBaseChange σ₁ σ₂ := hneg
  rw [prodBaseChange_mem_iff'] at hx' hneg'
  rw [map_neg] at hneg'
  apply hx0
  apply (TensorProduct.prodRight ℤ ℝ ℝ N₁ N₂).injective
  rw [map_zero]
  refine Prod.ext ?_ ?_
  · by_contra h
    exact hσ₁s _ hx'.1 h hneg'.1
  · by_contra h
    exact hσ₂s _ hx'.2 h hneg'.2

variable {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂] {n₁ n₂ : ℕ}

private lemma prod_isWeaklySemistable [Module.Free ℤ N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₂]
    [Module.Finite ℤ N₂]
    {σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂)}
    {φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)} {φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ)}
    (hws₁ : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] Module.Dual ℤ N₁) σ₁ φ₁)
    (hws₂ : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂) σ₂ φ₂)
    (hσ₁ : PointedCone.IsRationalPolyhedral σ₁) (hσ₁s : (σ₁ : ConvexCone ℝ (ℝ ⊗[ℤ] N₁)).Salient)
    (hσ₂ : PointedCone.IsRationalPolyhedral σ₂) (hσ₂s : (σ₂ : ConvexCone ℝ (ℝ ⊗[ℤ] N₂)).Salient) :
    PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] Module.Dual ℤ (N₁ × N₂))
      (PointedCone.prodBaseChange σ₁ σ₂) (prodPhi φ₁ φ₂) := by
  have h0 := PointedCone.IsWeaklySemistable.prodBaseChange hws₁ hws₂ hσ₁ hσ₁s hσ₂ hσ₂s
  have h1 := isWeaklySemistable_reindex _ (finSumFinEquiv (m := n₁) (n := n₂)) h0
  refine isWeaklySemistable_of_equiv LinearMap.id _
    (Module.dualProdDualEquivDual ℤ N₁ N₂) (fun m' => ?_) h1
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, b⟩ := x
  simp

end ProdCone

section ProdPoints

open Scheme.Pullback in
/-- Two points of `Y₁ ×_k Y₂` with the same projections, the first of which is closed, are
equal. -/
private lemma pullback_point_ext {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}}
    (f : Y₁ ⟶ Spec (.of k)) (g : Y₂ ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {t t' : ↥(pullback f g)} (hc : IsClosed ({(pullback.fst f g).base t} : Set Y₁))
    (h₁ : (pullback.fst f g).base t = (pullback.fst f g).base t')
    (h₂ : (pullback.snd f g).base t = (pullback.snd f g).base t') : t = t' := by
  set T := Triplet.ofPoint t with hT
  have hA : Function.Bijective (f.residueFieldMap T.x) :=
    (MMP.closedPoints_of_locallyOfFiniteType_field k).1 f T.x |>.mp (by
      rw [hT, Triplet.ofPoint_x]; exact hc)
  have hiso : IsIso (((Spec (.of k)).residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x) := by
    haveI : IsIso (f.residueFieldMap T.x) := (ConcreteCategory.isIso_iff_bijective _).mpr hA
    infer_instance
  haveI : IsIso (pushout.inr (((Spec (.of k)).residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
      (((Spec (.of k)).residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y)) :=
    inferInstance
  have hsub : Subsingleton (PrimeSpectrum T.tensor) := by
    exact ⟨fun a b => (PrimeSpectrum.comapEquiv (asIso (pushout.inr
      (((Spec (.of k)).residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
      (((Spec (.of k)).residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y))).commRingCatIsoToRingEquiv.symm).injective
      (Subsingleton.elim _ _)⟩
  have ht : (pullback.fst f g).base t = T.x ∧ (pullback.snd f g).base t = T.y := by
    rw [hT, Triplet.ofPoint_x, Triplet.ofPoint_y]; exact ⟨rfl, rfl⟩
  have ht' : (pullback.fst f g).base t' = T.x ∧ (pullback.snd f g).base t' = T.y := by
    rw [hT, Triplet.ofPoint_x, Triplet.ofPoint_y]; exact ⟨h₁.symm, h₂.symm⟩
  have := (MMP.pullbackFiberEquivPrimeSpectrumTensor T).injective
    (a₁ := ⟨t, ht⟩) (a₂ := ⟨t', ht'⟩) (Subsingleton.elim _ _)
  exact congrArg Subtype.val this

end ProdPoints

section ProdNeighbourhood

variable {k : Type u} [Field k] {B₁ B₂ X₁ X₂ : Scheme.{u}} {s₁ : B₁ ⟶ Spec (.of k)}
  {s₂ : B₂ ⟶ Spec (.of k)} (f₁ : X₁ ⟶ B₁) (f₂ : X₂ ⟶ B₂)

/-- The morphism `f₁ × f₂ : X₁ ×_k X₂ ⟶ B₁ ×_k B₂`. -/
private noncomputable abbrev prodF : pullback (f₁ ≫ s₁) (f₂ ≫ s₂) ⟶ pullback s₁ s₂ :=
  pullback.map (f₁ ≫ s₁) (f₂ ≫ s₂) s₁ s₂ f₁ f₂ (𝟙 _) (by simp) (by simp)

variable {V₁ V₂ : Scheme.{u}} (q₁ : V₁ ⟶ B₁) (q₂ : V₂ ⟶ B₂)

/-- The product of two cartesian squares `X_a ×_{B_a} V_a` is cartesian. -/
private lemma isPullback_prodF :
    IsPullback
      (pullback.map (pullback.fst f₁ q₁ ≫ f₁ ≫ s₁) (pullback.fst f₂ q₂ ≫ f₂ ≫ s₂) (f₁ ≫ s₁)
        (f₂ ≫ s₂) (pullback.fst f₁ q₁) (pullback.fst f₂ q₂) (𝟙 _) (by simp) (by simp))
      (pullback.map (pullback.fst f₁ q₁ ≫ f₁ ≫ s₁) (pullback.fst f₂ q₂ ≫ f₂ ≫ s₂) (q₁ ≫ s₁)
        (q₂ ≫ s₂) (pullback.snd f₁ q₁) (pullback.snd f₂ q₂) (𝟙 _)
        (by rw [Category.comp_id, ← Category.assoc, ← Category.assoc, pullback.condition])
        (by rw [Category.comp_id, ← Category.assoc, ← Category.assoc, pullback.condition]))
      (prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂) (prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂) :=
  isPullback_pullbackMap (IsPullback.of_hasPullback f₁ q₁) (IsPullback.of_hasPullback f₂ q₂)
    (f₁ ≫ s₁) (f₂ ≫ s₂) (q₁ ≫ s₁) (q₂ ≫ s₂) s₁ s₂ rfl rfl rfl rfl

end ProdNeighbourhood

section ToricSquare

open TensorProduct

variable (k : Type u) [Field k] {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
  (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)) (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂))

/-- The property of an isomorphism `k[P_{σ₁}] ⊗ k[P_{σ₂}] ≃ k[P_{σ₁ × σ₂}]` of sending
`χ^{m₁} ⊗ χ^{m₂}` to `χ^{(m₁, m₂)}`. -/
private def IsProdChar (e : supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁))) ⊗[k]
        supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _)
          (σ₂ : Set (ℝ ⊗[ℤ] N₂))) ≃ₐ[k]
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
          (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂))))) : Prop :=
  ∀ (m₁ : Module.Dual ℤ N₁) (hm₁ : m₁ ∈ toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁)))
        (m₂ : Module.Dual ℤ N₂) (hm₂ : m₂ ∈ toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _) (σ₂ : Set (ℝ ⊗[ℤ] N₂))),
        ((e (chi k _ m₁ hm₁ ⊗ₜ[k] chi k _ m₂ hm₂) : supportedSubalgebra k _) :
            AddMonoidAlgebra k (Module.Dual ℤ (N₁ × N₂))) =
          AddMonoidAlgebra.single (Module.dualProdDualEquivDual ℤ N₁ N₂ (m₁, m₂)) (1 : k)

private theorem exists_isProdChar : ∃ e, IsProdChar k σ₁ σ₂ e :=
  exists_algEquiv_toric_prod k σ₁ σ₂

end ToricSquare

section ToricSquare2

open TensorProduct

variable (k : Type u) [Field k] {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
  (σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)) (σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂))
  {B₁ B₂ : Scheme.{u}} (s₁ : B₁ ⟶ Spec (.of k)) (s₂ : B₂ ⟶ Spec (.of k))
  {V₁ V₂ : Scheme.{u}} (q₁ : V₁ ⟶ B₁) (q₂ : V₂ ⟶ B₂) {n₁ n₂ : ℕ}
  (z₁ : Fin n₁ → Γ(V₁, ⊤)) (z₂ : Fin n₂ → Γ(V₂, ⊤))
  (φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)) (φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ))
  (h₁ : Set.MapsTo (φ₁.baseChange ℝ) (σ₁ : Set (ℝ ⊗[ℤ] N₁))
      {u | ∀ j : Fin n₁, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n₁ → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n₁ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
  (h₂ : Set.MapsTo (φ₂.baseChange ℝ) (σ₂ : Set (ℝ ⊗[ℤ] N₂))
      {u | ∀ j : Fin n₂, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n₂ → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n₂ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
  (e : supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁))) ⊗[k]
        supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _)
          (σ₂ : Set (ℝ ⊗[ℤ] N₂))) ≃ₐ[k]
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
          (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂)))))
  (he : IsProdChar k σ₁ σ₂ e)

include k in
private lemma toric_cond {N : Type} [AddCommGroup N] {n : ℕ}
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ)) hmaps {V B : Scheme.{u}}
    (q : V ⟶ B) (s : B ⟶ Spec (.of k)) (z : Fin n → Γ(V, ⊤)) :
    pullback.fst (toricToAffine k σ φ hmaps)
        (AffineSpace.homOfVector (q ≫ s) fun j : ULift.{u} (Fin n) => z j.down) ≫
        toricStruct k σ =
      pullback.snd (toricToAffine k σ φ hmaps)
        (AffineSpace.homOfVector (q ≫ s) fun j : ULift.{u} (Fin n) => z j.down) ≫ q ≫ s := by
  rw [← toricToAffine_over k σ φ hmaps, ← Category.assoc, pullback.condition, Category.assoc,
    AffineSpace.homOfVector_over]

include he in
/-- The product of the two cartesian squares `X_{σ_a} ×_{𝔸^{n_a}} V_a` is the cartesian square
`X_{σ₁ × σ₂} ×_{𝔸^{n₁ + n₂}} (V₁ ×_k V₂)`. -/
private lemma isPullback_prodToric :
    IsPullback
      (pullback.map
        (pullback.fst (toricToAffine k σ₁ φ₁ h₁)
          (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down) ≫
            toricStruct k σ₁)
        (pullback.fst (toricToAffine k σ₂ φ₂ h₂)
          (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down) ≫
            toricStruct k σ₂)
        (toricStruct k σ₁) (toricStruct k σ₂)
        (pullback.fst (toricToAffine k σ₁ φ₁ h₁)
          (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down))
        (pullback.fst (toricToAffine k σ₂ φ₂ h₂)
          (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down))
        (𝟙 _) (by simp) (by simp) ≫ inv (specTensorHom e))
      (pullback.map
        (pullback.fst (toricToAffine k σ₁ φ₁ h₁)
          (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down) ≫
            toricStruct k σ₁)
        (pullback.fst (toricToAffine k σ₂ φ₂ h₂)
          (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down) ≫
            toricStruct k σ₂)
        (q₁ ≫ s₁) (q₂ ≫ s₂)
        (pullback.snd (toricToAffine k σ₁ φ₁ h₁)
          (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down))
        (pullback.snd (toricToAffine k σ₂ φ₂ h₂)
          (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down))
        (𝟙 _) (by rw [Category.comp_id]; exact toric_cond k σ₁ φ₁ h₁ q₁ s₁ z₁)
        (by rw [Category.comp_id]; exact toric_cond k σ₂ φ₂ h₂ q₂ s₂ z₂))
      (toricToAffine k (PointedCone.prodBaseChange σ₁ σ₂) (prodPhi φ₁ φ₂)
        (prodPhi_mapsTo σ₁ σ₂ φ₁ φ₂ h₁ h₂))
      (AffineSpace.homOfVector (prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂ ≫ pullback.fst s₁ s₂ ≫ s₁)
        fun j : ULift.{u} (Fin (n₁ + n₂)) => prodCoord (q₁ ≫ s₁) (q₂ ≫ s₂) z₁ z₂ j.down) := by
  have hP := isPullback_pullbackMap
    (IsPullback.of_hasPullback (toricToAffine k σ₁ φ₁ h₁)
      (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down))
    (IsPullback.of_hasPullback (toricToAffine k σ₂ φ₂ h₂)
      (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down))
    (toricStruct k σ₁) (toricStruct k σ₂) (q₁ ≫ s₁) (q₂ ≫ s₂)
    (𝔸(ULift.{u} (Fin n₁); Spec (.of k)) ↘ Spec (.of k))
    (𝔸(ULift.{u} (Fin n₂); Spec (.of k)) ↘ Spec (.of k))
    (toricToAffine_over k σ₁ φ₁ h₁) (toricToAffine_over k σ₂ φ₂ h₂)
    (AffineSpace.homOfVector_over _ _) (AffineSpace.homOfVector_over _ _)
  refine IsPullback.of_iso hP (Iso.refl _) (asIso (specTensorHom e)).symm (Iso.refl _)
    (asIso (affineSpaceProdHom (affineEquiv n₁ n₂))) ?_ ?_ ?_ ?_
  · simp
  · simp
  · change _ ≫ affineSpaceProdHom (affineEquiv n₁ n₂) = inv (specTensorHom e) ≫ _
    exact (IsIso.eq_inv_comp (specTensorHom e)).mpr
      (prod_toricToAffine k σ₁ σ₂ φ₁ φ₂ h₁ h₂ e he)
  · simp only [asIso_hom, Iso.refl_hom, Category.id_comp]
    exact prodQ_homOfVector s₁ s₂ q₁ q₂ z₁ z₂

end ToricSquare2

private lemma pullbackMap_apply_fst {T₁ T₂ B₁ B₂ S : Scheme.{u}} {t₁ : T₁ ⟶ S} {t₂ : T₂ ⟶ S}
    {b₁ : B₁ ⟶ S} {b₂ : B₂ ⟶ S} {a₁ : T₁ ⟶ B₁} {a₂ : T₂ ⟶ B₂} {h₁ h₂}
    (y : ↥(pullback t₁ t₂)) :
    (pullback.fst b₁ b₂).base ((pullback.map t₁ t₂ b₁ b₂ a₁ a₂ (𝟙 S) h₁ h₂).base y) =
      a₁.base ((pullback.fst t₁ t₂).base y) := by
  have : pullback.map t₁ t₂ b₁ b₂ a₁ a₂ (𝟙 S) h₁ h₂ ≫ pullback.fst b₁ b₂ =
      pullback.fst t₁ t₂ ≫ a₁ := by simp
  exact congrArg (fun φ => φ.base y) this

private lemma pullbackMap_apply_snd {T₁ T₂ B₁ B₂ S : Scheme.{u}} {t₁ : T₁ ⟶ S} {t₂ : T₂ ⟶ S}
    {b₁ : B₁ ⟶ S} {b₂ : B₂ ⟶ S} {a₁ : T₁ ⟶ B₁} {a₂ : T₂ ⟶ B₂} {h₁ h₂}
    (y : ↥(pullback t₁ t₂)) :
    (pullback.snd b₁ b₂).base ((pullback.map t₁ t₂ b₁ b₂ a₁ a₂ (𝟙 S) h₁ h₂).base y) =
      a₂.base ((pullback.snd t₁ t₂).base y) := by
  have : pullback.map t₁ t₂ b₁ b₂ a₁ a₂ (𝟙 S) h₁ h₂ ≫ pullback.snd b₁ b₂ =
      pullback.snd t₁ t₂ ≫ a₂ := by simp
  exact congrArg (fun φ => φ.base y) this

section ProdW

open TensorProduct

variable {k : Type u} [Field k] [IsAlgClosed k] {B₁ B₂ X₁ X₂ V₁ V₂ W₁ W₂ : Scheme.{u}}
  {s₁ : B₁ ⟶ Spec (.of k)} {s₂ : B₂ ⟶ Spec (.of k)} {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
  {q₁ : V₁ ⟶ B₁} {q₂ : V₂ ⟶ B₂} {p₁ : W₁ ⟶ pullback f₁ q₁} {p₂ : W₂ ⟶ pullback f₂ q₂}

private lemma cond_W (p : W₁ ⟶ pullback f₁ q₁) (s : B₁ ⟶ Spec (.of k)) :
    (p ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s) ≫ 𝟙 _ = p ≫ pullback.fst f₁ q₁ ≫ f₁ ≫ s := by
  rw [Category.comp_id, pullback.condition_assoc]

/-- The map `W₁ ×_k W₂ ⟶ (X₁ ×_{B₁} V₁) ×_k (X₂ ×_{B₂} V₂)`. -/
private noncomputable def prodPW (p₁ : W₁ ⟶ pullback f₁ q₁) (p₂ : W₂ ⟶ pullback f₂ q₂)
    (s₁ : B₁ ⟶ Spec (.of k)) (s₂ : B₂ ⟶ Spec (.of k)) :
    pullback (p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁) (p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂) ⟶
      pullback (pullback.fst f₁ q₁ ≫ f₁ ≫ s₁) (pullback.fst f₂ q₂ ≫ f₂ ≫ s₂) :=
  pullback.map _ _ _ _ p₁ p₂ (𝟙 _) (cond_W p₁ s₁) (cond_W p₂ s₂)

private lemma cond_W_fst (p : W₁ ⟶ pullback f₁ q₁) (s : B₁ ⟶ Spec (.of k)) :
    (p ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s) ≫ 𝟙 _ = (p ≫ pullback.fst f₁ q₁) ≫ f₁ ≫ s := by
  rw [Category.comp_id, Category.assoc p, pullback.condition_assoc]

private lemma cond_W_snd (p : W₁ ⟶ pullback f₁ q₁) (s : B₁ ⟶ Spec (.of k)) :
    (p ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s) ≫ 𝟙 _ = (p ≫ pullback.snd f₁ q₁) ≫ q₁ ≫ s := by
  rw [Category.comp_id, Category.assoc]

/-- The étale neighbourhood `W₁ ×_k W₂ ⟶ (X₁ ×_k X₂) ×_{B₁ ×_k B₂} (V₁ ×_k V₂)`. -/
private noncomputable def prodP (p₁ : W₁ ⟶ pullback f₁ q₁) (p₂ : W₂ ⟶ pullback f₂ q₂)
    (s₁ : B₁ ⟶ Spec (.of k)) (s₂ : B₂ ⟶ Spec (.of k)) :
    pullback (p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁) (p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂) ⟶
      pullback (prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂) (prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂) :=
  prodPW p₁ p₂ s₁ s₂ ≫ (isPullback_prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂ q₁ q₂).isoPullback.hom

private lemma prodP_fst :
    prodP p₁ p₂ s₁ s₂ ≫ pullback.fst _ _ =
      pullback.map _ _ (f₁ ≫ s₁) (f₂ ≫ s₂) (p₁ ≫ pullback.fst f₁ q₁) (p₂ ≫ pullback.fst f₂ q₂)
        (𝟙 _) (cond_W_fst p₁ s₁) (cond_W_fst p₂ s₂) := by
  unfold prodP
  rw [Category.assoc, IsPullback.isoPullback_hom_fst]
  apply pullback.hom_ext <;> simp [prodPW]

private lemma prodP_snd :
    prodP p₁ p₂ s₁ s₂ ≫ pullback.snd _ _ =
      pullback.map _ _ (q₁ ≫ s₁) (q₂ ≫ s₂) (p₁ ≫ pullback.snd f₁ q₁) (p₂ ≫ pullback.snd f₂ q₂)
        (𝟙 _) (cond_W_snd p₁ s₁) (cond_W_snd p₂ s₂) := by
  unfold prodP
  rw [Category.assoc, IsPullback.isoPullback_hom_snd]
  apply pullback.hom_ext <;> simp [prodPW]

private lemma exists_W_p_c {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N₂)}
    {n₁ n₂ : ℕ} {z₁ : Fin n₁ → Γ(V₁, ⊤)} {z₂ : Fin n₂ → Γ(V₂, ⊤)}
    {φ₁ : N₁ →ₗ[ℤ] (Fin n₁ → ℤ)} {φ₂ : N₂ →ₗ[ℤ] (Fin n₂ → ℤ)}
    (h₁ : Set.MapsTo (φ₁.baseChange ℝ) (σ₁ : Set (ℝ ⊗[ℤ] N₁))
      {u | ∀ j : Fin n₁, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n₁ → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n₁ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (h₂ : Set.MapsTo (φ₂.baseChange ℝ) (σ₂ : Set (ℝ ⊗[ℤ] N₂))
      {u | ∀ j : Fin n₂, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n₂ → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n₂ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    [AlgebraicGeometry.IsVariety k (f₁ ≫ s₁)] [AlgebraicGeometry.IsVariety k (f₂ ≫ s₂)]
    (hp₁ : Etale p₁) (hp₂ : Etale p₂)
    (hv₁ : AlgebraicGeometry.IsVariety k (p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁))
    (hv₂ : AlgebraicGeometry.IsVariety k (p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂))
    (c₁ : W₁ ⟶ pullback (toricToAffine k σ₁ φ₁ h₁)
      (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down))
    (c₂ : W₂ ⟶ pullback (toricToAffine k σ₂ φ₂ h₂)
      (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down))
    (hc₁ : Etale c₁) (hc₂ : Etale c₂)
    (hcs₁ : c₁ ≫ pullback.snd _ _ = p₁ ≫ pullback.snd f₁ q₁)
    (hcs₂ : c₂ ≫ pullback.snd _ _ = p₂ ≫ pullback.snd f₂ q₂)
    (e : supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N₁ →ₗ[ℤ] _) (σ₁ : Set (ℝ ⊗[ℤ] N₁))) ⊗[k]
        supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] _)
          (σ₂ : Set (ℝ ⊗[ℤ] N₂))) ≃ₐ[k]
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ (N₁ × N₂) →ₗ[ℤ] _)
          (PointedCone.prodBaseChange σ₁ σ₂ : Set (ℝ ⊗[ℤ] (N₁ × N₂)))))
    (he : IsProdChar k σ₁ σ₂ e)
    (x : ↥(pullback (f₁ ≫ s₁) (f₂ ≫ s₂)))
    (hx : IsClosed ({(pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂)).base x} : Set X₁))
    (w₁ : W₁) (w₂ : W₂)
    (hw₁ : (p₁ ≫ pullback.fst f₁ q₁).base w₁ = (pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂)).base x)
    (hw₂ : (p₂ ≫ pullback.fst f₂ q₂).base w₂ = (pullback.snd (f₁ ≫ s₁) (f₂ ≫ s₂)).base x) :
    ∃ (W : Scheme.{u}) (p : W ⟶ pullback (prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂)
        (prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂)) (w : W),
      Etale p ∧ (p ≫ pullback.fst _ _).base w = x ∧
      AlgebraicGeometry.IsVariety k
        (p ≫ pullback.snd _ _ ≫ prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂ ≫ pullback.fst s₁ s₂ ≫ s₁) ∧
      (pullback.fst (q₁ ≫ s₁) (q₂ ≫ s₂)).base ((p ≫ pullback.snd _ _).base w) =
        (p₁ ≫ pullback.snd f₁ q₁).base w₁ ∧
      (pullback.snd (q₁ ≫ s₁) (q₂ ≫ s₂)).base ((p ≫ pullback.snd _ _).base w) =
        (p₂ ≫ pullback.snd f₂ q₂).base w₂ ∧
      ∃ c : W ⟶ pullback (toricToAffine k (PointedCone.prodBaseChange σ₁ σ₂) (prodPhi φ₁ φ₂)
          (prodPhi_mapsTo σ₁ σ₂ φ₁ φ₂ h₁ h₂))
          (AffineSpace.homOfVector
            (prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂ ≫ pullback.fst s₁ s₂ ≫ s₁)
            fun j : ULift.{u} (Fin (n₁ + n₂)) => prodCoord (q₁ ≫ s₁) (q₂ ≫ s₂) z₁ z₂ j.down),
        Etale c ∧ c ≫ pullback.snd _ _ = p ≫ pullback.snd _ _ := by
  classical
  haveI hl₁ : LocallyOfFiniteType (f₁ ≫ s₁) :=
    (‹AlgebraicGeometry.IsVariety k (f₁ ≫ s₁)›).toLocallyOfFiniteType
  haveI := hv₁
  haveI := hv₂
  haveI := hp₁
  haveI := hp₂
  haveI := hc₁
  haveI := hc₂
  obtain ⟨w, hwf, hws⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁) (g := p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂)
    w₁ w₂ (Subsingleton.elim _ _)
  refine ⟨pullback (p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁) (p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂),
    prodP p₁ p₂ s₁ s₂, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpW : Etale (prodPW p₁ p₂ s₁ s₂) :=
      MorphismProperty.pullbackMap (P := @Etale) hp₁ hp₂
        ((Category.comp_id _).symm.trans (cond_W p₁ s₁)) ((Category.comp_id _).symm.trans (cond_W p₂ s₂))
    unfold prodP
    haveI := hpW
    infer_instance
  · have hy₁ : (pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂)).base
        ((prodP p₁ p₂ s₁ s₂ ≫ pullback.fst _ _).base w) =
        (pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂)).base x := by
      rw [prodP_fst, pullbackMap_apply_fst, hwf]; exact hw₁
    have hy₂ : (pullback.snd (f₁ ≫ s₁) (f₂ ≫ s₂)).base
        ((prodP p₁ p₂ s₁ s₂ ≫ pullback.fst _ _).base w) =
        (pullback.snd (f₁ ≫ s₁) (f₂ ≫ s₂)).base x := by
      rw [prodP_fst, pullbackMap_apply_snd, hws]; exact hw₂
    exact (pullback_point_ext (f₁ ≫ s₁) (f₂ ≫ s₂) hx hy₁.symm hy₂.symm).symm
  · have : prodP p₁ p₂ s₁ s₂ ≫ pullback.snd _ _ ≫ prodQ (s₁ := s₁) (s₂ := s₂) q₁ q₂ ≫
        pullback.fst s₁ s₂ ≫ s₁ =
        pullback.fst (p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁) (p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂) ≫
          p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁ := by
      rw [← Category.assoc (prodP p₁ p₂ s₁ s₂), prodP_snd, prodQ_struct, pullback.lift_fst_assoc]
      simp only [Category.assoc]
    rw [this]
    exact isVariety_pullback_of_isAlgClosed k _ _
  · rw [prodP_snd, pullbackMap_apply_fst, hwf]
  · rw [prodP_snd, pullbackMap_apply_snd, hws]
  · have hsq := isPullback_prodToric k σ₁ σ₂ s₁ s₂ q₁ q₂ z₁ z₂ φ₁ φ₂ h₁ h₂ e he
    have cc₁ : (p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁) ≫ 𝟙 _ = c₁ ≫
        (pullback.fst (toricToAffine k σ₁ φ₁ h₁)
          (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down) ≫
            toricStruct k σ₁) := by
      rw [Category.comp_id, toric_cond k σ₁ φ₁ h₁ q₁ s₁ z₁, ← Category.assoc c₁, hcs₁,
        Category.assoc]
    have cc₂ : (p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂) ≫ 𝟙 _ = c₂ ≫
        (pullback.fst (toricToAffine k σ₂ φ₂ h₂)
          (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down) ≫
            toricStruct k σ₂) := by
      rw [Category.comp_id, toric_cond k σ₂ φ₂ h₂ q₂ s₂ z₂, ← Category.assoc c₂, hcs₂,
        Category.assoc]
    let pc := pullback.map (p₁ ≫ pullback.snd f₁ q₁ ≫ q₁ ≫ s₁) (p₂ ≫ pullback.snd f₂ q₂ ≫ q₂ ≫ s₂)
      (pullback.fst (toricToAffine k σ₁ φ₁ h₁)
          (AffineSpace.homOfVector (q₁ ≫ s₁) fun j : ULift.{u} (Fin n₁) => z₁ j.down) ≫
            toricStruct k σ₁)
      (pullback.fst (toricToAffine k σ₂ φ₂ h₂)
          (AffineSpace.homOfVector (q₂ ≫ s₂) fun j : ULift.{u} (Fin n₂) => z₂ j.down) ≫
            toricStruct k σ₂) c₁ c₂ (𝟙 _) cc₁ cc₂
    refine ⟨pc ≫ hsq.isoPullback.hom, ?_, ?_⟩
    · have hpc : Etale pc :=
        MorphismProperty.pullbackMap (P := @Etale) hc₁ hc₂ ((Category.comp_id _).symm.trans cc₁)
          ((Category.comp_id _).symm.trans cc₂)
      haveI := hpc
      infer_instance
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, prodP_snd]
      apply pullback.hom_ext <;> simp [pc, hcs₁, hcs₂]

end ProdW

section ProdPrechart

variable {k : Type u} [Field k] [IsAlgClosed k] {X₁ X₂ B₁ B₂ : Scheme.{u}}
  {s₁ : B₁ ⟶ Spec (.of k)} {s₂ : B₂ ⟶ Spec (.of k)} {D₁ : Divisor B₁} {D₂ : Divisor B₂}
  (h₁ : IsSNCPair s₁ D₁) (h₂ : IsSNCPair s₂ D₂) {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
  [AlgebraicGeometry.IsVariety k (f₁ ≫ s₁)] [AlgebraicGeometry.IsVariety k (f₂ ≫ s₂)]
  (hf₁ : IsWeaklySemistable s₁ D₁ f₁) (hf₂ : IsWeaklySemistable s₂ D₂ f₂)
  {E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor (pullback s₁ s₂)}
  {E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor (pullback s₁ s₂)}
  (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
  (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂))

include h₁ h₂ hf₁ hf₂ hE₁ hE₂ in
private lemma exists_prechart_prod (x : ↥(pullback (f₁ ≫ s₁) (f₂ ≫ s₂)))
    (hx : x ∈ closedPoints ↥(pullback (f₁ ≫ s₁) (f₂ ≫ s₂))) :
    Nonempty (WeaklySemistablePrechart (pullback.fst s₁ s₂ ≫ s₁)
      (prodDivisor D₁ D₂ E₁ E₂) (prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂) x) := by
  classical
  haveI hvX : AlgebraicGeometry.IsVariety k (pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂) ≫ f₁ ≫ s₁) :=
    isVariety_pullback_of_isAlgClosed k _ _
  haveI hlX : LocallyOfFiniteType (pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂) ≫ f₁ ≫ s₁) :=
    hvX.toLocallyOfFiniteType
  haveI hl₁ : LocallyOfFiniteType (f₁ ≫ s₁) :=
    (‹AlgebraicGeometry.IsVariety k (f₁ ≫ s₁)›).toLocallyOfFiniteType
  haveI hl₂ : LocallyOfFiniteType (f₂ ≫ s₂) :=
    (‹AlgebraicGeometry.IsVariety k (f₂ ≫ s₂)›).toLocallyOfFiniteType
  have hxc : IsClosed ({x} : Set _) := hx
  have hx₁ : IsClosed ({(pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂)).base x} : Set X₁) :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2
      (pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂) ≫ f₁ ≫ s₁) (f₁ ≫ s₁) (pullback.fst _ _) rfl x hxc
  have hx₂ : IsClosed ({(pullback.snd (f₁ ≫ s₁) (f₂ ≫ s₂)).base x} : Set X₂) :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2
      (pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂) ≫ f₁ ≫ s₁) (f₂ ≫ s₂) (pullback.snd _ _)
      pullback.condition.symm x hxc
  obtain ⟨c₁, hws₁⟩ := hf₁ _ hx₁
  obtain ⟨c₂, hws₂⟩ := hf₂ _ hx₂
  letI := c₁.addCommGroup
  letI := c₂.addCommGroup
  haveI := c₁.free
  haveI := c₁.finite
  haveI := c₂.free
  haveI := c₂.finite
  obtain ⟨e, he⟩ := exists_isProdChar k c₁.σ c₂.σ
  obtain ⟨W, p, w, hpe, hpx, hpv, hb1, hb2, c, hce, hcs⟩ :=
    exists_W_p_c (s₁ := s₁) (s₂ := s₂) (f₁ := f₁) (f₂ := f₂) c₁.mapsTo c₂.mapsTo c₁.etale_p
      c₂.etale_p c₁.isVariety c₂.isVariety c₁.c c₂.c c₁.etale_c c₂.etale_c c₁.c_snd c₂.c_snd e he
      x hx₁ c₁.w c₂.w c₁.fst_apply c₂.fst_apply
  have hb₁ : (pullback.fst s₁ s₂).base ((prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂).base x) =
      f₁.base ((pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂)).base x) := pullbackMap_apply_fst x
  have hb₂ : (pullback.snd s₁ s₂).base ((prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂).base x) =
      f₂.base ((pullback.snd (f₁ ≫ s₁) (f₂ ≫ s₂)).base x) := pullbackMap_apply_snd x
  have hb'₁ : (pullback.fst (c₁.q ≫ s₁) (c₂.q ≫ s₂)).base ((p ≫ pullback.snd _ _).base w) =
      c₁.b' := by rw [hb1]; exact c₁.snd_apply
  have hb'₂ : (pullback.snd (c₁.q ≫ s₁) (c₂.q ≫ s₂)).base ((p ≫ pullback.snd _ _).base w) =
      c₂.b' := by rw [hb2]; exact c₂.snd_apply
  have hqb : (prodQ (s₁ := s₁) (s₂ := s₂) c₁.q c₂.q).base ((p ≫ pullback.snd _ _).base w) =
      (prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂).base x := by
    have hh : (p ≫ pullback.snd _ _) ≫ prodQ (s₁ := s₁) (s₂ := s₂) c₁.q c₂.q =
        (p ≫ pullback.fst _ _) ≫ prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂ := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    exact (congrArg (fun φ => φ.base w) hh).trans (congrArg (prodF f₁ f₂).base hpx)
  have hsnc := isSNCChart_prod hE₁ hE₂ (prodDivisor_reduced h₁ h₂ E₁ E₂ hE₁ hE₂) hb₁ hb₂
    c₁.isSNCChart c₂.isSNCChart ((p ≫ pullback.snd _ _).base w) hb'₁ hb'₂ hqb
  exact ⟨{
    V := pullback (c₁.q ≫ s₁) (c₂.q ≫ s₂), q := prodQ c₁.q c₂.q,
    b' := (p ≫ pullback.snd _ _).base w, n := c₁.n + c₂.n,
    z := prodCoord (c₁.q ≫ s₁) (c₂.q ≫ s₂) c₁.z c₂.z,
    i := prodLabel hE₁ hE₂ hb₁ hb₂ c₁.i c₂.i, isSNCChart := hsnc,
    N := c₁.N × c₂.N, addCommGroup := inferInstance, free := inferInstance,
    finite := inferInstance, σ := PointedCone.prodBaseChange c₁.σ c₂.σ,
    isRationalPolyhedral := isRationalPolyhedral_prod c₁.isRationalPolyhedral c₂.isRationalPolyhedral,
    salient := salient_prod c₁.salient c₂.salient, φ := prodPhi c₁.φ c₂.φ,
    mapsTo := prodPhi_mapsTo c₁.σ c₂.σ c₁.φ c₂.φ c₁.mapsTo c₂.mapsTo,
    isWeaklySemistable := prod_isWeaklySemistable hws₁ hws₂ c₁.isRationalPolyhedral c₁.salient
      c₂.isRationalPolyhedral c₂.salient,
    W := W, p := p, etale_p := hpe, w := w, fst_apply := hpx, snd_apply := rfl,
    isVariety := hpv, c := c, etale_c := hce, c_snd := hcs }⟩

end ProdPrechart

/-- **Products of weakly semistable morphisms.** Let `(B₁, D₁)` and `(B₂, D₂)` be snc pairs over
an algebraically closed field `k`, and `f_a : X_a ⟶ B_a` weakly semistable over `(B_a, D_a)`,
with `X_a` a variety. Let `E₁ E` be the prime divisor `E × B₂` of `B₁ ×_k B₂` for each component
`E` of `D₁`, and `E₂ E` the prime divisor `B₁ × E` for each component `E` of `D₂`. Then
`f₁ × f₂ : X₁ ×_k X₂ ⟶ B₁ ×_k B₂` is weakly semistable over
`(B₁ ×_k B₂, ∑ E₁ E + ∑ E₂ E)`. -/
@[mmp "lem_tsr_ws_product"]
public theorem IsWeaklySemistable.prod {k : Type u} [Field k] [IsAlgClosed k]
    {X₁ X₂ B₁ B₂ : Scheme.{u}} {s₁ : B₁ ⟶ Spec (.of k)} {s₂ : B₂ ⟶ Spec (.of k)}
    {D₁ : Divisor B₁} {D₂ : Divisor B₂} (h₁ : IsSNCPair s₁ D₁) (h₂ : IsSNCPair s₂ D₂)
    {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂} [AlgebraicGeometry.IsVariety k (f₁ ≫ s₁)]
    [AlgebraicGeometry.IsVariety k (f₂ ≫ s₂)]
    (hf₁ : IsWeaklySemistable s₁ D₁ f₁) (hf₂ : IsWeaklySemistable s₂ D₂ f₂)
    (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor (pullback s₁ s₂))
    (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor (pullback s₁ s₂))
    (hE₁ : ∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂))
    (hE₂ : ∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂)) :
    IsWeaklySemistable (pullback.fst s₁ s₂ ≫ s₁)
      ((∑ E ∈ D₁.support, Finsupp.single (E₁ E) 1) +
        ∑ E ∈ D₂.support, Finsupp.single (E₂ E) 1)
      (pullback.map (f₁ ≫ s₁) (f₂ ≫ s₂) s₁ s₂ f₁ f₂ (𝟙 _) (by simp) (by simp)) := by
  have hX : AlgebraicGeometry.IsVariety k
      (prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂ ≫ pullback.fst s₁ s₂ ≫ s₁) := by
    have : prodF (s₁ := s₁) (s₂ := s₂) f₁ f₂ ≫ pullback.fst s₁ s₂ ≫ s₁ =
        pullback.fst (f₁ ≫ s₁) (f₂ ≫ s₂) ≫ f₁ ≫ s₁ := by simp [prodF]
    rw [this]
    exact isVariety_pullback_of_isAlgClosed k _ _
  exact (isWeaklySemistable_of_forall_weaklySemistablePrechart (DB := prodDivisor D₁ D₂ E₁ E₂)
    hX fun x hx => exists_prechart_prod h₁ h₂ hf₁ hf₂ hE₁ hE₂ x hx).2.2

end MMP
