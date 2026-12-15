module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.ChartTransport
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.TranslatePermutation
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.StableAffineNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.ActionFromAutomorphismsAux

/-!
# Equivariant étale neighbourhoods carrying a toroidal chart

Let `H` be a finite diagonalizable group acting on a `B`-scheme `(S, D_S, f)` over an SNC base
`(B, D_B)`, let `w ∈ S` be a closed point fixed by `H`, and let
`(V, u, Q, θ, m, φ : U → S, ψ₀ : U → M)` be a toroidal chart of `(S, D_S, f)` at `w`
(`ToroidalChartOverBase`) with a point `x ∈ U` over `w`. Then the chart can be replaced by one
whose étale map to `S` is `H`-equivariant: there are an affine open `V' ⊆ V` containing `f(w)`, an
affine scheme `S̃` with an `H`-action, an `H`-equivariant étale morphism `ξ : S̃ → S`, a closed
point `w̃ ∈ S̃` fixed by `H` with `ξ(w̃) = w`, and an étale morphism
`ψ : S̃ → V' ×_{𝔸^r} 𝔸_Q × 𝔸^m` with `ψ(w̃) = ψ₀(x)`, such that `(V', u|_{V'}, Q, θ, m, ξ, ψ)` is a
toroidal chart of `(S, D_S, f)` at `w`.

The scheme `S̃` is an `H`-stable affine open neighbourhood of `(x)_{h ∈ H}` in the fibre product
over `S` of the étale morphisms `h ∘ φ : U → S`, on which `H` acts by permuting the factors; `ξ`
and `ψ` are `φ` and `ψ₀` composed with the first projection.

## Main results

* `ToroidalChartOverBase.exists_equivariant_etale_neighborhood`: a toroidal chart at an `H`-fixed
  point can be replaced by one with the same `r`, `u` (restricted), `Q`, `θ` and `m` whose étale
  map to `S` is `H`-equivariant from an affine `H`-scheme with an `H`-fixed point over `w`.

## Implementation notes

* The finite subgroup `H ⊆ T` is the diagonalizable group scheme `Spec k[N]` of a finite abelian
  group `N = X(H)`, viewed over `Spec k`; actions are `CategoryTheory.ModObj` structures, as in
  `IsLogAction`. Equivariance of `ξ` is `CategoryTheory.IsModHom` for `ξ` viewed as a morphism over
  `Spec k`.
* Closed points are `k`-points `Spec k ⟶ S`. A `k`-point `w` is fixed by `H` when the orbit map
  `H → S, h ↦ h · w` is the constant map `H → Spec k → S` at `w`. The point `x ∈ U` over `w` is a
  `k`-point `x` of `U` with `x ≫ φ = w`; over an algebraically closed field every point of `U` over
  the `k`-point `w` is such, as `φ` is étale.
* The new chart is spelled out by the fields of `ToroidalChartOverBase` for the data
  `(V', u|_{V'}, Q, θ, m, S̃, ξ, ψ)`, so that `r`, `Q`, `θ` and `m` are literally those of the
  given chart; the fields `injective_gp` and `not_isAddUnit` are those of the given chart. The open
  `V'` containing `f(w)` is part of `IsBaseChart`.
* The model `M' = V' ×_{𝔸^r} 𝔸_Q × 𝔸^m` is an open subscheme of `M`. The equation `ψ(w̃) = ψ₀(x)`
  of `k`-points of `M` is stated through the projection to `𝔸_Q` and the coordinates `z_1, …, z_m`:
  the projections to `V` agree since both points lie over `f(w)`, and a `k`-point of
  `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is determined by these three components.
* Abramovich and Karu work over `ℂ`; here `k` is any algebraically closed field of characteristic
  zero, in which case `Spec k[N]` is the constant group scheme of the finite group `Hom(N, kˣ)`.
  Log smoothness of `(S, D_S, f)`, the SNC condition on `(B, D_B)` and compatibility of the action
  with `f` and `D_S` (`IsLogAction`) are not used.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section WidePullbackAux

private lemma exists_widePullback_aux {C : Type*} [Category C] [HasPullbacks C]
    (P : MorphismProperty C)
    (hid : ∀ X : C, P (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (hbc : ∀ {X Y Y' S : C} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X},
      IsPullback f' g' g f → P g → P g')
    {J : Type*} {B : C} (X : J → C) (f : ∀ j, X j ⟶ B) (hf : ∀ j, P (f j)) [DecidableEq J]
    (s : Finset J) :
    ∃ (Y : C) (p : Y ⟶ B) (π : ∀ j, j ∈ s → (Y ⟶ X j)), P p ∧ (∀ j hj, π j hj ≫ f j = p) ∧
      ∀ (T : C) (t : T ⟶ B) (g : ∀ j, j ∈ s → (T ⟶ X j)), (∀ j hj, g j hj ≫ f j = t) →
        ∃! l : T ⟶ Y, l ≫ p = t ∧ ∀ j hj, l ≫ π j hj = g j hj := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨B, 𝟙 B, fun j hj => absurd hj (by simp), hid B, fun j hj => absurd hj (by simp), ?_⟩
    intro T t g _
    refine ⟨t, ⟨by simp, fun j hj => absurd hj (by simp)⟩, ?_⟩
    rintro l ⟨hl, -⟩
    simpa using hl
  | insert a s has ih =>
    obtain ⟨Y, p, π, hP, hπ, huniv⟩ := ih
    refine ⟨pullback p (f a), pullback.fst p (f a) ≫ p,
      fun j hj => if h : j = a then h ▸ pullback.snd p (f a) else
        pullback.fst p (f a) ≫ π j (by simpa [h] using hj), ?_, ?_, ?_⟩
    · exact hcomp _ _ (hbc (IsPullback.of_hasPullback p (f a)).flip (hf a)) hP
    · intro j hj
      by_cases h : j = a
      · subst h
        simp [pullback.condition]
      · simp [h, hπ]
    · intro T t g hg
      obtain ⟨ls, ⟨hls1, hls2⟩, hls3⟩ := huniv T t (fun j hj => g j (Finset.mem_insert_of_mem hj))
        (fun j hj => hg j _)
      have hc : ls ≫ p = g a (Finset.mem_insert_self a s) ≫ f a := by
        rw [hls1, hg]
      refine ⟨pullback.lift ls (g a (Finset.mem_insert_self a s)) hc, ⟨?_, ?_⟩, ?_⟩
      · simp [hls1]
      · intro j hj
        by_cases h : j = a
        · subst h; simp
        · simp [h, hls2]
      · rintro l ⟨hl1, hl2⟩
        apply pullback.hom_ext
        · simp only [pullback.lift_fst]
          refine hls3 _ ⟨?_, ?_⟩
          · simpa using hl1
          · intro j hj
            have hne : j ≠ a := fun h => has (h ▸ hj)
            simpa [hne] using hl2 j (Finset.mem_insert_of_mem hj)
        · simp only [pullback.lift_snd]
          simpa using hl2 a (Finset.mem_insert_self a s)

/-- A morphism property stable under base change and composition, containing the isomorphisms,
holds for the structure morphism of a finite wide pullback of morphisms having it. -/
private lemma widePullback_base_mem {C : Type*} [Category C] [HasPullbacks C]
    (P : MorphismProperty C)
    (hid : ∀ X : C, P (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (hbc : ∀ {X Y Y' S : C} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X},
      IsPullback f' g' g f → P g → P g')
    (hiso : ∀ {X Y : C} (e : X ⟶ Y) [IsIso e], P e)
    {J : Type*} [Finite J] {B : C} (X : J → C) (f : ∀ j, X j ⟶ B) [HasWidePullback B X f]
    (hf : ∀ j, P (f j)) : P (WidePullback.base f) := by
  classical
  haveI : Fintype J := Fintype.ofFinite J
  obtain ⟨Y, p, π, hP, hπ, huniv⟩ := exists_widePullback_aux P hid hcomp hbc X f hf Finset.univ
  obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := huniv (widePullback B X f) (WidePullback.base f)
    (fun j _ => WidePullback.π f j) (fun j _ => WidePullback.π_arrow f j)
  let v : Y ⟶ widePullback B X f := WidePullback.lift p (fun j => π j (Finset.mem_univ j))
    (fun j => hπ j _)
  have hv : v ≫ WidePullback.base f = p := by simp [v]
  have huv : u ≫ v = 𝟙 _ := by
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · simp [v, hu2]
    · simp [hv, hu1]
  have hvu : v ≫ u = 𝟙 Y := by
    obtain ⟨l, -, hl⟩ := huniv Y p (fun j _ => π j (Finset.mem_univ j)) (fun j _ => hπ j _)
    exact (hl (v ≫ u) ⟨by simp [hu1, hv], fun j _ => by simp [hu2, v]⟩).trans
      (hl (𝟙 Y) ⟨by simp, fun j _ => by simp⟩).symm
  haveI : IsIso u := ⟨v, huv, hvu⟩
  rw [← hu1]
  exact hcomp _ _ (hiso u) hP

/-- The structure morphism of a finite wide pullback of étale morphisms in `Over T` is étale. -/
private lemma etale_widePullback_base_left {T : Scheme.{u}} {J : Type u} [Finite J]
    {B : Over T} (X : J → Over T) (f : ∀ j, X j ⟶ B) [HasWidePullback B X f]
    (hf : ∀ j, Etale (f j).left) : Etale (WidePullback.base f).left := by
  refine widePullback_base_mem (C := Over T)
    (fun (X Y : Over T) (g : X ⟶ Y) => Etale g.left) ?_ ?_ ?_ ?_ X f hf
  · intro X; simp only [Over.id_left]; infer_instance
  · intro X Y Z f g hf hg
    simp only [Over.comp_left]
    haveI := hf; haveI := hg
    infer_instance
  · intro X Y Y' S f g f' g' h hg
    exact MorphismProperty.of_isPullback (P := @Etale) (h.map (Over.forget T)) hg
  · intro X Y e _
    haveI : IsIso e.left := (Over.forget T).map_isIso e
    infer_instance

/-- The wide pullback of affine schemes over a base in `Over T` is separated. -/
private lemma isSeparated_widePullback_left {T : Scheme.{u}} {J : Type u} [Finite J] [Nonempty J]
    {B : Over T} (X : J → Over T) (f : ∀ j, X j ⟶ B) [HasWidePullback B X f]
    [∀ j, IsAffine (X j).left] : (widePullback B X f).left.IsSeparated := by
  classical
  haveI : Fintype J := Fintype.ofFinite J
  obtain ⟨j0⟩ := ‹Nonempty J›
  let TT : Scheme.{u} := widePullback (⊤_ Scheme.{u}) (fun j => (X j).left)
    (fun j => terminal.from _)
  let m : (widePullback B X f).left ⟶ TT :=
    WidePullback.lift (terminal.from _) (fun j => (WidePullback.π f j).left)
      (fun j => Subsingleton.elim _ _)
  haveI : IsSeparated (WidePullback.base (fun j => (terminal.from ((X j).left) :
      (X j).left ⟶ ⊤_ Scheme.{u}))) := by
    refine widePullback_base_mem (C := Scheme.{u}) (@IsSeparated) ?_ ?_ ?_ ?_ _ _ ?_
    · intro X; infer_instance
    · intro X Y Z f g hf hg; haveI := hf; haveI := hg; infer_instance
    · intro X Y Y' S f g f' g' h hg
      exact MorphismProperty.of_isPullback (P := @IsSeparated) h hg
    · intro X Y e _; infer_instance
    · intro j; infer_instance
  haveI : Mono m := by
    refine ⟨fun {W} a b hab => ?_⟩
    have hπ : ∀ j, a ≫ (WidePullback.π f j).left = b ≫ (WidePullback.π f j).left := by
      intro j
      have := congrArg (· ≫ WidePullback.π (fun j => (terminal.from ((X j).left) :
        (X j).left ⟶ ⊤_ Scheme.{u})) j) hab
      simpa [m] using this
    have hbase : a ≫ (WidePullback.base f).left = b ≫ (WidePullback.base f).left := by
      rw [← WidePullback.π_arrow f j0, Over.comp_left, ← Category.assoc, hπ j0, Category.assoc]
    have hw : b ≫ (widePullback B X f).hom = a ≫ (widePullback B X f).hom := by
      rw [← Over.w (WidePullback.base f), ← Category.assoc, ← Category.assoc, hbase]
    let Wo : Over T := Over.mk (a ≫ (widePullback B X f).hom)
    let a' : Wo ⟶ widePullback B X f := Over.homMk a
    let b' : Wo ⟶ widePullback B X f := Over.homMk b hw
    have : a' = b' := by
      refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
      · ext1; simpa [a', b'] using hπ j
      · ext1; simpa [a', b'] using hbase
    exact congrArg (·.left) this
  haveI : IsSeparated m := inferInstance
  refine ⟨?_⟩
  have : (terminal.from (widePullback B X f).left) = m ≫ WidePullback.base
      (fun j => (terminal.from ((X j).left) : (X j).left ⟶ ⊤_ Scheme.{u})) :=
    Subsingleton.elim _ _
  rw [this]
  infer_instance

/-- Pulling back a global function along a morphism commutes with composition. -/
private lemma appTop_comp_eq_aux {X Y Z P P' : Scheme.{u}} (e : X ⟶ Y) (g : Y ⟶ Z) (x : X ⟶ Z)
    (hx : e ≫ g = x) (ψ : Y ⟶ P) (ψ' : Z ⟶ P') (t : Γ(P, ⊤)) (t' : Γ(P', ⊤))
    (h : ψ.appTop t = (g ≫ ψ').appTop t') : (e ≫ ψ).appTop t = (x ≫ ψ').appTop t' := by
  subst hx
  have h1 : ∀ {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (s : Γ(C, ⊤)),
      (a ≫ b).appTop s = a.appTop (b.appTop s) := fun a b s => rfl
  rw [h1, h, ← h1, ← Category.assoc]

end WidePullbackAux

section Points

open scoped MonObj

/-- The diagonalizable group scheme `Spec k[N]` over `Spec k`. -/
private noncomputable abbrev Hk (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))

/-- The `k`-points of `Spec k[N]`. -/
private abbrev Pk (k : Type u) [Field k] (N : Type u) [AddCommGroup N] : Type u :=
  𝟙_ (Over (Spec (.of k))) ⟶ Hk k N

/-- The automorphism of `X` given by a `k`-point of `H`. -/
private noncomputable def sig {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {X : Over (Spec (.of k))} [ModObj (Hk k N) X] (h : Pk k N) : X ⟶ X :=
  lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := Hk k N) (X := X)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N]
  [Finite N]

section Copies

open Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms in
private lemma bijective_evalAlg' {k : Type u} [Field k] {N : Type u} [AddCommGroup N] [Finite N]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Function.Bijective (Pi.algHom k (fun _ : Pts k N => k) (fun s => ptAlg s)) := by
  let E : (AddMonoidAlgebra k N →ₐ[k] k) ≃ AddChar N k :=
    (AddMonoidAlgebra.lift k k N).symm.trans AddChar.toMonoidHomEquiv.symm
  let e : Pts k N ≃ AddChar N k := (Equiv.ofBijective ptAlg ptAlg_bijective).trans E
  have h0 := bijective_addMonoidAlgebra_lift_addChar (k := k) (N := N)
  have h1 : Function.Bijective (fun g : AddChar N k → k => g ∘ e) :=
    (Equiv.arrowCongr e.symm (Equiv.refl k)).bijective
  have : (Pi.algHom k (fun _ : Pts k N => k) (fun s => ptAlg s) : _ → _) =
      (fun g : AddChar N k → k => g ∘ e) ∘
        (Pi.algHom k (fun _ : AddChar N k => k)
          fun ψ => AddMonoidAlgebra.lift k k N ψ.toMonoidHom) := by
    ext F s
    simp only [Function.comp_apply, Pi.algHom_apply, Equiv.trans_apply, Equiv.ofBijective_apply, e, E]
    rw [show (AddChar.toMonoidHomEquiv.symm
      ((AddMonoidAlgebra.lift k k N).symm (ptAlg s))).toMonoidHom =
        (AddMonoidAlgebra.lift k k N).symm (ptAlg s) from
          AddChar.toMonoidHomEquiv.apply_symm_apply _]
    simp
  rw [this]
  exact h1.comp h0

open Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms in
private lemma finite_pts' {k : Type u} [Field k] {N : Type u} [AddCommGroup N] [Finite N]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] : Finite (Pts k N) := by
  classical
  haveI : Module.Finite k (Pts k N → k) :=
    Module.Finite.of_surjective (Pi.algHom k (fun _ : Pts k N => k) (fun s => ptAlg s)).toLinearMap
      (bijective_evalAlg' (k := k) (N := N)).2
  exact (Pi.linearIndependent_single_one (Pts k N) k).finite

open Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms in
private lemma isColimit_points' {k : Type u} [Field k] {N : Type u} [AddCommGroup N] [Finite N]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Nonempty (IsColimit (Cofan.mk (f := fun _ : Pts k N => (𝟙_ (Over (Spec (.of k)))).left)
      (Hs k N).left (fun s => s.left))) := by
  haveI := finite_pts' (k := k) (N := N)
  have hΦ := bijective_evalAlg' (k := k) (N := N)
  set Φ := Pi.algHom k (fun _ : Pts k N => k) (fun s => ptAlg s) with hΦdef
  haveI : IsIso (CommRingCat.ofHom Φ.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hΦ
  have hdesc : Sigma.desc (fun s : Pts k N => Spec.map (CommRingCat.ofHom (ptAlg s).toRingHom)) =
      sigmaSpec (fun _ : Pts k N => CommRingCat.of k) ≫
        Spec.map (CommRingCat.ofHom Φ.toRingHom) := by
    refine Sigma.hom_ext _ _ fun s => ?_
    rw [Sigma.ι_desc, ← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
    rfl
  haveI : IsIso (Sigma.desc (Cofan.mk (f := fun _ : Pts k N => Spec (.of k))
      (Spec (.of (AddMonoidAlgebra k N)))
      (fun s => Spec.map (CommRingCat.ofHom (ptAlg s).toRingHom))).inj) := by
    show IsIso (Sigma.desc (fun s : Pts k N => Spec.map (CommRingCat.ofHom (ptAlg s).toRingHom)))
    rw [hdesc]
    infer_instance
  have key := Cofan.isColimitOfIsIsoSigmaDesc (Cofan.mk (f := fun _ : Pts k N => Spec (.of k))
      (Spec (.of (AddMonoidAlgebra k N)))
      (fun s => Spec.map (CommRingCat.ofHom (ptAlg s).toRingHom)))
  have hfun : (fun s : Pts k N => s.left) =
      fun s => Spec.map (CommRingCat.ofHom (ptAlg s).toRingHom) := funext left_eq_ptAlg
  rw [hfun]
  exact ⟨key⟩

end Copies

private lemma finite_Pk : Finite (Pk k N) := by
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity k (AddMonoid.exponent N) :=
    Helpers_lem_tzn1_qt_kernel_characters.hasEnoughRoots _
  exact finite_pts' (k := k) (N := N)

/-- Morphisms out of `H` are determined by their values on the `k`-points. -/
private lemma hom_ext_pts {T : Over (Spec (.of k))} (a b : Hk k N ⟶ T)
    (h : ∀ s : Pk k N, s ≫ a = s ≫ b) : a = b := by
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity k (AddMonoid.exponent N) :=
    Helpers_lem_tzn1_qt_kernel_characters.hasEnoughRoots _
  haveI := finite_pts' (k := k) (N := N)
  obtain ⟨hG⟩ := isColimit_points' (k := k) (N := N)
  obtain ⟨hc⟩ :=
    Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms.isColimit_tensor_points
      (Hk k N) hG (𝟙_ (Over (Spec (.of k))))
  have key : (ρ_ (Hk k N)).hom ≫ a = (ρ_ (Hk k N)).hom ≫ b := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun s => ?_
    have e : lift (toUnit (𝟙_ (Over (Spec (.of k)))) ≫ s) (𝟙 (𝟙_ (Over (Spec (.of k))))) ≫
        (ρ_ (Hk k N)).hom = s := by simp
    change lift (toUnit (𝟙_ (Over (Spec (.of k)))) ≫ s) (𝟙 (𝟙_ (Over (Spec (.of k))))) ≫
      (ρ_ (Hk k N)).hom ≫ a = lift (toUnit (𝟙_ (Over (Spec (.of k)))) ≫ s)
        (𝟙 (𝟙_ (Over (Spec (.of k))))) ≫ (ρ_ (Hk k N)).hom ≫ b
    rw [← Category.assoc, e, ← Category.assoc, e]
    exact h s
  exact (cancel_epi _).1 key

/-- A `k`-point of an `H`-scheme is fixed by `H` (orbit map constant) iff it is fixed by every
`k`-point of `H`. -/
private lemma fixed_iff_forall_pts {X : Over (Spec (.of k))} [ModObj (Hk k N) X]
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    lift (𝟙 (Hk k N)) (toUnit (Hk k N) ≫ p) ≫ ModObj.smul (M := Hk k N) (X := X) =
      toUnit (Hk k N) ≫ p ↔ ∀ h : Pk k N, p ≫ sig h = p := by
  have key : ∀ s : Pk k N, s ≫ lift (𝟙 (Hk k N)) (toUnit (Hk k N) ≫ p) ≫
      ModObj.smul (M := Hk k N) (X := X) = p ≫ sig s := by
    intro s
    have h1 : s ≫ lift (𝟙 (Hk k N)) (toUnit (Hk k N) ≫ p) = lift s p := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h2 : p ≫ lift (toUnit X ≫ s) (𝟙 X) = lift s p := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h1, sig, ← Category.assoc, h2]
  refine ⟨fun h s => ?_, fun h => ?_⟩
  · have := key s
    rw [h] at this
    rw [← this]
    simp
  · refine hom_ext_pts _ _ fun s => ?_
    rw [key s, h s]
    simp

private lemma isIso_sig {X : Over (Spec (.of k))} [ModObj (Hk k N) X] (h : Pk k N) :
    IsIso (sig (X := X) h) := by
  obtain ⟨ρ, hρ⟩ := ModObj.exists_monoidHom_aut (C := Over (Spec (.of k))) (Hk k N) X
  have : (ρ h).asIso.hom = sig (X := X) h := hρ h
  rw [← this]
  infer_instance

private lemma isModHom_iff_sig {X Y : Over (Spec (.of k))} [ModObj (Hk k N) X]
    [ModObj (Hk k N) Y] (φ : X ⟶ Y) :
    IsModHom (Hk k N) φ ↔ ∀ h : Pk k N, sig (X := X) h ≫ φ = φ ≫ sig (X := Y) h := by
  rw [isModHom_iff_forall_point_smul_comp]
  simp only [sig, Category.assoc]

/-- An open `H`-stable subscheme of an `H`-scheme is an `H`-scheme, and the inclusion is
equivariant. -/
private lemma exists_modObj_restrict {Z Y : Over (Spec (.of k))} [ModObj (Hk k N) Z]
    (emb : Y ⟶ Z) [IsOpenImmersion emb.left]
    (hstab : ∀ h : Pk k N,
      Set.range (emb.left ≫ (sig (X := Z) h).left).base ⊆ Set.range emb.left.base) :
    ∃ _ : ModObj (Hk k N) Y, ∀ h : Pk k N, sig (X := Y) h ≫ emb = emb ≫ sig (X := Z) h := by
  obtain ⟨ρ, hρ⟩ := ModObj.exists_monoidHom_aut (C := Over (Spec (.of k))) (Hk k N) Z
  have hρ' : ∀ h : Pk k N, (ρ h).asIso.hom = sig (X := Z) h := hρ
  haveI : Mono emb := (Over.forget _).mono_of_mono_map
    (by simpa using inferInstanceAs (Mono emb.left))
  let τ₀ : ∀ h : Pk k N, Y ⟶ Y := fun h =>
    Over.homMk (IsOpenImmersion.lift emb.left (emb.left ≫ (sig (X := Z) h).left) (hstab h)) (by
      rw [← Over.w emb, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
        Over.w (sig (X := Z) h)])
  have hτι : ∀ h, τ₀ h ≫ emb = emb ≫ sig (X := Z) h := fun h => by
    ext1; simp [τ₀]
  have hσ1 : sig (X := Z) (1 : Pk k N) = 𝟙 Z := by rw [← hρ', map_one]; rfl
  have hσmul : ∀ g h : Pk k N, sig (X := Z) (g * h) = sig h ≫ sig g := by
    intro g h; rw [← hρ', ← hρ', ← hρ', map_mul]; rfl
  have hτ1 : τ₀ 1 = 𝟙 Y := by rw [← cancel_mono emb, hτι, hσ1]; simp
  have hτmul : ∀ g h : Pk k N, τ₀ (g * h) = τ₀ h ≫ τ₀ g := by
    intro g h
    apply (cancel_mono emb).1
    calc τ₀ (g * h) ≫ emb = emb ≫ sig (X := Z) (g * h) := hτι _
      _ = emb ≫ sig h ≫ sig g := by rw [hσmul]
      _ = (τ₀ h ≫ emb) ≫ sig g := by rw [hτι, Category.assoc]
      _ = (τ₀ h ≫ τ₀ g) ≫ emb := by rw [Category.assoc, Category.assoc, hτι g]
  let τ : Pk k N →* Aut Y :=
    { toFun := fun g => Aut.of ⟨τ₀ g, τ₀ g⁻¹, by rw [← hτmul, inv_mul_cancel, hτ1],
        by rw [← hτmul, mul_inv_cancel, hτ1]⟩
      map_one' := by apply Aut.ext; apply Iso.ext; exact hτ1
      map_mul' := by intro g g'; apply Aut.ext; apply Iso.ext; exact hτmul g g' }
  obtain ⟨m, hact⟩ := exists_modObj_of_monoidHom_aut Y τ
  refine ⟨m, fun h => ?_⟩
  have : sig (X := Y) h = τ₀ h := hact h
  rw [this, hτι]

private lemma sig_one {X : Over (Spec (.of k))} [ModObj (Hk k N) X] :
    sig (X := X) (1 : Pk k N) = 𝟙 X := by
  obtain ⟨ρ, hρ⟩ := ModObj.exists_monoidHom_aut (C := Over (Spec (.of k))) (Hk k N) X
  have : ∀ h : Pk k N, (ρ h).asIso.hom = sig (X := X) h := hρ
  rw [← this, map_one]; rfl

/-- The family of translates `φ ≫ σ_h`. -/
private noncomputable abbrev Fam {S U : Over (Spec (.of k))} [ModObj (Hk k N) S] (φ : U ⟶ S) :
    Pk k N → (U ⟶ S) := fun h =>
  φ ≫ lift (toUnit S ≫ h) (𝟙 S) ≫ ModObj.smul (M := Hk k N) (X := S)

/-- The wide fibre product of the translates. -/
private noncomputable abbrev ZW {S U : Over (Spec (.of k))} [ModObj (Hk k N) S] (φ : U ⟶ S)
    [HasWidePullback S (fun _ : Pk k N => U) (Fam φ)] : Over (Spec (.of k)) :=
  widePullback S (fun _ : Pk k N => U) (Fam φ)

/-- The construction of the stable affine neighbourhood in the wide fibre product. -/
private lemma exists_stable_affine_cover {S_o U_o : Over (Spec (.of k))} [ModObj (Hk k N) S_o]
    (φo : U_o ⟶ S_o) [IsAffine U_o.left] [Etale φo.left]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ S_o) (hw : ∀ h : Pk k N, w ≫ sig h = w)
    (x_o : 𝟙_ (Over (Spec (.of k))) ⟶ U_o) (hx : x_o ≫ φo = w) :
    ∃ (S' : Scheme.{u}) (_ : IsAffine S') (gS : S' ⟶ U_o.left) (_ : Etale (gS ≫ φo.left))
      (_ : ModObj (Hk k N) (Over.mk ((gS ≫ φo.left) ≫ S_o.hom)))
      (_ : IsModHom (Hk k N) (Over.homMk (U := Over.mk ((gS ≫ φo.left) ≫ S_o.hom)) (V := S_o)
        (gS ≫ φo.left)))
      (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((gS ≫ φo.left) ≫ S_o.hom)),
      (∀ h : Pk k N, w' ≫ sig h = w') ∧
      w' ≫ Over.homMk (U := Over.mk ((gS ≫ φo.left) ≫ S_o.hom)) (V := S_o) (gS ≫ φo.left) = w ∧
      w'.left ≫ gS = x_o.left := by
  classical
  haveI := finite_Pk (k := k) (N := N)
  haveI : Fintype (Pk k N) := Fintype.ofFinite _
  haveI : Nonempty (Pk k N) := ⟨1⟩
  haveI : HasWidePullback S_o (fun _ : Pk k N => U_o) (Fam φo) := inferInstance
  obtain ⟨mZ, hperm, hmod⟩ := exists_modObj_widePullback_smul_comp_π (k := k) (N := N)
    (S := S_o) (U := U_o) φo
  have hF : ∀ h : Pk k N, Fam φo h = φo ≫ sig h := fun h => rfl
  have hπ1 : WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo = WidePullback.base (Fam φo) := by
    have := WidePullback.π_arrow (Fam φo) (1 : Pk k N)
    rw [hF, sig_one] at this
    simpa using this
  have hΦ : ∀ h : Pk k N, sig (X := ZW φo) h ≫ (WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo) =
      (WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo) ≫ sig h :=
    (isModHom_iff_sig (X := ZW φo) _).mp hmod
  have hsigπ : ∀ h j : Pk k N, sig (X := ZW φo) h ≫ WidePullback.π (Fam φo) j =
      WidePullback.π (Fam φo) (h⁻¹ * j) := by
    intro h j
    unfold sig
    rw [Category.assoc]
    exact hperm h j
  let z : 𝟙_ (Over (Spec (.of k))) ⟶ ZW φo := WidePullback.lift w (fun _ => x_o) (fun h => by
    rw [hF, ← Category.assoc, hx]
    exact hw h)
  have hzπ : ∀ j, z ≫ WidePullback.π (Fam φo) j = x_o := fun j => by simp [z]
  have hzb : z ≫ WidePullback.base (Fam φo) = w := by simp [z]
  have hzfix : ∀ h : Pk k N, z ≫ sig (X := ZW φo) h = z := by
    intro h
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Category.assoc, hsigπ, hzπ, hzπ]
    · calc (z ≫ sig (X := ZW φo) h) ≫ WidePullback.base (Fam φo)
          = z ≫ sig (X := ZW φo) h ≫ (WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo) := by
            rw [Category.assoc, hπ1]
        _ = z ≫ (WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo) ≫ sig h := by rw [hΦ]
        _ = (z ≫ WidePullback.base (Fam φo)) ≫ sig h := by rw [hπ1, ← Category.assoc]
        _ = z ≫ WidePullback.base (Fam φo) := by rw [hzb]; exact hw h
  haveI : (ZW φo).left.IsSeparated :=
    isSeparated_widePullback_left (B := S_o) (fun _ : Pk k N => U_o) (Fam φo)
  have hzpt : ∀ h : Pk k N, (lift (toUnit (ZW φo) ≫ h) (𝟙 (ZW φo)) ≫
      ModObj.smul (M := Hk k N) (X := ZW φo)).left.base
        (z.left (IsLocalRing.closedPoint k)) = z.left (IsLocalRing.closedPoint k) := by
    intro h
    have e : z.left ≫ (sig (X := ZW φo) h).left = z.left := by
      rw [← Over.comp_left, hzfix h]
    exact congrArg (fun m => m (IsLocalRing.closedPoint k)) e
  obtain ⟨W, hWaff, hzW, hWstab⟩ := exists_isAffineOpen_image_smul_eq_of_forall_smul_eq
    (Z := ZW φo) (z.left (IsLocalRing.closedPoint k)) hzpt
  have hbaseleft : (WidePullback.base (Fam φo)).left =
      (WidePullback.π (Fam φo) (1 : Pk k N)).left ≫ φo.left := by
    rw [← hπ1, Over.comp_left]
  let gS : W.toScheme ⟶ U_o.left := W.ι ≫ (WidePullback.π (Fam φo) (1 : Pk k N)).left
  have hξ : gS ≫ φo.left = W.ι ≫ (WidePullback.base (Fam φo)).left := by
    rw [hbaseleft, Category.assoc]
  let emb : Over.mk ((gS ≫ φo.left) ≫ S_o.hom) ⟶ ZW φo := Over.homMk W.ι (by
    show W.ι ≫ (ZW φo).hom = (gS ≫ φo.left) ≫ S_o.hom
    rw [← Over.w (WidePullback.base (Fam φo)), hξ, Category.assoc])
  haveI : IsOpenImmersion emb.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hstab : ∀ h : Pk k N,
      Set.range (emb.left ≫ (sig (X := ZW φo) h).left).base ⊆ Set.range emb.left.base := by
    intro h t ht
    obtain ⟨y, rfl⟩ := ht
    have hy : W.ι y ∈ (W : Set (ZW φo).left) := y.2
    have h3 := Set.mem_image_of_mem
      ⇑(Over.Hom.left (lift (toUnit (ZW φo) ≫ h) (𝟙 (ZW φo)) ≫
        ModObj.smul (M := Hk k N) (X := ZW φo))) hy
    rwa [hWstab h, ← Scheme.Opens.range_ι] at h3
  obtain ⟨mY, hY⟩ := exists_modObj_restrict emb hstab
  have hetale : Etale (gS ≫ φo.left) := by
    rw [hξ]
    haveI : Etale (WidePullback.base (Fam φo)).left :=
      etale_widePullback_base_left (B := S_o) (fun _ : Pk k N => U_o) (Fam φo) (fun j => by
        show Etale (φo ≫ sig j).left
        rw [Over.comp_left]
        haveI := isIso_sig (X := S_o) j
        haveI : IsIso (sig (X := S_o) j).left := (Over.forget _).map_isIso (sig (X := S_o) j)
        infer_instance)
    infer_instance
  have hξ' : Over.homMk (U := Over.mk ((gS ≫ φo.left) ≫ S_o.hom)) (V := S_o) (gS ≫ φo.left) =
      emb ≫ (WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo) := by
    ext1
    simp [gS, emb]
  have hmodY : IsModHom (Hk k N) (Over.homMk (U := Over.mk ((gS ≫ φo.left) ≫ S_o.hom))
      (V := S_o) (gS ≫ φo.left)) := by
    rw [hξ']
    refine (isModHom_iff_sig _).mpr fun h => ?_
    calc sig h ≫ (emb ≫ WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo)
        = (sig h ≫ emb) ≫ WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo :=
          (Category.assoc _ _ _).symm
      _ = (emb ≫ sig h) ≫ WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo := by rw [hY h]
      _ = emb ≫ sig h ≫ WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo := Category.assoc _ _ _
      _ = emb ≫ (WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo) ≫ sig h := by rw [hΦ h]
      _ = (emb ≫ WidePullback.π (Fam φo) (1 : Pk k N) ≫ φo) ≫ sig h :=
          (Category.assoc _ _ _).symm
  haveI : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hzrange : ∀ y, z.left y ∈ Set.range W.ι := by
    intro y
    have : y = IsLocalRing.closedPoint k := Subsingleton.elim (α := Spec (.of k)) _ _
    subst this
    rw [Scheme.Opens.range_ι]
    exact hzW
  let zW : Spec (.of k) ⟶ W.toScheme := IsOpenImmersion.lift W.ι z.left (by
    rintro _ ⟨y, rfl⟩
    exact hzrange y)
  have hzW' : zW ≫ W.ι = z.left := IsOpenImmersion.lift_fac _ _ _
  let w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((gS ≫ φo.left) ≫ S_o.hom) := Over.homMk zW (by
    have h1 : W.ι ≫ (ZW φo).hom = (gS ≫ φo.left) ≫ S_o.hom := Over.w emb
    have h2 := Over.w z
    show zW ≫ (gS ≫ φo.left) ≫ S_o.hom = (𝟙_ (Over (Spec (.of k)))).hom
    rw [← h2, ← h1, ← Category.assoc, hzW'])
  have hw'emb : w' ≫ emb = z := Over.OverMorphism.ext hzW'
  refine ⟨W.toScheme, (hWaff : IsAffine W.toScheme), gS, hetale, mY, hmodY, w', ?_, ?_, ?_⟩
  · intro h
    apply (cancel_mono emb).1
    calc (w' ≫ sig h) ≫ emb = w' ≫ sig h ≫ emb := Category.assoc _ _ _
      _ = w' ≫ emb ≫ sig h := by rw [hY h]
      _ = (w' ≫ emb) ≫ sig h := (Category.assoc _ _ _).symm
      _ = w' ≫ emb := by rw [hw'emb, hzfix h]
      _ = _ := by rw [hw'emb]
  · rw [hξ', ← Category.assoc, hw'emb, ← Category.assoc, hzπ, hx]
  · show zW ≫ W.ι ≫ (WidePullback.π (Fam φo) (1 : Pk k N)).left = x_o.left
    rw [← Category.assoc, hzW', ← Over.comp_left, hzπ]

/-- An equivariant étale cover of `S` by an affine scheme, through an étale map from `U`, mapping
into a given open of the base. -/
private lemma exists_equivariant_etale_cover {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {f : S ⟶ B} [ModObj (Hk k N) (Over.mk (f ≫ sB))]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)) (hw : ∀ h : Pk k N, w ≫ sig h = w)
    {U : Scheme.{u}} (φ : U ⟶ S) [Etale φ] (x : Spec (.of k) ⟶ U) (hx : x ≫ φ = w.left)
    (V' : B.Opens) (hV' : f.base (w.left (IsLocalRing.closedPoint k)) ∈ V') :
    ∃ (S' : Scheme.{u}) (_ : IsAffine S') (g : S' ⟶ U) (ξ : S' ⟶ S) (_ : ξ = g ≫ φ)
      (_ : Etale ξ)
      (_ : ModObj (Hk k N) (Over.mk (ξ ≫ f ≫ sB)))
      (_ : IsModHom (Hk k N) (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB))
        (V := Over.mk (f ≫ sB)) ξ))
      (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (ξ ≫ f ≫ sB)),
      (∀ h : Pk k N, w' ≫ sig h = w') ∧
      w' ≫ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ = w ∧
      w'.left ≫ g = x ∧ Set.range (ξ ≫ f).base ⊆ (V' : Set B) := by
  haveI : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let U'0 : U.Opens := (φ ≫ f) ⁻¹ᵁ V'
  have hxpt : φ.base (x (IsLocalRing.closedPoint k)) = w.left (IsLocalRing.closedPoint k) :=
    congrArg (fun m => m (IsLocalRing.closedPoint k)) hx
  have hxU'0 : x (IsLocalRing.closedPoint k) ∈ U'0 := by
    show f.base (φ.base (x (IsLocalRing.closedPoint k))) ∈ V'
    rw [hxpt]
    exact hV'
  obtain ⟨U₀, hU₀aff, hxU₀, hU₀sub⟩ := exists_isAffineOpen_mem_and_subset
    (X := U) (U := U'0) hxU'0
  haveI : Etale (U₀.ι ≫ φ) := inferInstance
  haveI : IsAffine U₀.toScheme := hU₀aff
  let φo : Over.mk ((U₀.ι ≫ φ) ≫ f ≫ sB) ⟶ Over.mk (f ≫ sB) :=
    Over.homMk (U₀.ι ≫ φ) (by simp)
  haveI : IsAffine (Over.mk ((U₀.ι ≫ φ) ≫ f ≫ sB)).left := hU₀aff
  haveI : Etale φo.left := inferInstanceAs (Etale (U₀.ι ≫ φ))
  have hrangex : Set.range x ⊆ Set.range U₀.ι := by
    rintro _ ⟨y, rfl⟩
    have : y = IsLocalRing.closedPoint k := Subsingleton.elim (α := Spec (.of k)) _ _
    subst this
    rw [Scheme.Opens.range_ι]
    exact hxU₀
  let x₀ : Spec (.of k) ⟶ U₀.toScheme := IsOpenImmersion.lift U₀.ι x hrangex
  have hx₀ : x₀ ≫ U₀.ι = x := IsOpenImmersion.lift_fac _ _ _
  have hx₀φ : x₀ ≫ (U₀.ι ≫ φ) = w.left := by rw [← Category.assoc, hx₀, hx]
  let x_o : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((U₀.ι ≫ φ) ≫ f ≫ sB) := Over.homMk x₀ (by
    show x₀ ≫ (U₀.ι ≫ φ) ≫ f ≫ sB = (𝟙_ (Over (Spec (.of k)))).hom
    rw [← Category.assoc, hx₀φ]
    exact Over.w w)
  have hxo : x_o ≫ φo = w := Over.OverMorphism.ext hx₀φ
  obtain ⟨S', hS', gS, hgS, mY, hmodY, w', hw'fix, hw'w, hw'x⟩ :=
    exists_stable_affine_cover φo w hw x_o hxo
  refine ⟨S', hS', gS ≫ U₀.ι, gS ≫ φo.left, (Category.assoc _ _ _).symm, hgS, mY, hmodY, w',
    hw'fix, hw'w, ?_, ?_⟩
  · calc w'.left ≫ gS ≫ U₀.ι = (w'.left ≫ gS) ≫ U₀.ι := (Category.assoc _ _ _).symm
      _ = x_o.left ≫ U₀.ι := by rw [hw'x]
      _ = x := hx₀
  · rintro _ ⟨y, rfl⟩
    have h0 : U₀.ι (gS y) ∈ (U₀ : Set U) := (gS y).2
    exact hU₀sub h0

end Points

/-- **Equivariant étale neighbourhoods carrying a chart.** Let the finite diagonalizable group
`H = Spec k[N]` act on the `B`-scheme `(S, D_S, f)`, let `w` be a `k`-point of `S` fixed by `H`,
and let `c = (V, u, Q, θ, m, φ, ψ₀)` be a toroidal chart at `w` with a `k`-point `x` of `U` over
`w`. Then there are an affine open `V' ⊆ V`, an affine scheme `S̃` with an `H`-action, an
`H`-equivariant étale morphism `ξ : S̃ ⟶ S`, an `H`-fixed `k`-point `w̃` of `S̃` over `w` and an
étale `ψ : S̃ ⟶ V' ×_{𝔸^r} 𝔸_Q × 𝔸^m` with `ψ(w̃) = ψ₀(x)` such that
`(V', u|_{V'}, Q, θ, m, ξ, ψ)` is a toroidal chart at `w`. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood"]
public theorem ToroidalChartOverBase.exists_equivariant_etale_neighborhood {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B} {DS : S.IdealSheafData}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hw : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w)
    (c : ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k)))
    (x : Spec (.of k) ⟶ c.U) (hx : x ≫ c.φ = w.left) :
    ∃ (V' : B.Opens) (hV' : V' ≤ c.V), IsAffineOpen V' ∧
    ∃ (S' : Scheme.{u}) (_ : IsAffine S') (ξ : S' ⟶ S) (_ : Etale ξ)
      (_ : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (Over.mk (ξ ≫ f ≫ sB)))
      (_ : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ))
      (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (ξ ≫ f ≫ sB)),
      lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
          (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w') ≫
          ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
            (X := Over.mk (ξ ≫ f ≫ sB)) =
        toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w' ∧
      w' ≫ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ = w ∧
      IsBaseChart sB DB (f.base (w.left (IsLocalRing.closedPoint k))) V'
        (fun i ↦ B.presheaf.map (homOfLE hV').op (c.u i)) ∧
      w.left (IsLocalRing.closedPoint k) ∈ Set.range ξ.base ∧
      Set.range (ξ ≫ f).base ⊆ (V' : Set B) ∧
      let a : V'.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦
              V'.topIso.inv (B.presheaf.map (homOfLE hV').op (c.u i.down))) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(V'.toScheme, ⊤))
      let a₀ : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤))
      let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
          Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
      ∃ ψ : S' ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b), Etale ψ ∧
        ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ V'.ι =
          ξ ≫ f ∧
        DS.comap ξ = ((monoidToricBoundary k c.Q).comap
          ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b)).comap ψ ∧
        w'.left ≫ ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
            pullback.snd a b =
          x ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a₀ b) ↘ pullback a₀ b) ≫
            pullback.snd a₀ b ∧
        ∀ j : ULift.{u} (Fin c.m),
          (w'.left ≫ ψ).appTop (AffineSpace.coord (pullback a b) j) =
            (x ≫ c.ψ).appTop (AffineSpace.coord (pullback a₀ b) j) := by
  classical
  have hfw : f.base (w.left (IsLocalRing.closedPoint k)) ∈ c.V := c.isBaseChart.mem
  have hex := exists_isAffineOpen_mem_and_subset
    (X := B) (x := f.base (w.left (IsLocalRing.closedPoint k))) (U := c.V) hfw
  obtain ⟨V', hV'aff, hfwV', hV'sub⟩ := hex
  have hV' : V' ≤ c.V := fun y hy => hV'sub hy
  haveI := c.etale_φ
  have hw' : ∀ h : Pk k N, w ≫ sig h = w := (fixed_iff_forall_pts w).mp hw
  have hcov := exists_equivariant_etale_cover w hw' c.φ x hx V' hfwV'
  obtain ⟨S', hS', g, ξ, hξ, hξe, mY, hmodY, w', hw'fix, hw'w, hw'x, hrange⟩ := hcov
  subst hξ
  haveI hge : Etale g :=
    MorphismProperty.of_postcomp (@Etale) (W' := @Etale) g c.φ inferInstance hξe
  have hwξ : w'.left ≫ (g ≫ c.φ) = w.left := congrArg (fun m => m.left) hw'w
  have hwr : w.left (IsLocalRing.closedPoint k) ∈ Set.range (g ≫ c.φ).base :=
    ⟨w'.left (IsLocalRing.closedPoint k),
      congrArg (fun m => m (IsLocalRing.closedPoint k)) hwξ⟩
  have hrange' : Set.range (g ≫ c.φ ≫ f).base ⊆ (V' : Set B) := by
    have e : (g ≫ c.φ) ≫ f = g ≫ c.φ ≫ f := Category.assoc _ _ _
    rw [e] at hrange
    exact hrange
  have hch := ToroidalChartOverBase.exists_etale_comp_of_le c V' hV' g hwr hrange'
  obtain ⟨hbase, hψ⟩ := hch
  refine ⟨V', hV', hV'aff, S', hS', g ≫ c.φ, hξe, mY, hmodY, w',
    (fixed_iff_forall_pts w').mpr hw'fix, hw'w, hbase, hwr, hrange, ?_⟩
  obtain ⟨ψ, hψe, hfst, hcomap, hsnd, hcoord⟩ := hψ
  refine ⟨ψ, hψe, hfst, hcomap, ?_, ?_⟩
  · exact (congrArg (fun m => w'.left ≫ m) hsnd).trans
      ((Category.assoc w'.left g _).symm.trans (congrArg (fun m => m ≫ _) hw'x))
  · intro j
    exact appTop_comp_eq_aux w'.left g x hw'x ψ c.ψ _ _ (hcoord j)

end MMP
