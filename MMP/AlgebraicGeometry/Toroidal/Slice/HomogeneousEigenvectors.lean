module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.DiagonalizablePoints
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.ActionFromAutomorphismsAux

/-!
# Homogeneous sections are eigenvectors of the points

Let `H = Spec k[N]` be the finite diagonalizable group of a finite abelian group `N = X(H)` over a
field `k` with enough roots of unity, acting on a `k`-scheme `X` by `act : H × X → X`. For a
`k`-point `h` of `H` let `σ_h : X → X` be the composite of `X ≅ {h} × X ↪ H × X` with `act`, let
`W ⊆ X` be an open subset with `σ_h(W) = W` for every `h`, and let `ρ_h : 𝒪_X(W) → 𝒪_X(W)` be the
pullback along `σ_h|_W`. Then a section `a ∈ 𝒪_X(W)` is homogeneous of degree `λ ∈ N`, i.e.
`act^* a = λ ⊗ a` on `H × W`, if and only if `ρ_h(a) = λ(h) a` for every point `h`.

The proof uses that `H` is the disjoint union of its `k`-points
(`bijective_addMonoidAlgebra_lift_addChar`), so that `𝒪(H × W) = ∏_h 𝒪_X(W)`, with `act^* a`
corresponding to `(ρ_h(a))_h` and `λ ⊗ a` to `(λ(h) a)_h`.

## Main results

* `mem_homogeneousSections_iff_forall_app_eq_mul`: `a ∈ homogeneousSections λ X W` if and only
  if `ρ_h(a) = λ(h) a` for every `k`-point `h` of `Spec k[N]`.

## Implementation notes

* As in `homogeneousSections`, the group `H` is `Spec k[N]` viewed over `Spec k`, the action is a
  `CategoryTheory.ModObj` structure, and the points of `H` are the morphisms
  `𝟙_ (Over (Spec k)) ⟶ H`. The composite `X ≅ {h} × X ↪ H × X → X` is
  `lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`.
* `σ_h(W) = W` is stated as `σ_h⁻¹(W) = W`; the two agree since `σ_h` is an automorphism with
  inverse `σ_{h⁻¹}`. The pullback `ρ_h` is `σ_h^* : 𝒪_X(W) → 𝒪_X(σ_h⁻¹ W)` followed by the
  identification `σ_h⁻¹ W = W`.
* The scalar `λ(h)` is the value of the monomial `λ ∈ k[N]` at `h`; as a section over `W` it is the
  pullback of `λ` along `X → Spec k → H` (the second map being `h`), restricted to `W`.
* Abramovich and Temkin work over `ℂ`; here `k` is any field with
  `HasEnoughRootsOfUnity k (AddMonoid.exponent N)`, which is what makes `Spec k[N]` the disjoint
  union of its `k`-points. Every algebraically closed field of characteristic zero qualifies.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Aux

open Limits Opposite
open Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms

/-- Sections over an open `U` of a scheme `K` covered by open immersions `f i : X ⟶ K` are
determined by their restrictions along the `f i`. -/
private lemma eq_of_forall_appLE {K X : Scheme.{u}} {ι : Type u} (f : ι → (X ⟶ K))
    [∀ i, IsOpenImmersion (f i)] (hsurj : ∀ z : K, ∃ i y, f i y = z) (U : K.Opens)
    (W : X.Opens) (hle : ∀ i, W ≤ f i ⁻¹ᵁ U) (hge : ∀ i, f i ⁻¹ᵁ U ≤ W)
    (s t : Γ(K, U)) (h : ∀ i, (f i).appLE U W (hle i) s = (f i).appLE U W (hle i) t) :
    s = t := by
  refine TopCat.Presheaf.section_ext K.sheaf U s t fun x hx => ?_
  obtain ⟨i, y, rfl⟩ := hsurj x
  have hy : y ∈ (f i) ⁻¹ᵁ U := hx
  have h1 := Scheme.Hom.germ_stalkMap (f i) U y hx
  have h2 : (K.presheaf.germ U (f i y) hx ≫ (f i).stalkMap y) s =
      (K.presheaf.germ U (f i y) hx ≫ (f i).stalkMap y) t := by
    rw [h1]
    simp only [CommRingCat.comp_apply]
    have h3 := congrArg (X.presheaf.germ W y (hge i hy)) (h i)
    simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply] at h3
    exact h3
  exact (ConcreteCategory.injective_of_mono_of_preservesPullback (f := (f i).stalkMap y)) h2

private lemma appLE_id_apply {X : Scheme.{u}} (g : X ⟶ X) (hg : g = 𝟙 X) (W : X.Opens)
    (h : W ≤ g ⁻¹ᵁ W) (a : Γ(X, W)) : g.appLE W W h a = a := by
  subst hg
  simp only [Scheme.Hom.appLE]
  have : X.presheaf.map (homOfLE h).op = 𝟙 _ := X.presheaf.map_id _
  rw [this]
  rfl

private lemma appLE_comp_apply {K X : Scheme.{u}} (act : K ⟶ X) (e : X ⟶ K) (W : X.Opens)
    (O : K.Opens) (a : Γ(X, W)) (h : O ≤ act ⁻¹ᵁ W) (hle : W ≤ e ⁻¹ᵁ O)
    (h' : W ≤ (e ≫ act) ⁻¹ᵁ W) :
    (e).appLE O W hle ((act.app W ≫ K.presheaf.map (homOfLE h).op) a) =
      ((e ≫ act).app W ≫ X.presheaf.map (homOfLE h').op) a := by
  have := Scheme.Hom.appLE_comp_appLE e act W O W h hle
  exact ConcreteCategory.congr_hom this a

private lemma appLE_const_apply {K X T : Scheme.{u}} (e : X ⟶ K) (fst : K ⟶ T) (χ : Γ(T, ⊤))
    (W : X.Opens) (O : K.Opens) (hle : W ≤ e ⁻¹ᵁ O) :
    e.appLE O W hle (K.presheaf.map (homOfLE (le_top (a := O))).op (fst.appTop χ)) =
      X.presheaf.map (homOfLE le_top).op ((e ≫ fst).appTop χ) := by
  have h1 := Scheme.Hom.map_appLE e (U := O) (U' := ⊤) (V := W) hle (homOfLE (le_top (a := O))).op
  have h2 := ConcreteCategory.congr_hom h1 (fst.appTop χ)
  simp only [CommRingCat.comp_apply] at h2
  rw [h2]
  rfl

/-- The scheme-theoretic form of the eigenvector criterion: if `K` is covered by open immersions
`e i : X ⟶ K` that are sections of `pr`, then an equation of sections over
`act⁻¹ W ⊓ pr⁻¹ W` holds iff it holds after pullback along every `e i`. -/
private lemma eq_iff_forall_appLE {K X T : Scheme.{u}} {ι : Type u} (e : ι → (X ⟶ K))
    [∀ i, IsOpenImmersion (e i)] (hsurj : ∀ z : K, ∃ i y, e i y = z)
    (act pr : K ⟶ X) (fst : K ⟶ T) (χ : Γ(T, ⊤)) (W : X.Opens)
    (hpr : ∀ i, e i ≫ pr = 𝟙 X) (hW : ∀ i, (e i ≫ act) ⁻¹ᵁ W = W) (a : Γ(X, W)) :
    (act.app W ≫ K.presheaf.map (homOfLE (inf_le_left (b := pr ⁻¹ᵁ W))).op) a =
      K.presheaf.map (homOfLE (le_top (a := act ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W))).op (fst.appTop χ) *
        (pr.app W ≫ K.presheaf.map (homOfLE (inf_le_right (a := act ⁻¹ᵁ W))).op) a ↔
    ∀ i, ((e i ≫ act).app W ≫ X.presheaf.map (homOfLE (hW i).ge).op) a =
      X.presheaf.map (homOfLE le_top).op ((e i ≫ fst).appTop χ) * a := by
  have hpt : ∀ i (x : X), pr (e i x) = x := fun i x => by
    have := congrArg (fun g => g x) (hpr i)
    exact this
  have hle : ∀ i, W ≤ e i ⁻¹ᵁ (act ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) := fun i x hx => by
    refine ⟨?_, ?_⟩
    · have : x ∈ (e i ≫ act) ⁻¹ᵁ W := by rw [hW i]; exact hx
      exact this
    · show pr (e i x) ∈ W
      rw [hpt]; exact hx
  have hge : ∀ i, e i ⁻¹ᵁ (act ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ≤ W := fun i x hx => by
    have : pr (e i x) ∈ W := hx.2
    rwa [hpt] at this
  have hL : ∀ i, (e i).appLE _ W (hle i)
      ((act.app W ≫ K.presheaf.map (homOfLE (inf_le_left (b := pr ⁻¹ᵁ W))).op) a) =
        ((e i ≫ act).app W ≫ X.presheaf.map (homOfLE (hW i).ge).op) a :=
    fun i => appLE_comp_apply act (e i) W _ a inf_le_left (hle i) (hW i).ge
  have hR : ∀ i, (e i).appLE _ W (hle i)
      ((pr.app W ≫ K.presheaf.map (homOfLE (inf_le_right (a := act ⁻¹ᵁ W))).op) a) = a :=
    fun i => by
    rw [appLE_comp_apply pr (e i) W _ a inf_le_right (hle i) (by rw [hpr i]; exact le_rfl)]
    exact appLE_id_apply (e i ≫ pr) (hpr i) W (by rw [hpr i]; exact le_rfl) a
  constructor
  · intro E i
    have := congrArg ((e i).appLE _ W (hle i)) E
    rwa [hL, map_mul, appLE_const_apply, hR] at this
  · intro H
    refine eq_of_forall_appLE e hsurj _ W hle hge _ _ fun i => ?_
    rw [hL, map_mul, appLE_const_apply, hR]
    exact H i

/-- A cofan of schemes which is a colimit consists of open immersions covering the vertex. -/
private lemma isOpenImmersion_of_isColimit {K : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ K) (hc : IsColimit (Cofan.mk K f)) :
    (∀ i, IsOpenImmersion (f i)) ∧ ∀ z : K, ∃ i y, f i y = z := by
  let e : (∐ Y : Scheme.{u}) ≅ K :=
    (colimit.isColimit (Discrete.functor Y)).coconePointUniqueUpToIso hc
  have hf : ∀ i, f i = Sigma.ι Y i ≫ e.hom := fun i => by
    have := (colimit.isColimit (Discrete.functor Y)).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
    exact this.symm
  have cov : ∀ w : (∐ Y : Scheme.{u}), ∃ (i : ι) (y : Y i), Sigma.ι Y i y = w := fun w => by
    obtain ⟨y, hy⟩ := (sigmaOpenCover Y).covers w
    exact ⟨_, y, hy⟩
  refine ⟨fun i => ?_, fun z => ?_⟩
  · rw [hf]; infer_instance
  · obtain ⟨i, y', hy'⟩ := cov (e.inv z)
    refine ⟨i, y', ?_⟩
    have h3 : ∀ i (y : Y i), f i y = e.hom (Sigma.ι Y i y) := fun i y => by
      rw [hf i]; rfl
    rw [h3, hy']
    exact congrArg (fun g => g z) (e.inv_hom_id)

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]

private lemma bijective_evalAlg [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Function.Bijective (Pi.algHom k (fun _ : Pts k N => k) ptAlg) := by
  let E : (AddMonoidAlgebra k N →ₐ[k] k) ≃ AddChar N k :=
    (AddMonoidAlgebra.lift k k N).symm.trans AddChar.toMonoidHomEquiv.symm
  let e : Pts k N ≃ AddChar N k := (Equiv.ofBijective ptAlg ptAlg_bijective).trans E
  have h0 := bijective_addMonoidAlgebra_lift_addChar (k := k) (N := N)
  have h1 : Function.Bijective (fun g : AddChar N k → k => g ∘ e) :=
    (Equiv.arrowCongr e.symm (Equiv.refl k)).bijective
  have : (Pi.algHom k (fun _ : Pts k N => k) ptAlg : _ → _) =
      (fun g : AddChar N k → k => g ∘ e) ∘
        (Pi.algHom k (fun _ : AddChar N k => k)
          fun ψ => AddMonoidAlgebra.lift k k N ψ.toMonoidHom) := by
    ext F s
    simp only [Function.comp_apply, Pi.algHom_apply, Equiv.trans_apply, Equiv.ofBijective_apply,
      e, E]
    rw [show (AddChar.toMonoidHomEquiv.symm
      ((AddMonoidAlgebra.lift k k N).symm (ptAlg s))).toMonoidHom =
        (AddMonoidAlgebra.lift k k N).symm (ptAlg s) from
          AddChar.toMonoidHomEquiv.apply_symm_apply _]
    simp
  rw [this]
  exact h1.comp h0

private lemma finite_pts [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Finite (Pts k N) := by
  classical
  haveI : Module.Finite k (Pts k N → k) :=
    Module.Finite.of_surjective (Pi.algHom k (fun _ : Pts k N => k)
      ptAlg).toLinearMap (bijective_evalAlg (k := k) (N := N)).2
  exact (Pi.linearIndependent_single_one (Pts k N) k).finite

private lemma isColimit_points [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Nonempty (IsColimit (Cofan.mk (f := fun _ : Pts k N => (𝟙_ (Over (Spec (.of k)))).left)
      (Hs k N).left (fun s => s.left))) := by
  haveI := finite_pts (k := k) (N := N)
  have hΦ := bijective_evalAlg (k := k) (N := N)
  set Φ := Pi.algHom k (fun _ : Pts k N => k) ptAlg with hΦdef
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

/-- The inclusions `X ⟶ H ⊗ X` of the `k`-points of `H = Spec k[N]` form a coproduct cofan in
`Scheme`. -/
private lemma isColimit_tensor_points_left [Finite N]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] (X : Over (Spec (.of k))) :
    Nonempty (IsColimit (Cofan.mk (f := fun _ : Pts k N => X.left) (Hs k N ⊗ X).left
      (fun s => (lift (toUnit X ≫ s) (𝟙 X)).left))) := by
  haveI := finite_pts (k := k) (N := N)
  obtain ⟨hG⟩ := isColimit_points (k := k) (N := N)
  obtain ⟨hc⟩ := isColimit_tensor_points (Hs k N) hG X
  exact ⟨(Cofan.isColimitMapCoconeEquiv (Over.forget _) _ _)
    (isColimitOfPreserves (Over.forget _) hc)⟩

end Aux

/-- **Homogeneous sections are eigenvectors of the points.** Let `H = Spec k[N]` act on the
`k`-scheme `X`, for a `k`-point `h` of `H` let `σ_h : X → X` be `X ≅ {h} × X ↪ H × X → X`, and
let `W ⊆ X` be an open with `σ_h⁻¹(W) = W` for all `h`. Then `a ∈ Γ(X, W)` is homogeneous of
degree `λ` if and only if, for every `h`, the pullback of `a` along `σ_h|_W` is `λ(h) · a`. -/
@[mmp "lem_tzn1_qt_slice_pullback_eigen"]
public theorem mem_homogeneousSections_iff_forall_app_eq_mul {k : Type u} [Field k]
    {N : Type u} [AddCommGroup N] [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    (W : X.left.Opens)
    (hW : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      (lift (toUnit X ≫ h) (𝟙 X) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := X)).left ⁻¹ᵁ W = W)
    (lam : N) (a : Γ(X.left, W)) :
    a ∈ homogeneousSections lam X W ↔
      ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
          (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
        ((lift (toUnit X ≫ h) (𝟙 X) ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := X)).left.app W ≫
          X.left.presheaf.map (homOfLE (hW h).ge).op) a =
        X.left.presheaf.map (homOfLE le_top).op
          ((toUnit X ≫ h).left.appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
              (AddMonoidAlgebra.of' k N lam))) * a := by
  obtain ⟨hc⟩ := isColimit_tensor_points_left (k := k) (N := N) X
  obtain ⟨hopen, hsurj⟩ := isOpenImmersion_of_isColimit _ hc
  haveI := hopen
  have hpr : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      (lift (toUnit X ≫ h) (𝟙 X)).left ≫
        (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left = 𝟙 X.left :=
    fun h => by rw [← Over.comp_left, lift_snd]; rfl
  have hfst : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      (lift (toUnit X ≫ h) (𝟙 X)).left ≫
        (fst ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left =
          (toUnit X ≫ h).left :=
    fun h => by rw [← Over.comp_left, lift_fst]
  have key := eq_iff_forall_appLE
    (fun h : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)) =>
      (lift (toUnit X ≫ h) (𝟙 X)).left) hsurj
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (X := X)).left
    (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left
    (fst ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N lam)) W hpr hW a
  refine key.trans (forall_congr' fun h => ?_)
  rw [hfst h]
  rfl

end MMP
