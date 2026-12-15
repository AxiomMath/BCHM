module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BranchesFixed
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.FiniteStabilizers

/-!
# Cobordant sequences carry simple actions

Let `(B, D_B)` be an SNC base over an algebraically closed field `k` of characteristic zero and
let `W = W_0 ← W_1 ← ⋯ ← W_n` be a cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)`
(`CobordantSequence`). Then the action of the torus `T_n = 𝔾ₘ^n` on `W_n` is simple
(`IsSimpleAction`): for every closed point `w ∈ W_n` the stabiliser `T_{n,w}` is finite, and
every `t ∈ T_{n,w}` maps each branch of `D_{W_n}` at `w` (each minimal prime of
`𝓘_{D_{W_n}} 𝒪^h_{W_n,w}`, `IdealSheafData.branches`) to itself.

We argue by induction on the length of the sequence. For `T_0 = 1` the only stabiliser element
is the identity. For the step, a closed point `w'` of the blow-up `σ : W_{i+1} → W_i` lies over a
closed point `w = σ(w')`; finiteness of `T_{i+1,w'}` follows from that of `T_{i,w}`, and for
`t = (t_0, λ) ∈ T_{i+1,w'}` equivariance of `σ` gives `t_0 ∈ T_{i,w}`, whence `t` fixes the
branches of `D_{W_{i+1}}` at `w'` because `t_0` fixes those of `D_{W_i}` at `w`.

## Main results

* `CobordantSequence.isSimpleAction`: the action of `T_n` on the last scheme `W_n` of a cobordant
  sequence is simple with respect to its boundary `D_{W_n}`.

## Implementation notes

* In [ATW20] the base field is `ℂ`; here `k` is any algebraically closed field of characteristic
  zero, and `(B, D_B)` is an SNC base (`IsSNCBase`).
* The action of `T_n` on `W_n` is the `ModObj` structure `act` indexing `CobordantSequence`, and
  `CobordantSequence.isSimpleAction` asserts `IsSimpleAction` for it.
* `CobordantSequence.isSimpleAction` relies on the sequence starting from the trivial torus
  `T_0 = 1`: for an arbitrary initial torus action, the action on `W_n` need not be simple.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section SimpleStabilizerHelpers

/-! ### The torus `T_n` is a group object -/

private noncomputable abbrev torusMon (k : Type u) [Field k] (n : ℕ) :
    Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

private theorem grpObj_tensor_gm {k : Type u} [Field k] (A : Over (Spec (.of k))) [m : MonObj A]
    (h : ∃ g : GrpObj A, g.toMonObj = m) :
    ∃ g : GrpObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))), g.toMonObj =
      (inferInstance : MonObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨inferInstance, rfl⟩

/-- The tori `T_n = 𝔾ₘ^n` are group objects, compatibly with their monoid structure. -/
private theorem exists_grpObj_torus (k : Type u) [Field k] :
    ∀ n : ℕ, ∃ g : GrpObj (torusMon k n).X, g.toMonObj = (torusMon k n).mon := by
  intro n
  induction n with
  | zero => exact ⟨inferInstanceAs (GrpObj (𝟙_ (Over (Spec (.of k))))), rfl⟩
  | succ n ih => exact grpObj_tensor_gm (torusMon k n).X ih

/-! ### Henselizations -/

private theorem isLocalHom_of_comp_alg {R Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
    [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] (ϑ : Rh →+* Rh) (τ : R →+* R)
    [IsLocalHom τ] (h : ϑ.comp (algebraMap R Rh) = (algebraMap R Rh).comp τ) : IsLocalHom ϑ := by
  haveI : IsLocalHom (algebraMap R Rh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  have e : IsLocalRing.maximalIdeal Rh =
      Ideal.map (algebraMap R Rh) (IsLocalRing.maximalIdeal R) :=
    (IsLocalRing.IsHenselization.map_maximalIdeal (R := R) (L := IsLocalRing.ResidueField R)
      (Rh := Rh)).symm
  have key : Ideal.map ϑ (IsLocalRing.maximalIdeal Rh) ≤ IsLocalRing.maximalIdeal Rh := by
    rw [e, Ideal.map_map, h, ← Ideal.map_map]
    exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le τ)
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  exact key (Ideal.mem_map_of_mem ϑ (show a ∈ IsLocalRing.maximalIdeal Rh from hna)) ha

/-- Uniqueness in the universal property of the henselization. -/
private theorem hens_hom_ext {R T Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
    [IsLocalRing Rh] [Algebra R Rh] [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh]
    [CommRing T] [HenselianLocalRing T] (f₁ f₂ : Rh →+* T) [IsLocalHom f₁] [IsLocalHom f₂]
    (h : f₁.comp (algebraMap R Rh) = f₂.comp (algebraMap R Rh)) : f₁ = f₂ := by
  haveI : IsLocalHom (algebraMap R Rh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  letI : Algebra R T := (f₁.comp (algebraMap R Rh)).toAlgebra
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom (f₁.comp (algebraMap R Rh)))
  have hind := IsLocalRing.IsHenselization.ind_etale (R := R) (L := IsLocalRing.ResidueField R)
    (Rh := Rh)
  have hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R Rh)) :=
    (IsLocalRing.IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let F₁ : Rh →ₐ[R] T := { f₁ with commutes' := fun _ => rfl }
  let F₂ : Rh →ₐ[R] T := { f₂ with commutes' := fun r => (RingHom.congr_fun h r).symm }
  have h1 := HenselianLocalRing.indEtaleAlgHom_unique hind hres F₁ ⟨fun a ha =>
    (inferInstance : IsLocalHom f₁).map_nonunit a ha⟩
  have h2 := HenselianLocalRing.indEtaleAlgHom_unique hind hres F₂ ⟨fun a ha =>
    (inferInstance : IsLocalHom f₂).map_nonunit a ha⟩
  have := h1.trans h2.symm
  ext x
  exact congrArg (fun F : Rh →ₐ[R] T => F x) this

/-! ### The trivial torus -/

private lemma pact_unit {k : Type u} [Field k] {W : Scheme.{u}} (p : W ⟶ Spec (.of k))
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ 𝟙_ (Over (Spec (.of k)))) :
    lift (toUnit (Over.mk p) ≫ t) (𝟙 _) ≫
      ModObj.smul (M := 𝟙_ (Over (Spec (.of k)))) (X := Over.mk p) = 𝟙 _ := by
  simp [ModObj.smul]

private lemma stalk_act_id {X : Scheme.{u}} (a : X ⟶ X) (ha : a = 𝟙 X) (x : X) (h : a x = x) :
    ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ a.stalkMap x).hom = RingHom.id _ := by
  subst ha
  rw [Scheme.Hom.stalkMap_id]
  ext t
  simp [TopCat.Presheaf.stalkCongr]

/-- The trivial torus `T_0 = 1` acts simply on any scheme over `k`. -/
private lemma simple_nil {k : Type u} [Field k] {W : Scheme.{u}} (p : W ⟶ Spec (.of k))
    (D : W.IdealSheafData) :
    @IsSimpleAction k _ (𝟙_ (Over (Spec (.of k)))) _ W p (ModObj.instTensorUnit _) D := by
  refine ⟨fun w _ => ?_, fun w _ t ht Rh _ _ _ _ g hg 𝔭 _ => ?_⟩
  · exact Set.Subsingleton.finite (fun a _ b _ => toUnit_unique a b)
  · have h1 := stalk_act_id _ (by rw [pact_unit]; rfl) w ht
    rw [h1] at hg
    haveI : IsLocalHom g := isLocalHom_of_comp_alg g (RingHom.id _) hg
    haveI : HenselianLocalRing Rh := IsLocalRing.IsHenselization.henselian (W.presheaf.stalk w)
      (IsLocalRing.ResidueField (W.presheaf.stalk w))
    have : g = RingHom.id _ :=
      hens_hom_ext (R := W.presheaf.stalk w) g (RingHom.id _) (by rw [hg]; rfl)
    rw [this, Ideal.map_id]

/-! ### Log smooth schemes are locally of finite type -/

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
private noncomputable def baseChartMap_ss {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
private noncomputable abbrev affineSpaceToBase_ss {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

private theorem baseChartMap_comp_ss {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_ss sB V u ≫ affineSpaceToBase_ss r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_ss, affineSpaceToBase_ss]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

private theorem locallyOfFiniteType_affineSpaceToBase_ss {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_ss.{u} (k := k) r) := by
  rw [affineSpaceToBase_ss, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

private theorem locallyOfFiniteType_ι_comp_ss {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V))
    {DB : Mori.Divisor B} {b : B}
    (hV : IsBaseChart sB DB b V u) : LocallyOfFiniteType (V.ι ≫ sB) := by
  haveI : Smooth (baseChartMap_ss sB V u) := hV.smooth
  rw [← baseChartMap_comp_ss sB V u]
  haveI h1 : LocallyOfFinitePresentation (baseChartMap_ss sB V u) := inferInstance
  haveI h1' : LocallyOfFiniteType (baseChartMap_ss sB V u) := inferInstance
  haveI h2 := locallyOfFiniteType_affineSpaceToBase_ss.{u} (k := k) r
  exact locallyOfFiniteType_comp _ _

/-- The source of a toroidal chart is locally of finite type over `k`. -/
private theorem locallyOfFiniteType_chart_ss {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := by
  haveI := c.etale_ψ
  haveI := locallyOfFiniteType_ι_comp_ss sB c.V c.u c.isBaseChart
  haveI : AddMonoid.FG c.Q := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k c.θ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k c.Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k c.Q)
  have e := c.pr_comp_ψ
  rw [← e]
  simp only [Category.assoc]
  infer_instance

/-- A log smooth scheme over an SNC base is locally of finite type over the base field. -/
private theorem locallyOfFiniteType_of_logSmooth_ss {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) :
    LocallyOfFiniteType (f ≫ sB) := by
  rw [LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget.iff_forall_exists_etale_neighborhood]
  intro w
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase w
  obtain ⟨x, hx⟩ := c.mem_range
  haveI := c.etale_φ
  refine ⟨c.U, Spec (.of k), c.φ, 𝟙 _, (c.φ ≫ f) ≫ sB, x, c.etale_φ, inferInstance, hx, ?_,
    locallyOfFiniteType_chart_ss c⟩
  simp

/-- Every scheme of a cobordant sequence is log smooth. -/
private theorem CobordantSequence.isLogSmoothOver {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-! ### Closed points -/

/-- A `k`-morphism between schemes locally of finite type over `k` sends closed points to closed
points. -/
private theorem isClosed_image_of_lft {k : Type u} [Field k] {S S' : Scheme.{u}}
    (sS : S ⟶ Spec (.of k)) (sS' : S' ⟶ Spec (.of k)) [LocallyOfFiniteType sS]
    [LocallyOfFiniteType sS'] (h : S' ⟶ S) (hh : h ≫ sS = sS') (s' : S')
    (hs' : IsClosed ({s'} : Set S')) : IsClosed ({h s'} : Set S) := by
  have hc : LocallyOfFiniteType (h ≫ sS) := by
    rw [hh]
    infer_instance
  have : LocallyOfFiniteType h := @LocallyOfFiniteType.of_comp _ _ _ h sS hc
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace sS
  exact h.closePoints_subset_preimage_closedPoints hs'

/-- At a closed point of a scheme locally of finite type over an algebraically closed field `k`,
the residue field is `k`. -/
private theorem isIso_residueFieldMap_of_isClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) : IsIso (f.residueFieldMap x) := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x).symm
  have he : IsIso ((Spec (.of k)).fromSpecResidueField (f x)) :=
    Flat.isIso_of_surjective_of_mono _
  have h1 := SpecMap_residueFieldIsoBase_inv f x hx
  have : IsIso (Spec.map (f.residueFieldMap x)) := by
    have : Spec.map (f.residueFieldMap x) =
        Spec.map (residueFieldIsoBase f x hx).inv ≫
          inv ((Spec (.of k)).fromSpecResidueField (f x)) := by
      rw [h1, hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  have : IsIso (Scheme.Spec.map (f.residueFieldMap x).op) := this
  have := isIso_of_fully_faithful Scheme.Spec (f.residueFieldMap x).op
  exact (isIso_op_iff _).mp this

/-! ### Equivariance of the blow-up map on `k`-points -/

/-- Equivariance of a morphism `σo` for the projection `G × 𝔾ₘ → G` gives the equivariance of the
actions of the `k`-points. -/
private lemma equivariant_act {k : Type u} [Field k] {G Gm Y Wo : Over (Spec (.of k))}
    [MonObj G] [MonObj Gm] [ModObj (G ⊗ Gm) Y] [ModObj G Wo] (σo : Y ⟶ Wo)
    (hequiv : (ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left =
      ((fst G Gm ⊗ₘ σo) ≫ ModObj.smul (M := G) (X := Wo)).left)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ Gm) :
    (lift (toUnit Y ≫ t) (𝟙 Y) ≫ ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left =
      σo.left ≫
        (lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) ≫ ModObj.smul (M := G) (X := Wo)).left := by
  have key : lift (toUnit Y ≫ t) (𝟙 Y) ≫ (fst G Gm ⊗ₘ σo) =
      σo ≫ lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc _ = (lift (toUnit Y ≫ t) (𝟙 Y)).left ≫
        ((ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left) := by
        rw [Over.comp_left, Category.assoc]
    _ = (lift (toUnit Y ≫ t) (𝟙 Y)).left ≫
        ((fst G Gm ⊗ₘ σo) ≫ ModObj.smul (M := G) (X := Wo)).left := by
        rw [hequiv]
    _ = (lift (toUnit Y ≫ t) (𝟙 Y) ≫ (fst G Gm ⊗ₘ σo) ≫
        ModObj.smul (M := G) (X := Wo)).left := by
        simp only [Over.comp_left]
    _ = (σo ≫ lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) ≫
        ModObj.smul (M := G) (X := Wo)).left := by
        rw [← Category.assoc, key, Category.assoc]
    _ = _ := by simp only [Over.comp_left]

/-! ### The inductive step -/

/-- The cobordant blow-up step preserves simplicity of the action: if the action of a group
object `G` on `X` is simple, then so is the lifted action of `G × 𝔾ₘ` on the cobordant blow-up
`X'`. -/
private theorem simple_step {k : Type u} [Field k] [IsAlgClosed k]
    {B X X' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fX : X ⟶ B}
    {DX K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    (hX : IsLogSmoothOver sB DB fX DX) (hK : IsToroidalCentre sB DB fX DX K d)
    (hX' : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
    (G : Over (Spec (.of k))) [m : MonObj G] (hG : ∃ gi : GrpObj G, gi.toMonObj = m)
    [ModObj G (Over.mk (fX ≫ sB))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ fX ≫ sB))]
    [act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk ((σ ≫ fX) ≫ sB))]
    (hσ : IsCobordantBlowup (fX ≫ sB) K d σ s)
    (hres : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫
          ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk ((σ ≫ fX) ≫ sB)))
    (hσt : act'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk ((σ ≫ fX) ≫ sB)) (V := Over.mk (fX ≫ sB)) σ) ≫
        ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left)
    (hst : act'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s)
    (IH : IsSimpleAction G (fX ≫ sB) DX) :
    IsSimpleAction (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ((σ ≫ fX) ≫ sB)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
  obtain ⟨gi, rfl⟩ := hG
  haveI hlftX : LocallyOfFiniteType (fX ≫ sB) := locallyOfFiniteType_of_logSmooth_ss hX
  haveI hlftX' : LocallyOfFiniteType ((σ ≫ fX) ≫ sB) := locallyOfFiniteType_of_logSmooth_ss hX'
  have hclosed : ∀ w' : X', IsClosed ({w'} : Set X') → IsClosed ({σ w'} : Set X) :=
    fun w' hw' => isClosed_image_of_lft (fX ≫ sB) ((σ ≫ fX) ≫ sB) σ (Category.assoc _ _ _).symm
      w' hw'
  refine ⟨fun w' hw' => ?_, fun w' hw' t ht Rh _ _ _ _ g' hg' 𝔭 h𝔭 => ?_⟩
  · have hκ : IsIso ((σ ≫ fX ≫ sB).residueFieldMap w') :=
      isIso_residueFieldMap_of_isClosed ((σ ≫ fX) ≫ sB) w' hw'
    exact IsCobordantBlowup.finite_stabilizer G hσ hres hσt w' hκ
      (IH.finite_stabilizer (σ w') (hclosed w' hw'))
  · have ht₀ : (lift (toUnit (Over.mk (fX ≫ sB)) ≫ t ≫ fst _ _) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left (σ w') = σ w' := by
      have e := equivariant_act (G := G) (Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Y := Over.mk ((σ ≫ fX) ≫ sB)) (Wo := Over.mk (fX ≫ sB))
        (Over.homMk (U := Over.mk ((σ ≫ fX) ≫ sB)) (V := Over.mk (fX ≫ sB)) σ) hσt t
      have e' := congrArg (fun q => q w') e
      simp only [Scheme.Hom.comp_apply] at e'
      rw [ht] at e'
      exact e'.symm
    exact IsCobordantBlowup.map_branches_of_map_branches hσ hX hK G hσt hst hw' t ht
      (hclosed w' hw') ht₀
      (fun Rh _ _ _ _ g hg => IH.map_branches (σ w') (hclosed w' hw') (t ≫ fst _ _) ht₀ Rh g hg)
      Rh g' hg' 𝔭 h𝔭

end SimpleStabilizerHelpers

/-- For a cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)` over an SNC base, ending
at `(W_n, D_{W_n}, f_n)` with the action `act` of `T_n = 𝔾ₘ^n`, the action of `T_n` on `W_n` is
simple: at every closed point `w ∈ W_n` the stabiliser is finite and each stabiliser element maps
every branch of `D_{W_n}` at `w` to itself. -/
@[mmp "lem_tzn1_cb_simple_stabilizers"]
public theorem CobordantSequence.isSimpleAction {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    @IsSimpleAction k _ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X _ X
      (fX ≫ sB) act DX := by
  induction S with
  | nil hW => exact simple_nil _ _
  | snoc S K d hK comap_K comap_wsi σ s act' hcb smul_comp_σ smul_s hX' hact' ih =>
    obtain ⟨_, hres, hσ⟩ := hcb
    exact simple_step S.isLogSmoothOver hK hX' _ (exists_grpObj_torus k _) hσ hres smul_comp_σ
      smul_s ih

end MMP
