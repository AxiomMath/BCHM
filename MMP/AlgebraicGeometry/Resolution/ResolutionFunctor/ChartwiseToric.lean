module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.Defs
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.ToricSmoothCharts
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.SmoothBaseChange
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Projective
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap
public import MMP.AlgebraicGeometry.Dimension.SmoothConstantRelativeDimension
public import MMP.AlgebraicGeometry.Toroidal.Chart.ExistsSmoothChartAux

/-!
# The resolution of a toroidal morphism is chartwise toric

Let `𝓑𝓡` be a resolution functor over a field `k`, `B` a `k`-scheme with a divisor `D_B`,
`f : Z → B` a morphism which is toroidal with respect to `(D_Z, D_B)` (`IsToroidal`), and
`Π : Z' → Z` the composite of the blow-up sequence `𝓑𝓡(Z)`. Then `Π` is chartwise toric over
`(f, D_Z, D_B)` (`IsChartwiseToric`).

At a closed point `x'` of `Z'` one takes a toroidal chart `(W, p, w, c)` of `f` at `Π(x')`, with
cone `σ`. The étale `g = pr_Z ∘ p : W → Z` and the smooth `h = pr_{X_σ} ∘ c : W → X_σ` are smooth
of constant relative dimension, so `𝓑𝓡` commutes with both base changes and
`Z' ×_Z W ≅ 𝓑𝓡(W) ≅ X'_σ ×_{X_σ} W` over `W`, with `X'_σ` the last scheme of `𝓑𝓡(X_σ)`. A
point of `Z' ×_Z W` over `x'` and `w` is closed, and the smooth toric charts of `𝓑𝓡(X_σ)`
supply the open immersion `ι : X_τ → X'_σ` through its image.

## Main results

* `Resolution.ResolutionFunctor.isChartwiseToric_toBase`: the composite of `𝓑𝓡(Z)` is
  chartwise toric over `(f, D_Z, D_B)`.

## Implementation notes

* Abramovich and Karu work over `ℂ`; the statement is made over an arbitrary field `k`. The
  point of `Z' ×_Z W` over `x'` and `w` is closed over any field: it lies in the fibre of the
  étale projection `Z' ×_Z W → Z'` over the closed point `x'`, and that fibre is discrete.
* The lattice of a toroidal chart lies in the smallest universe, while `𝓑𝓡` acts on schemes in
  the universe of `k`. The affine toric variety `X_σ` is therefore compared with the toric variety
  of the same cone for the lattice of characters lifted to the universe of `k`, by an isomorphism
  compatible with the structure morphisms and with the toric morphisms `X_{id_N}`.
* `Z` is a `k`-scheme through `f ≫ s_B`, the structure under which `W` is a variety in
  `ToroidalChart`. The resolution functor is only defined on disjoint unions of varieties, so this
  is a hypothesis; it is the only one used of "`Z` is a variety".
* The standing assumptions of Abramovich and Karu — `(B, D_B)` an snc pair (`IsSNCPair`), `Z` a
  normal variety and `D_Z` reduced — are not needed: the charts of `ToroidalChart` already carry
  the smooth variety `V` and the variety `W`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Kollár, *Lectures on resolution of singularities*, Thm. 3.36]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MMP.Mori TensorProduct

universe u

namespace MMP.Resolution

section UniverseLift

variable {k : Type u} [Field k] {N : Type} [AddCommGroup N] {M₀ : Type} {M₁ : Type u}
  [AddCommGroup M₀] [AddCommGroup M₁]

private lemma mem_toricMonoid_comp (p : M₀ →ₗ[ℤ] N →ₗ[ℤ] ℤ) (E : M₁ ≃ₗ[ℤ] M₀)
    (S : Set (ℝ ⊗[ℤ] N)) (m : M₁) :
    m ∈ toricMonoid ℝ (p ∘ₗ E.toLinearMap) S ↔ E m ∈ toricMonoid ℝ p S := by
  have h : ∀ (u : ℝ ⊗[ℤ] N), pairingBaseChange ℝ (p ∘ₗ E.toLinearMap).flip u (1 ⊗ₜ m) =
      pairingBaseChange ℝ p.flip u (1 ⊗ₜ E m) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  constructor
  · intro hm u hu
    have := hm hu
    change 0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ E m)
    rw [← h]; exact this
  · intro hm u hu
    change 0 ≤ pairingBaseChange ℝ (p ∘ₗ E.toLinearMap).flip u (1 ⊗ₜ m)
    rw [h]; exact hm hu

private lemma domCongr_mem_supportedSubalgebra {M M' : Type*} [AddCommMonoid M]
    [AddCommMonoid M'] (E : M ≃+ M') {S : AddSubmonoid M}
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
`k[S] ≃ k[S']`. -/
private noncomputable def supportedAlgEquiv {M M' : Type*} [AddCommMonoid M]
    [AddCommMonoid M'] (E : M ≃+ M') {S : AddSubmonoid M}
    {S' : AddSubmonoid M'} (h : ∀ m, E m ∈ S' ↔ m ∈ S) :
    supportedSubalgebra k S ≃ₐ[k] supportedSubalgebra k S' :=
  AlgEquiv.ofBijective
    (((AddMonoidAlgebra.domCongr k k E).toAlgHom.comp (supportedSubalgebra k S).val).codRestrict
      (supportedSubalgebra k S') fun x => domCongr_mem_supportedSubalgebra E
        (fun m hm => (h m).2 hm) x.2)
    (by
      constructor
      · intro x y hxy
        apply Subtype.ext
        exact (AddMonoidAlgebra.domCongr k k E).injective (congrArg Subtype.val hxy)
      · intro y
        refine ⟨⟨(AddMonoidAlgebra.domCongr k k E).symm y.1,
          domCongr_mem_supportedSubalgebra E.symm (fun m' hm' => ?_) y.2⟩, ?_⟩
        · exact (h _).1 (by simpa using hm')
        · apply Subtype.ext
          show AddMonoidAlgebra.domCongr k k E (AddMonoidAlgebra.domCongr k k E.symm y.1) = y.1
          rw [← AddMonoidAlgebra.domCongr_symm]
          exact (AddMonoidAlgebra.domCongr k k E).apply_symm_apply _)

private lemma mapDomain_id' {R M : Type*} [Semiring R] (y : AddMonoidAlgebra R M) :
    AddMonoidAlgebra.mapDomain (id : M → M) y = y := by
  change AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain id y.coeff) = y
  rw [Finsupp.mapDomain_id]

section LiftIso

variable (p : M₀ →ₗ[ℤ] N →ₗ[ℤ] ℤ) (E : M₁ ≃ₗ[ℤ] M₀) (S : Set (ℝ ⊗[ℤ] N))

/-- The algebra isomorphism `k[P_σ] ≃ k[P_σ']` for the pairings `p ∘ E` and `p`, with `E` an
isomorphism of the character lattices. -/
private noncomputable def liftRingEquiv :
    supportedSubalgebra k (toricMonoid ℝ (p ∘ₗ E.toLinearMap) S) ≃ₐ[k]
      supportedSubalgebra k (toricMonoid ℝ p S) :=
  supportedAlgEquiv E.toAddEquiv (fun m => (mem_toricMonoid_comp p E S m).symm)

/-- The isomorphism of affine toric varieties induced by an isomorphism of character lattices
`E`; it compares the lattice `Hom(N, ℤ)` with its lift to the universe of `k`. -/
private noncomputable def liftIso :
    affineToricVariety k ℝ p S ≅ affineToricVariety k ℝ (p ∘ₗ E.toLinearMap) S where
  hom := Spec.map (CommRingCat.ofHom (liftRingEquiv (k := k) p E S).toAlgHom.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (liftRingEquiv (k := k) p E S).symm.toAlgHom.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp

private lemma liftIso_hom_comp_structure :
    (liftIso (k := k) p E S).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k
      (supportedSubalgebra k (toricMonoid ℝ (p ∘ₗ E.toLinearMap) S)))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ p S)))) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

private lemma liftIso_natural (τ σ : Set (ℝ ⊗[ℤ] N))
    (h0 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ)
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ) :
    (liftIso (k := k) p E τ).hom ≫ toricMorphism k ℝ (p := p ∘ₗ E.toLinearMap)
        (p' := p ∘ₗ E.toLinearMap) LinearMap.id LinearMap.id (fun _ _ => rfl) h1 ≫
      (liftIso (k := k) p E σ).inv =
    toricMorphism k ℝ (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl) h0 := by
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext ?_)
  have hs : (((liftRingEquiv (k := k) p E σ).symm x : supportedSubalgebra k
      (toricMonoid ℝ (p ∘ₗ E.toLinearMap) σ)) : AddMonoidAlgebra k M₁) =
      AddMonoidAlgebra.domCongr k k E.toAddEquiv.symm x.1 := by
    have := congrArg Subtype.val ((liftRingEquiv (k := k) p E σ).apply_symm_apply x)
    rw [← this]
    change _ = AddMonoidAlgebra.domCongr k k E.toAddEquiv.symm
      (AddMonoidAlgebra.domCongr k k E.toAddEquiv _)
    rw [← AddMonoidAlgebra.domCongr_symm]
    exact ((AddMonoidAlgebra.domCongr k k E.toAddEquiv).symm_apply_apply _).symm
  simp only [AlgEquiv.coe_ringEquiv]
  change AddMonoidAlgebra.domCongr k k E.toAddEquiv
    (AddMonoidAlgebra.mapDomain id (((liftRingEquiv (k := k) p E σ).symm x :
      supportedSubalgebra k (toricMonoid ℝ (p ∘ₗ E.toLinearMap) σ)) : AddMonoidAlgebra k M₁)) =
    AddMonoidAlgebra.mapDomain id x.1
  rw [hs]
  refine (congrArg (AddMonoidAlgebra.domCongr k k E.toAddEquiv) (mapDomain_id' _)).trans ?_
  refine Eq.trans ?_ (mapDomain_id' _).symm
  rw [← AddMonoidAlgebra.domCongr_symm]
  exact (AddMonoidAlgebra.domCongr k k E.toAddEquiv).apply_symm_apply _

end LiftIso

end UniverseLift

/-- A variety is a disjoint union of varieties, with one component. -/
private theorem isDisjointUnionOfVarieties_of_isVariety' {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (hX : AlgebraicGeometry.IsVariety k sX) :
    IsDisjointUnionOfVarieties sX := by
  haveI := hX
  haveI : IsIntegral X := hX.toIsIntegral
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro C hC C' hC' hne
  rw [irreducibleComponents_eq_singleton] at hC hC'
  exact absurd (hC.trans hC'.symm) hne

/-- `𝓑𝓡(W)` only depends on the structure morphism of `W`. -/
private theorem exists_iso_toFun_of_eq {k : Type u} [Field k] (BR : ResolutionFunctor k)
    {W : Scheme.{u}} {s s' : W ⟶ Spec (.of k)} (h : s = s') (hs : IsDisjointUnionOfVarieties s)
    (hs' : IsDisjointUnionOfVarieties s') :
    ∃ γ : (BR.toFun s hs).target ≅ (BR.toFun s' hs').target,
      γ.hom ≫ (BR.toFun s' hs').toBase = (BR.toFun s hs).toBase := by
  subst h
  exact ⟨Iso.refl _, by simp⟩

/-- A fibre product is unchanged, up to isomorphism over the second factor, by an isomorphism of
the base. -/
private theorem exists_iso_pullback_comp_iso {A B B' C : Scheme.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (e : B ≅ B') (g' : C ⟶ B') (hg : g ≫ e.hom = g') :
    ∃ ψ : pullback f g ≅ pullback (f ≫ e.hom) g',
      ψ.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst hg
  refine ⟨⟨pullback.map f g (f ≫ e.hom) (g ≫ e.hom) (𝟙 _) (𝟙 _) e.hom (by simp) (by simp),
    pullback.map (f ≫ e.hom) (g ≫ e.hom) f g (𝟙 _) (𝟙 _) e.inv (by simp) (by simp), ?_, ?_⟩, ?_⟩
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext <;> simp
  · simp

private abbrev pid (N : Type) [AddCommGroup N] : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N :=
  LinearMap.id

private noncomputable abbrev sStr (k : Type u) [Field k] {M : Type u} {N : Type*}
    [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (S : Set (ℝ ⊗[ℤ] N)) :
    affineToricVariety k ℝ p S ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ p S))))

private noncomputable abbrev sStr0 (k : Type u) [Field k] {M : Type} {N : Type*}
    [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (S : Set (ℝ ⊗[ℤ] N)) :
    affineToricVariety k ℝ p S ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ p S))))

/-- The last scheme of the resolution of the affine toric variety `X_σ'` for the lattice of
characters lifted to the universe of `k`, transported to `X_σ`, commutes with smooth base change
and is covered by the images of smooth toric charts. -/
private theorem exists_toric_data {k : Type u} [Field k] (BR : ResolutionFunctor k) {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) :
    ∃ (X' : Scheme.{u}) (ρ' : X' ⟶ affineToricVariety k ℝ (pid N) (σ : Set (ℝ ⊗[ℤ] N))),
      (∀ {W : Scheme.{u}} (h : W ⟶ affineToricVariety k ℝ (pid N) (σ : Set (ℝ ⊗[ℤ] N)))
        (d : ℕ) [SmoothOfRelativeDimension d h]
        (hW : IsDisjointUnionOfVarieties (h ≫ sStr0 k (pid N) (σ : Set (ℝ ⊗[ℤ] N)))),
        ∃ ψ : (BR.toFun _ hW).target ≅ pullback ρ' h,
          ψ.hom ≫ pullback.snd _ _ = (BR.toFun _ hW).toBase) ∧
      ∀ x : X', ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (hτ : τ ≤ σ), PointedCone.IsSmooth τ ∧
        ∃ ι : affineToricVariety k ℝ (pid N) (τ : Set (ℝ ⊗[ℤ] N)) ⟶ X',
          IsOpenImmersion ι ∧
          ι ≫ ρ' = toricMorphism k ℝ (p := pid N) (p' := pid N) LinearMap.id LinearMap.id
            (fun _ _ => rfl) (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
          x ∈ Set.range ι.base := by
  classical
  let E : ULift.{u} (Module.Dual ℤ N) ≃ₗ[ℤ] Module.Dual ℤ N := ULift.moduleEquiv
  let p1 : ULift.{u} (Module.Dual ℤ N) →ₗ[ℤ] N →ₗ[ℤ] ℤ := pid N ∘ₗ E.toLinearMap
  haveI hp1 : p1.IsPerfPair :=
    LinearMap.IsPerfPair.of_bijective p1 (by
      change Function.Bijective (fun m : ULift.{u} (Module.Dual ℤ N) => (m.down : N →ₗ[ℤ] ℤ))
      exact ⟨fun a b h => ULift.ext h, fun y => ⟨ULift.up y, rfl⟩⟩)
  haveI : Module.Free ℤ (ULift.{u} (Module.Dual ℤ N)) :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p1 (LinearMap.IsPerfPair.bijective_left p1)).symm
  haveI : Module.Finite ℤ (ULift.{u} (Module.Dual ℤ N)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective p1 (LinearMap.IsPerfPair.bijective_left p1)).symm
  haveI : IsAddTorsionFree (ULift.{u} (Module.Dual ℤ N)) := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hX1 : IsDisjointUnionOfVarieties (sStr k p1 (σ : Set (ℝ ⊗[ℤ] N))) :=
    isDisjointUnionOfVarieties_of_isVariety' _ (isVariety_affineToricVariety p1 hσ)
  refine ⟨(BR.toFun _ hX1).target, (BR.toFun _ hX1).toBase ≫
    (liftIso (k := k) (pid N) E (σ : Set (ℝ ⊗[ℤ] N))).inv, ?_, ?_⟩
  · intro W h d _ hW
    set e := liftIso (k := k) (pid N) E (σ : Set (ℝ ⊗[ℤ] N)) with he
    have hs : (h ≫ e.hom) ≫ sStr k p1 (σ : Set (ℝ ⊗[ℤ] N)) =
        h ≫ sStr0 k (pid N) (σ : Set (ℝ ⊗[ℤ] N)) := by
      rw [Category.assoc, liftIso_hom_comp_structure]
    haveI : SmoothOfRelativeDimension d (h ≫ e.hom) := smoothOfRelativeDimension_comp d 0 h e.hom
    have hW1 : IsDisjointUnionOfVarieties
        ((h ≫ e.hom) ≫ sStr k p1 (σ : Set (ℝ ⊗[ℤ] N))) := by rw [hs]; exact hW
    obtain ⟨α, hα⟩ := BR.exists_iso_pullback_toBase _ hX1 (h ≫ e.hom) d hW1
    obtain ⟨γ, hγ⟩ := exists_iso_toFun_of_eq BR hs.symm hW hW1
    obtain ⟨ψ, hψ⟩ := exists_iso_pullback_comp_iso (BR.toFun _ hX1).toBase (h ≫ e.hom) e.symm h
      (by simp)
    refine ⟨γ ≪≫ α ≪≫ ψ, ?_⟩
    simp only [Iso.symm_hom] at hψ
    simp only [Iso.trans_hom, Category.assoc, hψ, hα, hγ]
  · intro x
    obtain ⟨τ, hτ, hsm, ι, hι, hcomp, hx⟩ := BR.exists_isSmooth_isOpenImmersion_mem_range p1 hσ hσs
      hX1 x
    refine ⟨τ, hτ, hsm, (liftIso (k := k) (pid N) E (τ : Set (ℝ ⊗[ℤ] N))).hom ≫ ι, inferInstance,
      ?_, ?_⟩
    · calc _ = (liftIso (k := k) (pid N) E (τ : Set (ℝ ⊗[ℤ] N))).hom ≫
            ((ι ≫ (BR.toFun _ hX1).toBase) ≫
              (liftIso (k := k) (pid N) E (σ : Set (ℝ ⊗[ℤ] N))).inv) := by
            simp only [Category.assoc]
        _ = _ := by
            rw [hcomp]
            exact liftIso_natural (k := k) (pid N) E τ σ _ _
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨z, rfl⟩ := (liftIso (k := k) (pid N) E (τ : Set (ℝ ⊗[ℤ] N))).hom.surjective y
      exact ⟨z, rfl⟩

/-- A point over a closed point of the base of an étale morphism is closed, over a locally
Noetherian Jacobson base: its residue field is finite over that of the closed point. -/
private theorem isClosed_singleton_of_etale {S T : Scheme.{u}} (F : T ⟶ S) [Etale F]
    [JacobsonSpace S] [IsLocallyNoetherian S] (y : T) (hy : IsClosed ({F y} : Set S)) :
    IsClosed ({y} : Set T) := by
  haveI : JacobsonSpace T := LocallyOfFiniteType.jacobsonSpace F
  rw [isClosed_singleton_iff_locallyOfFiniteType] at hy ⊢
  have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField F y).symm
  have hfin : (F.residueFieldMap y).hom.Finite := (MMP.Etale.stalkMap_structure F y).2.2.2.1
  haveI : LocallyOfFiniteType (Spec.map (F.residueFieldMap y)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hfin.finiteType
  haveI : LocallyOfFiniteType (T.fromSpecResidueField y ≫ F) := by
    rw [hcomp]; infer_instance
  exact locallyOfFiniteType_of_comp (T.fromSpecResidueField y) F

/-- A smooth morphism with irreducible source has constant relative dimension. -/
private theorem exists_smoothOfRelativeDimension_of_smooth_of_irreducible {V Y : Scheme.{u}}
    [IrreducibleSpace V] (z : V ⟶ Y) [Smooth z] : ∃ d : ℕ, SmoothOfRelativeDimension d z := by
  have hc : IsLocallyConstant fun v : V =>
      topologicalKrullDimAt (z.fiber (z v)) (z.asFiber v) :=
    isLocallyConstant_fiberDimensionAt z (syntomic_of_smooth z)
  obtain ⟨v₀, -⟩ := (IrreducibleSpace.isIrreducible_univ V).nonempty
  set d : ℕ := Module.finrank (ToType (V.sheaf.presheaf.stalk v₀))
    (ToType (TopCat.Presheaf.stalk (Scheme.Hom.relativeDifferentials z).val.presheaf v₀)) with hd
  have hpre : _root_.IsPreconnected (Set.univ : Set V) :=
    IsPreirreducible.isPreconnected (IrreducibleSpace.isIrreducible_univ V).2
  have hz : ∀ v : V, topologicalKrullDimAt (z.fiber (z v)) (z.asFiber v) = d := fun v =>
    (hc.apply_eq_of_isPreconnected hpre (Set.mem_univ v) (Set.mem_univ v₀)).trans
      (finrank_stalk_relativeDifferentials_eq_fiberDimensionAt z v₀).symm
  exact ⟨d, Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq z d hz⟩

/-- A toric morphism commutes with the structure morphisms to `Spec k`. -/
private theorem toricMorphism_comp_structure {R : Type*} {N N' : Type*} {M M' : Type}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (k : Type u) [CommRing k] (A : Type*) [CommSemiring A] [PartialOrder A] [IsOrderedRing A]
    [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R} {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N')
    (ψ : M' →ₗ[R] M) (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)}
    {σ' : Set (A ⊗[R] N')} (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    toricMorphism k A (p := p) (p' := p') φ ψ hφψ hσ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid A p' σ')))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid A p σ)))) := by
  unfold toricMorphism
  exact MMP.ExistsSmoothToroidalChart.spec_map_algHom_comp_structure k _ _ _

/-- Through a morphism `c` to a fibre product `X_σ ×_A V`, the two structure morphisms to
`Spec k` agree. -/
private theorem comp_fst_structure {k : Type u} [Field k] {W Xs A V : Scheme.{u}}
    {ξ : Xs ⟶ A} {z : V ⟶ A} (c : W ⟶ pullback ξ z) (pA : A ⟶ Spec (.of k))
    (sV : V ⟶ Spec (.of k)) (hz : z ≫ pA = sV) (sσ : Xs ⟶ Spec (.of k)) (hξ : ξ ≫ pA = sσ) :
    c ≫ pullback.fst ξ z ≫ sσ = c ≫ pullback.snd ξ z ≫ sV := by
  rw [← hξ, ← hz, ← Category.assoc (pullback.fst ξ z), pullback.condition, Category.assoc]

/-- **The resolution of a toroidal morphism is chartwise toric.** Let `𝓑𝓡` be a resolution
functor over `k`, `f : Z ⟶ B` a morphism which is toroidal with respect to `(D_Z, D_B)`, with
`Z` a disjoint union of varieties over `k` through `f ≫ s_B`, and `Π : Z' ⟶ Z` the composite of
`𝓑𝓡(Z)`. Then `Π` is chartwise toric over `(f, D_Z, D_B)`. -/
@[mmp "lem_tsr_res2_br_chartwise"]
public theorem ResolutionFunctor.isChartwiseToric_toBase {k : Type u} [Field k]
    (BR : ResolutionFunctor k) {Z B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Divisor B)
    (f : Z ⟶ B) (DZ : Divisor Z) (hZ : IsDisjointUnionOfVarieties (f ≫ sB))
    (hf : IsToroidal sB DB f DZ) :
    IsChartwiseToric sB DB f DZ (BR.toFun (f ≫ sB) hZ).toBase := by
  classical
  intro x' hx'
  haveI : LocallyOfFiniteType (f ≫ sB) := hZ.1
  haveI hprop : IsProper (BR.toFun (f ≫ sB) hZ).toBase :=
    IsProjective.isProper (BR.isGrothendieckProjective_toBase (f ≫ sB) hZ)
  haveI : LocallyOfFiniteType ((BR.toFun (f ≫ sB) hZ).toBase ≫ f ≫ sB) := inferInstance
  haveI : JacobsonSpace (BR.toFun (f ≫ sB) hZ).target :=
    LocallyOfFiniteType.jacobsonSpace ((BR.toFun (f ≫ sB) hZ).toBase ≫ f ≫ sB)
  haveI : IsLocallyNoetherian (BR.toFun (f ≫ sB) hZ).target :=
    LocallyOfFiniteType.isLocallyNoetherian ((BR.toFun (f ≫ sB) hZ).toBase ≫ f ≫ sB)
  have hcl : IsClosed ({x'} : Set (BR.toFun (f ≫ sB) hZ).target) := mem_closedPoints_iff.1 hx'
  have hxcl : IsClosed ({(BR.toFun (f ≫ sB) hZ).toBase.base x'} : Set Z) := by
    have h2 := (BR.toFun (f ≫ sB) hZ).toBase.isClosedMap _ hcl
    rwa [Set.image_singleton] at h2
  have hxc : (BR.toFun (f ≫ sB) hZ).toBase.base x' ∈ closedPoints Z := mem_closedPoints_iff.2 hxcl
  have hf' : ∀ x ∈ closedPoints Z, Nonempty (ToroidalChart sB DB f DZ x) := hf
  have hne := hf' _ hxc
  refine Nonempty.elim hne fun C => ?_
  refine ⟨C, ?_⟩
  letI := C.addCommGroup
  haveI := C.free
  haveI := C.finite
  dsimp only
  haveI : Etale C.q := C.isSNCChart.etale
  haveI : Etale C.p := C.etale_p
  haveI : Etale C.c := C.etale_c
  haveI hz : Smooth (AffineSpace.homOfVector (C.q ≫ sB)
      fun j : ULift.{u} (Fin C.n) ↦ C.z j.down) := C.isSNCChart.smooth
  haveI hint : IsIntegral C.V := C.isSNCChart.isVariety.toIsIntegral
  haveI hirr : IrreducibleSpace C.V := inferInstance
  have hex := @exists_smoothOfRelativeDimension_of_smooth_of_irreducible C.V _ hirr
    (AffineSpace.homOfVector (C.q ≫ sB) fun j : ULift.{u} (Fin C.n) ↦ C.z j.down) hz
  refine Exists.elim hex fun d hd => ?_
  haveI := hd
  haveI hh0 : SmoothOfRelativeDimension (0 + d) (C.c ≫ pullback.fst _ _) :=
    smoothOfRelativeDimension_comp 0 d _ _
  haveI hg : SmoothOfRelativeDimension 0 (C.p ≫ pullback.fst f C.q) := inferInstance
  haveI : Etale (C.p ≫ pullback.fst f C.q) := inferInstance
  have hsc := comp_fst_structure C.c
    (𝔸(ULift.{u} (Fin C.n); Spec (.of k)) ↘ Spec (.of k))
    (C.q ≫ sB) (AffineSpace.homOfVector_over _ _)
    (sStr0 k (pid C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))
    (by
      rw [Category.assoc, AffineSpace.homOfVector_over]
      exact toricMorphism_comp_structure k ℝ _ _ _ _)
  have e1 : (C.p ≫ pullback.fst f C.q) ≫ f ≫ sB = C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB := by
    rw [Category.assoc, pullback.condition_assoc]
  have e2 : (C.c ≫ pullback.fst _ _) ≫ sStr0 k (pid C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)) =
      C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB := by
    rw [Category.assoc, hsc, ← Category.assoc C.c, C.c_snd]
    simp only [Category.assoc]
  have hWg : IsDisjointUnionOfVarieties ((C.p ≫ pullback.fst f C.q) ≫ f ≫ sB) := by
    rw [e1]; exact isDisjointUnionOfVarieties_of_isVariety' _ C.isVariety
  have hWh : IsDisjointUnionOfVarieties
      ((C.c ≫ pullback.fst _ _) ≫ sStr0 k (pid C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N))) := by
    rw [e2]; exact isDisjointUnionOfVarieties_of_isVariety' _ C.isVariety
  have key := exists_toric_data BR C.isRationalPolyhedral C.salient
  have hαe := BR.exists_iso_pullback_toBase (f ≫ sB) hZ (C.p ≫ pullback.fst f C.q) 0 hWg
  have hγe := exists_iso_toFun_of_eq BR (e1.trans e2.symm) hWg hWh
  refine key.elim fun X' key => key.elim fun ρ' key => ?_
  refine hαe.elim fun α hα => ?_
  refine hγe.elim fun γ hγ => ?_
  refine (key.1 (C.c ≫ pullback.fst _ _) (0 + d) hWh).elim fun ψ hψ => ?_
  refine ⟨X', ρ', α.symm ≪≫ γ ≪≫ ψ, ?_, ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hψ, hγ]
    rw [← hα, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  · have hxe := Scheme.Pullback.exists_preimage_pullback
      (f := (BR.toFun (f ≫ sB) hZ).toBase) (g := C.p ≫ pullback.fst f C.q) x' C.w
      C.fst_apply.symm
    refine hxe.elim fun xt hxt => ?_
    refine (key.2 (((α.symm ≪≫ γ ≪≫ ψ).hom ≫ pullback.fst ρ'
      (C.c ≫ pullback.fst _ _)).base xt)).elim fun τ h1 => h1.elim fun hτ h2 => ?_
    refine h2.2.elim fun ι h3 => ?_
    refine ⟨τ, hτ, h2.1, ι, h3.1, h3.2.1, xt, ?_, hxt.1, hxt.2, h3.2.2⟩
    refine mem_closedPoints_iff.2 (isClosed_singleton_of_etale
      (pullback.fst (BR.toFun (f ≫ sB) hZ).toBase (C.p ≫ pullback.fst f C.q)) xt ?_)
    rw [hxt.1]
    exact hcl

end MMP.Resolution
