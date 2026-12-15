module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.DiagonalizablePoints
public import MMP.AlgebraicGeometry.Toric.FiniteKernelCharactersAux

/-!
# Actions of a finite diagonalizable group from automorphisms

Let `H = Spec k[N]` be the finite diagonalizable group scheme of a finite abelian group `N` over
an algebraically closed field `k` of characteristic zero. Then `H` is the disjoint union of its
`k`-points, so an action of `H` on a `k`-scheme `X` is the same as a family of automorphisms of
`X` indexed by the points of `H`. Precisely: if `h ↦ τ_h` is a group homomorphism from the group
of `k`-points of `H` to the group of `k`-automorphisms of `X`, then there is an action
`act : H × X → X` such that for every point `h` the composite
`X ≅ {h} × X ↪ H × X → X` is `τ_h`.

## Main results

* `exists_modObj_of_monoidHom_aut`: a group homomorphism from the `k`-points of `Spec k[N]` to
  the `k`-automorphisms of a `k`-scheme `X` comes from an action of `Spec k[N]` on `X`.

## Implementation notes

* A finite subgroup `H` of a torus is the diagonalizable group scheme `Spec k[N]` of the finite
  abelian group `N` of its characters, viewed over `Spec k` with the group structure
  `AlgebraicGeometry.instGrpObjSpecAsOverSpec`. Actions are `CategoryTheory.ModObj`
  structures in `Over (Spec k)`.
* The points of `H` are the `k`-points `𝟙_ ⟶ H`, a group under `CategoryTheory.Hom.group`;
  `k`-automorphisms of `X` are `CategoryTheory.Aut X` in `Over (Spec k)`, where
  `(σ * τ).asIso = τ.asIso ≪≫ σ.asIso`, so a homomorphism satisfies `τ_{gh} = τ_g ∘ τ_h`.
* The composite `X ≅ {h} × X ↪ H × X → X` is `lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`.
* [AK00] works over `ℂ`; here `k` is any algebraically closed field of characteristic zero, for
  which `k[N] ≅ ∏_{h ∈ H(k)} k` by evaluation at the points.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Limits
open scoped MonObj

attribute [local instance] Hom.group

universe u

namespace MMP

namespace ActionFromAut

/-- The pullback of the inclusion of a point `s : 𝟙_ ⟶ G` along the projection `G ⊗ Y ⟶ G` is
`Y ⟶ G ⊗ Y`. -/
private lemma isPullback_lift_toUnit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G Y : C) (s : 𝟙_ C ⟶ G) :
    IsPullback (lift (toUnit Y ≫ s) (𝟙 Y)) (toUnit Y) (fst G Y) s := by
  refine IsPullback.of_isLimit' ⟨by simp⟩
    (PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ snd G Y) ?_ ?_ ?_)
  · intro c
    have h : c.fst ≫ fst G Y = toUnit c.pt ≫ s := by
      rw [PullbackCone.condition, toUnit_unique c.snd (toUnit _)]
    apply CartesianMonoidalCategory.hom_ext
    · simp [h]
    · simp
  · intro c
    exact toUnit_unique _ _
  · intro c m h1 h2
    rw [← h1]; simp

/-- If the points of `G` form a coproduct cofan of `G` in `Scheme`, then for every `Y` the
inclusions `Y ⟶ G ⊗ Y` indexed by the points form a coproduct cofan of `G ⊗ Y` in `Over S`:
coproducts are stable under pullback in `Scheme`. -/
private lemma isColimit_tensor_points {S : Scheme} (G : Over S)
    [Finite (𝟙_ (Over S) ⟶ G)]
    (hG : IsColimit (Cofan.mk (f := fun _ : 𝟙_ (Over S) ⟶ G => (𝟙_ (Over S)).left) G.left
      (fun s => s.left))) (Y : Over S) :
    Nonempty (IsColimit (Cofan.mk (f := fun _ : 𝟙_ (Over S) ⟶ G => Y) (G ⊗ Y)
      (fun s => lift (toUnit Y ≫ s) (𝟙 Y)))) := by
  have hU := FinitaryPreExtensive.isUniversal_finiteCoproducts hG
  let F' : Discrete (𝟙_ (Over S) ⟶ G) ⥤ Scheme := Discrete.functor (fun _ => Y.left)
  let c' : Cofan (fun _ : 𝟙_ (Over S) ⟶ G => Y.left) := Cofan.mk (G ⊗ Y).left
    (fun s => (lift (toUnit Y ≫ s) (𝟙 Y)).left)
  let α : F' ⟶ Discrete.functor (fun _ : 𝟙_ (Over S) ⟶ G => (𝟙_ (Over S)).left) :=
    Discrete.natTrans (fun _ => (toUnit Y).left)
  have := hU c' α (fst G Y).left ?_ (NatTrans.Equifibered.of_discrete α) ?_
  · obtain ⟨hc'⟩ := this
    exact ⟨isColimitOfReflects (Over.forget S)
      ((Cofan.isColimitMapCoconeEquiv (Over.forget S) _ _).symm hc')⟩
  · ext ⟨s⟩
    simp only [Functor.const_obj_obj, NatTrans.comp_app, Functor.const_map_app]
    show (toUnit Y).left ≫ s.left = (lift (toUnit Y ≫ s) (𝟙 Y)).left ≫ (fst G Y).left
    rw [← Over.comp_left, ← Over.comp_left, lift_fst]
  · rintro ⟨s⟩
    exact (isPullback_lift_toUnit G Y s).map (Over.forget S)

/-- A group object whose points form a coproduct cofan after tensoring with every object acts on
`X` as soon as the points act by automorphisms through a group homomorphism. -/
private lemma exists_modObj_of_isColimit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [GrpObj G] (X : C)
    (hcol : ∀ Y : C, Nonempty (IsColimit (Cofan.mk (f := fun _ : 𝟙_ C ⟶ G => Y) (G ⊗ Y)
      (fun s => lift (toUnit Y ≫ s) (𝟙 Y)))))
    (τ : (𝟙_ C ⟶ G) →* Aut X) :
    ∃ _ : ModObj G X, ∀ h : 𝟙_ C ⟶ G,
      lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = (τ h).asIso.hom := by
  have hc : ∀ Y : C, IsColimit (Cofan.mk (f := fun _ : 𝟙_ C ⟶ G => Y) (G ⊗ Y)
      (fun s => lift (toUnit Y ≫ s) (𝟙 Y))) := fun Y => (hcol Y).some
  let sm : G ⊗ X ⟶ X := Cofan.IsColimit.desc (hc X) (fun s => (τ s).asIso.hom)
  have hsm : ∀ s, lift (toUnit X ≫ s) (𝟙 X) ≫ sm = (τ s).asIso.hom :=
    fun s => Cofan.IsColimit.fac (hc X) _ s
  have hA : ∀ s t : 𝟙_ C ⟶ G, lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
      (α_ G G X).inv ≫ μ[G] ▷ X = lift (toUnit X ≫ (s * t)) (𝟙 X) := by
    intro s t
    rw [Hom.mul_def]
    have key : lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
        (α_ G G X).inv ≫ fst (G ⊗ G) X = toUnit X ≫ lift s t := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    apply CartesianMonoidalCategory.hom_ext
    · have := congrArg (· ≫ μ[G]) key
      simp only [Category.assoc] at this
      simpa using this
    · simp
  have hB : ∀ s : 𝟙_ C ⟶ G, lift (toUnit (G⊗X) ≫ s) (𝟙 (G⊗X)) ≫ G ◁ sm =
      sm ≫ lift (toUnit X ≫ s) (𝟙 X) := by
    intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  refine ⟨{ smul := sm, one_smul := ?_, mul_smul := ?_ }, hsm⟩
  · show η[G] ▷ X ≫ sm = (λ_ X).hom
    rw [← cancel_epi (λ_ X).inv]
    have : (λ_ X).inv ≫ η[G] ▷ X = lift (toUnit X ≫ (1 : 𝟙_ C ⟶ G)) (𝟙 X) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Hom.one_def]
      · simp
    rw [← Category.assoc, this, hsm, map_one]
    simp
  · show μ[G] ▷ X ≫ sm = (α_ G G X).hom ≫ G ◁ sm ≫ sm
    have key2 : (α_ G G X).inv ≫ μ[G] ▷ X ≫ sm = G ◁ sm ≫ sm := by
      refine Cofan.IsColimit.hom_ext (hc (G ⊗ X)) _ _ fun s => ?_
      refine Cofan.IsColimit.hom_ext (hc X) _ _ fun t => ?_
      change lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
        (α_ G G X).inv ≫ μ[G] ▷ X ≫ sm = lift (toUnit X ≫ t) (𝟙 X) ≫
          lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫ G ◁ sm ≫ sm
      have e : lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫ G ◁ sm ≫ sm
          = (lift (toUnit X ≫ t) (𝟙 X) ≫ sm) ≫ (lift (toUnit X ≫ s) (𝟙 X) ≫ sm) := by
        rw [← Category.assoc (lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X))), hB s]
        simp only [Category.assoc]
      rw [e, hsm, hsm]
      calc _ = (lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
            (α_ G G X).inv ≫ μ[G] ▷ X) ≫ sm := by simp only [Category.assoc]
        _ = (τ t).asIso.hom ≫ (τ s).asIso.hom := by
            rw [hA, hsm, map_mul, Aut.mul_asIso]; rfl
    calc μ[G] ▷ X ≫ sm = (α_ G G X).hom ≫ (α_ G G X).inv ≫ μ[G] ▷ X ≫ sm := by simp
      _ = _ := by rw [key2]

section Points

/-- The diagonalizable group scheme `Spec k[N]`, as an object over `Spec k`. -/
private noncomputable abbrev diagGroup (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))

/-- The `k`-points of `Spec k[N]`. -/
private abbrev Pts (k : Type u) [Field k] (N : Type u) [AddCommGroup N] : Type u :=
  𝟙_ (Over (Spec (.of k))) ⟶ diagGroup k N

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]

/-- The `k`-algebra homomorphism `k[N] → k` of a `k`-point of `Spec k[N]`. -/
private noncomputable def ptAlg (s : Pts k N) : AddMonoidAlgebra k N →ₐ[k] k :=
  ((Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k)).symm
    (Helpers_lem_tzn1_qt_kernel_characters.precompEquiv s)).ofConv

private lemma left_eq_ptAlg (s : Pts k N) :
    s.left = Spec.map (CommRingCat.ofHom (ptAlg s).toRingHom) := by
  obtain ⟨g, hg⟩ := (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k)).surjective
    (Helpers_lem_tzn1_qt_kernel_characters.precompEquiv s)
  have h1 : s = Helpers_lem_tzn1_qt_kernel_characters.precompEquiv.symm
      (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k) g) := by
    rw [hg]; exact (Helpers_lem_tzn1_qt_kernel_characters.precompEquiv.symm_apply_apply s).symm
  have h2 : ptAlg s = g.ofConv := by
    unfold ptAlg; rw [← hg]; simp
  rw [h2]
  conv_lhs => rw [h1]
  exact Category.id_comp _

private lemma ptAlg_bijective : Function.Bijective (ptAlg (k := k) (N := N)) := by
  have h1 : Function.Bijective
      (fun f : WithConv (AddMonoidAlgebra k N →ₐ[k] k) => f.ofConv) := (WithConv.equiv _).bijective
  exact h1.comp ((Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k)).symm.bijective.comp
    Helpers_lem_tzn1_qt_kernel_characters.precompEquiv.bijective)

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
    simp only [Function.comp_apply, Pi.algHom_apply, Equiv.trans_apply,
      Equiv.ofBijective_apply, e, E]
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
    Module.Finite.of_surjective (Pi.algHom k (fun _ : Pts k N => k) ptAlg).toLinearMap
      (bijective_evalAlg (k := k) (N := N)).2
  exact (Pi.linearIndependent_single_one (Pts k N) k).finite

private lemma isColimit_points [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Nonempty (IsColimit (Cofan.mk (f := fun _ : Pts k N => (𝟙_ (Over (Spec (.of k)))).left)
      (diagGroup k N).left (fun s => s.left))) := by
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

end Points

end ActionFromAut

/-- **Actions of a finite diagonalizable group from automorphisms.** Let `k` be algebraically
closed of characteristic zero, `N` a finite abelian group and `H = Spec k[N]`. If `τ` is a group
homomorphism from the `k`-points of `H` to the `k`-automorphisms of a `k`-scheme `X`, then there
is an action of `H` on `X` whose composite with `X ≅ {h} × X ↪ H × X` is `τ h` for every
`k`-point `h` of `H`. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms"]
public theorem exists_modObj_of_monoidHom_aut {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] (X : Over (Spec (.of k)))
    (τ : (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      →* Aut X) :
    ∃ _ : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X,
      ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
        lift (toUnit X ≫ h) (𝟙 X) ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := X) =
          (τ h).asIso.hom := by
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity k (AddMonoid.exponent N) :=
    Helpers_lem_tzn1_qt_kernel_characters.hasEnoughRoots _
  haveI := ActionFromAut.finite_pts (k := k) (N := N)
  obtain ⟨hG⟩ := ActionFromAut.isColimit_points (k := k) (N := N)
  exact ActionFromAut.exists_modObj_of_isColimit _ X
    (fun Y => ActionFromAut.isColimit_tensor_points (ActionFromAut.diagGroup k N) hG Y) τ

end MMP
