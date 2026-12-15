module
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.GenericFibreGeometricallyIntegral

/-!
# Algebraic closedness of function fields in a semistable root model

Let $k$ be a field of characteristic zero and $f : X \to Y$ a contraction of integral $k$-schemes
(dominant, with $\mathcal{O}_Y \cong f_* \mathcal{O}_X$), let $b \ge 1$ be an integer and $\varphi$
a nonzero rational function on $X$ such that $(b, \varphi)$ is normalized data for $f$
(`Flips.IsNormalizedData`). Consider a semistable root model of $f$
(`Flips.IsSemistableRootModel`); among its data are a generically finite surjective morphism
$\alpha : T \to Y$ and a dominant morphism $h : V \to T$ of integral schemes. Write $k(X)$,
$k(Y)$, $k(T)$ and $k(V)$ for the function fields of $X$, $Y$, $T$ and $V$. Then $k(T)$, embedded
in $k(V)$ by $h^*$, is algebraically closed in $k(V)$.

## Main results

* `Flips.IsSemistableRootModel.algebraicClosure_functionField_eq_bot`: the algebraic closure
  of $k(T)$ in $k(V)$, along $h^*$, is $k(T)$.

## Implementation notes

Ambro (*Shokurov's boundary property*, §2) states the algebraic closedness of $k(T)$ in $k(V)$ for
a klt-trivial fibration $f : (X, B) \to Y$ of complex normal projective varieties, with boundary
$B$, a rational $b$-form $\Omega$ on $X$ and normalized data $(b, \varphi, D)$.
`Flips.IsSemistableRootModel.algebraicClosure_functionField_eq_bot` assumes only the following: $f$
is dominant with $\mathcal{O}_Y(U) \to \mathcal{O}_X(f^{-1}U)$ an isomorphism for every open
$U \subseteq Y$ ($f_* \mathcal{O}_X = \mathcal{O}_Y$), $(b, \varphi)$ is normalized for $f$
(`Flips.IsNormalizedData`) with $b \ge 1$, the polynomial $t^b - 1$ splits over $k(X)$ (over
$\mathbb{C}$ the $b$-th roots of unity lie in $\mathbb{C} \subseteq k(X)$), and $k$ has
characteristic zero. The klt-trivial condition, $\Omega$, $B$ and $D$ enter only as arguments of
`Flips.IsSemistableRootModel`.

"Algebraically closed in" is the equality $\operatorname{algebraicClosure}(k(T), k(V)) = \bot$ of
intermediate fields, for the algebra structure `Mori.functionFieldMapAlgebra` given by $h^*$. The
equality needs $V$ integral and $h$ dominant, which are instance arguments.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The generic fibre of the root cover over `k(Y)` is geometrically integral. -/
private theorem geometricallyIntegral_fiberToSpecResidueField_normalization_aux
    {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral Y]
    (sY : Y ⟶ Spec (.of k)) {f : X ⟶ Y} [IsDominant f] (hf : ∀ U : Y.Opens, IsIso (f.app U))
    {b : ℕ} {φ : (RationalFunctions X)ˣ} (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits) :
    GeometricallyIntegral
      (((Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization ≫ f).fiberToSpecResidueField
        (genericPoint Y)) := by
  classical
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    hφ.isField_adjoinRoot hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom
      (f := ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
        Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom) (RingHom.injective _)
  haveI : CharZero X.functionField :=
    charZero_of_injective_ringHom (f := functionFieldMap f) (RingHom.injective _)
  have hb' : (b : X.functionField) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hex := hφ.exists_algebraMap_eq_of_isAlgebraic_adjoinRoot hf hb' hsplit
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
        X.fromSpecStalk (genericPoint X) with hjdef
  haveI : IsDominant j.fromNormalization :=
    isDominant_fromNormalization_of_algebra _ j rfl
  haveI : IsIntegral j.normalization := inferInstance
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_functionField_normalization _ j rfl
  refine MMP.geometricallyIntegral_fiberToSpecResidueField_genericPoint_of_algebraicClosure_eq_bot
    sY (j.fromNormalization ≫ f) ?_
  letI := (functionFieldMap f).toAlgebra
  letI := (functionFieldMap (j.fromNormalization ≫ f)).toAlgebra
  have hcomm : ∀ c : Y.functionField,
      Φ (functionFieldMap (j.fromNormalization ≫ f) c) =
        algebraMap Y.functionField _ c := by
    intro c
    rw [Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply, hΦ]
    rfl
  exact algebraicClosure_eq_bot_of_ringHom Φ hcomm hex

/-- If `κ` is a perfect field, `R` a `κ`-algebra in which `κ` is separably closed, and `F` a field
over `K ≃ κ` with a ring homomorphism `F → R` compatible with `K ≃ κ`, then `K` is algebraically
closed in `F`. -/
private lemma algebraicClosure_eq_bot_of_equiv {K F κ R : Type*} [Field K] [Field F] [Field κ]
    [Field R] [Algebra K F] [Algebra κ R] [PerfectField κ] (e : K ≃+* κ) (Θ : F →+* R)
    (hΘ : ∀ c : K, Θ (algebraMap K F c) = algebraMap κ R (e c))
    (hR : separableClosure κ R = ⊥) : algebraicClosure K F = ⊥ := by
  letI : Algebra K κ := (e : K →+* κ).toAlgebra
  letI : Algebra K R := ((algebraMap κ R).comp (e : K →+* κ)).toAlgebra
  haveI : IsScalarTower K κ R := IsScalarTower.of_algebraMap_eq fun c => rfl
  refine eq_bot_iff.mpr fun z hz => ?_
  have hz1 : IsAlgebraic K z := mem_algebraicClosure_iff.mp hz
  let Θ' : F →ₐ[K] R := { Θ with commutes' := hΘ }
  have h2 : IsAlgebraic K (Θ z) := (isAlgebraic_algHom_iff Θ' Θ.injective).mpr hz1
  have h3 : IsAlgebraic κ (Θ z) := h2.tower_top κ
  have h4 : Θ z ∈ separableClosure κ R :=
    mem_separableClosure_iff.mpr (PerfectField.separable_of_irreducible
      (minpoly.irreducible h3.isIntegral))
  rw [hR] at h4
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h4
  refine IntermediateField.mem_bot.mpr ⟨e.symm c, Θ.injective ?_⟩
  rw [hΘ]
  simpa using hc

/-- If the fibre of `g` over `g p` is geometrically integral and `p` is a generic point of an
irreducible component of the source, then the residue field of `g p` is separably closed in the
residue field of the fibre at `p`. -/
private lemma separableClosure_fiber_eq_bot {P T : Scheme.{u}} (g : P ⟶ T) (p : P)
    (hp : closure {p} ∈ irreducibleComponents P)
    [GeometricallyIntegral (g.fiberToSpecResidueField (g p))] :
    letI : Algebra (T.residueField (g p)) ((g.fiber (g p)).residueField (g.asFiber p)) :=
      ((Scheme.ΓSpecIso (T.residueField (g p))).inv ≫
        (g.fiberToSpecResidueField (g p)).appTop ≫
          (g.fiber (g p)).Γevaluation (g.asFiber p)).hom.toAlgebra
    separableClosure (T.residueField (g p)) ((g.fiber (g p)).residueField (g.asFiber p)) = ⊥ := by
  letI : Algebra (T.residueField (g p)) ((g.fiber (g p)).residueField (g.asFiber p)) :=
      ((Scheme.ΓSpecIso (T.residueField (g p))).inv ≫
        (g.fiberToSpecResidueField (g p)).appTop ≫
          (g.fiber (g p)).Γevaluation (g.asFiber p)).hom.toAlgebra
  haveI hI : IsIntegral (g.fiber (g p)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (g.fiberToSpecResidueField (g p))
  have hξ : g.fiberι (g p) (genericPoint (g.fiber (g p))) = p := by
    have h1 : genericPoint (g.fiber (g p)) ⤳ g.asFiber p :=
      (genericPoint_spec (g.fiber (g p))).specializes (Set.mem_univ _)
    have h2 : g.fiberι (g p) (genericPoint (g.fiber (g p))) ⤳ g.fiberι (g p) (g.asFiber p) :=
      h1.map (g.fiberι (g p)).continuous
    rw [Scheme.Hom.fiberι_asFiber] at h2
    have h3 : closure {p} ⊆ closure {g.fiberι (g p) (genericPoint (g.fiber (g p)))} :=
      specializes_iff_closure_subset.mp h2
    have h4 : closure {g.fiberι (g p) (genericPoint (g.fiber (g p)))} ⊆ closure {p} :=
      hp.2 (isIrreducible_singleton.closure) h3
    exact (h2.antisymm (specializes_iff_closure_subset.mpr h4)).eq
  have hgen : genericPoint (g.fiber (g p)) = g.asFiber p :=
    Scheme.Hom.injective (g.fiberι (g p)) (hξ.trans (Scheme.Hom.fiberι_asFiber g p).symm)
  have hgp : IsGenericPoint (g.asFiber p) Set.univ := hgen ▸ genericPoint_spec _
  have hGI : GeometricallyIrreducible (g.fiberToSpecResidueField (g p)) := inferInstance
  exact ((geometricallyIrreducible_tfae_functionField (T.residueField (g p)) (g.fiber (g p))
      (g.fiberToSpecResidueField (g p)) (g.asFiber p) hgp).out 1 3).mp hGI

/-- Let `ι : Z ⟶ P` be a closed immersion onto an irreducible component of `P`, `ℓ : V ⟶ Z` a
birational morphism of integral schemes and `g : P ⟶ T` a morphism to an integral scheme whose
generic fibre is geometrically integral. If `h = ℓ ≫ ι ≫ g` is dominant, then `k(T)` is
algebraically closed in `k(V)`. -/
private theorem algebraicClosure_eq_bot_of_isBirationalMorphism_component
    {P T V Z : Scheme.{u}} [IsIntegral T] [IsIntegral V] [IsIntegral Z]
    (g : P ⟶ T) (ι : Z ⟶ P) [IsClosedImmersion ι] (ℓ : V ⟶ Z)
    (hℓ : IsBirationalMorphism ℓ) (hZ : Set.range ι ∈ irreducibleComponents P)
    (h : V ⟶ T) (hh : ℓ ≫ ι ≫ g = h) [IsDominant h] [CharZero T.functionField]
    (hfib : GeometricallyIntegral (g.fiberToSpecResidueField (genericPoint T))) :
    letI := functionFieldMapAlgebra h
    algebraicClosure T.functionField V.functionField = ⊥ := by
  subst hh
  letI := functionFieldMapAlgebra (ℓ ≫ ι ≫ g)
  show algebraicClosure T.functionField V.functionField = ⊥
  haveI : IsDominant ℓ := hℓ.isDominant
  have hz : ℓ (genericPoint V) = genericPoint Z := map_genericPoint_of_isDominant ℓ
  have hgp : g (ι (ℓ (genericPoint V))) = genericPoint T :=
    map_genericPoint_of_isDominant (ℓ ≫ ι ≫ g)
  haveI : GeometricallyIntegral (g.fiberToSpecResidueField (g (ι (ℓ (genericPoint V))))) := by
    rwa [hgp]
  have hp : closure {ι (ℓ (genericPoint V))} ∈ irreducibleComponents P := by
    rw [hz]
    have : closure {ι (genericPoint Z)} = Set.range ι := by
      rw [← Set.image_singleton, ι.isClosedEmbedding.closure_image_eq,
        (genericPoint_spec Z).def, Set.image_univ]
    rwa [this]
  have hsep := separableClosure_fiber_eq_bot g _ hp
  letI : Algebra (T.residueField (g (ι (ℓ (genericPoint V)))))
      ((g.fiber (g (ι (ℓ (genericPoint V))))).residueField (g.asFiber (ι (ℓ (genericPoint V))))) :=
    ((Scheme.ΓSpecIso (T.residueField (g (ι (ℓ (genericPoint V)))))).inv ≫
      (g.fiberToSpecResidueField (g (ι (ℓ (genericPoint V))))).appTop ≫
        (g.fiber (g (ι (ℓ (genericPoint V))))).Γevaluation
          (g.asFiber (ι (ℓ (genericPoint V))))).hom.toAlgebra
  have hℓb : Function.Bijective ((ℓ.residueFieldMap (genericPoint V)).hom) := by
    have h1 := residueFieldMap_comp_genericResidueEquivOfDominant ℓ
    have h2 : Function.Bijective (((ℓ.residueFieldMap (genericPoint V)).hom).comp
        (genericResidueEquivOfDominant ℓ).toRingHom) := by
      rw [h1]
      exact (genericResidueEquiv V).bijective.comp (hℓ.functionFieldMap_bijective)
    exact (Function.Bijective.of_comp_iff _ (genericResidueEquivOfDominant ℓ).bijective).mp h2
  have hιb : Function.Bijective ((ι.residueFieldMap (ℓ (genericPoint V))).hom) :=
    Scheme.Hom.bijective_residueFieldMap ι _
  have hθ : Function.Bijective ((ℓ ≫ ι).residueFieldMap (genericPoint V)).hom := by
    rw [Scheme.residueFieldMap_comp]
    exact hℓb.comp hιb
  let θ := RingEquiv.ofBijective ((ℓ ≫ ι).residueFieldMap (genericPoint V)).hom hθ
  let Θ : V.functionField →+* (g.fiber (g (ι (ℓ (genericPoint V))))).residueField
      (g.asFiber (ι (ℓ (genericPoint V)))) :=
    ((g.fiberResidueFieldHom (ι (ℓ (genericPoint V)))).hom.comp θ.symm.toRingHom).comp
      (genericResidueEquiv V).toRingHom
  let e : T.functionField ≃+* T.residueField (g (ι (ℓ (genericPoint V)))) :=
    genericResidueEquivOfDominant (ℓ ≫ ι ≫ g)
  haveI : CharZero (T.residueField (g (ι (ℓ (genericPoint V))))) :=
    charZero_of_injective_ringHom (f := e.toRingHom) e.injective
  haveI : PerfectField (T.residueField (g (ι (ℓ (genericPoint V))))) := PerfectField.ofCharZero
  refine algebraicClosure_eq_bot_of_equiv e Θ ?_ hsep
  intro c
  have h1 := congrArg (fun φ => φ c)
    (residueFieldMap_comp_genericResidueEquivOfDominant (ℓ ≫ ι ≫ g))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h1
  have h2 : ((ℓ ≫ ι ≫ g).residueFieldMap (genericPoint V)).hom (e c) =
      ((ℓ ≫ ι).residueFieldMap (genericPoint V)).hom
        ((g.residueFieldMap (ι (ℓ (genericPoint V)))).hom (e c)) := by
    rw [Scheme.residueFieldMap_comp ℓ (ι ≫ g), Scheme.residueFieldMap_comp ι g,
      Scheme.residueFieldMap_comp ℓ ι]
    rfl
  have h3 := congrArg CommRingCat.Hom.hom (g.fiberResidueFieldHom_algebraMap
    (ι (ℓ (genericPoint V))))
  simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp] at h3
  have h4 := congrArg (fun φ => φ (e c)) h3
  simp only [RingHom.comp_apply] at h4
  show Θ (functionFieldMap (ℓ ≫ ι ≫ g) c) = _
  have h5 : (genericResidueEquiv V) (functionFieldMap (ℓ ≫ ι ≫ g) c) =
      ((ℓ ≫ ι).residueFieldMap (genericPoint V)).hom
        ((g.residueFieldMap (ι (ℓ (genericPoint V)))).hom (e c)) := h1.symm.trans h2
  show (g.fiberResidueFieldHom (ι (ℓ (genericPoint V)))).hom
    (θ.symm ((genericResidueEquiv V) (functionFieldMap (ℓ ≫ ι ≫ g) c))) = _
  rw [h5]
  have : θ.symm (((ℓ ≫ ι).residueFieldMap (genericPoint V)).hom
        ((g.residueFieldMap (ι (ℓ (genericPoint V)))).hom (e c))) =
      (g.residueFieldMap (ι (ℓ (genericPoint V)))).hom (e c) :=
    θ.symm_apply_apply ((g.residueFieldMap (ι (ℓ (genericPoint V)))).hom (e c))
  rw [this]
  exact h4.symm

/-- The fibre of the base change `pullback.snd f α` over `t` is geometrically integral as soon as
the fibre of `f` over `α t` is. -/
private lemma geometricallyIntegral_fiberToSpecResidueField_snd {X Y T : Scheme.{u}}
    (f : X ⟶ Y) (α : T ⟶ Y) (t : T) (y : Y) (hy : α t = y)
    (hf : GeometricallyIntegral (f.fiberToSpecResidueField y)) :
    GeometricallyIntegral ((pullback.snd f α).fiberToSpecResidueField t) := by
  subst hy
  have hA : IsPullback (pullback.fst f α) (pullback.snd f α) f α := IsPullback.of_hasPullback f α
  have hB : IsPullback (pullback.fst (pullback.snd f α) (T.fromSpecResidueField t))
      (pullback.snd (pullback.snd f α) (T.fromSpecResidueField t)) (pullback.snd f α)
      (T.fromSpecResidueField t) := IsPullback.of_hasPullback _ _
  have hAB := hB.paste_horiz hA
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField α t] at hAB
  have hC : IsPullback (f.fiberι (α t)) (f.fiberToSpecResidueField (α t)) f
      (Y.fromSpecResidueField (α t)) := IsPullback.of_hasPullback _ _
  let l : (pullback.snd f α).fiber t ⟶ f.fiber (α t) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst f α)
      (pullback.snd _ _ ≫ Spec.map (α.residueFieldMap t))
      (hAB.w.trans (Category.assoc _ _ _).symm)
  have hl1 : l ≫ f.fiberι (α t) = pullback.fst _ _ ≫ pullback.fst f α := pullback.lift_fst _ _ _
  have hl2 : l ≫ f.fiberToSpecResidueField (α t) =
      pullback.snd _ _ ≫ Spec.map (α.residueFieldMap t) := pullback.lift_snd _ _ _
  have hL : IsPullback l (pullback.snd (pullback.snd f α) (T.fromSpecResidueField t))
      (f.fiberToSpecResidueField (α t)) (Spec.map (α.residueFieldMap t)) := by
    refine IsPullback.of_right ?_ hl2 hC
    rw [hl1]
    exact hAB
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hL hf

/-- **Algebraic closedness of `k(T)` in `k(V)` for a semistable root model.** Let `f : X ⟶ Y` be
a dominant morphism with `f.app U` an isomorphism for every open `U`, and `(b, φ)` normalized for
`f` with `b ≥ 1`, over a field `k` of characteristic zero, such that `t^b - 1` splits over
`k(X)`. For a semistable root model `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` of `f`, the function
field `k(T)`, embedded by `h^*`, is algebraically closed in `k(V)`. -/
@[mmp "lem_msp_model_algebraically_closed"]
public theorem IsSemistableRootModel.algebraicClosure_functionField_eq_bot
    {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} [IsIntegral V] {gV : rootsOfUnity b k → (V ≅ V)}
    {h : V ⟶ T} [IsDominant h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (hf : ∀ U : Y.Opens, IsIso (f.app U)) (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits) :
    letI := functionFieldMapAlgebra h
    algebraicClosure T.functionField V.functionField = ⊥ := by
  classical
  obtain ⟨Z, hZ, -, ℓ, hℓι, hℓ⟩ := hM.exists_isBirationalMorphism
  haveI : CharZero T.functionField :=
    charZero_of_injective_ringHom
      (f := ((Scheme.ΓSpecIso (.of k)).inv ≫ sT.appTop ≫
        T.presheaf.germ ⊤ (genericPoint T) trivial).hom) (RingHom.injective _)
  haveI : Surjective α := hM.surjective_α
  haveI : IsDominant α := ⟨(Scheme.Hom.surjective α).denseRange⟩
  have hfib0 := geometricallyIntegral_fiberToSpecResidueField_normalization_aux sY hf hφ hb hsplit
  have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  have hrange : Set.range (Scheme.IdealSheafData.vanishingIdeal
      (⟨Z, hZc⟩ : TopologicalSpace.Closeds _)).subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  haveI : IrreducibleSpace (Z : Set _) := Subtype.irreducibleSpace hZ.1
  haveI : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal
      (⟨Z, hZc⟩ : TopologicalSpace.Closeds _)).subscheme :=
    ((Scheme.IdealSheafData.vanishingIdeal
      (⟨Z, hZc⟩ : TopologicalSpace.Closeds _)).subschemeι.isClosedEmbedding.isEmbedding
      |>.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.irreducibleSpace_iff.mp
      inferInstance
  haveI : IsIntegral (Scheme.IdealSheafData.vanishingIdeal
      (⟨Z, hZc⟩ : TopologicalSpace.Closeds _)).subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  refine algebraicClosure_eq_bot_of_isBirationalMorphism_component
    (pullback.snd _ α) (Scheme.IdealSheafData.vanishingIdeal
      (⟨Z, hZc⟩ : TopologicalSpace.Closeds _)).subschemeι ℓ hℓ (by rw [hrange]; exact hZ) h ?_ ?_
  · rw [← Category.assoc, hℓι, pullback.lift_snd]
  · exact geometricallyIntegral_fiberToSpecResidueField_snd _ α (genericPoint T)
      (genericPoint Y) (map_genericPoint_of_isDominant α) hfib0

end MMP.Flips
