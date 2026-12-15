module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField

/-!
# Generic finiteness of the base change morphism of an induced fibration

Let $f : X \to Y$ be a contraction of normal varieties over a field $k$ of characteristic zero,
$B$ an $\mathbb{R}$-divisor on $X$ and $\alpha : Y' \to Y$ a proper, dominant, generically finite
morphism from a normal integral scheme. If $f' : (X', B') \to Y'$, with $\nu_X : X' \to X$, is the
fibration induced by $\alpha$ from $f : (X, B) \to Y$ (`IsInducedFibration`), so that $X'$ is the
normalization of an integral closed subscheme $Z$ of $X \times_Y Y'$ dominating $X$, then $\nu_X$
is proper, surjective and generically finite.

The morphism $\nu_X$ is the composite of the finite normalization morphism $X' \to Z$, the closed
immersion $Z \to X \times_Y Y'$ and the first projection $X \times_Y Y' \to X$, a base change of
the proper morphism $\alpha$, so $\nu_X$ is proper. Being proper and dominant, $\nu_X$ is
surjective. By `IsInducedFibration.exists_ringEquiv_tensorProduct_functionField`, the function
field $k(X')$ is isomorphic to $k(X) \otimes_{k(Y)} k(Y')$, a $k(X)$-vector space of dimension
$[k(Y') : k(Y)]$.

## Main results

* `IsInducedFibration.isProper_surjective_finite_functionField`: $\nu_X$ is proper, surjective and
  generically finite.

## Implementation notes

*Generically finite* for $\nu_X$ means that $k(X')$ is finite over $k(X)$ through $\nu_X^*$, and
for $\alpha$ that $k(Y')$ is finite over $k(Y)$ through $\alpha^*$. The base field of [Ambro2004]
is $\mathbb{C}$; here the base field $k$ is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace MMP.Flips

open MMP.Mori

/-- A morphism `p` with `p_* 𝒪 = 𝒪` onto an integral scheme is dominant. -/
private theorem isDominant_of_isIso_app {X Y : Scheme.{u}} [IsIntegral Y] (p : X ⟶ Y)
    (hp : ∀ U : Y.Opens, IsIso (p.app U)) : IsDominant p := by
  refine ⟨dense_iff_inter_open.mpr fun V hV ⟨y, hy⟩ => ?_⟩
  by_contra hempty
  let V' : Y.Opens := ⟨V, hV⟩
  have hbot : p ⁻¹ᵁ V' = ⊥ := TopologicalSpace.Opens.ext <| Set.eq_empty_iff_forall_notMem.mpr
    fun x hx => hempty ⟨p x, hx, x, rfl⟩
  have : Subsingleton Γ(X, p ⁻¹ᵁ V') := by
    rw [hbot]
    infer_instance
  have : Subsingleton Γ(Y, V') := (ConcreteCategory.bijective_of_isIso (p.app V')).1.subsingleton
  have h10 := congrArg (Y.presheaf.germ V' y hy).hom (Subsingleton.elim (1 : Γ(Y, V')) 0)
  rw [map_one, map_zero] at h10
  exact one_ne_zero h10

/-- If `α` is proper, the composite of an isomorphism `e` onto the normalization of an integral
closed subscheme `Z` of `X ×_Y Y'`, the normalization morphism, the closed immersion of `Z` and the
first projection to `X` is proper, provided it is locally of finite type over `k`. -/
private theorem isProper_comp_aux {k : Type u} [Field k] {X Y Y' : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {f : X ⟶ Y} {α : Y' ⟶ Y} [IsProper α]
    {Z : (pullback f α).IdealSheafData} [IsIntegral Z.subscheme] {X' : Scheme.{u}}
    (e : X' ≅ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).normalization)
    [LocallyOfFiniteType ((e.hom ≫ (Z.subscheme.fromSpecStalk
      (genericPoint Z.subscheme)).fromNormalization ≫ Z.subschemeι ≫ pullback.fst f α) ≫ sX)] :
    IsProper (e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
      Z.subschemeι ≫ pullback.fst f α) := by
  let j := Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)
  haveI : IsIntegralHom j.fromNormalization := inferInstance
  haveI : LocallyOfFiniteType (e.hom ≫ j.fromNormalization) := by
    have h1 : LocallyOfFiniteType ((e.hom ≫ j.fromNormalization) ≫
        (Z.subschemeι ≫ pullback.fst f α ≫ sX)) := by
      simpa only [Category.assoc] using ‹LocallyOfFiniteType ((e.hom ≫
        (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
        Z.subschemeι ≫ pullback.fst f α) ≫ sX)›
    exact locallyOfFiniteType_of_comp (e.hom ≫ j.fromNormalization)
      (Z.subschemeι ≫ pullback.fst f α ≫ sX)
  haveI : LocallyOfFiniteType j.fromNormalization := by
    have : j.fromNormalization = e.inv ≫ (e.hom ≫ j.fromNormalization) := by simp
    rw [this]
    infer_instance
  haveI : IsProper j.fromNormalization := {}
  infer_instance

/-- Let `f : X ⟶ Y` be a contraction of normal varieties over a field of characteristic zero and
`α : Y' ⟶ Y` a proper, dominant, generically finite morphism. If `f' : X' ⟶ Y'`, with
`νX : X' ⟶ X`, is the fibration induced by `α` from `f`, then `νX` is proper, surjective and
generically finite: the function field of `X'` is a finite extension of that of `X`. -/
@[mmp "lem_cbf_induced_fibration_nu_generically_finite"]
public theorem IsInducedFibration.isProper_surjective_finite_functionField {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y Y' : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y']
    [IsLocallyNoetherian Y'] [IsNormal Y'] {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Y} {α : Y' ⟶ Y}
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {φ : (RationalFunctions X)ˣ}
    {D : QDivisor Y} {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
    {f' : X' ⟶ Y'} {B' : RDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (h : IsInducedFibration sX f α n Ω B φ D νX f' B' φ' D')
    (hf : IsContraction k sY sX f) [IsProper α] [IsDominant α]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField) :
    IsProper νX ∧ Surjective νX ∧
      letI := functionFieldMapAlgebra νX
      Module.Finite X.functionField X'.functionField := by
  classical
  haveI : IsIntegral Y := hf.isVariety_target.toIsIntegral
  haveI : IsDominant f := isDominant_of_isIso_app f hf.isIso_app
  obtain ⟨hdom, hFF⟩ := h.exists_ringEquiv_tensorProduct_functionField hf hα
  have hprop : IsProper νX := by
    unfold IsInducedFibration at h
    obtain ⟨hZ, e, hν, -⟩ := h
    haveI := hZ
    subst hν
    exact isProper_comp_aux (sX := sX) e
  have hfin : letI := functionFieldMapAlgebra νX
      Module.Finite X.functionField X'.functionField := by
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra α
    letI := functionFieldMapAlgebra νX
    haveI := hα
    obtain ⟨ε, hε⟩ := hFF
    let ε' : (X.functionField ⊗[Y.functionField] Y'.functionField) ≃ₐ[X.functionField]
        X'.functionField :=
      AlgEquiv.ofRingEquiv (f := ε) (fun a => by
        have := hε a 1
        rw [map_one, mul_one] at this
        exact this)
    exact Module.Finite.equiv ε'.toLinearEquiv
  haveI := hprop
  exact ⟨hprop, inferInstance, hfin⟩

end MMP.Flips
