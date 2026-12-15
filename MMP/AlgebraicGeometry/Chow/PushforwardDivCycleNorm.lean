module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Chow.DivCycle
public import MMP.AlgebraicGeometry.Chow.ProperPushforwardCycles
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward

/-!
# Push-forward of a principal divisor along a generically finite morphism

Let `f : X ⟶ Y` be a dominant proper morphism of integral schemes locally of finite type over a
base, with `dim X = dim Y = n`, and let `r ∈ R(X)`. Then the extension of function fields
`R(Y) ↪ R(X)` induced by `f` is finite, and the proper push-forward of the `(n-1)`-cycle of the
divisor of `r` is the divisor of its norm:
`f_* [div r] = [div (N_{R(X)/R(Y)} r)]` in `Z_{n-1} Y`.

## Main results

* `properPushforwardHom_principalDivisorCycle`: `R(X)/R(Y)` is finite and
  `f_* [div r] = [div (N_{R(X)/R(Y)} r)]`.

## Implementation notes

The statement is made in an arbitrary Chow situation `C` (a base `S` with a dimension function);
varieties over a field `K` are the case `C = Stacks.Chow.fieldChowSituation K`, where the
δ-dimension is the dimension. A proper dominant morphism is surjective, so `IsDominant f` is the
same hypothesis as surjectivity here.

The cycle `[div r] ∈ Z_{n-1} X` of a rational function on the integral scheme `X` itself is
`Stacks.Chow.principalDivisorCycle`, whose coefficient at `z` is
`AlgebraicGeometry.Scheme.ord r z`. The extension `R(Y) ↪ R(X)` is
`AlgebraicGeometry.dominantFunctionFieldMap f`, and the norm is Mathlib's `Algebra.norm` for that
algebra structure. The rational function `r` is allowed to be `0`: both sides then vanish, since
`ord 0 = 0` and the norm of `0` in a finite extension is `0`.

## References

* W. Fulton, *Intersection Theory*, Proposition 1.4(b)
* [Stacks Project, Lemma 42.18.1](https://stacks.math.columbia.edu/tag/02RS)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Chow

/-- If `B` is a domain of finite type over a domain `A`, with fraction fields `K` and `L`, and
`L` is algebraic over `K`, then `L` is finite over `K`: the subfield of `L` generated over `K` by
the images of finitely many algebra generators of `B` is finite over `K`, and being a field
containing the image of `B` it is all of `L`. -/
private theorem finite_fractionRing_of_finiteType_of_isAlgebraic' {A B K L : Type*} [CommRing A]
    [IsDomain A] [CommRing B] [IsDomain B] [Field K] [Field L] [Algebra A B] [Algebra A K]
    [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [Algebra.FiniteType A B]
    [Algebra.IsAlgebraic K L] : Module.Finite K L := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B).FG)
  set T : Set L := algebraMap B L '' (s : Set B)
  have : Finite T := (s.finite_toSet.image (algebraMap B L)).to_subtype
  have hfd : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hmemB : ∀ b : B, algebraMap B L b ∈ IntermediateField.adjoin K T := by
    intro b
    have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K T ⟨x, hx, rfl⟩
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L]
      exact (IntermediateField.adjoin K T).algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have htop : IntermediateField.adjoin K T = ⊤ := by
    refine top_le_iff.mp fun z _ => ?_
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact div_mem (hmemB x) (hmemB y)
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- For a dominant morphism of integral schemes locally of finite type, an algebraic extension of
function fields is finite. -/
private theorem finite_functionField_of_isAlgebraic {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f]
    (halg : letI : Algebra Y.functionField X.functionField :=
        (dominantFunctionFieldMap f).toAlgebra
      Algebra.IsAlgebraic Y.functionField X.functionField) :
    letI : Algebra Y.functionField X.functionField := (dominantFunctionFieldMap f).toAlgebra
    Module.Finite Y.functionField X.functionField := by
  let : Algebra Y.functionField X.functionField := (dominantFunctionFieldMap f).toAlgebra
  let : Algebra.IsAlgebraic Y.functionField X.functionField := halg
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (genericPoint X)))
      isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (f ⁻¹ᵁ V).2
  have : Nonempty V := ⟨⟨f (genericPoint X), hxV⟩⟩
  have : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra Γ(Y, V) X.functionField :=
    (f.appLE V U hUV ≫ X.germToFunctionField U).hom.toAlgebra
  have : IsScalarTower Γ(Y, V) Γ(X, U) X.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, V) Y.functionField X.functionField :=
    .of_algebraMap_eq fun a => by
      have := congrArg (fun k : Γ(Y, V) →+* X.functionField => k a)
        (appLE_germToFunctionField_commutes f (genericPoint X) V hxV U hxU hUV)
      exact this
  have := functionField_isFractionRing_of_isAffineOpen Y V hV
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := IsIntegral.component_integral (X := Y) V
  have := IsIntegral.component_integral (X := X) U
  have : Algebra.FiniteType Γ(Y, V) Γ(X, U) := f.finiteType_appLE hV hU hUV
  exact finite_fractionRing_of_finiteType_of_isAlgebraic' (A := Γ(Y, V)) (B := Γ(X, U))

/-- **Push-forward of a principal divisor** (Fulton, Proposition 1.4(b); Stacks, Lemma 42.18.1).
Let `f : X ⟶ Y` be a dominant proper morphism of integral schemes locally of finite type over
the base of a Chow situation `C`, with `dim_δ X = dim_δ Y = n`. Then the extension of function
fields `R(Y) ↪ R(X)` induced by `f` is finite, and for every `r ∈ R(X)` the proper push-forward of
`[div r] ∈ Z_{n-1} X` is `[div (N_{R(X)/R(Y)} r)] ∈ Z_{n-1} Y`. -/
@[mmp "prop_c01_pushforward_div_norm"]
public theorem properPushforwardHom_principalDivisorCycle (C : Stacks.Chow.ChowSituation.{u})
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] (hf : f ≫ sY = sX) {n : ℤ}
    (hX : Stacks.Chow.schemeDeltaDimension C sX = WithBotTop.coe n)
    (hY : Stacks.Chow.schemeDeltaDimension C sY = WithBotTop.coe n) (r : X.functionField) :
    letI := (dominantFunctionFieldMap f).toAlgebra
    Module.Finite Y.functionField X.functionField ∧
      Stacks.Chow.properPushforwardHom C sX sY f hf (n - 1)
          (Stacks.Chow.principalDivisorCycle C sX hX r) =
        Stacks.Chow.principalDivisorCycle C sY hY (Algebra.norm Y.functionField r) := by
  classical
  let _ : Algebra Y.functionField X.functionField := (dominantFunctionFieldMap f).toAlgebra
  have hgen : f (genericPoint X) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hdimX := Stacks.Chow.schemeDeltaDimension_eq_genericPoint C sX
  have hdimY := Stacks.Chow.schemeDeltaDimension_eq_genericPoint C sY
  have hnX : Stacks.Chow.relativeDimension C.dimensionFunction sX (genericPoint X) = n :=
    WithBotTop.coe_injective (hdimX.symm.trans hX)
  have hnY : Stacks.Chow.relativeDimension C.dimensionFunction sY (genericPoint Y) = n :=
    WithBotTop.coe_injective (hdimY.symm.trans hY)
  have hres : Stacks.Chow.residueTrdeg f (genericPoint X) = 0 :=
    Stacks.Chow.residueTrdeg_eq_zero_of_relativeDimension_eq C.dimensionFunction sY hf
      (by rw [hnX, hgen, hnY])
  have htrdeg : Algebra.trdeg Y.functionField X.functionField = 0 := by
    have h := toENat_trdeg_functionField_eq_residueFieldTrdeg_genericPoint f
    have h2 : residueFieldTranscendenceDegree f (genericPoint X) = 0 := by
      unfold residueFieldTranscendenceDegree
      exact (congrArg Cardinal.toENat hres).trans (by simp)
    rw [h2] at h
    simpa using h
  have hfin : Module.Finite Y.functionField X.functionField :=
    finite_functionField_of_isAlgebraic f (trdeg_eq_zero_iff.mp htrdeg)
  refine ⟨hfin, ?_⟩
  by_cases hr : r = 0
  · subst hr
    have h0 : Algebra.norm Y.functionField (0 : X.functionField) = 0 := Algebra.norm_zero
    rw [h0]
    let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
    have hz : ∀ (Z : Scheme.{u}) [IsIntegral Z] [IsLocallyNoetherian Z] (s : Z ⟶ C.S)
        [LocallyOfFiniteType s] (h : Stacks.Chow.schemeDeltaDimension C s = WithBotTop.coe n),
        Stacks.Chow.principalDivisorCycle C s h (0 : Z.functionField) = 0 := by
      intro Z _ _ s _ h
      apply Subtype.ext
      ext z
      rw [Stacks.Chow.principalDivisorCycle_apply]
      simp
    rw [hz X sX hX, hz Y sY hY, map_zero]
  · exact Stacks.Chow.properPushforward_principalDivisorCycle C sX sY hX hY f hf r hr

end MMP.Chow
