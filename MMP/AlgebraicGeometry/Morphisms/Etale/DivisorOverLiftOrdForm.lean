module
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormOrder
public import MMP.AlgebraicGeometry.Morphisms.Flat.IsOpenMap
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv

/-!
# Lifting divisors along étale morphisms, preserving orders of forms

Let `g : W ⟶ X` be an étale morphism of varieties over a field `k` and `(Y, f, E)` a divisor over
`X` with `f` proper, whose center `closure (f(E))` meets `g(W)`. Then there is a divisor
`(Y', f', E')` over `W` with `f'` proper and `g(f'(η_{E'})) = f(η_E)`, such that
`ord_{E'}(f'^* g^* τ) = ord_E(f^* τ)` for every `m ∈ ℤ` and every rational `m`-canonical form `τ`
on `X`.

The divisor is obtained by base change: `Y' = Y ×_X W` is a normal variety, the projection
`f' : Y' ⟶ W` is proper and birational, and `E'` is the closure of a point `ζ_E` of `Y'` lying over
`η_E` and over a point `w_E ∈ W` with `g(w_E) = f(η_E)`. Since `f ∘ g_Y = g ∘ f'` for the étale
projection `g_Y : Y' ⟶ Y`, `f'^* g^* τ = g_Y^* f^* τ`, and the étale `g_Y` preserves orders of
forms along `E'` and `E`.

## Main results

* `Mori.DivisorOver.exists_lift_ordForm_pullback_eq_of_etale`: a divisor over `X` with proper
  morphism, whose center meets the image of an étale `g : W ⟶ X`, lifts to a divisor over `W` with
  proper morphism, lying over the same point of `X`, along which the orders of pull-backs of
  rational pluricanonical forms agree.

## Implementation notes

The variety `W` has structure morphism `g ≫ s_X`, so divisors over `W` are
`Mori.DivisorOver k (g ≫ s_X)`. Kollár–Mori work over `ℂ`; here `k` is a perfect field, as for
`Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale`, so that rational pluricanonical
forms pull back geometrically. Kollár–Mori ask for normal varieties `W` and `X`; only the normality
of `Y` enters, so `W` and `X` are only assumed to be varieties. The forms are of degree
`d = dim X`. The dominance of `g`, needed to form `g^* τ`, is supplied by
`isDominant_and_topologicalKrullDim_eq_of_etale`. The hypothesis `τ ≠ 0` of Kollár–Mori is dropped:
for `τ = 0` both sides are the order of the zero form.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.24, 2.25
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace MMP.Mori.DivisorOver

open Helpers_lem_tsr_etale_divisor_lift

section Helpers

/-- The base change of a separated birational morphism of irreducible schemes along an étale
dominant morphism from an irreducible scheme is irreducible. -/
private theorem irreducibleSpace_pullback' {W X Z : Scheme.{u}} [IrreducibleSpace W]
    [IrreducibleSpace X] [IrreducibleSpace Z] (f : Z ⟶ X) [IsSeparated f] [IsDominant f]
    (hf : IsBirationalMorphism f) (g : W ⟶ X) [Etale g] [IsDominant g] :
    IrreducibleSpace (pullback f g : Scheme.{u}) := by
  obtain ⟨V, hη, hbir⟩ := exists_isBiregular_pullback_snd f hf g
  set V' : W.Opens := g ⁻¹ᵁ V
  have hηZ : f (genericPoint Z) = genericPoint X := map_genericPoint_of_isDominant f
  have hηW : g (genericPoint W) = genericPoint X := map_genericPoint_of_isDominant g
  have hV'ne : (V' : Set W).Nonempty :=
    ⟨genericPoint W, show g (genericPoint W) ∈ V by rw [hηW]; exact hη⟩
  haveI : IsIso (pullback.snd f g ∣_ V') := hbir
  haveI : Nonempty V' := hV'ne.to_subtype
  haveI : IrreducibleSpace V'.toScheme := Subtype.irreducibleSpace
    ⟨hV'ne, (IrreducibleSpace.isIrreducible_univ W).2.open_subset V'.isOpen (Set.subset_univ _)⟩
  let j : V'.toScheme ⟶ pullback f g :=
    inv (pullback.snd f g ∣_ V') ≫ (pullback.snd f g ⁻¹ᵁ V').ι
  have hrange : Set.range j = pullback.snd f g ⁻¹' (V' : Set W) := by
    have h1 : Set.range j = Set.range (pullback.snd f g ⁻¹ᵁ V').ι :=
      (inv (pullback.snd f g ∣_ V')).surjective.range_comp (pullback.snd f g ⁻¹ᵁ V').ι
    rw [h1, Scheme.Opens.range_ι]
    rfl
  have hirr : IsIrreducible (pullback.snd f g ⁻¹' (V' : Set W)) := by
    rw [← hrange, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ V'.toScheme).image j j.continuous.continuousOn
  have hdense : Dense (pullback.snd f g ⁻¹' (V' : Set W)) := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hopen : IsOpen ((pullback.fst f g) '' U) :=
      (Scheme.Hom.isOpenMap_of_flat (pullback.fst f g)) U hU
    obtain ⟨z, hzU, hz⟩ := (genericPoint_mem_of_nonempty
      (U := ⟨_, hopen⟩) (hUne.image _) : genericPoint Z ∈ (pullback.fst f g) '' U)
    refine ⟨z, hzU, ?_⟩
    change g (pullback.snd f g z) ∈ V
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hz, hηZ]
    exact hη
  rw [irreducibleSpace_def]
  have := hirr.closure
  rwa [hdense.closure_eq] at this

/-- The extension of function fields `k(X) → k(W)` induced by an étale morphism of integral schemes
is formally étale. -/
private theorem formallyEtale_functionFieldMapAlgebra {W X : Scheme.{u}} [IsIntegral X]
    [IsIntegral W] (g : W ⟶ X) [Etale g] [IsDominant g] :
    letI := functionFieldMapAlgebra g
    Algebra.FormallyEtale X.functionField W.functionField := by
  have h1 : ((g.stalkMap (_root_.genericPoint W)).hom).FormallyUnramified :=
    FormallyUnramified.stalkMap g _
  have h2 : ((g.stalkMap (_root_.genericPoint W)).hom).EssFiniteType :=
    LocallyOfFiniteType.stalkMap g _
  set c := (X.presheaf.stalkCongr
    (Inseparable.of_eq (map_genericPoint_of_isDominant g).symm)).hom.hom
  have hb : Function.Bijective c := ConcreteCategory.bijective_of_isIso _
  have h3 : c.FormallyUnramified := RingHom.FormallyUnramified.of_surjective hb.2
  have h4 : c.EssFiniteType := (RingHom.FiniteType.of_surjective _ hb.2).essFiniteType
  have e : functionFieldMap g = (g.stalkMap (_root_.genericPoint W)).hom.comp c := rfl
  have hu : (functionFieldMap g).FormallyUnramified := e ▸ RingHom.FormallyUnramified.comp h3 h1
  have hf : (functionFieldMap g).EssFiniteType := e ▸ RingHom.EssFiniteType.comp h4 h2
  letI := functionFieldMapAlgebra g
  have : Algebra.FormallyUnramified X.functionField W.functionField := hu
  have : Algebra.EssFiniteType X.functionField W.functionField := hf
  exact Algebra.FormallyEtale.of_formallyUnramified_of_field _ _

/-- A bijective extension of function fields is formally étale. -/
private theorem formallyEtale_functionFieldMapAlgebra_of_bijective {W X : Scheme.{u}}
    [IsIntegral X] [IsIntegral W] (g : W ⟶ X) [IsDominant g]
    (hg : Function.Bijective (functionFieldMap g)) :
    letI := functionFieldMapAlgebra g
    Algebra.FormallyEtale X.functionField W.functionField := by
  letI := functionFieldMapAlgebra g
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId X.functionField W.functionField) hg)

/-- Pulling a rational form back along `a` and then along `c` is pulling it back along `c ≫ a`,
when both induce formally étale extensions of function fields, in dimension `d`. -/
private theorem pullbackRationalPluriForms_comp_of_formallyEtale {k : Type u} [Field k]
    [PerfectField k] {X A Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral A]
    [IsIntegral Z] [LocallyOfFiniteType sX] (a : A ⟶ X) (c : Z ⟶ A) [IsDominant a] [IsDominant c]
    [LocallyOfFiniteType (a ≫ sX)] [IsDominant (c ≫ a)]
    (hea : letI := functionFieldMapAlgebra a
      Algebra.FormallyEtale X.functionField A.functionField)
    (hec : letI := functionFieldMapAlgebra c
      Algebra.FormallyEtale A.functionField Z.functionField) {d : ℕ}
    (hdX : letI := functionFieldAlgebra sX; (Algebra.trdeg k X.functionField).toNat = d)
    (hdA : letI := functionFieldAlgebra (a ≫ sX); (Algebra.trdeg k A.functionField).toNat = d)
    {m : ℤ} (τ : RationalPluriForms sX d m) :
    pullbackRationalPluriForms (a ≫ sX) c (pullbackRationalPluriForms sX a τ) =
      pullbackRationalPluriForms sX (c ≫ a) τ := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (a ≫ sX)
  let := functionFieldAlgebra (c ≫ a ≫ sX)
  let := functionFieldMapAlgebra a
  let := functionFieldMapAlgebra c
  let := functionFieldMapAlgebra (c ≫ a)
  have := isScalarTower_functionFieldMap sX a
  have := isScalarTower_functionFieldMap (a ≫ sX) c
  have : IsScalarTower k X.functionField Z.functionField :=
    isScalarTower_functionFieldMap sX (c ≫ a)
  have : IsScalarTower X.functionField A.functionField Z.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => functionFieldMap_comp_apply c a x
  have := hea
  have := hec
  have := essFiniteType_functionField (sX := sX)
  have := essFiniteType_functionField (sX := a ≫ sX)
  have : FiniteDimensional X.functionField Ω[X.functionField⁄k] :=
    (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k X.functionField).1
  have : FiniteDimensional A.functionField Ω[A.functionField⁄k] :=
    (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k A.functionField).1
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_formallyEtale (k := k) (K := X.functionField)
    (K' := A.functionField) ((finrank_kaehlerDifferential_eq_trdeg k X.functionField).trans hdX)
  obtain ⟨ω₁, hω₁⟩ := exists_isPullbackGenerator_of_formallyEtale (k := k) (K := A.functionField)
    (K' := Z.functionField) ((finrank_kaehlerDifferential_eq_trdeg k A.functionField).trans hdA)
  exact MMP.Threefold.Mori.Helpers.pullbackForms_comp hω
    (MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω₁ hω.2.1 hω.2.2) τ

/-- The order of a pulled-back form along a prime divisor depends only on the morphism. -/
private theorem ordForm_pullbackRationalPluriForms_congr {k : Type u} [Field k] {X Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Z] [IsLocallyNoetherian Z]
    {φ ψ : Z ⟶ X} (h : φ = ψ) [IsDominant φ] [IsDominant ψ] (E : PrimeDivisor Z) {d : ℕ}
    {m : ℤ} (τ : RationalPluriForms sX d m) :
    E.ordForm (pullbackRationalPluriForms sX φ τ) =
      E.ordForm (pullbackRationalPluriForms sX ψ τ) := by
  subst h
  rfl

/-- An étale morphism preserves the coheight of points. -/
public theorem coheight_eq_coheight_map_of_etale {A B : Scheme.{u}} (g : A ⟶ B) [Etale g]
    [IsLocallyNoetherian B] (z : A) :
    Order.coheight z = Order.coheight (g z) := by
  have h := (MMP.Etale.stalkMap_structure g z).2.2.2.2.2
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h

/-- For the base change `Y ×_X W` of a birational morphism `f : Y ⟶ X` along an étale `g : W ⟶ X`,
the order along a prime divisor `E'` of `Y ×_X W` lying over `E` of the pull-back of a form from
`X` to `W` and then to `Y ×_X W` is the order along `E` of its pull-back to `Y`. -/
public theorem ordForm_pullback_snd_eq_of_fst_genericPoint_eq {k : Type u} [Field k]
    [PerfectField k] {W X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsVariety k sX] (g : W ⟶ X)
    [Etale g] [IsVariety k (g ≫ sX)] [IsDominant g] {d : ℕ} (hd : topologicalKrullDim X = d)
    (hdW : topologicalKrullDim W = d) (D : DivisorOver k sX) [IsIntegral D.Y]
    [IsLocallyNoetherian D.Y] [IsNormal D.Y] [IsDominant D.f] [IsIntegral (pullback D.f g)]
    [IsLocallyNoetherian (pullback D.f g)] [IsNormal (pullback D.f g)]
    [IsDominant (pullback.fst D.f g)] [IsDominant (pullback.snd D.f g)]
    [IsVariety k (pullback.snd D.f g ≫ g ≫ sX)]
    (hbir : IsBirationalMorphism (pullback.snd D.f g)) (E' : PrimeDivisor (pullback D.f g))
    (hE : pullback.fst D.f g E'.genericPoint = D.E.genericPoint) {m : ℤ}
    (τ : RationalPluriForms sX d m) :
    E'.ordForm (pullbackRationalPluriForms (g ≫ sX) (pullback.snd D.f g)
        (pullbackRationalPluriForms sX g τ)) =
      D.E.ordForm (pullbackRationalPluriForms sX D.f τ) := by
  haveI : LocallyOfFiniteType sX := ‹IsVariety k sX›.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (g ≫ sX) := ‹IsVariety k (g ≫ sX)›.toLocallyOfFiniteType
  haveI hDvar : IsVariety k (D.f ≫ sX) := D.isNormalVariety.1
  haveI : LocallyOfFiniteType (D.f ≫ sX) := hDvar.toLocallyOfFiniteType
  haveI : IsDominant (pullback.snd D.f g ≫ g) := inferInstance
  haveI : IsDominant (pullback.fst D.f g ≫ D.f) := inferInstance
  have hcond : pullback.snd D.f g ≫ g = pullback.fst D.f g ≫ D.f := pullback.condition.symm
  have hdY : topologicalKrullDim D.Y = d :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (D.f ≫ sX)
      D.isBirationalMorphism).symm.trans hd
  have hdX' : letI := functionFieldAlgebra sX; (Algebra.trdeg k X.functionField).toNat = d :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hd
  have hdW' : letI := functionFieldAlgebra (g ≫ sX);
      (Algebra.trdeg k W.functionField).toNat = d :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := g ≫ sX) hdW
  have hdY' : letI := functionFieldAlgebra (D.f ≫ sX);
      (Algebra.trdeg k D.Y.functionField).toNat = d :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := D.f ≫ sX) hdY
  have step1 := pullbackRationalPluriForms_comp_of_formallyEtale (sX := sX) g
    (pullback.snd D.f g) (formallyEtale_functionFieldMapAlgebra g)
    (formallyEtale_functionFieldMapAlgebra_of_bijective _ hbir.functionFieldMap_bijective)
    hdX' hdW' τ
  have step3 := pullbackRationalPluriForms_comp_of_formallyEtale (sX := sX) D.f
    (pullback.fst D.f g)
    (formallyEtale_functionFieldMapAlgebra_of_bijective _
      D.isBirationalMorphism.functionFieldMap_bijective)
    (formallyEtale_functionFieldMapAlgebra _) hdX' hdY' τ
  have step4 := MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale (D.f ≫ sX)
    (pullback.fst D.f g) hdY (pullbackRationalPluriForms sX D.f τ) (Γ' := E') (Γ := D.E) hE
  exact (congrArg (fun t => E'.ordForm (sX := pullback.snd D.f g ≫ g ≫ sX) t) step1).trans
    ((ordForm_pullbackRationalPluriForms_congr hcond E' τ).trans
      ((congrArg (fun t => E'.ordForm (sX := pullback.fst D.f g ≫ D.f ≫ sX) t) step3).symm.trans
        step4))

end Helpers

/-- **Lifting divisors along étale morphisms, preserving orders of forms.** Let `g : W ⟶ X` be an
étale morphism of varieties over a perfect field `k` (with `W` a `k`-variety through `g ≫ s_X`),
`X` of dimension `d`, and `D = (Y, f, E)` a divisor over `X` with `f` proper whose center meets
`g(W)`. Then there is a divisor `D' = (Y', f', E')` over `W` with `f'` proper and
`g(f'(η_{E'})) = f(η_E)` such that `ord_{E'}(f'^* g^* τ) = ord_E(f^* τ)` for every `m ∈ ℤ` and
every rational `m`-canonical form `τ` on `X`. -/
@[mmp "lem_tsr_sing_etale_log_discrepancy"]
public theorem exists_lift_ordForm_pullback_eq_of_etale {k : Type u} [Field k] [PerfectField k]
    {W X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsVariety k sX] (g : W ⟶ X) [Etale g]
    [IsVariety k (g ≫ sX)] {d : ℕ} (hd : topologicalKrullDim X = d) (D : DivisorOver k sX)
    [IsProper D.f] (hD : ((D.center : Set X) ∩ Set.range g).Nonempty) :
    ∃ D' : DivisorOver k (g ≫ sX), IsProper D'.f ∧
      g (D'.f D'.E.genericPoint) = D.f D.E.genericPoint ∧
      ∀ (m : ℤ) (τ : RationalPluriForms sX d m),
        haveI := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
        haveI := D.isIntegral
        haveI := D.isLocallyNoetherian
        haveI := D.isDominant
        haveI := D'.isIntegral
        haveI := D'.isLocallyNoetherian
        haveI := D'.isDominant
        D'.E.ordForm (pullbackRationalPluriForms (g ≫ sX) D'.f
            (pullbackRationalPluriForms sX g τ)) =
          D.E.ordForm (pullbackRationalPluriForms sX D.f τ) := by
  haveI hdomg : IsDominant g := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
  have hdW : topologicalKrullDim W = d :=
    ((isDominant_and_topologicalKrullDim_eq_of_etale sX g).2).trans hd
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  haveI : IsSeparated D.f := inferInstance
  have hDvar : IsVariety k (D.f ≫ sX) := D.isNormalVariety.1
  haveI : LocallyOfFiniteType (D.f ≫ sX) := hDvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sX := ‹IsVariety k sX›.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (g ≫ sX) := ‹IsVariety k (g ≫ sX)›.toLocallyOfFiniteType
  haveI hirr : IrreducibleSpace (pullback D.f g : Scheme.{u}) :=
    irreducibleSpace_pullback' D.f D.isBirationalMorphism g
  haveI hnorm : IsNormal (pullback D.f g) := isNormal_of_etale (pullback.fst D.f g)
  haveI : IsReduced (pullback D.f g) := inferInstance
  haveI : IsIntegral (pullback D.f g) := isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsLocallyNoetherian (pullback D.f g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd D.f g ≫ g ≫ sX)
  haveI : IsProper (pullback.snd D.f g) := inferInstance
  haveI : QuasiCompact (pullback.snd D.f g) := inferInstance
  haveI : QuasiCompact (g ≫ sX) := ‹IsVariety k (g ≫ sX)›.toQuasiCompact
  haveI : IsSeparated (g ≫ sX) := ‹IsVariety k (g ≫ sX)›.toIsSeparated
  haveI : QuasiCompact (pullback.snd D.f g ≫ g ≫ sX) := inferInstance
  haveI : IsVariety k (pullback.snd D.f g ≫ g ≫ sX) := ⟨⟩
  haveI : IsDominant (pullback.fst D.f g) :=
    ⟨((Scheme.Hom.isOpenMap_of_flat (pullback.fst D.f g)).isOpen_range).dense
      (Set.range_nonempty _)⟩
  have hbir : IsBirationalMorphism (pullback.snd D.f g) :=
    isBirationalMorphism_pullback_snd D.f D.isBirationalMorphism g
  haveI : IsDominant (pullback.snd D.f g) := hbir.isDominant
  obtain ⟨x, hxc, w0, hw0⟩ := hD
  have hx : x ∈ closure {D.f D.E.genericPoint} := D.center_eq_closure_genericPoint ▸ hxc
  have hopen : IsOpen (Set.range g) := (Scheme.Hom.isOpenMap_of_flat g).isOpen_range
  obtain ⟨y, ⟨w, rfl⟩, hy⟩ := mem_closure_iff.1 hx _ hopen ⟨w0, hw0⟩
  obtain ⟨ζ, hζ1, hζ2⟩ := Scheme.Pullback.exists_preimage_pullback D.E.genericPoint w
    (Set.mem_singleton_iff.1 hy).symm
  have hcoh : Order.coheight ζ = 1 := by
    rw [coheight_eq_coheight_map_of_etale (pullback.fst D.f g) ζ, hζ1]
    exact D.E.coheight_genericPoint
  let E' : PrimeDivisor (pullback D.f g) := PrimeDivisor.ofCoheightOne ζ hcoh
  have hE' : E'.genericPoint = ζ := PrimeDivisor.genericPoint_ofCoheightOne ζ hcoh
  let D' : DivisorOver k (g ≫ sX) :=
    { Y := pullback D.f g
      f := pullback.snd D.f g
      isNormalVariety := ⟨inferInstance, hnorm⟩
      isBirationalMorphism := hbir
      E := E' }
  have hcond : pullback.snd D.f g ≫ g = pullback.fst D.f g ≫ D.f := pullback.condition.symm
  refine ⟨D', inferInstanceAs (IsProper (pullback.snd D.f g)), ?_, fun m τ => ?_⟩
  · change g (pullback.snd D.f g E'.genericPoint) = D.f D.E.genericPoint
    rw [hE', ← Scheme.Hom.comp_apply, hcond, Scheme.Hom.comp_apply, hζ1]
  exact ordForm_pullback_snd_eq_of_fst_genericPoint_eq g hd hdW D hbir E'
    (by rw [hE', hζ1]) τ

end MMP.Mori.DivisorOver
