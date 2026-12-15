module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricCartier
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux

/-!
# Restriction to the geometric generic fibre commutes with pull-back

Let `π : X ⟶ U` be a morphism with generic fibre `j : X_η ⟶ X`, Stein field `K'` and geometric
generic fibre `q : Y = X_η ×_{K'} Spec L ⟶ X_η` along a ring homomorphism `ι : K' → L`. For an
`ℝ`-divisor `D` on `X` write `D_Y = q^♮ j^♮ D` for its restriction to `Y`. Let `f : X' ⟶ X` be a
morphism, `j' : X'_η ⟶ X'` the generic fibre of `π ∘ f`, `q' : Y' ⟶ X'_η` its geometric generic
fibre along some `ι' : K'' → L`, and `f_Y : Y' ⟶ Y` a morphism lying over `f`, that is, with
`j ∘ q ∘ f_Y = f ∘ j' ∘ q'`. If `D` is `ℝ`-Cartier with pull-back `f^*D`, then
`(f^*D)_{Y'} = f_Y^*(D_Y)`.

## Main results

* `IsRCartierPullback.restrictAlong_geometricGenericFibre`: if `G` is the pull-back of `D` along
  `f`, then `G_{Y'}` is the pull-back of `D_Y` along `f_Y`.

## Implementation notes

[BCHM] takes `π` a surjective projective morphism of normal complex projective varieties, `f` a
projective birational morphism from a normal projective variety, `L = ℂ` and `f_Y = f_η × id`,
where `f_η : X'_η ⟶ X_η` is the base change of `f` and `ι' ∘ f_η^* = ι`. The proof only uses that
`f_Y` lies over `f`, so `f_Y` is any morphism with `f_Y ≫ q ≫ j = q' ≫ j' ≫ f`; `f_η × id` is
one. Projectivity is weakened to universal closedness plus local finite type (which, with `X` and
`X'` integral and the morphisms dominant, makes the Stein fields `K'` and `K''` fields),
birationality of `f` to dominance, and `ℂ` to a field `L` of characteristic zero (which makes `K'`
and `K''` perfect) that is algebraic over the images `ι(K')` and `ι'(K'')`. In [BCHM] `ι` is
chosen so that `ℂ` is algebraic over `ι(K')`; without algebraicity, `q` may send prime divisors of
`Y` to the generic point of `X_η`.

The pull-back of `ℝ`-Cartier divisors is the relation `IsRCartierPullback`; the hypothesis that
`D` is `ℝ`-Cartier is contained in the hypothesis that `G` is a pull-back of `D`. The facts that
the generic fibres are normal integral Noetherian schemes and the geometric generic fibres are
normal integral Noetherian schemes, with dominant projections, which the restrictions and
pull-backs require in order to be defined and compared, are taken as instance hypotheses; each
holds in this setting.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Flips

open MMP.Mori

section Aux

open Helpers_lem_voc_sections_non_positive

/-- The order, along a prime divisor `F` of `X`, of the pull-back of a local equation along a
dominant morphism of integral schemes: the order of vanishing of the image of the local equation
in the function field of `X`. -/
private theorem ordUnit_pullbackComponent_eq_ord {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (φ : X ⟶ Y) [IsDominant φ] {B : Divisor Y}
    (hB : ∀ Z : irreducibleComponents X, φ (componentGenericPoint X Z) ∉ B.supp)
    {U : Y.Opens} {ψ : (RationalFunctions Y)ˣ} (hψ : B.IsLocalEquation U ψ)
    (F : MMP.Mori.PrimeDivisor X) (hF : (F.support ∩ φ ⁻¹ᵁ U).Nonempty) :
    F.ordUnit (pullbackComponent φ hB hψ F.component (F.map_componentGenericPoint_mem φ hF)) =
      X.ord (functionFieldMap φ (rationalFunctionsEquivFunctionField Y ψ)) F.genericPoint := by
  obtain ⟨W, hW⟩ := exists_mem_irreducibleComponents (φ (componentGenericPoint X F.component))
  have hmem := F.map_componentGenericPoint_mem φ hF
  obtain ⟨a, ha⟩ := hψ.exists_unit_stalk hmem (hB _) hW
  rw [pullbackComponent_eq hB hψ hmem hW a ha]
  set χ := functionFieldMap φ (rationalFunctionsEquivFunctionField Y ψ)
  have hχ : χ ≠ 0 := (map_ne_zero_iff _ (functionFieldMap φ).injective).mpr
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
  have h1 := F.valuation_eq_exp_ordUnit
    (Units.map (φ.stalkMap (componentGenericPoint X F.component)).hom.toMonoidHom a)
  rw [valuation_eq_exp_ord' F _ χ ?_ hχ] at h1
  · exact (WithZero.exp_injective h1).symm
  change algebraMap (X.presheaf.stalk (componentGenericPoint X F.component)) X.functionField
    ((φ.stalkMap _).hom a) = χ
  rw [← functionFieldMap_algebraMap_stalk, ← algebraMap_stalkSpecializes
    ((isGenericPoint_componentGenericPoint Y W).specializes hW)]
  change functionFieldMap φ ((Y.presheaf.stalkSpecializes _).hom
    ((stalkToRationalFunctions Y hW).hom a)) = χ
  rw [ha]
  have := stalkSpecializes_rationalFunctionsEquivFunctionField_symm W
    (rationalFunctionsEquivFunctionField Y ψ)
  rw [RingEquiv.symm_apply_apply] at this
  rw [this]

/-- Incomparability for an integral morphism of schemes: two points in the same fibre, one a
generization of the other, coincide. -/
private theorem eq_of_specializes_of_apply_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    {a b : X} (h : b ⤳ a) (hf : f a = f b) : a = b := by
  obtain ⟨U, hU, hfa, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤)
    (x := f a) trivial
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hU
  have ha : a ∈ f ⁻¹ᵁ U := hfa
  have hb : b ∈ f ⁻¹ᵁ U := show f b ∈ U from hf ▸ hfa
  obtain ⟨a', ha'⟩ : a ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact ha
  obtain ⟨b', hb'⟩ : b ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hb
  haveI := hV.isOpenImmersion_fromSpec
  haveI := hU.isOpenImmersion_fromSpec
  have hspec : b' ⤳ a' := by
    rw [← hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff, ha', hb']
    exact h
  have hint : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.IsIntegral := by
    rw [Scheme.Hom.appLE_eq_app]
    exact f.isIntegral_app U hU
  have hcomm : ∀ x, hU.fromSpec ((Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) x) = f (hV.fromSpec x) :=
    fun x => by
      rw [← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl,
        Scheme.Hom.comp_apply]
  have hmap : (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) a' =
      (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) b' := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hcomm, hcomm, ha', hb', hf]
  letI := (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : Algebra.IsIntegral _ _ := ⟨hint⟩
  haveI : b'.asIdeal.IsPrime := b'.isPrime
  have hle : b'.asIdeal ≤ a'.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hspec
  have heq : b' = a' := by
    refine PrimeSpectrum.ext (hle.eq_of_not_lt fun hlt => ?_)
    have := Ideal.IsIntegral.comap_lt_comap (R := Γ(Y, U)) hlt
    exact this.ne (congrArg PrimeSpectrum.asIdeal hmap).symm
  rw [← ha', ← hb', heq]

/-- A morphism `g : A ⟶ B` of integral schemes is dominant if its composite with an integral
morphism `q` followed by an injective map `j` sends the generic point of `A` where it sends that
of `B`. -/
private theorem isDominant_of_apply_genericPoint_eq {A B M C : Scheme.{u}} [IsIntegral A]
    [IsIntegral B] (g : A ⟶ B) (q : B ⟶ M) [IsIntegralHom q] (j : M ⟶ C)
    (hj : Function.Injective j)
    (h : j (q (g (genericPoint A))) = j (q (genericPoint B))) : IsDominant g := by
  have h2 : g (genericPoint A) = genericPoint B :=
    eq_of_specializes_of_apply_eq q (genericPoint_specializes _) (hj h)
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  refine Set.eq_univ_of_subset (closure_mono (Set.singleton_subset_iff.mpr
    ⟨genericPoint A, h2⟩)) ?_
  exact (genericPoint_spec B).def

/-- The generic fibre inclusion `X_η ⟶ X` is injective on points. -/
private theorem injective_fiberι {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    Function.Injective (f.fiberι y) := fun a b hab =>
  (f.fiberHomeo y).injective (Subtype.ext (by
    rw [Scheme.Hom.fiberHomeo_apply, Scheme.Hom.fiberHomeo_apply]; exact hab))

/-- The projection from the geometric generic fibre to the generic fibre is integral, when the
target field is algebraic over the image of the Stein field. -/
private theorem isIntegralHom_fst_geometricGenericFibre {X U : Scheme.{u}} [IsIntegral X]
    [IsIntegral U] (π : X ⟶ U) [IsDominant π] [UniversallyClosed π] [LocallyOfFiniteType π]
    {L : Type u} [Field L] (ι : π.steinField →+* L) (hι : Algebra.IsAlgebraic ι.range L) :
    IsIntegralHom (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) := by
  have hK : IsField π.steinField := (MMP.Scheme.Hom.isField_steinField_and_finite π).1
  letI : Field π.steinField := hK.toField
  letI : Algebra π.steinField L := ι.toAlgebra
  haveI : Algebra.IsAlgebraic π.steinField L :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (R := π.steinField) (S := ι.range) (A := L) (B := L)
      (f := ι.rangeRestrict) (g := RingHom.id L) ι.rangeRestrict_surjective
      Function.injective_id rfl
  haveI : Algebra.IsIntegral π.steinField L := Algebra.IsAlgebraic.isIntegral
  have hint0 : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap π.steinField L))) := by
    rw [IsIntegralHom.SpecMap_iff]
    exact Algebra.IsIntegral.isIntegral
  infer_instance

/-- **Pull-backs and restrictions that are computed by local equations.** Let `f : S' ⟶ S` and
`fY : T' ⟶ T` be dominant morphisms of normal integral Noetherian schemes lying over each other
through `j, q, j', q'`, and let `RT`, `RT'` be restriction operations on divisors which carry a
local equation `g` to the local equation obtained by transporting `g` through the extensions of
function fields `ΘT`, `ΘT'`, where `ΘT`, `ΘT'` are compatible with `f` and `fY`. Then the
restriction of a pull-back of a Cartier divisor `L` is a pull-back of the restriction of `L`. -/
private theorem isPullback_restrict_of_isPullback
    {S S' T T' M M' : Scheme.{u}}
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S]
    [IsIntegral S'] [IsLocallyNoetherian S'] [IsNormal S']
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    [IsIntegral T'] [IsLocallyNoetherian T'] [IsNormal T']
    (f : S' ⟶ S) [IsDominant f] (fY : T' ⟶ T) [IsDominant fY]
    (j : M ⟶ S) (q : T ⟶ M) (j' : M' ⟶ S') (q' : T' ⟶ M')
    (hfY : fY ≫ q ≫ j = q' ≫ j' ≫ f)
    (ΘT : S.functionField →+* T.functionField) (ΘT' : S'.functionField →+* T'.functionField)
    (hΘ : ∀ a, functionFieldMap fY (ΘT a) = ΘT' (functionFieldMap f a))
    (RT : Divisor S → Divisor T) (RT' : Divisor S' → Divisor T')
    (hRT : ∀ (L : Divisor S), L.IsCartier → ∀ (W : S.Opens) (g : (RationalFunctions S)ˣ),
      L.IsLocalEquation W g → (RT L).IsLocalEquation (q ⁻¹ᵁ (j ⁻¹ᵁ W))
        (Units.map ((rationalFunctionsEquivFunctionField T).symm.toRingHom.comp
          (ΘT.comp (rationalFunctionsEquivFunctionField S).toRingHom)).toMonoidHom g))
    (hRT' : ∀ (L : Divisor S'), L.IsCartier → ∀ (W : S'.Opens) (g : (RationalFunctions S')ˣ),
      L.IsLocalEquation W g → (RT' L).IsLocalEquation (q' ⁻¹ᵁ (j' ⁻¹ᵁ W))
        (Units.map ((rationalFunctionsEquivFunctionField T').symm.toRingHom.comp
          (ΘT'.comp (rationalFunctionsEquivFunctionField S').toRingHom)).toMonoidHom g))
    {L : Divisor S} (hL : L.IsCartier) {L' : Divisor S'}
    {hB : ∀ Z : irreducibleComponents S', f (componentGenericPoint S' Z) ∉ L.supp}
    (hp : L.IsPullback f hB L')
    (hB2 : ∀ Z : irreducibleComponents T', fY (componentGenericPoint T' Z) ∉ (RT L).supp) :
    (RT L).IsPullback fY hB2 (RT' L') := by
  refine Divisor.IsPullback.of_forall_exists fun E => ?_
  have hpt : ∀ x : T', j (q (fY x)) = f (j' (q' x)) := fun x => by
    simpa using congrArg (fun h : T' ⟶ S => h x) hfY
  let pb : (RationalFunctions S)ˣ → (RationalFunctions S')ˣ := fun g =>
    Units.map ((rationalFunctionsEquivFunctionField S').symm.toRingHom.comp
      ((functionFieldMap f).comp (rationalFunctionsEquivFunctionField S).toRingHom)).toMonoidHom g
  have hFFpb : ∀ g : (RationalFunctions S)ˣ,
      rationalFunctionsEquivFunctionField S' (pb g : RationalFunctions S') =
      functionFieldMap f (rationalFunctionsEquivFunctionField S (g : RationalFunctions S)) :=
    fun g => by simp [pb]
  have key : ∀ (W : S.Opens) (g : (RationalFunctions S)ˣ), L.IsLocalEquation W g →
      L'.IsLocalEquation (f ⁻¹ᵁ W) (pb g) := fun W g hg P hP => by
    have hPW : f P.genericPoint ∈ W := (P.genericPoint_mem_iff _).mpr hP
    rw [coeff_eq_ord_of_isPullback' f hp hg P hPW,
      ord_eq_ord_rationalFunctionsEquivFunctionField' P (pb g), hFFpb]
  have hL' : L'.IsCartier := fun x => by
    obtain ⟨W, hxW, g, hg⟩ := hL (f x)
    exact ⟨f ⁻¹ᵁ W, hxW, pb g, key W g hg⟩
  obtain ⟨W, hxW, g, hg⟩ := hL (j (q (fY E.genericPoint)))
  have hψ := hRT L hL W g hg
  have hE : (E.support ∩ fY ⁻¹ᵁ (q ⁻¹ᵁ (j ⁻¹ᵁ W))).Nonempty :=
    (E.genericPoint_mem_iff _).mp hxW
  refine ⟨_, _, hψ, hE, ?_⟩
  rw [ordUnit_pullbackComponent_eq_ord fY hB2 hψ E hE]
  have hψ' := hRT' L' hL' (f ⁻¹ᵁ W) (pb g) (key W g hg)
  have hE' : (E.support ∩ (q' ⁻¹ᵁ (j' ⁻¹ᵁ (f ⁻¹ᵁ W)))).Nonempty := by
    refine (E.genericPoint_mem_iff _).mp ?_
    show f (j' (q' E.genericPoint)) ∈ W
    rw [← hpt]
    exact hxW
  rw [hψ' E hE', ord_eq_ord_rationalFunctionsEquivFunctionField']
  congr 1
  change rationalFunctionsEquivFunctionField T'
      ((rationalFunctionsEquivFunctionField T').symm
        (ΘT' (rationalFunctionsEquivFunctionField S' (pb g : RationalFunctions S')))) =
    functionFieldMap fY (rationalFunctionsEquivFunctionField T
      ((rationalFunctionsEquivFunctionField T).symm
        (ΘT (rationalFunctionsEquivFunctionField S (g : RationalFunctions S)))))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hFFpb, hΘ]

section Linear

variable {Y Z : Scheme.{u}} [NoetherianSpace Y] [IrreducibleSpace Y] (q : Y ⟶ Z) [IsDominant q]

open scoped Classical in
private theorem coeff_restrictAlong_aux {R : Type*} [Zero R] (D : DivisorWithCoeffs R Z)
    (Q : MMP.Mori.PrimeDivisor Y) :
    (D.restrictAlong q).coeff Q =
      if hQ : Order.coheight (q Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]

private theorem restrictAlong_add_aux (D D' : RDivisor Z) :
    (D + D').restrictAlong q = D.restrictAlong q + D'.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_add, coeff_restrictAlong_aux, coeff_restrictAlong_aux,
    coeff_restrictAlong_aux]
  split_ifs <;> simp

private theorem restrictAlong_smul_aux (r : ℝ) (D : RDivisor Z) :
    (r • D).restrictAlong q = r • D.restrictAlong q := by
  ext Q
  rw [DivisorWithCoeffs.coeff_smul, coeff_restrictAlong_aux, coeff_restrictAlong_aux]
  split_ifs <;> simp

private theorem restrictAlong_toRDivisor_aux (L : Divisor Z) :
    (Divisor.toRDivisor L).restrictAlong q = Divisor.toRDivisor (L.restrictAlong q) := by
  ext Q
  rw [Divisor.coeff_toRDivisor, coeff_restrictAlong_aux, coeff_restrictAlong_aux]
  split_ifs <;> simp

/-- Restriction along `q` as an `ℝ`-linear map. -/
private noncomputable def restrictLinAux : RDivisor Z →ₗ[ℝ] RDivisor Y where
  toFun D := D.restrictAlong q
  map_add' := restrictAlong_add_aux q
  map_smul' := restrictAlong_smul_aux q

/-- Restriction along `q` carries `∑ r_j L_j` to `∑ r_j (L_j|_q)`. -/
private theorem restrictAlong_sum_smul_toRDivisor {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Z) :
    (∑ j, r j • Divisor.toRDivisor (L j)).restrictAlong q =
      ∑ j, r j • Divisor.toRDivisor ((L j).restrictAlong q) := by
  change restrictLinAux q (∑ j, r j • Divisor.toRDivisor (L j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change r j • (Divisor.toRDivisor (L j)).restrictAlong q = _
  rw [restrictAlong_toRDivisor_aux]

end Linear

end Aux

/-- **Restriction to the geometric generic fibre commutes with pull-back.** Let `π : X ⟶ U` and
`f : X' ⟶ X`, let `Y` and `Y'` be the geometric generic fibres of `π` and `π ∘ f` along
`ι : K' → L` and `ι' : K'' → L`, with `L` algebraic over `ι(K')` and over `ι'(K'')`, and let
`f_Y : Y' ⟶ Y` lie over `f`. If `G` is the pull-back of the `ℝ`-Cartier divisor `D` along `f`,
then the restriction `G_{Y'}` is the pull-back of the restriction `D_Y` along `f_Y`. -/
@[mmp "lem_bfd_geometric_generic_fibre_pullback"]
public theorem IsRCartierPullback.restrictAlong_geometricGenericFibre
    {X X' U : Scheme.{u}} [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsNormal X'] [IsLocallyNoetherian X'] [IsIntegral U]
    (π : X ⟶ U) [IsDominant π] [UniversallyClosed π] [LocallyOfFiniteType π]
    (f : X' ⟶ X) [IsDominant f] [UniversallyClosed f] [LocallyOfFiniteType f]
    {L : Type u} [Field L] [CharZero L]
    (ι : π.steinField →+* L) (ι' : (f ≫ π).steinField →+* L)
    (hι : Algebra.IsAlgebraic ι.range L) (hι' : Algebra.IsAlgebraic ι'.range L)
    [IsIntegral (π.fiber (genericPoint U))] [IsNoetherian (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    [IsIntegral ((f ≫ π).fiber (genericPoint U))] [IsNoetherian ((f ≫ π).fiber (genericPoint U))]
    [IsNormal ((f ≫ π).fiber (genericPoint U))] [IsDominant ((f ≫ π).fiberι (genericPoint U))]
    [NoetherianSpace (π.geometricGenericFibre ι)] [IsIntegral (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian (π.geometricGenericFibre ι)] [IsNormal (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))]
    [NoetherianSpace ((f ≫ π).geometricGenericFibre ι')]
    [IsIntegral ((f ≫ π).geometricGenericFibre ι')]
    [IsLocallyNoetherian ((f ≫ π).geometricGenericFibre ι')]
    [IsNormal ((f ≫ π).geometricGenericFibre ι')]
    [IsDominant (pullback.fst _ _ :
      (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))]
    (fY : (f ≫ π).geometricGenericFibre ι' ⟶ π.geometricGenericFibre ι)
    (hfY : fY ≫ pullback.fst _ _ ≫ π.fiberι (genericPoint U) =
      pullback.fst _ _ ≫ (f ≫ π).fiberι (genericPoint U) ≫ f)
    {D : RDivisor X} {G : RDivisor X'} (hG : IsRCartierPullback f D G) :
    IsRCartierPullback fY
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) D))
      (DivisorWithCoeffs.restrictAlong
        (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))
        (DivisorWithCoeffs.restrictAlong ((f ≫ π).fiberι (genericPoint U)) G)) := by
  classical
  haveI : IsDominant (f ≫ π) := inferInstance
  have hpt : ∀ x : (f ≫ π).geometricGenericFibre ι',
      π.fiberι (genericPoint U) ((pullback.fst _ _ :
        π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)) (fY x)) =
        f ((f ≫ π).fiberι (genericPoint U) ((pullback.fst _ _ :
          (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U)) x)) := fun x => by
    simpa using congrArg (fun h : (f ≫ π).geometricGenericFibre ι' ⟶ X => h x) hfY
  haveI hdom : IsDominant fY := by
    haveI := isIntegralHom_fst_geometricGenericFibre π ι hι
    refine isDominant_of_apply_genericPoint_eq fY
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (π.fiberι (genericPoint U)) (injective_fiberι _ _) ?_
    rw [hpt, map_genericPoint_of_isDominant (pullback.fst _ _ :
        (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U)),
      map_genericPoint_of_isDominant ((f ≫ π).fiberι (genericPoint U)),
      map_genericPoint_of_isDominant f,
      map_genericPoint_of_isDominant (pullback.fst _ _ :
        π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)),
      map_genericPoint_of_isDominant (π.fiberι (genericPoint U))]
  have hCπ := fun (L : Divisor X) (hL : L.IsCartier) =>
    MMP.Mori.Divisor.IsCartier.restrictAlong_geometricGenericFibre π ι hι hL
  have hCfπ := fun (L : Divisor X') (hL : L.IsCartier) =>
    MMP.Mori.Divisor.IsCartier.restrictAlong_geometricGenericFibre (f ≫ π) ι' hι' hL
  have hΘ : ∀ a : X.functionField,
      functionFieldMap fY (((functionFieldMap (pullback.fst _ _ :
          π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))).comp
        (functionFieldMap (π.fiberι (genericPoint U)))) a) =
      ((functionFieldMap (pullback.fst _ _ :
          (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))).comp
        (functionFieldMap ((f ≫ π).fiberι (genericPoint U)))) (functionFieldMap f a) := by
    intro a
    have h1 := Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply fY
      (pullback.fst _ _ ≫ π.fiberι (genericPoint U)) a
    have h2 := Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply
      (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))
      (π.fiberι (genericPoint U)) a
    have h3 := Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply
      (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))
      ((f ≫ π).fiberι (genericPoint U) ≫ f) a
    have h4 := Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply
      ((f ≫ π).fiberι (genericPoint U)) f a
    have h5 := Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hfY a
    simp only [RingHom.comp_apply]
    rw [← h2, ← h4, ← h1, ← h3]
    exact h5
  obtain ⟨m, r, L, L', hLc, hD, hpb, hG⟩ := hG
  refine ⟨m, r, fun i => ((L i).restrictAlong (π.fiberι (genericPoint U))).restrictAlong
      (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)),
    fun i => ((L' i).restrictAlong ((f ≫ π).fiberι (genericPoint U))).restrictAlong
      (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U)),
    fun i => (hCπ (L i) (hLc i)).1, ?_, fun i => ?_, ?_⟩
  · rw [hD, restrictAlong_sum_smul_toRDivisor (π.fiberι (genericPoint U)) r L,
      restrictAlong_sum_smul_toRDivisor
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)) r
        (fun i => (L i).restrictAlong (π.fiberι (genericPoint U)))]
  · obtain ⟨hB, hpi⟩ := hpb i
    have hB2 : ∀ Z : irreducibleComponents ((f ≫ π).geometricGenericFibre ι'),
        fY (componentGenericPoint _ Z) ∉
          (((L i).restrictAlong (π.fiberι (genericPoint U))).restrictAlong
            (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))).supp :=
      fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant fY _ Z
    exact ⟨hB2, isPullback_restrict_of_isPullback f fY (π.fiberι (genericPoint U))
      (pullback.fst _ _) ((f ≫ π).fiberι (genericPoint U)) (pullback.fst _ _) hfY
      ((functionFieldMap (pullback.fst _ _ :
          π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U))).comp
        (functionFieldMap (π.fiberι (genericPoint U))))
      ((functionFieldMap (pullback.fst _ _ :
          (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U))).comp
        (functionFieldMap ((f ≫ π).fiberι (genericPoint U))))
      hΘ
      (fun L => (L.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst _ _ : π.geometricGenericFibre ι ⟶ π.fiber (genericPoint U)))
      (fun L => (L.restrictAlong ((f ≫ π).fiberι (genericPoint U))).restrictAlong
        (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U)))
      (fun L hL W g hg => (hCπ L hL).2 W g hg)
      (fun L hL W g hg => (hCfπ L hL).2 W g hg) (hLc i) hpi hB2⟩
  · rw [hG, restrictAlong_sum_smul_toRDivisor ((f ≫ π).fiberι (genericPoint U)) r L',
      restrictAlong_sum_smul_toRDivisor
        (pullback.fst _ _ : (f ≫ π).geometricGenericFibre ι' ⟶ (f ≫ π).fiber (genericPoint U)) r
        (fun i => (L' i).restrictAlong ((f ≫ π).fiberι (genericPoint U)))]

end MMP.Flips
