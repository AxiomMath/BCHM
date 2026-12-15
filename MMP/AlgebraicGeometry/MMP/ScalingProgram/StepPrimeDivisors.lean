module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Divisor.Birational.IsoInCodimOnePushforward
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionsIsoInCodimOne

/-!
# Prime divisors on the target of a step of the minimal model program

Let `φ : X ⤏ Y` be a step of the `(K_X + Δ)`-minimal model program over `U`. Then every prime
divisor `Q` of `Y` is the push-forward `φ_* P` of exactly one prime divisor `P` of `X`.

If the step is divisorial, `φ` is the divisorial contraction `f : X ⟶ Z` followed by the
isomorphism `f_Y⁻¹ : Z ≅ Y`, and `P` is the strict transform of `Q` under the proper birational
morphism `f` onto the normal variety `Z`. If the step is a flip, `φ` is an isomorphism outside
closed subsets of codimension at least two of `X` and `Y`, both contractions being small, so
`φ_*` is a bijection on prime divisors.

## Main results

* `BCHM.IsMMPStep.existsUnique_transformPrimeDivisor_eq_some`: every prime divisor of `Y` is
  the push-forward of exactly one prime divisor of `X`.

## Implementation notes

For a prime divisor `P`, the push-forward `φ_* P` is either `0` or a single prime divisor with
coefficient one, and the divisor-level push-forward `Mori.RationalMap.transformDivisor` is the
linear extension of the prime-divisor-level one. The statement is therefore given at the level
of prime divisors: `φ_* P = Q` is `Mori.RationalMap.transformPrimeDivisor φ P = some Q`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.BCHM

open MMP.Mori

private lemma isSeparated_of_isVariety {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : AlgebraicGeometry.IsVariety k sX) : X.IsSeparated := by
  haveI : IsSeparated sX := hX.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  exact ⟨this⟩

private lemma compHom_inv_cancel {X Y Z : Scheme.{u}} (φ : X.RationalMap Y) (e : Y ⟶ Z)
    [IsIso e] : (φ.compHom e).compHom (inv e) = φ := by
  induction φ using Quotient.inductionOn with
  | _ g =>
    change ((g.compHom e).compHom (inv e)).toRationalMap = g.toRationalMap
    have : (g.compHom e).compHom (inv e) = g := by
      cases g
      simp [Scheme.PartialMap.compHom]
    rw [this]

private lemma compHom_toRationalMap' {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.toRationalMap.compHom g = (f ≫ g).toRationalMap := by
  rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- A closed subset of codimension `≥ 2` of an irreducible space is not everything. -/
private lemma nonempty_compl_of_two_le {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {V : Closeds T} (h : 2 ≤ closedsCodimension V) : ((V.compl : Opens T) : Set T).Nonempty := by
  by_contra hne
  have hall : ∀ x, x ∈ (V : Set T) := fun x ↦ by
    by_contra hx
    exact hne ⟨x, hx⟩
  have h2 := le_closedsCodimension_iff.mp h
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ (fun x _ ↦ hall x)
  have hmax : IsMax (⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ :
      IrreducibleCloseds T) :=
    fun _ _ _ _ ↦ trivial
  rw [codimension_eq_coheight, Order.coheight_eq_zero.mpr hmax] at h2
  exact absurd h2 (by norm_num)

/-- If `φ` is a modification of a proper morphism `f : X ⟶ Z` into an isomorphism `f_Y : Y ⟶ Z`
onto a normal variety, then every prime divisor of `Y` is the push-forward under `φ` of exactly
one prime divisor of `X`. -/
private theorem existsUnique_transformPrimeDivisor_of_isIso {k : Type u} [Field k]
    {X Z Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)} {f : X ⟶ Z} {fY : Y ⟶ Z} [IsIso fY] {φ : X.RationalMap Y}
    (hY : IsNormalVariety k sY) (hX : Mori.IsVariety k sX) (hf : IsProper f)
    (hsX : f ≫ sZ = sX) (hsY : fY ≫ sZ = sY)
    (hmod : MMP.Flips.IsModificationOf f fY φ) (Q : Mori.PrimeDivisor Y) :
    ∃! P : Mori.PrimeDivisor X, RationalMap.transformPrimeDivisor φ P = some Q := by
  have hφ : φ = (f ≫ inv fY).toRationalMap := by
    have h2 : φ.compHom fY = f.toRationalMap := hmod.2
    rw [← compHom_inv_cancel φ fY, h2, compHom_toRationalMap']
  have hp : IsBirationalMorphism (f ≫ inv fY) := by
    unfold IsBirationalMorphism
    rw [← hφ]
    exact hmod.1
  have hW : Mori.IsVariety k ((f ≫ inv fY) ≫ sY) := by
    have : (f ≫ inv fY) ≫ sY = sX := by
      rw [Category.assoc, ← hsY, IsIso.inv_hom_id_assoc, hsX]
    rw [this]
    exact hX
  rw [hφ]
  exact existsUnique_transformPrimeDivisor_eq_some hY hW hp Q

/-- If `φ` is a modification of small contractions `f : X ⟶ Z` and `fp : Xp ⟶ Z`, then every
prime divisor of `Xp` is the push-forward under `φ` of exactly one prime divisor of `X`. -/
private theorem existsUnique_transformPrimeDivisor_of_isSmall {k : Type u} [Field k]
    {X Xp Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sXp : Xp ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} {f : X ⟶ Z} {fp : Xp ⟶ Z} {φ : X.RationalMap Xp}
    (hf : MMP.Flips.IsSmall k sZ sX f) (hfp : MMP.Flips.IsSmall k sZ sXp fp)
    (hg : MMP.Flips.IsModificationOf f fp φ) (Q : Mori.PrimeDivisor Xp) :
    ∃! P : Mori.PrimeDivisor X, RationalMap.transformPrimeDivisor φ P = some Q := by
  have hXv : AlgebraicGeometry.IsVariety k sX := hf.isVariety_source
  have hXpv : AlgebraicGeometry.IsVariety k sXp := hfp.isVariety_source
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsIntegral Xp := hXpv.toIsIntegral
  haveI : X.IsSeparated := isSeparated_of_isVariety hXv
  haveI : Xp.IsSeparated := isSeparated_of_isVariety hXpv
  obtain ⟨V, Vp, hV, hVp, ι, ⟨p, hp, hVle, hιp⟩, -⟩ :=
    MMP.Flips.IsModificationOf.exists_iso_of_isSmall hf hfp hg
  have hVd : Dense ((V.compl : Opens X) : Set X) := V.compl.2.dense (nonempty_compl_of_two_le hV)
  have hVpd : Dense ((Vp.compl : Opens Xp) : Set Xp) :=
    Vp.compl.2.dense (nonempty_compl_of_two_le hVp)
  let e' : X.PartialIso Xp := ⟨V.compl, hVd, Vp.compl, hVpd, ι⟩
  have he' : e'.toRationalMap = φ := by
    rw [← hp, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨V.compl, hVd, le_rfl, hVle, ?_⟩
    have h0 : X.homOfLE (le_refl V.compl) = 𝟙 _ := by
      rw [← cancel_mono (Scheme.Opens.ι V.compl)]
      simp
    change X.homOfLE (le_refl V.compl) ≫ ι.hom ≫ Scheme.Opens.ι Vp.compl =
      X.homOfLE hVle ≫ p.hom
    rw [hιp, h0, Category.id_comp]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Scheme.RationalMap Xp X, ψ = e'.symm.toRationalMap := ⟨_, rfl⟩
  have hinv : RationalMap.IsInverse φ ψ := ⟨e', he', hψdef.symm⟩
  have hinv' : RationalMap.IsInverse ψ φ := hinv.symm
  have A1 : ∀ D : DivisorWithCoeffs ℕ X,
      RationalMap.transformDivisor ψ (RationalMap.transformDivisor φ D) = D := fun D =>
    RationalMap.IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso hinv
      (O := V.compl) (O' := Vp.compl) (by rwa [Closeds.compl_compl]) ι
      ⟨p, hp, hVle, hιp⟩ D
  have A2 : ∀ D : DivisorWithCoeffs ℕ Xp,
      RationalMap.transformDivisor φ (RationalMap.transformDivisor ψ D) = D := fun D =>
    RationalMap.IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso hinv'
      (O := Vp.compl) (O' := V.compl) (by rwa [Closeds.compl_compl]) ι.symm
      ⟨e'.symm.toPartialMap, hψdef.symm, le_rfl, by
        change Xp.homOfLE (le_refl Vp.compl) ≫ (ι.symm.hom ≫ Scheme.Opens.ι V.compl) =
          ι.symm.hom ≫ Scheme.Opens.ι V.compl
        have : Xp.homOfLE (le_refl Vp.compl) = 𝟙 _ := by
          rw [← cancel_mono (Scheme.Opens.ι Vp.compl)]
          simp
        rw [this, Category.id_comp]⟩ D
  have hne : (Finsupp.single Q (1 : ℕ) : DivisorWithCoeffs ℕ Xp) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  obtain ⟨P', hP'⟩ : ∃ P : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor φ P = some Q := by
    have h0 := A2 (Finsupp.single Q 1)
    cases hψ : RationalMap.transformPrimeDivisor ψ Q with
    | none =>
      rw [RationalMap.transformDivisor_single_of_eq_none hψ, map_zero] at h0
      exact absurd h0.symm hne
    | some P' =>
      rw [RationalMap.transformDivisor_single_of_eq_some hψ] at h0
      cases hφ : RationalMap.transformPrimeDivisor φ P' with
      | none =>
        rw [RationalMap.transformDivisor_single_of_eq_none hφ] at h0
        exact absurd h0.symm hne
      | some Q' =>
        rw [RationalMap.transformDivisor_single_of_eq_some hφ] at h0
        have : Q' = Q := Finsupp.single_left_injective one_ne_zero h0
        subst this
        exact ⟨P', hφ⟩
  refine ⟨P', hP', fun P₂ h₂ => ?_⟩
  have e₁ := A1 (Finsupp.single P' (1 : ℕ))
  have e₂ := A1 (Finsupp.single P₂ (1 : ℕ))
  rw [RationalMap.transformDivisor_single_of_eq_some hP'] at e₁
  rw [RationalMap.transformDivisor_single_of_eq_some h₂] at e₂
  exact Finsupp.single_left_injective one_ne_zero (e₂.symm.trans e₁)

/-- Let `φ : X ⤏ Y` be a step of the `(K + Δ)`-minimal model program over `U`. Then every
prime divisor `Q` of `Y` is the push-forward `φ_* P` of exactly one prime divisor `P` of `X`. -/
@[mmp "lem_bcv_scaling_step_prime_divisors"]
public theorem IsMMPStep.existsUnique_transformPrimeDivisor_eq_some
    {k : Type u} [Field k] {X U Z Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (Q : Mori.PrimeDivisor Y) :
    ∃! P : Mori.PrimeDivisor X, RationalMap.transformPrimeDivisor φ P = some Q := by
  rcases h.divisorial_or_flip with ⟨_, hiso, hmod⟩ | hflip
  · haveI := hiso
    exact existsUnique_transformPrimeDivisor_of_isIso h.isNormalVariety
      h.isContractionOfExtremalRay.isContraction.isVariety_source
      h.isContractionOfExtremalRay.isContraction.isProper
      h.isContractionOfExtremalRay.isContraction.comp_eq h.comp_eq hmod Q
  · exact existsUnique_transformPrimeDivisor_of_isSmall hflip.isFlip.isSmall_source
      hflip.isFlip.isSmall hflip.isFlip.isModificationOf Q

end MMP.BCHM
