module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.ModuliPartCartier
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.ModuliPartPowers
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.GlobalGeneration
public import MMP.AlgebraicGeometry.Positivity.Ample.NefOfGloballyGeneratedMultiples
public import MMP.AlgebraicGeometry.Positivity.SerreGlobalGeneration
public import MMP.AlgebraicGeometry.MMP.BasepointFree.RealBasepointFreeAux
public import MMP.AlgebraicGeometry.MMP.Fourfold.AffineBaseRegularGeneration
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatesTotalSpace
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatesRootCover
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Finite
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.NormalProjective
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EffectiveFunctionRegularForm
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalBoundary
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EffectiveFunctionRegularForm
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.ModuliPartPowers
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.RankOne

/-!
# The moduli part on a semistable root model is nef

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, and let `T`
be a semistable root model of `f` (`Flips.IsSemistableRootModel`): a smooth projective variety `T`
with a non-zero top form `ω_T`, a generically finite surjection `α : T → Y`, and a normal
projective variety `V` with a weakly semistable morphism `h : V → T` and a morphism `ρ : V → X̃` to
the root cover `X̃` of `f` such that `(ρ, h) : V → X̃ ×_Y T` is birational onto a component
dominating `T`, together with the klt-trivial fibration `f_T : (X_T, B_{X_T}) → T` induced by `α`,
whose divisor part is `D_T`. With `K_T = div_T(ω_T)` and `B_T` the discriminant of `f_T`, the
moduli part `M_T = D_T - K_T - B_T` of `f_T` is a Cartier divisor on `T`
(`Flips.IsSemistableRootModel.exists_isCartier_moduliPart_eq`), and it is nef: for an ample,
globally generated `L` on `T` and `N = 𝒪_T(div_T(ω_T)) ⊗ L^{⊗(dim T + 1)}`, every sheaf
`𝒪_T(s M_T) ⊗ N` with `s ≥ 1` is globally generated, which forces `(M_T · C) ≥ 0` for every curve
`C ⊆ T`.

## Main results

* `Flips.IsSemistableRootModel.isNef_moduliPart`: every `ℚ`-divisor on `T` whose coefficients are
  those of `M_T` is nef.

## Implementation notes

The moduli part `Flips.moduliPart` is a function on the prime divisors of `T` with values in `ℝ`.
That `M_T` is nef is stated for every `ℚ`-divisor `M` on `T` whose coefficient at each prime
divisor equals that of `M_T`; such an `M` exists, and it is the `ℚ`-divisor of a Cartier divisor,
by `Flips.IsSemistableRootModel.exists_isCartier_moduliPart_eq`. Nefness is `Mori.QDivisor.IsNef`
over `ℂ`.

Let `D_L` be a Cartier divisor on `T` with `𝒪_T(D_L) ≅ L`, let `V^{(s)}` be the `s`-th fibre power
of `V` over `T`, with structure morphism `h^{(s)} : V^{(s)} → T` and root function `ψ^{(s)}`, and
let `𝓕_s` be its `s`-th eigensheaf. The global generation of `𝒪_T(s M_T) ⊗ 𝒪_T(E)`, with
`E = div_T(ω_T) + (dim T + 1) D_L`, is deduced from the global generation of `𝓕_s ⊗ 𝒪_T(E)`
(`Flips.IsSemistableRootModel.isGloballyGenerated_fibrePowerEigensheaf_tensor`), through the
identification `𝓕_s ≅ 𝒪_T(s M_T)` given by `a ↦ (h^{(s)})^* a · ψ^{(s)}`
(`Flips.IsSemistableRootModel.bijOn_divisorialSubmodule_fibrePowerEigensheaf`). Sections over an
open set containing the generic point of `T` are written as elements of the function field `K(T)`;
the divisor `E` being Cartier, a section of `𝓕_s ⊗ 𝒪_T(E)` is locally the quotient of a section of
`𝓕_s` by a local equation of `E`.

The base field is `ℂ`, and all schemes live in `Scheme.{0}`, as in [Ambro2004]. The klt-trivial
fibration has a `ℚ`-boundary `B`, and the model carries the `ℝ`-divisor `QDivisor.toRDivisor B`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite

namespace MMP.Flips

open MMP.Mori

namespace NefModel

universe u

section Emb

variable {X : Scheme.{u}} [IsIntegral X]

private theorem emb_restrict {U V : X.Opens} (hVU : V ≤ U) (a : X.functionField) :
    (rationalFunctionsPresheaf X).map (homOfLE hVU).op (emb U a) = emb V a := rfl

private theorem emb_add (U : X.Opens) (a b : X.functionField) :
    emb U (a + b) = emb U a + emb U b := by
  simp only [emb, map_add]

private theorem emb_zero (U : X.Opens) : emb U (0 : X.functionField) = 0 := by
  simp only [emb, map_zero]

private theorem emb_one (U : X.Opens) : emb U (1 : X.functionField) = 1 := by
  simp only [emb, map_one]

private theorem emb_smul {U : X.Opens} (hU : genericPoint X ∈ U) (r : Γ(X, U))
    (a : X.functionField) :
    r • emb U a = emb U (X.presheaf.germ U (genericPoint X) hU r * a) := by
  funext Z
  have key : ∀ y : X.functionField, emb U y Z = (rationalFunctionsEquivFunctionField X).symm y Z.1 :=
    fun y => rfl
  rw [rationalFunctions_smul_apply, key, key, map_mul, Pi.mul_apply,
    Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm U r hU
    Z.1 Z.2]

private theorem emb_mul' (U : X.Opens) (a b : X.functionField) :
    emb U (a * b) = emb U a * emb U b := by
  simp only [emb, map_mul]

private theorem rf_subsingleton {U : X.Opens} (hU : genericPoint X ∉ U) :
    Subsingleton (ToType ((rationalFunctionsPresheaf X).obj (op U))) := by
  have : IsEmpty {Z : irreducibleComponents X // componentGenericPoint X Z ∈ U} :=
    ⟨fun ⟨Z, hZ⟩ => hU (by
      rwa [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z] at hZ)⟩
  change Subsingleton (∀ Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ U},
    X.presheaf.stalk (componentGenericPoint X Z.1))
  infer_instance

end Emb

section Frac

private theorem algebraMap_germ' (X : Scheme.{0}) [IsIntegral X] {U : X.Opens} {x : X}
    (hx : x ∈ U) (hη : genericPoint X ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      X.presheaf.germ U (genericPoint X) hη s :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx
    ((genericPoint_spec X).specializes trivial) s

private theorem genericPoint_mem_of_mem {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x : X}
    (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes trivial).mem_open U.isOpen hx

private theorem exists_frac {X : Scheme.{0}} [IsIntegral X] (x : X) (y : X.functionField) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a c : Γ(X, U)),
      X.presheaf.germ U (genericPoint X) (genericPoint_mem_of_mem hx) c ≠ 0 ∧
      X.presheaf.germ U (genericPoint X) (genericPoint_mem_of_mem hx) c * y =
        X.presheaf.germ U (genericPoint X) (genericPoint_mem_of_mem hx) a := by
  obtain ⟨a₀, s₀, hs₀, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk x) y
  obtain ⟨U₁, hx₁, a₁, rfl⟩ := X.presheaf.germ_exist a₀
  obtain ⟨U₂, hx₂, c₂, rfl⟩ := X.presheaf.germ_exist s₀
  have hne : algebraMap (X.presheaf.stalk x) X.functionField
      ((X.presheaf.germ U₂ x hx₂) c₂) ≠ 0 := fun h => by
    have := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      (h.trans (map_zero (algebraMap (X.presheaf.stalk x) X.functionField)).symm)
    exact nonZeroDivisors.ne_zero hs₀ this
  refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, X.presheaf.map (homOfLE inf_le_left).op a₁,
    X.presheaf.map (homOfLE inf_le_right).op c₂, ?_, ?_⟩
  · rw [TopCat.Presheaf.germ_res_apply, ← algebraMap_germ' X hx₂ (genericPoint_mem_of_mem hx₂)]
    exact hne
  · rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      ← algebraMap_germ' X hx₂ (genericPoint_mem_of_mem hx₂),
      ← algebraMap_germ' X hx₁ (genericPoint_mem_of_mem hx₁)]
    exact mul_div_cancel₀ _ hne

end Frac

section Pull

variable {T W : Scheme.{0}} [IsIntegral T] [IsIntegral W] (g : W ⟶ T) [IsDominant g]
  (hg : MapsGenericPointsToGenericPoints g)

private theorem pb_emb {U : T.Opens} (a : T.functionField) :
    rationalFunctionsPullbackHom hg (V := U) (U' := g ⁻¹ᵁ U) (fun _ hx => hx) (emb U a) =
      emb (g ⁻¹ᵁ U) (functionFieldMap g a) := by
  have h1 := rationalFunctionsPullbackHom_eq g hg ((rationalFunctionsEquivFunctionField T).symm a)
  rw [RingEquiv.apply_symm_apply] at h1
  have h2 : rationalFunctionsPullbackHom hg (V := ⊤) (U' := ⊤) (fun _ _ => trivial)
      ((rationalFunctionsPresheafTopEquiv T).symm ((rationalFunctionsEquivFunctionField T).symm a)) =
      (rationalFunctionsPresheafTopEquiv W).symm
        ((rationalFunctionsEquivFunctionField W).symm (functionFieldMap g a)) := by
    rw [← h1, RingEquiv.symm_apply_apply]
    exact (RingEquiv.symm_apply_apply _ _).symm
  have h3 := congrArg ((rationalFunctionsPresheaf W).map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op) h2
  exact h3

private theorem functionFieldMap_germ' {U : T.Opens} (hU : genericPoint T ∈ U)
    (hU' : genericPoint W ∈ g ⁻¹ᵁ U) (s : Γ(T, U)) :
    functionFieldMap g (T.presheaf.germ U (genericPoint T) hU s) =
      W.presheaf.germ (g ⁻¹ᵁ U) (genericPoint W) hU' (g.app U s) := by
  have e1 := g.germ_stalkMap U (genericPoint W) hU'
  have e2 := congrArg (fun g => g.hom s) e1
  simp only [CommRingCat.comp_apply] at e2
  refine Eq.trans ?_ e2
  simp only [functionFieldMap, TopCat.Presheaf.stalkCongr_hom, CommRingCat.comp_apply]
  congr 1
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

private theorem base_app_smul_emb {U : T.Opens} (hU : genericPoint T ∈ U) (r : Γ(T, U))
    (w : W.functionField) :
    g.app U r • emb (g ⁻¹ᵁ U) w =
      emb (g ⁻¹ᵁ U) (functionFieldMap g (T.presheaf.germ U (genericPoint T) hU r) * w) := by
  have hU' : genericPoint W ∈ g ⁻¹ᵁ U := by
    change g (genericPoint W) ∈ U
    rwa [map_genericPoint_of_isDominant]
  rw [emb_smul hU' (g.app U r) w, functionFieldMap_germ' g hU hU' r]

private theorem genericPoint_mem_preimage {U : T.Opens} (hU : genericPoint T ∈ U) :
    genericPoint W ∈ g ⁻¹ᵁ U := by
  change g (genericPoint W) ∈ U
  rwa [map_genericPoint_of_isDominant]

end Pull

section Core

variable {T W : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
  [IsIntegral W] (g : W ⟶ T) [IsDominant g] (hg : MapsGenericPointsToGenericPoints g)
  (Ψ : (RationalFunctions W)ˣ)

/-- The map `a ↦ g^* a · ψ`. -/
private noncomputable abbrev PhiMap (U : T.Opens) :
    ToType ((rationalFunctionsPresheaf T).obj (op U)) →
      ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))) :=
  fun a => (show ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))) from
    rationalFunctionsPullbackHom hg (V := U) (U' := g ⁻¹ᵁ U) (fun _ hx => hx) a) *
    (rationalFunctionsPresheaf W).map (homOfLE (le_top : g ⁻¹ᵁ U ≤ ⊤)).op
      ((rationalFunctionsPresheafTopEquiv W).symm (Ψ : RationalFunctions W))

private theorem phiMap_emb {U : T.Opens} (a : T.functionField) :
    PhiMap g hg Ψ U (emb U a) =
      emb (g ⁻¹ᵁ U) (functionFieldMap g a *
        rationalFunctionsEquivFunctionField W (Ψ : RationalFunctions W)) := by
  unfold PhiMap
  rw [pb_emb g hg a, emb_mul]
  congr 1
  simp only [emb, RingEquiv.symm_apply_apply]

private theorem emb_mem_fam {D₁ : Divisor T}
    {𝓕 : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hbij : ∀ U : T.Opens, Set.BijOn (PhiMap g hg Ψ U) (D₁.divisorialSubmodule U : Set _) (𝓕 U))
    {U : T.Opens} {a : T.functionField} (ha : emb U a ∈ D₁.divisorialSubmodule U) :
    emb (g ⁻¹ᵁ U) (functionFieldMap g a *
      rationalFunctionsEquivFunctionField W (Ψ : RationalFunctions W)) ∈ 𝓕 U := by
  rw [← phiMap_emb g hg Ψ a]
  exact (hbij U).mapsTo ha

private theorem exists_of_emb_mem_fam {D₁ : Divisor T}
    {𝓕 : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hbij : ∀ U : T.Opens, Set.BijOn (PhiMap g hg Ψ U) (D₁.divisorialSubmodule U : Set _) (𝓕 U))
    {U : T.Opens} (hU : genericPoint T ∈ U) (v : W.functionField)
    (hv : emb (g ⁻¹ᵁ U) v ∈ 𝓕 U) :
    ∃ a : T.functionField, emb U a ∈ D₁.divisorialSubmodule U ∧
      v = functionFieldMap g a * rationalFunctionsEquivFunctionField W (Ψ : RationalFunctions W) := by
  obtain ⟨x, hx, hxv⟩ := (hbij U).surjOn hv
  obtain ⟨a, rfl⟩ := (emb_bijective U hU).2 x
  rw [phiMap_emb g hg Ψ a] at hxv
  exact ⟨a, hx, ((emb_bijective _ (genericPoint_mem_preimage g hU)).1 hxv).symm⟩

private noncomputable abbrev psiF : W.functionField :=
  rationalFunctionsEquivFunctionField W (Ψ : RationalFunctions W)

private theorem psiF_ne_zero : psiF Ψ ≠ 0 :=
  (Ψ.isUnit.map (rationalFunctionsEquivFunctionField W)).ne_zero

private theorem mem_G_of_mem {D₁ E : Divisor T}
    {𝓕 : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hbij : ∀ U : T.Opens, Set.BijOn (PhiMap g hg Ψ U) (D₁.divisorialSubmodule U : Set _) (𝓕 U))
    {G : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hG : ∀ U σ, σ ∈ G U ↔ ∀ (U' : T.Opens) (hU' : U' ≤ U) (a c : Γ(T, U'))
        (ψ : ToType ((rationalFunctionsPresheaf T).obj (op U'))),
        ψ ∈ (-E).divisorialSubmodule U' →
        c • ψ = a • (1 : ToType ((rationalFunctionsPresheaf T).obj (op U'))) →
        ∃ u ∈ 𝓕 U', g.app U' a •
            (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op σ =
          g.app U' c • u)
    {U : T.Opens} {a : T.functionField}
    (ha : ∀ P : MMP.Mori.PrimeDivisor T, (P.support ∩ U).Nonempty →
      a = 0 ∨ -(D₁ + E).coeff P ≤ T.ord a P.genericPoint) :
    emb (g ⁻¹ᵁ U) (functionFieldMap g a * psiF Ψ) ∈ G U := by
  rw [hG]
  intro U' hU' a' c ψ hψ hcψ
  by_cases hη' : genericPoint T ∈ U'
  · obtain ⟨p, rfl⟩ := (emb_bijective U' hη').2 ψ
    have e1 : c • emb U' p = emb U' (T.presheaf.germ U' (genericPoint T) hη' c * p) :=
      emb_smul hη' c p
    have e2 : a' • (1 : ToType ((rationalFunctionsPresheaf T).obj (op U'))) =
        emb U' (T.presheaf.germ U' (genericPoint T) hη' a') := by
      rw [← emb_one U', emb_smul hη' a' 1, mul_one]
    have hcp : T.presheaf.germ U' (genericPoint T) hη' c * p =
        T.presheaf.germ U' (genericPoint T) hη' a' :=
      (emb_bijective U' hη').1 (by rw [← e1, hcψ, e2])
    have hmem : emb U' (a * p) ∈ D₁.divisorialSubmodule U' := by
      rw [Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff']
      intro P hP
      have h1 := ha P (hP.mono (Set.inter_subset_inter_right _ hU'))
      have h2 := (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' (-E) U' p).1
        hψ P hP
      rcases h1 with h1 | h1
      · exact Or.inl (by rw [h1, zero_mul])
      rcases h2 with h2 | h2
      · exact Or.inl (by rw [h2, mul_zero])
      by_cases ha0 : a = 0
      · exact Or.inl (by rw [ha0, zero_mul])
      by_cases hp0 : p = 0
      · exact Or.inl (by rw [hp0, mul_zero])
      right
      rw [Scheme.ord_mul ha0 hp0]
      simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_neg] at h1 h2
      omega
    refine ⟨emb (g ⁻¹ᵁ U') (functionFieldMap g (a * p) * psiF Ψ),
      emb_mem_fam g hg Ψ hbij hmem, ?_⟩
    have hr : (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op
        (emb (g ⁻¹ᵁ U) (functionFieldMap g a * psiF Ψ)) =
        emb (g ⁻¹ᵁ U') (functionFieldMap g a * psiF Ψ) := rfl
    rw [hr, base_app_smul_emb g hη' a', base_app_smul_emb g hη' c, ← hcp]
    congr 1
    simp only [map_mul]
    ring
  · haveI := rf_subsingleton (X := W) (U := g ⁻¹ᵁ U') (fun h => hη' (by
      change g (genericPoint W) ∈ U' at h
      rwa [map_genericPoint_of_isDominant] at h))
    exact ⟨_, (hbij U').mapsTo (Submodule.zero_mem _), Subsingleton.elim _ _⟩

private theorem local_data {D₁ E : Divisor T} (hE : E.IsCartier)
    {𝓕 : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hbij : ∀ U : T.Opens, Set.BijOn (PhiMap g hg Ψ U) (D₁.divisorialSubmodule U : Set _) (𝓕 U))
    {G : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hG : ∀ U σ, σ ∈ G U ↔ ∀ (U' : T.Opens) (hU' : U' ≤ U) (a c : Γ(T, U'))
        (ψ : ToType ((rationalFunctionsPresheaf T).obj (op U'))),
        ψ ∈ (-E).divisorialSubmodule U' →
        c • ψ = a • (1 : ToType ((rationalFunctionsPresheaf T).obj (op U'))) →
        ∃ u ∈ 𝓕 U', g.app U' a •
            (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op σ =
          g.app U' c • u)
    {w : W.functionField} (hw : emb (g ⁻¹ᵁ ⊤) w ∈ G ⊤) (x : T) :
    ∃ (U : T.Opens) (_ : x ∈ U) (ψx α : T.functionField), ψx ≠ 0 ∧
      (∀ P : MMP.Mori.PrimeDivisor T, (P.support ∩ U).Nonempty →
        E.coeff P = T.ord ψx P.genericPoint) ∧
      (∀ P : MMP.Mori.PrimeDivisor T, (P.support ∩ U).Nonempty →
        α = 0 ∨ -D₁.coeff P ≤ T.ord α P.genericPoint) ∧
      functionFieldMap g ψx * w = functionFieldMap g α * psiF Ψ := by
  obtain ⟨U₀, hxU₀, φ, hφ⟩ := hE x
  obtain ⟨ψx, hψx⟩ : ∃ ψx : T.functionField,
      ψx = rationalFunctionsEquivFunctionField T (φ : RationalFunctions T) := ⟨_, rfl⟩
  have hψ0 : ψx ≠ 0 := hψx ▸ (φ.isUnit.map _).ne_zero
  obtain ⟨U₁, hxU₁, a, c, hc0, hca⟩ := exists_frac x ψx
  have hxU : x ∈ U₀ ⊓ U₁ := ⟨hxU₀, hxU₁⟩
  have hηU := genericPoint_mem_of_mem hxU
  have hloc : ∀ P : MMP.Mori.PrimeDivisor T, (P.support ∩ (U₀ ⊓ U₁ : T.Opens)).Nonempty →
      E.coeff P = T.ord ψx P.genericPoint := fun P hP => by
    rw [hφ P (hP.mono (Set.inter_subset_inter_right _ inf_le_left)), hψx]
    exact Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'
      P φ
  obtain ⟨a', hga⟩ : ∃ a' : Γ(T, U₀ ⊓ U₁),
      T.presheaf.germ (U₀ ⊓ U₁) (genericPoint T) hηU a' =
        T.presheaf.germ U₁ (genericPoint T) (genericPoint_mem_of_mem hxU₁) a :=
    ⟨T.presheaf.map (homOfLE inf_le_right).op a, by rw [TopCat.Presheaf.germ_res_apply]⟩
  obtain ⟨c', hgc⟩ : ∃ c' : Γ(T, U₀ ⊓ U₁),
      T.presheaf.germ (U₀ ⊓ U₁) (genericPoint T) hηU c' =
        T.presheaf.germ U₁ (genericPoint T) (genericPoint_mem_of_mem hxU₁) c :=
    ⟨T.presheaf.map (homOfLE inf_le_right).op c, by rw [TopCat.Presheaf.germ_res_apply]⟩
  have hψmem : emb (U₀ ⊓ U₁) ψx ∈ (-E).divisorialSubmodule (U₀ ⊓ U₁) := by
    rw [Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff']
    intro P hP
    right
    rw [DivisorWithCoeffs.coeff_neg, neg_neg]
    exact (hloc P hP).le
  have hcψ : c' • emb (U₀ ⊓ U₁) ψx =
      a' • (1 : ToType ((rationalFunctionsPresheaf T).obj (op (U₀ ⊓ U₁)))) := by
    rw [emb_smul hηU c' ψx, ← emb_one (U₀ ⊓ U₁), emb_smul hηU a' 1, mul_one, hgc, hga, hca]
  obtain ⟨u, hu, hequ⟩ := (hG ⊤ _).1 hw (U₀ ⊓ U₁) le_top a' c' _ hψmem hcψ
  have hηW := genericPoint_mem_preimage g hηU
  obtain ⟨uf, rfl⟩ := (emb_bijective _ hηW).2 u
  obtain ⟨α, hα, huf⟩ := exists_of_emb_mem_fam g hg Ψ hbij hηU uf hu
  refine ⟨U₀ ⊓ U₁, hxU, ψx, α, hψ0, hloc, ?_, ?_⟩
  · exact fun P hP => (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff'
      D₁ _ α).1 hα P hP
  · have hr : (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono le_top)).op
        (emb (g ⁻¹ᵁ ⊤) w) = emb (g ⁻¹ᵁ (U₀ ⊓ U₁)) w := rfl
    rw [hr, base_app_smul_emb g hηU a', base_app_smul_emb g hηU c'] at hequ
    have h1 := (emb_bijective _ hηW).1 hequ
    rw [hga, ← hca, hgc] at h1
    have hc' : functionFieldMap g (T.presheaf.germ U₁ (genericPoint T)
        (genericPoint_mem_of_mem hxU₁) c) ≠ 0 :=
      (map_ne_zero_iff _ (functionFieldMap g).injective).2 hc0
    apply mul_left_cancel₀ hc'
    rw [huf] at h1
    simp only [map_mul] at h1 ⊢
    linear_combination h1

private theorem exists_of_mem_G_top {D₁ E : Divisor T} (hE : E.IsCartier)
    {𝓕 : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hbij : ∀ U : T.Opens, Set.BijOn (PhiMap g hg Ψ U) (D₁.divisorialSubmodule U : Set _) (𝓕 U))
    {G : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hG : ∀ U σ, σ ∈ G U ↔ ∀ (U' : T.Opens) (hU' : U' ≤ U) (a c : Γ(T, U'))
        (ψ : ToType ((rationalFunctionsPresheaf T).obj (op U'))),
        ψ ∈ (-E).divisorialSubmodule U' →
        c • ψ = a • (1 : ToType ((rationalFunctionsPresheaf T).obj (op U'))) →
        ∃ u ∈ 𝓕 U', g.app U' a •
            (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op σ =
          g.app U' c • u)
    {w : W.functionField} (hw : emb (g ⁻¹ᵁ ⊤) w ∈ G ⊤) :
    ∃ b : T.functionField, (∀ P : MMP.Mori.PrimeDivisor T,
      b = 0 ∨ -(D₁ + E).coeff P ≤ T.ord b P.genericPoint) ∧
      w = functionFieldMap g b * psiF Ψ := by
  obtain ⟨U, hxU, ψ, α, hψ0, -, -, hw'⟩ := local_data g hg Ψ hE hbij hG hw (genericPoint T)
  have hψf : functionFieldMap g ψ ≠ 0 := (map_ne_zero_iff _ (functionFieldMap g).injective).2 hψ0
  have hwb : w = functionFieldMap g (α / ψ) * psiF Ψ := by
    rw [map_div₀]
    field_simp
    linear_combination hw'
  refine ⟨α / ψ, fun P => ?_, hwb⟩
  obtain ⟨U', hxU', ψ', α', hψ'0, hloc', hα', hw''⟩ :=
    local_data g hg Ψ hE hbij hG hw P.genericPoint
  have hP : (P.support ∩ U').Nonempty := (P.genericPoint_mem_iff U').1 hxU'
  have hb : ψ' * (α / ψ) = α' := by
    apply (functionFieldMap g).injective
    apply mul_right_cancel₀ (psiF_ne_zero Ψ)
    rw [map_mul, mul_assoc, ← hwb, hw'']
  by_cases hb0 : α / ψ = 0
  · exact Or.inl hb0
  · right
    have hα'0 : α' ≠ 0 := hb ▸ mul_ne_zero hψ'0 hb0
    have h1 := (hα' P hP).resolve_left hα'0
    rw [← hb, Scheme.ord_mul hψ'0 hb0, ← hloc' P hP] at h1
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_neg]
    omega

private theorem emb_sum {X : Scheme.{0}} [IsIntegral X] {ι : Type*} (s : Finset ι) (U : X.Opens)
    (f : ι → X.functionField) : emb U (∑ i ∈ s, f i) = ∑ i ∈ s, emb U (f i) := by
  simp only [emb, map_sum]

/-- The sheaf `𝒪_T(D₁ + E)` is globally generated, once the sections of `𝓕 ⊗ 𝒪_T(E)` are. -/
private theorem core_gg {D₁ E : Divisor T} (hE : E.IsCartier)
    {𝓕 : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hbij : ∀ U : T.Opens, Set.BijOn (PhiMap g hg Ψ U) (D₁.divisorialSubmodule U : Set _) (𝓕 U))
    {G : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ U))))}
    (hG : ∀ U σ, σ ∈ G U ↔ ∀ (U' : T.Opens) (hU' : U' ≤ U) (a c : Γ(T, U'))
        (ψ : ToType ((rationalFunctionsPresheaf T).obj (op U'))),
        ψ ∈ (-E).divisorialSubmodule U' →
        c • ψ = a • (1 : ToType ((rationalFunctionsPresheaf T).obj (op U'))) →
        ∃ u ∈ 𝓕 U', g.app U' a •
            (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op σ =
          g.app U' c • u)
    (hgen : ∀ (t : T) (U : T.Opens), t ∈ U → ∀ σ ∈ G U,
      ∃ (U' : T.Opens) (hU' : U' ≤ U) (_ : t ∈ U') (m : ℕ)
        (σ' : Fin m → ToType ((rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ ⊤))))
        (_ : ∀ i, σ' i ∈ G ⊤) (r : Fin m → Γ(T, U')),
        (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op σ =
          ∑ i, g.app U' (r i) • (rationalFunctionsPresheaf W).map
            (homOfLE (g.preimage_mono (le_top : U' ≤ ⊤))).op (σ' i)) :
    MMP.Intersection.IsGloballyGenerated (D₁ + E).divisorialSheaf := by
  intro x _ U hxU t
  have hηU : genericPoint T ∈ U := genericPoint_mem_of_mem hxU
  obtain ⟨a, ha⟩ := (emb_bijective U hηU).2 t.1
  have ha2 : emb U a ∈ (D₁ + E).divisorialSubmodule U := by rw [ha]; exact t.2
  have haS := (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' (D₁ + E) U a).1
    ha2
  have hσ : emb (g ⁻¹ᵁ U) (functionFieldMap g a * psiF Ψ) ∈ G U :=
    mem_G_of_mem g hg Ψ hbij hG haS
  obtain ⟨U'', hU'', hxU'', m, σ', hσ', r, hEq⟩ := hgen x U hxU _ hσ
  have hη'' : genericPoint T ∈ U'' := genericPoint_mem_of_mem hxU''
  have hw : ∀ i, ∃ w : W.functionField, emb (g ⁻¹ᵁ ⊤) w = σ' i := fun i =>
    (emb_bijective (g ⁻¹ᵁ ⊤)
      (genericPoint_mem_preimage g (trivial : genericPoint T ∈ (⊤ : T.Opens)))).2 (σ' i)
  choose w hw using hw
  choose b hb hwb using fun i => exists_of_mem_G_top g hg Ψ hE hbij hG
    (w := w i) (by rw [hw i]; exact hσ' i)
  refine ⟨U'', hU'', hxU'', m, fun i => ⟨emb ⊤ (b i), ?_⟩, r, ?_⟩
  · rw [Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff']
    exact fun P _ => hb i P
  · apply Subtype.ext
    have hr1 : (rationalFunctionsPresheaf T).map (homOfLE hU'').op t.1 = emb U'' a := by
      rw [← ha]; rfl
    have hrhs : ∀ i, (rationalFunctionsPresheaf W).map
        (homOfLE (g.preimage_mono (le_top : U'' ≤ ⊤))).op (σ' i) =
        emb (g ⁻¹ᵁ U'') (functionFieldMap g (b i) * psiF Ψ) := fun i => by
      rw [← hw i, hwb i]; rfl
    have hlhs : (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU'')).op
        (emb (g ⁻¹ᵁ U) (functionFieldMap g a * psiF Ψ)) =
        emb (g ⁻¹ᵁ U'') (functionFieldMap g a * psiF Ψ) := rfl
    rw [hlhs] at hEq
    have hsum : ∑ i, g.app U'' (r i) • (rationalFunctionsPresheaf W).map
        (homOfLE (g.preimage_mono (le_top : U'' ≤ ⊤))).op (σ' i) =
        emb (g ⁻¹ᵁ U'') (∑ i, functionFieldMap g (T.presheaf.germ U'' (genericPoint T) hη'' (r i)) *
          (functionFieldMap g (b i) * psiF Ψ)) := by
      rw [emb_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrhs i, base_app_smul_emb g hη'' (r i)]
    rw [hsum] at hEq
    have h3 := (emb_bijective _ (genericPoint_mem_preimage g hη'')).1 hEq
    have h4 : a = ∑ i, T.presheaf.germ U'' (genericPoint T) hη'' (r i) * b i := by
      apply (functionFieldMap g).injective
      apply mul_right_cancel₀ (psiF_ne_zero Ψ)
      rw [h3, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      ring
    have key : (rationalFunctionsPresheaf T).map (homOfLE hU'').op t.1 =
        ∑ i, r i • emb U'' (b i) := by
      rw [hr1, h4, emb_sum]
      exact Finset.sum_congr rfl fun i _ => (emb_smul hη'' (r i) (b i)).symm
    refine key.trans ?_
    symm
    refine (Submodule.coe_sum _ _ _).trans ?_
    exact Finset.sum_congr rfl fun i _ => rfl

end Core

section Ample

/-- Global generation is invariant under isomorphism of `𝒪_X`-modules. -/
private theorem isGloballyGenerated_of_iso' {X : Scheme.{0}} {F G : X.Modules} (e : F ≅ G)
    (hF : MMP.Intersection.IsGloballyGenerated F) : MMP.Intersection.IsGloballyGenerated G := by
  intro x hx U hxU t
  obtain ⟨W, hWU, hxW, m, s, r, h⟩ := hF x hx U hxU (e.inv.app U t)
  refine ⟨W, hWU, hxW, m, fun i => e.hom.app ⊤ (s i), r, ?_⟩
  have h1 := congrArg (e.hom.app W) h
  have hnat : ∀ {V V' : X.Opens} (i : V' ⟶ V) (u : Γ(F, V)),
      e.hom.app V' (F.presheaf.map i.op u) = G.presheaf.map i.op (e.hom.app V u) :=
    fun i u => ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality i.op) u
  have he : e.hom.app U (e.inv.app U t) = t := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id,
      Scheme.Modules.Hom.id_app]
    rfl
  rw [hnat, he, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.Modules.Hom.app_smul, hnat]

open MonoidalCategory in
/-- A projective variety carries a Cartier divisor `D_L` whose sheaf `𝒪_T(D_L)` is ample and
globally generated. -/
private theorem exists_ample_gg {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] [CompactSpace T] {sT : T ⟶ Spec (.of ℂ)}
    (hT : AlgebraicGeometry.IsProjectiveVariety ℂ sT) :
    ∃ (DL : Divisor T) (hDL : DL.IsCartier),
      (haveI := hDL.isInvertibleModule_divisorialSheaf; Stacks.Ample.IsAmple T DL.divisorialSheaf) ∧
      MMP.Intersection.IsGloballyGenerated DL.divisorialSheaf := by
  obtain ⟨A, hA⟩ := Helpers_thm_bfd_real_basepoint_free.exists_isAmple_cartierSheaf hT
  have hev := MMP.CartierDivisor.eventually_isGeneratedByGlobalSections_tensorObj_sheaf_zsmul A hA
    (SheafOfModules.unit T.ringCatSheaf)
  obtain ⟨m, hm, hm1⟩ := (hev.and (Filter.eventually_ge_atTop (1 : ℤ))).exists
  lift m to ℕ using (by omega)
  have hm' : 0 < m := by omega
  obtain ⟨w, hw, ⟨e⟩⟩ := Helpers_thm_bfd_real_basepoint_free.exists_divisor_iso_sheaf (m • A)
  refine ⟨w, hw, ?_, ?_⟩
  · haveI := hw.isInvertibleModule_divisorialSheaf
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr
      ((MMP.Resolution.Bridges.isAmple_lineBundle_iff_nsmul A m hm').1 hA)
  · refine isGloballyGenerated_of_iso' e.symm ?_
    apply MMP.Fourfold.isGloballyGenerated_of_isGeneratedByGlobalSections
    rw [natCast_zsmul] at hm
    exact Stacks.SheafOfModules.Intrinsic.isGeneratedByGlobalSections_of_iso
      (λ_ (MMP.CartierDivisor.sheaf (m • A))) hm

end Ample

section Assembly

private theorem mapsGeneric_of_isDominant {S R : Scheme.{0}} [IsIntegral S] [IsIntegral R]
    (p : S ⟶ R) [IsDominant p] : MapsGenericPointsToGenericPoints p := fun Z' =>
  ⟨⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩, by
    rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z',
      Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq]
    exact map_genericPoint_of_isDominant p⟩

set_option maxHeartbeats 4000000 in
/-- Global generation of `𝒪_T(s M_T + div_T(ω_T) + (n_T + 1) D_L)`. -/
private theorem gg_aux
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hf : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier) {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (hVdim : topologicalKrullDim V = n)
    (MT : Divisor T)
    (hMT : ∀ P : MMP.Mori.PrimeDivisor T, (MT.coeff P : ℝ) =
      moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
        (divisorOfForm ωT) P)
    {s : ℕ} (hs : 1 ≤ s)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    (DL : Divisor T) (hDL : DL.IsCartier)
    (hL : haveI := hDL.isInvertibleModule_divisorialSheaf;
      Stacks.Ample.IsAmple T DL.divisorialSheaf)
    (hLgg : MMP.Intersection.IsGloballyGenerated DL.divisorialSheaf) :
    MMP.Intersection.IsGloballyGenerated
      ((s • MT + (divisorOfForm ωT + (nT + 1) • DL)).divisorialSheaf) := by
  classical
  have hf' : ∀ U : Y.Opens, IsIso (f.app U) := hf.1.isIso_app
  have hb : 0 < b := hf.2.2.2.2.2.2.1
  have hΩ : Ω ≠ 0 := hf.2.2.2.1
  have hfs : f ≫ sY = sX := hf.1.comp_eq
  obtain ⟨hWn, hWp⟩ := hM.isNormalVariety_and_isProjectiveVariety_widePullback hf' hφ hb s
  haveI hWint : IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h)) :=
    hWn.1.toIsIntegral
  haveI hWcpt : CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0}) := by
    haveI : AlgebraicGeometry.IsVariety ℂ (WidePullback.base (fun _ : Fin s => h) ≫ sT) := hWn.1
    exact QuasiCompact.compactSpace_of_compactSpace (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  haveI hbaseD : IsDominant (WidePullback.base (fun _ : Fin s => h)) := isDominant_wide_base h s
  haveI hπD : ∀ i : Fin s, IsDominant (WidePullback.π (fun _ : Fin s => h) i) :=
    fun i => isDominant_wide_π h s i
  haveI : NeZero s := ⟨by omega⟩
  have hbase : MapsGenericPointsToGenericPoints (WidePullback.base (fun _ : Fin s => h)) :=
    mapsGeneric_of_isDominant _
  have hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i) :=
    fun i => mapsGeneric_of_isDominant _
  haveI := hDL.isInvertibleModule_divisorialSheaf
  have hE : (divisorOfForm ωT + (nT + 1) • DL).IsCartier := hωT.add (hDL.nsmul (nT + 1))
  let 𝓕 : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf
      (widePullback T (fun _ : Fin s => V) (fun _ => h))).obj
        (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)))) := fun U =>
    (fibrePowerEigensheaf sX Ω ωT hωT
      (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) h gV hM.gV_comp_h s U : Set _)
  have hbij := fun U => hM.bijOn_divisorialSubmodule_fibrePowerEigensheaf hf hφ hX hY hωT MT hMT
    hs hbase hp U
  let G : ∀ U : T.Opens, Set (ToType ((rationalFunctionsPresheaf
      (widePullback T (fun _ : Fin s => V) (fun _ => h))).obj
        (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)))) := fun U =>
    {σ | ∀ (U' : T.Opens) (hU' : U' ≤ U) (a c : Γ(T, U'))
        (ψ : (rationalFunctionsPresheaf T).obj (op U')),
        ψ ∈ (-(divisorOfForm ωT + (nT + 1) • DL)).divisorialSubmodule U' →
        c • ψ = a • (1 : (rationalFunctionsPresheaf T).obj (op U')) →
        ∃ u ∈ 𝓕 U', (WidePullback.base (fun _ : Fin s => h)).app U' a •
              (rationalFunctionsPresheaf (widePullback T (fun _ : Fin s => V) (fun _ => h))).map
                (homOfLE ((WidePullback.base (fun _ : Fin s => h)).preimage_mono hU')).op σ =
            (WidePullback.base (fun _ : Fin s => h)).app U' c • u}
  have hgen := hM.isGloballyGenerated_fibrePowerEigensheaf_tensor hfs hf' hφ hb hΩ hVdim
    (p := ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) rfl hωT s
    DL.divisorialSheaf hL hLgg DL hDL ⟨Iso.refl _⟩ G (fun U σ => Iff.rfl)
  exact core_gg (WidePullback.base (fun _ : Fin s => h)) hbase
    (fibrePowerRootFunction b φ ρ h s hp) hE hbij (G := G) (fun U σ => Iff.rfl) hgen

end Assembly

set_option maxHeartbeats 4000000 in
/-- Every `ℚ`-divisor on `T` with the coefficients of the moduli part `M_T` is nef. -/
private theorem isNef_aux
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T} {V : Scheme.{0}} {gV : rootsOfUnity b ℂ → (V ≅ V)}
    {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV
      h ρ νX fT BXT φT DT ν)
    (M : QDivisor T)
    (hMT : ∀ P : MMP.Mori.PrimeDivisor T,
      moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
        (divisorOfForm ωT) P = (M P : ℝ)) :
    M.IsNef ℂ sT := by
  classical
  obtain ⟨M', hM'c, hM'⟩ := hM.exists_isCartier_moduliPart_eq hX hY hK hφ
  have hMM : M = Divisor.toQDivisor M' := by
    refine Finsupp.ext fun P => ?_
    have h1 := (hMT P).symm.trans (hM' P)
    have h2 : (M P : ℚ) = (M' P : ℚ) := by exact_mod_cast h1
    rw [h2]
    exact (Divisor.coeff_toQDivisor M' P).symm
  rw [hMM]
  have hb : 0 < b := hK.2.2.2.2.2.2.1
  have hf' : ∀ U : Y.Opens, IsIso (f.app U) := hK.1.isIso_app
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : ℂ[X])).map
      (algebraMap ℂ X.functionField)
    simpa using this
  have hVvar : AlgebraicGeometry.IsVariety ℂ (h ≫ sT) := hM.isNormalVariety_V.1
  haveI : IsIntegral V := hVvar.toIsIntegral
  haveI : LocallyOfFiniteType (h ≫ sT) := hVvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sT)
  haveI : IsNormal V := hM.isNormalVariety_V.2
  haveI : QuasiCompact (h ≫ sT) := hVvar.toQuasiCompact
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (h ≫ sT)
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    IsNormalizedData.isField_adjoinRoot hφ hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  haveI hIntXt : IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization := inferInstance
  have hsurj := IsSemistableRootModel.surjective_comp_fromNormalization hX hY hf' hφ hb hsplit hM
  haveI : IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) := inferInstance
  haveI hρs : Surjective ρ := IsSemistableRootModel.surjective_ρ hK.1 hφ hb hsplit hM
  haveI : IsDominant ρ := inferInstance
  have hh := hM.isWeaklySemistableWithReducedFibres
  haveI := hh.surjective
  haveI : IsDominant h := inferInstance
  haveI : LocallyOfFinitePresentation h := by
    haveI : LocallyOfFiniteType h := LocallyOfFiniteType.of_comp (f := h) (g := sT) inferInstance
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hsXeq : f ≫ sY = sX := hK.1.comp_eq
  have hstr : ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) = h ≫ sT := by
    have h1 := congrArg (· ≫ sY) hM.ρ_comp
    simp only [Category.assoc] at h1
    rw [hsXeq, hM.α_comp_sY] at h1
    rw [Category.assoc]
    exact h1
  haveI : LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) := by rw [hstr]; infer_instance
  have hVdim : topologicalKrullDim V = n := by
    obtain ⟨-, -, -, -, hKcan, -⟩ := id hK
    have hn : topologicalKrullDim X = n := hKcan.topologicalKrullDim_eq
    haveI := hM.surjective_α
    obtain ⟨Z, hZ, -, ℓ, hℓ, hbirℓ⟩ := hM.exists_isBirationalMorphism
    obtain ⟨-, hu⟩ := hb_isGenericPoint_and_surjective_of_isBirationalMorphism Z hZ
      (pullback.lift ρ h hM.ρ_comp) ℓ hℓ hbirℓ
    have hfinπ := isFinite_surjective_isNormal_normalization_adjoinRoot sX
      (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))
    haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization := hfinπ.1
    exact (topologicalKrullDim_eq_of_residue (sX := sX) _ f α hM.finite_functionField ρ h
      hM.ρ_comp hu).trans hn
  have hc : ∀ D : Divisor T, D.IsCartier := fun D =>
    MMP.Fourfold.isCartier_of_isSmoothScheme hM.isSmoothScheme_T D
  have hωT : (divisorOfForm ωT).IsCartier := hc _
  obtain ⟨DL, hDL, hL, hLgg⟩ := exists_ample_gg hM.isProjectiveVariety_T
  haveI := hDL.isInvertibleModule_divisorialSheaf
  have hE : (divisorOfForm ωT + (nT + 1) • DL).IsCartier := hωT.add (hDL.nsmul (nT + 1))
  haveI := hE.isInvertibleModule_divisorialSheaf
  refine Divisor.IsCartier.isNef_of_isGloballyGenerated_nsmul_tensor sT hM'c
    (divisorOfForm ωT + (nT + 1) • DL).divisorialSheaf ?_
  intro s hs
  obtain ⟨hWn, -⟩ := hM.isNormalVariety_and_isProjectiveVariety_widePullback hf' hφ hb s
  haveI : IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h)) := hWn.2
  haveI : IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h)) := by
    haveI : LocallyOfFiniteType (WidePullback.base (fun _ : Fin s => h) ≫ sT) :=
      hWn.1.toLocallyOfFiniteType
    exact LocallyOfFiniteType.isLocallyNoetherian (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  have key := gg_aux hK hφ hX hY hωT hM hVdim M'
    (fun P => by rw [DivisorWithCoeffs.coeff_apply]; exact (hM' P).symm) hs (DL := DL) hDL hL hLgg
  exact isGloballyGenerated_of_iso' ((hM'c.nsmul s).divisorialSheafTensorIso hE).symm key

end NefModel

/-- **The moduli part on a semistable root model is nef.** Let `f : (X, B) → Y` be a klt-trivial
fibration of normal projective complex varieties, with normalized data `(b, φ, D)`. For a
semistable root model `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` of `f`, with induced fibration
`f_T : (X_T, B_{X_T}) → T`, the moduli part `M_T` of `f_T` with respect to `K_T = div_T(ω_T)` is
nef: every `ℚ`-divisor `M` on `T` with the coefficients of `M_T` is nef. -/
@[mmp "prop_msp_moduli_nef_on_model"]
public theorem IsSemistableRootModel.isNef_moduliPart
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T} {V : Scheme.{0}} {gV : rootsOfUnity b ℂ → (V ≅ V)}
    {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV
      h ρ νX fT BXT φT DT ν)
    (M : QDivisor T)
    (hMT : ∀ P : Mori.PrimeDivisor T,
      moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
        (divisorOfForm ωT) P = (M P : ℝ)) :
    M.IsNef ℂ sT :=
  NefModel.isNef_aux hX hY hK hφ hM M hMT

end MMP.Flips
