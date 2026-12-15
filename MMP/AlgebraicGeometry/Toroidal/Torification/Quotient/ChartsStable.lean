module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.ChartsOverAffineOpen
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.StableAffineOpenGrading

/-!
# The charts of the normalized blow-up are stable

Let `T = Spec k[M]` act on an integral `k`-scheme `X`, let `I ⊆ 𝒪_X` be an ideal sheaf, `U ⊆ X` a
`T`-stable affine open (`act⁻¹(U) = pr⁻¹(U)`) with `R = 𝒪_X(U)`, and `(a_μ)_{μ ∈ κ}` nonzero
invariant elements of `R` generating `I(U)`. Let `ν : Z^tor → Bl_I X` be the normalization of the
blow-up, `b = μ_I ∘ ν`, and `U_μ = ν⁻¹(D_+(a_μ t))` the charts of `normalizedBlowUp_affineCharts`.
If `T` acts on `Z^tor` so that `b` is equivariant, then every `U_μ` is `T`-stable,
`act⁻¹(U_μ) = pr⁻¹(U_μ)`, and consequently `𝒪(U_μ) = ⨁_χ 𝒪(U_μ)_χ`.

The proof compares the pull-backs of the generators along `act` and `pr`: they agree since the
`a_μ` are invariant and `b` is equivariant, and they are nonzerodivisors in the local rings of
`T × Z^tor` because `pr` is flat and `𝒪(U_μ)` is a domain. This forces the ratios `a_ν / a_μ`
to be units at the relevant points, so `act` and `pr` have the same preimage of each `U_μ`.

## Main results

* `normalizedBlowUp_affineCharts_stable`: the charts `U_μ` are `T`-stable and their rings of
  sections are graded.

## Implementation notes

* Abramovich and Temkin work with a good quotient `π : Z → Y`, `U = π⁻¹(V)` and `a_μ = π^* g_μ`.
  Only two consequences are used: `U` is `T`-stable and the `a_μ` are invariant, i.e. lie in
  `homogeneousSections 0 X U`. The lemma is stated under these two hypotheses.
* As in `homogeneousSections`, the group is `Spec k[M]` for any field `k` and commutative monoid
  `M`, and actions are `CategoryTheory.ModObj` structures; `act` is `ModObj.smul` and `pr` is
  `CartesianMonoidalCategory.snd`. `Z^tor` is regarded as a `k`-scheme through `b`, and
  equivariance of `b` is `CategoryTheory.IsModHom`.
* A grading of `𝒪(U_μ)` is `DirectSum.IsInternal` of its homogeneous sections.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.2.1
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Stacks.AlgebraicGeometry.Normalization

universe u

namespace MMP

/-- The germ of `f^* r` at `y` is the image under the stalk map of the germ of `r` at `f y`. -/
private lemma stalkMap_germ_appLE {P Z : Scheme.{u}} (f : P ⟶ Z) (V : Z.Opens) (O : P.Opens)
    (h : O ≤ f ⁻¹ᵁ V) (y : P) (hy : y ∈ O) (r : Γ(Z, V)) :
    f.stalkMap y (Z.presheaf.germ V (f y) (h hy) r) =
      P.presheaf.germ O y hy (f.appLE V O h r) := by
  have h1 := congr(($(Scheme.Hom.germ_stalkMap f V y (h hy))).hom r)
  have h2 : f.appLE V O h r = P.presheaf.map (homOfLE h).op (f.app V r) := rfl
  rw [h2, TopCat.Presheaf.germ_res_apply]
  exact h1

/-- A relation `t * r|_W = r'|_W` on an open `W` gives the same relation on germs. -/
private lemma germ_ratio {Z : Scheme.{u}} {V W : Z.Opens} (hW : W ≤ V) (t : Γ(Z, W))
    (r r' : Γ(Z, V))
    (h : t * Z.presheaf.map (homOfLE hW).op r = Z.presheaf.map (homOfLE hW).op r')
    (x : Z) (hx : x ∈ W) :
    Z.presheaf.germ W x hx t * Z.presheaf.germ V x (hW hx) r = Z.presheaf.germ V x (hW hx) r' := by
  have := congrArg (Z.presheaf.germ W x hx) h
  rwa [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at this

/-- The key step: if `act^* s_μ = pr^* s_μ`, the germs of the `s_μ` at points of the charts are
nonzerodivisors, `pr` is flat, and the charts overlap in the loci `D(T μ μ')`, then
`act y ∈ U_ν` and `pr y ∈ U_μ` force `act y ∈ U_μ` and `pr y ∈ U_ν`. -/
private lemma core_aux {Z P : Scheme.{u}} (act pr : P ⟶ Z) [Flat pr]
    {κ : Type*} (V : Z.Opens) (s : κ → Γ(Z, V)) (Uc : κ → Z.Opens) (hle : ∀ μ, Uc μ ≤ V)
    (hs : ∀ μ, act.appLE V (act ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_left (s μ) =
      pr.appLE V (act ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_right (s μ))
    (hreg : ∀ μ x (hx : x ∈ Uc μ),
      IsSMulRegular (Z.presheaf.stalk x) (Z.presheaf.germ V x (hle μ hx) (s μ)))
    (T : ∀ μ μ', Γ(Z, Uc μ))
    (hT : ∀ μ μ', T μ μ' * Z.presheaf.map (homOfLE (hle μ)).op (s μ) =
      Z.presheaf.map (homOfLE (hle μ)).op (s μ'))
    (hD : ∀ μ μ', Uc μ ⊓ Uc μ' = Z.basicOpen (T μ μ')) (μ ν : κ) (y : P)
    (hz : act y ∈ Uc ν) (hz' : pr y ∈ Uc μ) : act y ∈ Uc μ ∧ pr y ∈ Uc ν := by
  have hzV := hle ν hz
  have hz'V := hle μ hz'
  have hyO : y ∈ act ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V := ⟨hzV, hz'V⟩
  let C : κ → P.presheaf.stalk y := fun μ =>
    P.presheaf.germ (act ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) y hyO (act.appLE V _ inf_le_left (s μ))
  have hCa : ∀ μ, act.stalkMap y (Z.presheaf.germ V (act y) hzV (s μ)) = C μ := fun μ =>
    stalkMap_germ_appLE act V _ inf_le_left y hyO (s μ)
  have hCp : ∀ μ, pr.stalkMap y (Z.presheaf.germ V (pr y) hz'V (s μ)) = C μ := fun μ => by
    rw [stalkMap_germ_appLE pr V _ inf_le_right y hyO (s μ), ← hs μ]
  have h1 := congrArg (act.stalkMap y)
    (germ_ratio (hle ν) (T ν μ) (s ν) (s μ) (hT ν μ) (act y) hz)
  have h2 := congrArg (pr.stalkMap y)
    (germ_ratio (hle μ) (T μ ν) (s μ) (s ν) (hT μ ν) (pr y) hz')
  rw [map_mul, hCa, hCa] at h1
  rw [map_mul, hCp, hCp] at h2
  letI : Algebra (Z.presheaf.stalk (pr y)) (P.presheaf.stalk y) := (pr.stalkMap y).hom.toAlgebra
  haveI : Module.Flat (Z.presheaf.stalk (pr y)) (P.presheaf.stalk y) :=
    (Flat.stalkMap (f := pr) y : (pr.stalkMap y).hom.Flat)
  have hreg' : IsSMulRegular (P.presheaf.stalk y) (C μ) := by
    rw [← hCp μ]
    exact IsSMulRegular.of_flat (hreg μ (pr y) hz')
  set x := act.stalkMap y (Z.presheaf.germ (Uc ν) (act y) hz (T ν μ)) with hx
  set y' := pr.stalkMap y (Z.presheaf.germ (Uc μ) (pr y) hz' (T μ ν)) with hy'
  have hxy : x * y' = 1 := by
    have : C μ * (x * y') = C μ * 1 := by
      calc C μ * (x * y') = x * (y' * C μ) := by ring
        _ = x * C ν := by rw [h2]
        _ = C μ * 1 := by rw [h1, mul_one]
    exact hreg' this
  have hxu : IsUnit x := IsUnit.of_mul_eq_one _ hxy
  have hyu : IsUnit y' := IsUnit.of_mul_eq_one x (by rw [mul_comm]; exact hxy)
  have hxu' := (isUnit_map_iff (act.stalkMap y).hom _).1 hxu
  have hyu' := (isUnit_map_iff (pr.stalkMap y).hom _).1 hyu
  have m1 := (Z.mem_basicOpen (T ν μ) (act y) hz).2 hxu'
  have m2 := (Z.mem_basicOpen (T μ ν) (pr y) hz').2 hyu'
  rw [← hD] at m1 m2
  exact ⟨m1.2, m2.2⟩

/-- Under the hypotheses of `core_aux`, and if the charts cover `V = act⁻¹ = pr⁻¹`, each chart
has the same inverse image under `act` and `pr`. -/
private lemma preimage_eq_aux {Z P : Scheme.{u}} (act pr : P ⟶ Z) [Flat pr]
    {κ : Type*} (V : Z.Opens) (hV : act ⁻¹ᵁ V = pr ⁻¹ᵁ V) (s : κ → Γ(Z, V))
    (Uc : κ → Z.Opens) (hle : ∀ μ, Uc μ ≤ V) (hcov : (⨆ μ, Uc μ) = V)
    (hs : ∀ μ, act.appLE V (act ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_left (s μ) =
      pr.appLE V (act ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_right (s μ))
    (hreg : ∀ μ x (hx : x ∈ Uc μ),
      IsSMulRegular (Z.presheaf.stalk x) (Z.presheaf.germ V x (hle μ hx) (s μ)))
    (T : ∀ μ μ', Γ(Z, Uc μ))
    (hT : ∀ μ μ', T μ μ' * Z.presheaf.map (homOfLE (hle μ)).op (s μ) =
      Z.presheaf.map (homOfLE (hle μ)).op (s μ'))
    (hD : ∀ μ μ', Uc μ ⊓ Uc μ' = Z.basicOpen (T μ μ')) (μ : κ) :
    act ⁻¹ᵁ Uc μ = pr ⁻¹ᵁ Uc μ := by
  ext y
  constructor
  · intro hy
    have hyV : y ∈ pr ⁻¹ᵁ V := hV ▸ (act.preimage_mono (hle μ) hy)
    have hpr : pr y ∈ ⨆ μ, Uc μ := hcov ▸ hyV
    obtain ⟨ν, hν⟩ := TopologicalSpace.Opens.mem_iSup.1 hpr
    exact (core_aux act pr V s Uc hle hs hreg T hT hD ν μ y hy hν).2
  · intro hy
    have hyV : y ∈ act ⁻¹ᵁ V := hV ▸ (pr.preimage_mono (hle μ) hy)
    have hact : act y ∈ ⨆ μ, Uc μ := hcov ▸ hyV
    obtain ⟨ν, hν⟩ := TopologicalSpace.Opens.mem_iSup.1 hact
    exact (core_aux act pr V s Uc hle hs hreg T hT hD μ ν y hν hy).1

/-- A nonzero section of a domain of sections over an affine open has regular germs. -/
private lemma regular_germ {Z : Scheme.{u}} {W : Z.Opens} (hW : IsAffineOpen W)
    [IsDomain Γ(Z, W)] {r : Γ(Z, W)} (hr : r ≠ 0) (x : Z) (hx : x ∈ W) :
    IsSMulRegular (Z.presheaf.stalk x) (Z.presheaf.germ W x hx r) := by
  letI := TopCat.Presheaf.algebra_section_stalk Z.presheaf (⟨x, hx⟩ : W)
  have hloc := hW.isLocalization_stalk ⟨x, hx⟩
  haveI : IsDomain (Z.presheaf.stalk x) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Z.presheaf.stalk x)
      (Ideal.primeCompl_le_nonZeroDivisors (hW.primeIdealOf ⟨x, hx⟩).asIdeal)
  have hinj : Function.Injective (algebraMap Γ(Z, W) (Z.presheaf.stalk x)) :=
    IsLocalization.injective _
      (Ideal.primeCompl_le_nonZeroDivisors (hW.primeIdealOf ⟨x, hx⟩).asIdeal)
  have h0 : Z.presheaf.germ W x hx r ≠ 0 := fun h => hr (hinj (by
    rw [map_zero]; exact h))
  exact mul_right_injective₀ h0

private noncomputable abbrev chGm (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

private noncomputable abbrev chAct {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (X : Over (Spec (.of k))) [ModObj (chGm k M) X] : (chGm k M ⊗ X).left ⟶ X.left :=
  (ModObj.smul (M := chGm k M) (X := X)).left

private noncomputable abbrev chPr {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (X : Over (Spec (.of k))) : (chGm k M ⊗ X).left ⟶ X.left := (snd (chGm k M) X).left

/-- Invariant sections have equal pull-backs along `act` and `pr`. -/
private lemma invariant_aux {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))} [ModObj (chGm k M) X]
    (U : X.left.Opens) {a : Γ(X.left, U)} (ha : a ∈ homogeneousSections (0 : M) X U) :
    (chAct (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U) inf_le_left a =
      (chPr (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U)
        inf_le_right a := by
  have h : (chAct (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U)
        inf_le_left a =
      (chGm k M ⊗ X).left.presheaf.map (homOfLE (le_top :
          chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U ≤ ⊤)).op
        ((fst (chGm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M 0))) *
      (chPr (M := M) X).appLE U (chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U)
        inf_le_right a := ha
  have hc : (AddMonoidAlgebra.of' k M 0) = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  have hc1 : (chGm k M ⊗ X).left.presheaf.map (homOfLE (le_top :
      chAct (M := M) X ⁻¹ᵁ U ⊓ chPr (M := M) X ⁻¹ᵁ U ≤ ⊤)).op
      ((fst (chGm k M) X).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M 0))) = 1 := by
    rw [hc]
    erw [map_one, map_one, map_one]
  rw [hc1, one_mul] at h
  exact h

private lemma appLE_congr_hom_aux {P Q : Scheme.{u}} {f g : P ⟶ Q} (h : f = g) (U : Q.Opens)
    (V : P.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst h
  rfl

/-- Naturality of `appLE` for a commuting square. -/
private lemma nat_aux {P Q Y Z : Scheme.{u}} (κ : Q ⟶ P) (g : P ⟶ Y) (j : Z ⟶ Y) (g' : Q ⟶ Z)
    (hg : κ ≫ g = g' ≫ j) (U : Y.Opens) (O : P.Opens) (OA : Q.Opens) (W : Z.Opens)
    (e1 : O ≤ g ⁻¹ᵁ U) (hle : OA ≤ κ ⁻¹ᵁ O) (e1' : W ≤ j ⁻¹ᵁ U) (e2' : OA ≤ g' ⁻¹ᵁ W) :
    Scheme.Hom.appLE g U O e1 ≫ Scheme.Hom.appLE κ O OA hle =
      Scheme.Hom.appLE j U W e1' ≫ Scheme.Hom.appLE g' W OA e2' := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_hom_aux hg _ _ _ _

/-- The pull-back along a composite, on sections, is the composite of pull-backs. -/
private lemma appLE_comp_apply_aux {X B Z : Scheme.{u}} (π : B ⟶ X) (ν : Z ⟶ B) (U : X.Opens)
    (W : B.Opens) (V : Z.Opens) (hW : W ≤ π ⁻¹ᵁ U) (hV : V ≤ ν ⁻¹ᵁ W)
    (h : V ≤ (ν ≫ π) ⁻¹ᵁ U) (r : Γ(X, U)) :
    (ν ≫ π).appLE U V h r = ν.appLE W V hV (π.appLE U W hW r) := by
  rw [← Scheme.Hom.appLE_comp_appLE ν π U W V hW hV]
  rfl

/-- **The charts of the normalized blow-up are stable.** Let `Spec k[M]` act on an integral
`k`-scheme `X`, let `I` be an ideal sheaf, `U` a `T`-stable affine open and `a μ` nonzero invariant
generators of `I(U)`. Let `b : Z^tor → X` be the normalized blow-up along `I`, with a `T`-action on
`Z^tor` making `b` equivariant, and `U μ = ν⁻¹(D_+(a_μ t))` its charts over `U`. Then
`act⁻¹(U μ) = pr⁻¹(U μ)` and `Γ(Z^tor, U μ)` is the internal direct sum of its homogeneous
sections. -/
@[mmp "lem_tzn1_qt_torific_quotient_charts_stable"]
public theorem normalizedBlowUp_affineCharts_stable {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] [DecidableEq M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] [IsIntegral X.left]
    (I : X.left.IdealSheafData) (U : X.left.affineOpens)
    (hU : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ⁻¹ᵁ U.1 =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ⁻¹ᵁ U.1)
    {κ : Type*} (a : κ → I.ideal U)
    (ha : Ideal.span (Set.range fun μ ↦ (a μ : Γ(X.left, U))) = I.ideal U)
    (ha₀ : ∀ μ, (a μ : Γ(X.left, U)) ≠ 0)
    (hainv : ∀ μ, (a μ : Γ(X.left, U)) ∈ homogeneousSections (0 : M) X U.1)
    (hX : ∀ V : (blowUp I).Opens, IsCompact (V : Set (blowUp I)) →
      (irreducibleComponents V).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp I hX ≫ X.hom))]
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp I hX) rfl : Over.mk (normalizedBlowUp I hX ≫ X.hom) ⟶ X)) :
    let G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    let Xt : Over (Spec (.of k)) := Over.mk (normalizedBlowUp I hX ≫ X.hom)
    -- the charts `U μ = ν⁻¹(D_+(a_μ t))`
    let Uc : κ → Xt.left.Opens := fun μ ↦
      normalization (blowUp I) hX ⁻¹ᵁ (blowUpChartOpen I U (a μ)).1
    ∀ μ, (ModObj.smul (M := G) (X := Xt)).left ⁻¹ᵁ Uc μ = (snd G Xt).left ⁻¹ᵁ Uc μ ∧
      DirectSum.IsInternal (fun χ : M ↦ homogeneousSections χ Xt (Uc μ)) := by
  intro G Xt Uc
  have H := normalizedBlowUp_affineCharts I U a ha ha₀ hX
  obtain ⟨hch, hcov, hne, -, hrat⟩ := H
  have hB := blowUpChartOpen_affineCharts I U a ha
  let bh : Xt ⟶ X := Over.homMk (normalizedBlowUp I hX) rfl
  let b : Xt.left ⟶ X.left := normalizedBlowUp I hX
  have hact : (G ◁ bh).left ≫ (ModObj.smul (M := G) (X := X)).left =
      (ModObj.smul (M := G) (X := Xt)).left ≫ b := by
    have := congrArg Over.Hom.left (IsModHom.smul_hom (A := G) (f := bh))
    rw [Over.comp_left, Over.comp_left] at this
    exact this.symm
  have hpr : (G ◁ bh).left ≫ (snd G X).left = (snd G Xt).left ≫ b := by
    have := congrArg Over.Hom.left (whiskerLeft_snd G bh)
    rw [Over.comp_left, Over.comp_left] at this
    exact this
  haveI hflat : Flat (snd G Xt).left := by
    change Flat (Limits.pullback.snd G.hom Xt.hom)
    have : Flat G.hom := by
      show Flat (Spec.map _)
      rw [Flat.SpecMap_iff]
      have : Module.Flat k (AddMonoidAlgebra k M) := inferInstance
      exact RingHom.flat_algebraMap_iff.2 this
    infer_instance
  let V : Xt.left.Opens := b ⁻¹ᵁ U.1
  have hpre : ∀ (g : (G ⊗ X).left ⟶ X.left) (g' : (G ⊗ Xt).left ⟶ Xt.left),
      (G ◁ bh).left ≫ g = g' ≫ b → (G ◁ bh).left ⁻¹ᵁ (g ⁻¹ᵁ U.1) = g' ⁻¹ᵁ V := fun g g' h => by
    show ((G ◁ bh).left ≫ g) ⁻¹ᵁ U.1 = (g' ≫ b) ⁻¹ᵁ U.1
    rw [h]
  have hV : (ModObj.smul (M := G) (X := Xt)).left ⁻¹ᵁ V = (snd G Xt).left ⁻¹ᵁ V := by
    rw [← hpre _ _ hact, ← hpre _ _ hpr]
    exact congrArg (fun W => (G ◁ bh).left ⁻¹ᵁ W) hU
  let s : κ → Γ(Xt.left, V) := fun μ ↦ b.appLE U.1 V le_rfl (a μ : Γ(X.left, U))
  have hs : ∀ μ, (ModObj.smul (M := G) (X := Xt)).left.appLE V
      ((ModObj.smul (M := G) (X := Xt)).left ⁻¹ᵁ V ⊓ (snd G Xt).left ⁻¹ᵁ V) inf_le_left (s μ) =
      (snd G Xt).left.appLE V
      ((ModObj.smul (M := G) (X := Xt)).left ⁻¹ᵁ V ⊓ (snd G Xt).left ⁻¹ᵁ V) inf_le_right (s μ) := by
    intro μ
    have hleO : (ModObj.smul (M := G) (X := Xt)).left ⁻¹ᵁ V ⊓ (snd G Xt).left ⁻¹ᵁ V ≤
        (G ◁ bh).left ⁻¹ᵁ ((ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ U.1 ⊓
          (snd G X).left ⁻¹ᵁ U.1) := fun y hy => by
      have h1 : y ∈ (G ◁ bh).left ⁻¹ᵁ ((ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ U.1) := by
        rw [hpre _ _ hact]; exact hy.1
      have h2 : y ∈ (G ◁ bh).left ⁻¹ᵁ ((snd G X).left ⁻¹ᵁ U.1) := by
        rw [hpre _ _ hpr]; exact hy.2
      exact ⟨h1, h2⟩
    have e1 := congrArg (fun φ => φ.hom (a μ : Γ(X.left, U)))
      (nat_aux (G ◁ bh).left (ModObj.smul (M := G) (X := X)).left b
        (ModObj.smul (M := G) (X := Xt)).left hact U.1 _ _ V inf_le_left hleO le_rfl inf_le_left)
    have e2 := congrArg (fun φ => φ.hom (a μ : Γ(X.left, U)))
      (nat_aux (G ◁ bh).left (snd G X).left b (snd G Xt).left hpr U.1 _ _ V inf_le_right hleO
        le_rfl inf_le_right)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1 e2
    show _ = _
    rw [← e1, ← e2]
    exact congrArg _ (invariant_aux (M := M) U.1 (hainv μ))
  let ν := normalization (blowUp I) hX
  have hle : ∀ μ, Uc μ ≤ V := fun μ ↦ ν.preimage_mono (blowUpChartOpen_le I U (a μ))
  have hres : ∀ μ μ', Xt.left.presheaf.map (homOfLE (hle μ)).op (s μ') =
      ν.app (blowUpChartOpen I U (a μ)).1 ((blowUpToBase I).appLE U.1
        (blowUpChartOpen I U (a μ)).1 (blowUpChartOpen_le I U (a μ)) (a μ' : Γ(X.left, U))) := by
    intro μ μ'
    have h1 : Xt.left.presheaf.map (homOfLE (hle μ)).op (s μ') =
        b.appLE U.1 (Uc μ) (hle μ) (a μ' : Γ(X.left, U)) := by
      rw [← Scheme.Hom.appLE_map b (le_rfl : V ≤ b ⁻¹ᵁ U.1) (homOfLE (hle μ)).op]
      rfl
    rw [h1]
    exact (appLE_comp_apply_aux (blowUpToBase I) ν U.1 (blowUpChartOpen I U (a μ)).1 (Uc μ)
      (blowUpChartOpen_le I U (a μ)) le_rfl (hle μ) (a μ' : Γ(X.left, U))).trans
      (by rw [Scheme.Hom.app_eq_appLE])
  have hreg : ∀ μ x (hx : x ∈ Uc μ),
      IsSMulRegular (Xt.left.presheaf.stalk x) (Xt.left.presheaf.germ V x (hle μ hx) (s μ)) := by
    intro μ x hx
    haveI := (hch μ).2.1
    have h0 : Xt.left.presheaf.map (homOfLE (hle μ)).op (s μ) ≠ 0 := by
      rw [hres]; exact hne μ
    have := regular_germ (hch μ).1 h0 x hx
    have e : Xt.left.presheaf.germ V x (hle μ hx) (s μ) =
        Xt.left.presheaf.germ (Uc μ) x hx
          (Xt.left.presheaf.map (homOfLE (hle μ)).op (s μ)) :=
      (TopCat.Presheaf.germ_res_apply _ (homOfLE (hle μ)) x hx (s μ)).symm
    rw [e]
    exact this
  have hfrac : ∀ μ μ', ∃ t : Γ(blowUp I, (blowUpChartOpen I U (a μ)).1),
      t * ((blowUpToBase I).appLE U.1 (blowUpChartOpen I U (a μ)).1
        (blowUpChartOpen_le I U (a μ))).hom (a μ : Γ(X.left, U)) =
      ((blowUpToBase I).appLE U.1 (blowUpChartOpen I U (a μ)).1
        (blowUpChartOpen_le I U (a μ))).hom (a μ' : Γ(X.left, U)) :=
    fun μ μ' ↦ (hB.2.2.2.1 μ μ').exists
  choose t ht using hfrac
  let T : ∀ μ μ', Γ(Xt.left, Uc μ) := fun μ μ' ↦
    ν.app (blowUpChartOpen I U (a μ)).1 (t μ μ')
  have hT : ∀ μ μ', T μ μ' * Xt.left.presheaf.map (homOfLE (hle μ)).op (s μ) =
      Xt.left.presheaf.map (homOfLE (hle μ)).op (s μ') := by
    intro μ μ'
    rw [hres μ μ, hres μ μ']
    exact (hrat μ μ' (t μ μ') (ht μ μ')).1
  have hstab : ∀ μ, (ModObj.smul (M := G) (X := Xt)).left ⁻¹ᵁ Uc μ =
      (snd G Xt).left ⁻¹ᵁ Uc μ := fun μ ↦
    preimage_eq_aux (ModObj.smul (M := G) (X := Xt)).left (snd G Xt).left V hV s Uc hle hcov hs
      hreg T hT (fun μ μ' ↦ (hrat μ μ' (t μ μ') (ht μ μ')).2) μ
  exact fun μ ↦ ⟨hstab μ,
    (homogeneousSections_isInternal_basicOpen_of_stable (hch μ).1 (hstab μ)).1.1⟩

end MMP
