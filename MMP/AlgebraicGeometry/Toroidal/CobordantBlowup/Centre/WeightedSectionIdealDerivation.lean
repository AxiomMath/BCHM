module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealQuasiCoherent
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealToric
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartGeneration
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatDescent
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Logarithmic derivatives lower the weight of the sections of a centre

Let `k` be a field of characteristic zero, let `(W, DW, f)` be a log smooth `B`-scheme over an SNC
base `(B, DB)` over `k` (`IsLogSmoothOver`), and let `(K, d)` be a centre on `W`
(`IsToroidalCentre`), with ideals of sections of weight `e` written `J_e = J_e(K, d)`
(`weightedSectionIdeal`). Then logarithmic differential operators of order `≤ i` lower the weight
by at most `i`: for all `i ≥ 0` and `e ∈ ℤ`, `𝒟^{(≤ i)}_{W/B}(J_e) ⊆ J_{e - i}`.

## Main results

* `IsToroidalCentre.logDerivativeIdeal_weightedSectionIdeal_le`:
  `logDerivativeIdeal f DW i (weightedSectionIdeal K d e) ≤ weightedSectionIdeal K d (e - i)`.

## Implementation notes

* `𝒟^{(≤ i)}_{W/B}(J_e)` is `logDerivativeIdeal f DW i J_e`, whose family `F` of allowed
  derivations is left at its default `fun _ ↦ Set.univ`, so that all local logarithmic derivations
  of `W` relative to `B` are used.
* Characteristic zero of `k` is used to describe the logarithmic derivations on an étale toroidal
  chart.
* By `IsLogSmoothOver.logDerivativeIdeal_logDerivativeIdeal` it suffices to treat `i = 1`, and the
  inclusion `𝒟^{(≤ 1)}_{W/B}(J_e) ⊆ J_{e-1}` is checked on stalks. Outside the support of `K` the
  stalk of `J_e(K, d)` is the unit ideal. At a point `x` of the support of `K`, let `φ : U ⟶ W` be
  an étale toroidal chart at `x` (`ToroidalChartOverBase`) adapted to `(K, d)`, with toric monoid
  `Q`, parameters `z_1, …, z_n`, monomial ideal `N₀ ⊆ k[Q]` and projection
  `ρ₀ : U ⟶ 𝔸_Q = Spec k[Q]`, and let `Z = (z_1, …, z_n)` be the ideal of the parameters. Write
  `I 𝒪_U` for the pullback of an ideal sheaf `I` along `φ` or along `ρ₀`. Then
  `ToroidalChartOverBase.comap_weightedSectionIdeal_eq_sum` gives
  `J_e(K, d) 𝒪_U = ∑_{j=0}^{e} J_j(N₀, d) 𝒪_U · Z^{e-j}`, and by
  `ToroidalChartOverBase.exists_derivation_eq_sum_coord_add_sum` every logarithmic derivation on
  `U` is a combination of the coordinate derivations `∂/∂z_l` and of toric derivations, which
  multiply the pullback of each monomial of `k[Q]` by a function on `U`. Each of these derivations
  maps every `J_j(N₀, d) 𝒪_U` into itself and `Z^{a+1}` into `Z^a`, so the pullback of
  `𝒟^{(≤ 1)}_{W/B}(J_e)` to `U` lies in `J_{e-1}(K, d) 𝒪_U`; since `φ` is flat and `x` lies in its
  image, this inclusion on `U` gives the inclusion of the stalks at `x`.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

namespace CbSecDerivAux

/-! ### Ring-level lemmas about additive Leibniz maps -/

section Ring

variable {R : Type*} [CommRing R] (D : R →+ R) (hD : ∀ a b, D (a * b) = a * D b + b * D a)

include hD

private theorem D_mul_mem {I I' L L' : Ideal R} (hI : ∀ x ∈ I, D x ∈ I')
    (hL : ∀ x ∈ L, D x ∈ L') : ∀ x ∈ I * L, D x ∈ I' * L ⊔ I * L' := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [hD]
    refine Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_mul ha (hL b hb)))
      (Ideal.mem_sup_left ?_)
    rw [mul_comm b (D a)]
    exact Ideal.mul_mem_mul (hI a ha) hb
  · rw [map_add]; exact Ideal.add_mem _ hx hy

private theorem D_pow_succ_mem (z : Ideal R) : ∀ m : ℕ, ∀ x ∈ z ^ (m + 1), D x ∈ z ^ m := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    have := D_mul_mem D hD (I := z ^ (m + 1)) (I' := z ^ m) (L := z) (L' := ⊤) ih
      (fun _ _ => trivial) x hx
    have hle : z ^ m * z ⊔ z ^ (m + 1) * ⊤ ≤ z ^ (m + 1) := by
      refine sup_le ?_ ?_
      · rw [← pow_succ]
      · rw [Ideal.mul_top]
    exact hle this

private theorem D_sum_mem (p : ℕ → Ideal R) (z : Ideal R) (hp : ∀ j, ∀ x ∈ p j, D x ∈ p j)
    (hmono : ∀ j, p (j + 1) ≤ p j) (e : ℕ) :
    ∀ x ∈ ∑ j ∈ Finset.range (e + 2), p j * z ^ (e + 1 - j),
      D x ∈ ∑ j ∈ Finset.range (e + 1), p j * z ^ (e - j) := by
  set T := ∑ j ∈ Finset.range (e + 1), p j * z ^ (e - j) with hT
  have hterm : ∀ j ∈ Finset.range (e + 2), ∀ x ∈ p j * z ^ (e + 1 - j), D x ∈ T := by
    intro j hj x hx
    rw [Finset.mem_range] at hj
    rcases Nat.lt_or_ge j (e + 1) with hj' | hj'
    · obtain ⟨m, hm⟩ : ∃ m, e + 1 - j = m + 1 := ⟨e - j, by omega⟩
      rw [hm] at hx
      have h := D_mul_mem D hD (I := p j) (I' := p j) (L := z ^ (m + 1)) (L' := z ^ m)
        (hp j) (D_pow_succ_mem D hD z m) x hx
      have hm' : e - j = m := by omega
      have hle : p j * z ^ (m + 1) ⊔ p j * z ^ m ≤ p j * z ^ (e - j) := by
        rw [hm']
        exact sup_le (Ideal.mul_mono_right (Ideal.pow_le_pow_right (Nat.le_succ m))) le_rfl
      have hmem : p j * z ^ (e - j) ≤ T :=
        Finset.single_le_sum (f := fun j => p j * z ^ (e - j)) (fun _ _ => bot_le)
          (Finset.mem_range.2 hj')
      exact hmem (hle h)
    · have hje : j = e + 1 := by omega
      subst hje
      simp only [Nat.sub_self, pow_zero, mul_one] at hx
      have h1 := hp (e + 1) x hx
      have h2 := hmono e h1
      have hmem : p e * z ^ (e - e) ≤ T :=
        Finset.single_le_sum (f := fun j => p j * z ^ (e - j)) (fun _ _ => bot_le)
          (Finset.mem_range.2 (Nat.lt_succ_self e))
      simp only [Nat.sub_self, pow_zero, mul_one] at hmem
      exact hmem h2
  intro x hx
  have key : ∀ s : Finset ℕ, (∀ j ∈ s, ∀ x ∈ p j * z ^ (e + 1 - j), D x ∈ T) →
      ∀ x ∈ ∑ j ∈ s, p j * z ^ (e + 1 - j), D x ∈ T := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ x hx; simp at hx; subst hx; simp
    | insert a s ha ih =>
      intro h x hx
      rw [Finset.sum_insert ha, Ideal.add_eq_sup, Submodule.mem_sup] at hx
      obtain ⟨y, hy, w, hw, rfl⟩ := hx
      rw [map_add]
      exact Ideal.add_mem _ (h a (Finset.mem_insert_self _ _) y hy)
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) w hw)
  exact key _ hterm x hx

end Ring

/-! ### Sheaf-level utilities -/

private theorem ideal_finset_sum {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (A : X.affineOpens) :
    (∑ i ∈ s, I i).ideal A = ∑ i ∈ s, (I i).ideal A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact congrFun (Scheme.IdealSheafData.ideal_bot (X := X)) A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    show (I a ⊔ ∑ i ∈ s, I i).ideal A = _
    rw [Scheme.IdealSheafData.ideal_sup]
    rfl

private theorem logDerivativeIdeal_mono_ideal {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (a : ℕ) {I I' : W.IdealSheafData} (h : I ≤ I') :
    logDerivativeIdeal f DW a I ≤ logDerivativeIdeal f DW a I' := by
  unfold logDerivativeIdeal
  refine sInf_le_sInf fun J hJ W₀ l hl hδ V g hg => hJ W₀ l hl hδ V g ?_
  exact (Scheme.IdealSheafData.le_def.1 (Scheme.IdealSheafData.comap_mono W₀.ι h) V) hg

/-- Flat pullback reflects inclusion of stalks at a point. -/
private theorem stalk_le_of_comap_le {X Y : Scheme.{u}} (h : Y ⟶ X) [Flat h] (y : Y)
    {I J : X.IdealSheafData} (hIJ : I.comap h ≤ J.comap h) :
    IdealSheafData.stalk I (h y) ≤ IdealSheafData.stalk J (h y) := by
  have hy : IdealSheafData.stalk (I.comap h) y ≤ IdealSheafData.stalk (J.comap h) y :=
    iSup₂_mono fun U _ => Ideal.map_mono (hIJ U)
  rw [IdealSheafData.stalk_comap, IdealSheafData.stalk_comap] at hy
  algebraize [(h.stalkMap y).hom]
  have : Module.FaithfullyFlat (X.presheaf.stalk (h y)) (Y.presheaf.stalk y) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap h y) (h.toLRSHom.prop y)
  have hc := Ideal.comap_mono (f := algebraMap (X.presheaf.stalk (h y)) (Y.presheaf.stalk y)) hy
  have e := fun K : Ideal (X.presheaf.stalk (h y)) =>
    Ideal.comap_map_eq_self_of_faithfullyFlat (B := Y.presheaf.stalk y) K
  rwa [← RingHom.algebraMap_toAlgebra (h.stalkMap y).hom, e, e] at hc

private theorem ideal_weighted_eq_top {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) (e : ℤ) (U : X.affineOpens) (h : K.ideal U ^ e.toNat = ⊤) :
    (weightedSectionIdeal K d e).ideal U = ⊤ := by
  obtain ⟨hid, -⟩ := coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : Γ(X, U)) ∈ ((weightedSectionIdeal K d e).ideal U : Set Γ(X, U)) := by
    rw [hid e U]
    refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, by simp, fun i => ?_⟩
    have : (K ^ e.toNat).ideal U = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      exact h
    rw [this, Ideal.top_pow]; trivial
  exact h1

private theorem weighted_eq_top_of_nonpos {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) (e : ℤ) (he : e ≤ 0) : weightedSectionIdeal K d e = ⊤ := by
  rw [eq_top_iff, Scheme.IdealSheafData.le_def]
  intro U
  have : e.toNat = 0 := by omega
  rw [Scheme.IdealSheafData.ideal_top, ideal_weighted_eq_top K hd e U (by rw [this]; simp)]
  exact le_top

/-! ### Derivations of the structure sheaf -/

/-- A derivation of `𝒪_X`, viewed as an additive map on the ring of sections over `Y`. -/
private def dRhom {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (Y : (X.Opens)ᵒᵖ) :
    X.presheaf.obj Y →+ X.presheaf.obj Y := D.d (X := Y)

private theorem dRhom_mul {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (Y : (X.Opens)ᵒᵖ)
    (a b : X.presheaf.obj Y) : dRhom D Y (a * b) = a * dRhom D Y b + b * dRhom D Y a :=
  D.d_mul a b

private theorem derivation_mem_comap_ideal {U T S : Scheme.{u}} [IsAffine T] {g : U ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c) (ρ : U ⟶ T)
    (N : T.IdealSheafData) (G : Set Γ(T, ⊤))
    (hN : N.ideal ⟨⊤, isAffineOpen_top T⟩ = Ideal.span G)
    (hD : ∀ s ∈ G, ∃ a : Γ(U, ⊤), dRhom D (op ⊤) (ρ.appTop s) = a * ρ.appTop s)
    (A : U.affineOpens) (y : Γ(U, A.1)) (hy : y ∈ (N.comap ρ).ideal A) :
    dRhom D (op A.1) y ∈ (N.comap ρ).ideal A := by
  rw [Stacks.IdealSheaf.ideal_comap_appLE N ρ ⟨⊤, isAffineOpen_top T⟩ A le_top, hN,
    Ideal.map_span] at hy ⊢
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨a, ha⟩ := hD s hs
    have h1 : (ρ.appLE ⊤ A.1 le_top).hom s =
        U.presheaf.map (homOfLE le_top : A.1 ⟶ ⊤).op (ρ.appTop s) := rfl
    rw [h1]
    have h2 : dRhom D (op A.1) (U.presheaf.map (homOfLE le_top : A.1 ⟶ ⊤).op (ρ.appTop s)) =
        U.presheaf.map (homOfLE le_top : A.1 ⟶ ⊤).op (dRhom D (op ⊤) (ρ.appTop s)) :=
      D.d_map (X := op ⊤) (Y := op A.1) (homOfLE le_top).op (ρ.appTop s)
    rw [h2, ha, map_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, hs, ?_⟩)
    rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [smul_eq_mul, dRhom_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hxm)

private theorem derivation_maps_sum {U T S : Scheme.{u}} [IsAffine T] {g : U ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c) (ρ : U ⟶ T)
    (N : T.IdealSheafData) (d : ℕ) (Z : U.IdealSheafData)
    (hG : ∀ j : ℕ, ∃ G : Set Γ(T, ⊤),
      (weightedSectionIdeal N d j).ideal ⟨⊤, isAffineOpen_top T⟩ = Ideal.span G ∧
        ∀ s ∈ G, ∃ a : Γ(U, ⊤), dRhom D (op ⊤) (ρ.appTop s) = a * ρ.appTop s)
    (m : ℕ) (A : U.affineOpens) (y : Γ(U, A.1))
    (hy : y ∈ (∑ j ∈ Finset.range (m + 2),
      (weightedSectionIdeal N d j).comap ρ * Z ^ (m + 1 - j)).ideal A) :
    dRhom D (op A.1) y ∈ (∑ j ∈ Finset.range (m + 1),
      (weightedSectionIdeal N d j).comap ρ * Z ^ (m - j)).ideal A := by
  rw [ideal_finset_sum] at hy ⊢
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_pow,
    Pi.pow_apply] at hy ⊢
  refine D_sum_mem (dRhom D (op A.1)) (dRhom_mul D (op A.1))
    (fun j => ((weightedSectionIdeal N d j).comap ρ).ideal A) (Z.ideal A) ?_ ?_ m y hy
  · intro j x hx
    obtain ⟨G, hG1, hG2⟩ := hG j
    exact derivation_mem_comap_ideal D ρ _ G hG1 hG2 A x hx
  · intro j
    refine Scheme.IdealSheafData.le_def.1 (Scheme.IdealSheafData.comap_mono ρ ?_) A
    exact (weightedSectionIdeal_mul_le_and_antitone N d).2 (by push_cast; omega)

private theorem monomial_generators {k Q : Type u} [Field k] [AddCommMonoid Q] [IsCancelAdd Q]
    [IsAddTorsionFree Q] {r : ℕ} (q : Fin r → Q) {d : ℕ} (hd : 0 < d) (j : ℤ) :
    ∃ P : Set Q, (weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
        fun j ↦ (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.single (q j) 1)))) d j).ideal
        ⟨⊤, isAffineOpen_top (Spec (.of (AddMonoidAlgebra k Q)))⟩ =
      Ideal.span ((fun p ↦ (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q p)) '' P) := by
  obtain ⟨P, hP⟩ := exists_weightedSectionIdeal_ofIdealTop_span_of'_eq (k := k) (Set.range q) hd j
  refine ⟨P, ?_⟩
  have hN : (Ideal.span (Set.range fun j ↦ (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.single (q j) 1))) =
      (Ideal.span (AddMonoidAlgebra.of' k Q '' Set.range q)).map
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom := by
    rw [Ideal.map_span]
    congr 1
    ext z
    simp [AddMonoidAlgebra.of'_apply]
  rw [hN, hP, Ideal.map_span, Set.image_image]

private theorem finite_addMonoidHom {G : Type*} [AddCommGroup G] [AddGroup.FG G] (k : Type*)
    [Field k] : Module.Finite k (G →+ k) := by
  obtain ⟨S, hS, hfin⟩ := AddGroup.fg_iff.1 ‹AddGroup.FG G›
  haveI := hfin.fintype
  let L : (G →+ k) →ₗ[k] (S → k) :=
    { toFun := fun φ s => φ s
      map_add' := fun φ ψ => by ext s; rfl
      map_smul' := fun c φ => by ext s; rfl }
  have hL : Function.Injective L := by
    intro φ ψ h
    have hle : AddSubgroup.closure S ≤ AddMonoidHom.eqLocus φ ψ :=
      (AddSubgroup.closure_le _).2 fun s hs => congrFun h ⟨s, hs⟩
    ext x
    exact hle (by rw [hS]; trivial)
  exact Module.Finite.of_injective L hL

/-- If a derivation of `𝒪_X` maps `I` into `I'` on all affine opens of `X`, and `δ` is a
combination of such derivations on an open `U₀` of `X`, then `δ` maps `I|_{U₀}` into `I'|_{U₀}`. -/
private theorem mem_of_generation {S X : Scheme.{u}} {g : X ⟶ S} {ι κ : Type*} [Fintype ι]
    [Fintype κ] (I I' : X.IdealSheafData)
    (dz : ι → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (dℓ : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (hz : ∀ j, ∀ A : X.affineOpens, ∀ y ∈ I.ideal A, dRhom (dz j) (op A.1) y ∈ I'.ideal A)
    (hℓ : ∀ i, ∀ A : X.affineOpens, ∀ y ∈ I.ideal A, dRhom (dℓ i) (op A.1) y ∈ I'.ideal A)
    (U₀ : X.Opens) (δ : (PresheafOfModulesOfCommRing.unit U₀.toScheme.presheaf).Derivation
      (U₀.ι ≫ g).c) (a : ι → Γ(U₀.toScheme, ⊤)) (e : κ → Γ(U₀.toScheme, ⊤))
    (hform : ∀ (V : U₀.toScheme.Opens) (s : Γ(U₀.toScheme, V)),
      dRhom δ (op V) s =
        ∑ j, U₀.toScheme.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (a j) *
          (U₀.ι.appIso V).hom (dRhom (dz j) (op (U₀.ι ''ᵁ V)) ((U₀.ι.appIso V).inv s)) +
        ∑ i, U₀.toScheme.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (e i) *
          (U₀.ι.appIso V).hom (dRhom (dℓ i) (op (U₀.ι ''ᵁ V)) ((U₀.ι.appIso V).inv s)))
    (V : U₀.toScheme.affineOpens) (s : Γ(U₀.toScheme, V.1)) (hs : s ∈ (I.comap U₀.ι).ideal V) :
    dRhom δ (op V.1) s ∈ (I'.comap U₀.ι).ideal V := by
  have hA : IsAffineOpen (U₀.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion _
  have key : ∀ t : Γ(X, U₀.ι ''ᵁ V.1), t ∈ I'.ideal ⟨U₀.ι ''ᵁ V.1, hA⟩ →
      (U₀.ι.appIso V.1).hom t ∈ (I'.comap U₀.ι).ideal V := by
    intro t ht
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
    erw [Iso.hom_inv_id_apply]
    exact ht
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap] at hs
  rw [hform V.1 s]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun j _ => ?_) (Ideal.sum_mem _ fun i _ => ?_)
  · exact Ideal.mul_mem_left _ _ (key _ (hz j ⟨U₀.ι ''ᵁ V.1, hA⟩ _ hs))
  · exact Ideal.mul_mem_left _ _ (key _ (hℓ i ⟨U₀.ι ''ᵁ V.1, hA⟩ _ hs))

/-! ### The chart -/

section Chart

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- The projection `U ⟶ 𝔸_Q` of a toroidal chart. -/
private noncomputable def rho0 {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    c.U ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
  c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
          Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))

private theorem chart_maps {w : W} (c : ToroidalChartOverBase sB DB f DW w) (K : W.IdealSheafData)
    {d : ℕ} (hd : 0 < d) {r : ℕ} (q : Fin r → c.Q) (Z : c.U.IdealSheafData) (m : ℕ)
    (hE1 : (weightedSectionIdeal K d ((m + 1 : ℕ) : ℤ)).comap c.φ =
      ∑ j ∈ Finset.range (m + 2),
        (weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun j ↦
          (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.single (q j) 1)))) d j).comap (rho0 c) * Z ^ (m + 1 - j))
    (hE0 : (weightedSectionIdeal K d (m : ℤ)).comap c.φ =
      ∑ j ∈ Finset.range (m + 1),
        (weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun j ↦
          (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.single (q j) 1)))) d j).comap (rho0 c) * Z ^ (m - j))
    (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (hD : ∀ p : c.Q, ∃ a : Γ(c.U, ⊤), dRhom D (op ⊤) ((rho0 c).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q p))) =
        a * (rho0 c).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q p)))
    (A : c.U.affineOpens) (y : Γ(c.U, A.1))
    (hy : y ∈ ((weightedSectionIdeal K d ((m + 1 : ℕ) : ℤ)).comap c.φ).ideal A) :
    dRhom D (op A.1) y ∈ ((weightedSectionIdeal K d (m : ℤ)).comap c.φ).ideal A := by
  rw [hE1] at hy
  rw [hE0]
  refine derivation_maps_sum D (rho0 c) _ d Z (fun j => ?_) m A y hy
  obtain ⟨P, hP⟩ := monomial_generators (k := k) q hd (j : ℤ)
  refine ⟨_, hP, ?_⟩
  rintro _ ⟨p, -, rfl⟩
  exact hD p

/-- The inverse image of a reduced closed subscheme under a smooth morphism is reduced, so its
radical is itself. -/
private theorem radical_comap_eq' {X Y : Scheme.{u}} {DW : Y.IdealSheafData}
    (hred : IsReduced DW.subscheme) (g : X ⟶ Y) [Smooth g] :
    (DW.comap g).radical = DW.comap g := by
  obtain ⟨T, e⟩ : ∃ T, DW = Scheme.IdealSheafData.vanishingIdeal T :=
    ⟨_, Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme DW _ rfl⟩
  subst e
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth g T
    ⟨g.base ⁻¹' (T : Set Y), T.isClosed.preimage g.continuous⟩ rfl]
  exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl

/-- In a chart adapted to `(K, d)`, the pullback of `𝒟^{(≤ 1)}(J_{m+1})` lies in the pullback of
`J_m`. -/
private theorem chart_core [CharZero k] (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData}
    {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {x : W} (hx : x ∈ K.support) (m : ℕ) :
    ∃ c : ToroidalChartOverBase sB DB f DW x,
      (logDerivativeIdeal f DW 1 (weightedSectionIdeal K d ((m + 1 : ℕ) : ℤ))).comap c.φ ≤
        (weightedSectionIdeal K d (m : ℤ)).comap c.φ := by
  obtain ⟨c, n, hn, r, q, hq, hc⟩ := hK.exists_adapted x hx
  refine ⟨c, ?_⟩
  haveI := c.etale_φ
  have hd := hK.pos
  rw [← IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth hW c.φ _ 1,
    radical_comap_eq' hW.isReduced c.φ]
  have hE1 := c.comap_weightedSectionIdeal_eq_sum K hd n q hc (m + 1)
  have hE0 := c.comap_weightedSectionIdeal_eq_sum K hd n q hc m
  have hb := c.exists_basis_pullback_logDerivations
  dsimp only at hb
  obtain ⟨-, -, dz, dℓ, h1, h2, h3, h4, -, -, -⟩ := hb
  haveI : AddGroup.FG (Algebra.GrothendieckAddGroup c.Q) :=
    AddGroup.fg_iff_addMonoid_fg.2 inferInstance
  haveI : Module.Finite k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k) :=
    finite_addMonoidHom k
  let b := Module.Free.chooseBasis k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
  have gen := c.exists_derivation_eq_sum_coord_add_sum
    (ι := Module.Free.ChooseBasisIndex k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k))
  dsimp only at gen
  have hgen := gen b dz (fun i => dℓ (b i)) h1 h2 (fun i q => h3 (b i) q) (fun i j => h4 (b i) j)
  have hmaps := chart_maps c K hd q _ m hE1 hE0
  have hanti : weightedSectionIdeal K d ((m + 1 : ℕ) : ℤ) ≤ weightedSectionIdeal K d (m : ℤ) :=
    (weightedSectionIdeal_mul_le_and_antitone K d).2 (by push_cast; omega)
  have hz : ∀ j, ∀ A : c.U.affineOpens, ∀ y ∈ ((weightedSectionIdeal K d
      ((m + 1 : ℕ) : ℤ)).comap c.φ).ideal A,
      dRhom (dz j) (op A.1) y ∈ ((weightedSectionIdeal K d (m : ℤ)).comap c.φ).ideal A :=
    fun j A y hy => hmaps (dz j) (fun p => ⟨0, by rw [zero_mul]; exact h2 j p⟩) A y hy
  have hℓ : ∀ i, ∀ A : c.U.affineOpens, ∀ y ∈ ((weightedSectionIdeal K d
      ((m + 1 : ℕ) : ℤ)).comap c.φ).ideal A,
      dRhom (dℓ (b i)) (op A.1) y ∈ ((weightedSectionIdeal K d (m : ℤ)).comap c.φ).ideal A :=
    fun i A y hy => hmaps (dℓ (b i)) (fun p => ⟨_, h3 (b i) p⟩) A y hy
  unfold logDerivativeIdeal
  refine sInf_le ?_
  intro U₀ l hl hlog V s hs
  rcases l with _ | ⟨δ, _ | ⟨δ', l'⟩⟩
  · change s ∈ _
    exact (Scheme.IdealSheafData.le_def.1 (Scheme.IdealSheafData.comap_mono U₀.ι
      (Scheme.IdealSheafData.comap_mono c.φ hanti)) V) hs
  · change δ.d (X := op V.1) s ∈ _
    have hδ : ∀ V : U₀.toScheme.affineOpens, ∀ a ∈ (DW.comap (U₀.ι ≫ c.φ)).ideal V,
        δ.d (X := op V.1) a ∈ (DW.comap (U₀.ι ≫ c.φ)).ideal V := by
      intro V a ha
      rw [Scheme.IdealSheafData.comap_comp] at ha ⊢
      exact (hlog δ (List.mem_singleton_self δ)).2 V a ha
    obtain ⟨e, he⟩ := hgen U₀ δ hδ
    exact mem_of_generation _ _ dz (fun i => dℓ (b i)) hz hℓ U₀ δ _ e he V s hs
  · exfalso
    simp only [List.length_cons] at hl
    omega

end Chart

/-! ### Points outside the support, and the case `i = 1` -/

private theorem ideal_eq_top_of_le_compl {Z : Scheme.{u}} (K : Z.IdealSheafData)
    (U : Z.affineOpens) (hU : (U : Z.Opens) ≤ K.support.compl) : K.ideal U = ⊤ := by
  have h1 := Scheme.IdealSheafData.coe_support_inter K U
  have h2 : (K.support : Set Z) ∩ (U : Set Z) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    exact hU hx2 hx1
  have h3 : Z.zeroLocus (U := U.1) (K.ideal U : Set Γ(Z, U.1)) ∩ (U : Set Z) = ∅ := by
    rw [← h1, h2]
  have h4 := U.2.fromSpec_image_zeroLocus (K.ideal U : Set Γ(Z, U.1))
  rw [h3] at h4
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 (Set.image_eq_empty.1 h4)

private theorem notMem_support_of_ideal_eq_top {Z : Scheme.{u}} (K : Z.IdealSheafData)
    (U : Z.affineOpens) (hU : K.ideal U = ⊤) {x : Z} (hx : x ∈ U.1) : x ∉ K.support := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, hU]
  intro h
  have : ((⊤ : Ideal Γ(Z, U.1)) : Set Γ(Z, U.1)) = Set.univ := rfl
  rw [this, Scheme.zeroLocus_univ] at h
  exact h hx

private theorem stalk_eq_top_iff_notMem_support' {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  have : IdealSheafData.stalk I x = I.stalkIdeal x := by
    unfold IdealSheafData.stalk Scheme.IdealSheafData.stalkIdeal
    rw [iSup_subtype']
    rfl
  rw [this, I.stalkIdeal_eq_top_iff]

/-- At a point outside the support of `K`, the stalk of `J_e(K, d)` is the unit ideal. -/
private theorem stalk_weighted_eq_top {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) (e : ℤ) {x : X} (hx : x ∉ K.support) :
    IdealSheafData.stalk (weightedSectionIdeal K d e) x = ⊤ := by
  obtain ⟨Y, hY, hxY, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x)
    (U := K.support.compl) hx
  rw [stalk_eq_top_iff_notMem_support']
  refine notMem_support_of_ideal_eq_top _ ⟨Y, hY⟩ ?_ hxY
  refine ideal_weighted_eq_top K hd e ⟨Y, hY⟩ ?_
  rw [ideal_eq_top_of_le_compl K ⟨Y, hY⟩ hsub, Ideal.top_pow]

/-- The case `i = 1`: `𝒟^{(≤ 1)}(J_e) ⊆ J_{e-1}`. -/
private theorem core_one {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) (e : ℤ) :
    logDerivativeIdeal f DW 1 (weightedSectionIdeal K d e) ≤ weightedSectionIdeal K d (e - 1) := by
  have hd := hK.pos
  by_cases he : e - 1 ≤ 0
  · rw [weighted_eq_top_of_nonpos K hd _ he]
    exact le_top
  obtain ⟨m, hm⟩ : ∃ m : ℕ, e - 1 = m := ⟨(e - 1).toNat, by omega⟩
  have hem : e = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [hm, hem]
  refine IdealSheafData.le_of_stalk_le _ _ fun x => ?_
  by_cases hx : x ∈ K.support
  · obtain ⟨c, hc⟩ := chart_core hW hK hx m
    obtain ⟨y, hy⟩ := c.mem_range
    haveI := c.etale_φ
    have key := stalk_le_of_comap_le c.φ y hc
    have hy' : c.φ y = x := hy
    rw [hy'] at key
    exact key
  · rw [stalk_weighted_eq_top K hd _ hx]
    exact le_top

/-- The case `i = 0`. -/
private theorem logDerivativeIdeal_zero_le' {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (I : W.IdealSheafData) : logDerivativeIdeal f DW 0 I ≤ I := by
  unfold logDerivativeIdeal
  refine sInf_le ?_
  intro W₀ l hl _ V s hs
  have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
  subst this
  exact hs

end CbSecDerivAux

/-- **Derivatives lower the weight.** If `(K, d)` is a centre on a log smooth `B`-scheme
`(W, DW, f)` over a field of characteristic zero, then for all `i ≥ 0` and `e ∈ ℤ` the derivative
ideal `𝒟^{(≤ i)}_{W/B}(J_e(K, d))` is contained in `J_{e - i}(K, d)`. -/
@[mmp "lem_tzn1_cb_sections_derivations"]
public theorem IsToroidalCentre.logDerivativeIdeal_weightedSectionIdeal_le {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) (i : ℕ) (e : ℤ) :
    logDerivativeIdeal f DW i (weightedSectionIdeal K d e) ≤
      weightedSectionIdeal K d (e - i) := by
  induction i with
  | zero =>
    simpa using CbSecDerivAux.logDerivativeIdeal_zero_le' f DW (weightedSectionIdeal K d e)
  | succ i ih =>
    rw [← IsLogSmoothOver.logDerivativeIdeal_logDerivativeIdeal hW (weightedSectionIdeal K d e) i 1]
    have h1 := CbSecDerivAux.logDerivativeIdeal_mono_ideal f DW 1 ih
    have h2 := CbSecDerivAux.core_one hW hK (e - i)
    have h3 : e - ((i + 1 : ℕ) : ℤ) = e - i - 1 := by push_cast; ring
    rw [h3]
    exact h1.trans h2

end MMP
