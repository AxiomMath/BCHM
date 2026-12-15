module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Chart.Rank
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
import all MMP.AlgebraicGeometry.Toroidal.Chart.Rank

/-!
# The relative logarithmic dimension is the fibre rank of the log derivations

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over a base lying over a field
`k` of characteristic zero, `w ∈ W` and `c` a toroidal chart at `w` (`ToroidalChartOverBase`).
Then the relative logarithmic dimension of `c` (`ToroidalChartOverBase.relativeLogDimension`) is
the dimension of the fibre `𝒟_{W/B,w} ⊗_{𝒪_{W,w}} κ(w)` of the sheaf of logarithmic derivations
relative to `B`. Since the fibre does not involve the chart, all toroidal charts at `w` have the
same relative logarithmic dimension.

## Main results

* `ToroidalChartOverBase.relativeLogDimension_eq_finrank_logDerivations`: the relative
  logarithmic dimension of a toroidal chart at `w` is `dim_{κ(w)} κ(w) ⊗_A 𝒟_{W/B}(Spec A)` for
  every affine open `Spec A ∋ w`.

## Implementation notes

* The sections of `𝒟_{W/B}` over an affine open `Spec A ⊆ W` are recorded as the `A`-span of the
  derivations of `A = Γ(W, Spec A)` induced on global sections, through `Scheme.Opens.topIso`, by
  the logarithmic derivations (`IsLogDerivation`) of the open subscheme `Spec A`.
* The sheaf `𝒟_{W/B}` is quasi-coherent: it is the kernel of the map of quasi-coherent sheaves
  `Hom(Ω_{W/B}, 𝒪_W) → Hom(ℐ_{D_W}, 𝒪_W / ℐ_{D_W})`, `δ ↦ (j ↦ δ(j) mod ℐ_{D_W})`, with `Ω_{W/B}`
  of finite presentation. So for every affine open `Spec A ∋ w` one has
  `𝒟_{W/B,w} = 𝒟_{W/B}(Spec A)_{𝔭_w}` and the fibre is `κ(w) ⊗_A 𝒟_{W/B}(Spec A)`, where `A → κ(w)`
  is `Scheme.evaluation`. Accordingly,
  `ToroidalChartOverBase.relativeLogDimension_eq_finrank_logDerivations` is stated for every such
  affine open.
* Abramovich, Temkin and Włodarczyk work over `ℂ`. Characteristic zero is needed: over a field
  of characteristic `p`, the chart `k[s] → k[t]`, `s ↦ tᵖ` (`Q = ℕ`, `θ(1) = p`, `m = 0`) has
  relative logarithmic dimension `0`, while `t d/dt` kills `s = tᵖ` and preserves `(t)`, so the
  logarithmic derivations relative to `k[s]` form a free `k[t]`-module of rank `1`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

universe u

namespace MMP

open AffLocAux Helpers_lem_tzn1_mk_derivative_ideal_coherent

private noncomputable def extDer {S T : Type*} [CommRing S] [CommRing T] (α : S →+* T)
    (hα : α.Etale) (d : Derivation ℤ S S) : Derivation ℤ T T :=
  (Helpers_lem_tzn1_etale_derivations.exists_derivation_of_etale α hα d).choose

private lemma extDer_apply {S T : Type*} [CommRing S] [CommRing T] (α : S →+* T)
    (hα : α.Etale) (d : Derivation ℤ S S) (a : S) : extDer α hα d (α a) = α (d a) :=
  (Helpers_lem_tzn1_etale_derivations.exists_derivation_of_etale α hα d).choose_spec a

private lemma extDer_eq {S T : Type*} [CommRing S] [CommRing T] (α : S →+* T)
    (hα : α.Etale) (d : Derivation ℤ S S) (D : Derivation ℤ T T)
    (h : ∀ a, D (α a) = α (d a)) : D = extDer α hα d :=
  Helpers_lem_tzn1_etale_derivations.derivation_eq_of_etale α hα _ _
    (fun a => by rw [h, extDer_apply])

private lemma bo_res' {W : Scheme.{u}} {V A : W.Opens} (hle : A ≤ V) (h : Γ(W, V)) :
    W.basicOpen (rs hle h) = A ⊓ W.basicOpen h := W.basicOpen_res h (homOfLE hle).op

/-- Uniform torsion bound on an arbitrary affine open. -/
private theorem exists_pow_killed {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {V : W.Opens} (hV : IsAffineOpen V) (h : Γ(W, V)) (ε : FD f V) (hε : LogFD DW ε)
    (hz : ∀ (X : W.Opens) (hXh : X ≤ W.basicOpen h) (a : Γ(W, X)),
        ε.d X (hXh.trans (W.basicOpen_le h)) a = 0) :
    ∃ m : ℕ, ∀ (X : W.Opens) (hX : X ≤ V) (a : Γ(W, X)), rs hX h ^ m * ε.d X hX a = 0 := by
  obtain ⟨ι, hι, g, R, hcover, hgR⟩ := exists_cover (f := f) hV
  haveI := Fintype.ofFinite ι
  let A : ι → W.Opens := fun i => W.basicOpen (g i)
  have hAV : ∀ i, A i ≤ V := fun i => W.basicOpen_le (g i)
  have hloc : ∀ i, ∃ m : ℕ, ∀ (X : W.Opens) (hX : X ≤ A i) (a : Γ(W, X)),
      rs (hX.trans (hAV i)) h ^ m * ε.d X (hX.trans (hAV i)) a = 0 := by
    intro i
    let Ai : W.affineOpens := ⟨A i, hV.basicOpen (g i)⟩
    let hh : Γ(W, Ai.1) := rs (hAV i) h
    have hle : W.basicOpen hh ≤ W.basicOpen h := by
      show W.basicOpen (rs (hAV i) h) ≤ _
      rw [bo_res']; exact inf_le_right
    obtain ⟨m, hm⟩ := (local_dep hW (R i) Ai (hgR i) hh).2 (ε.restrict (hAV i))
      (logFD_restrict hε _) (fun X hXh a => hz X (hXh.trans hle) a)
    refine ⟨m, fun X hX a => ?_⟩
    have := hm X hX a
    have e : rs hX hh = rs (hX.trans (hAV i)) h := rs_comp _ _ h
    rwa [e] at this
  choose m hm using hloc
  refine ⟨Finset.univ.sup m, fun X hX a => ?_⟩
  apply Helpers_lem_tzn1_etale_derivations.ext_of_local
  intro x hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcover (hX hx))
  refine ⟨X ⊓ A i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  have hm' := hm i (X ⊓ A i) inf_le_right (rs inf_le_left a)
  have hmM : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
  have e1 : rs (inf_le_left : X ⊓ A i ≤ X) (rs hX h ^ Finset.univ.sup m * ε.d X hX a) =
      rs (inf_le_right.trans (hAV i)) h ^ Finset.univ.sup m *
        ε.d (X ⊓ A i) (inf_le_right.trans (hAV i)) (rs inf_le_left a) := by
    rw [map_mul, map_pow, rs_comp, ε.res hX inf_le_left a]
  rw [e1]
  have : rs (inf_le_right.trans (hAV i)) h ^ Finset.univ.sup m *
        ε.d (X ⊓ A i) (inf_le_right.trans (hAV i)) (rs inf_le_left a) = 0 := by
    rw [← Nat.sub_add_cancel hmM, pow_add, mul_assoc, hm', mul_zero]
  rw [this, map_zero]

private theorem finrank_core {S S' K K' : Type*} [CommRing S] [CommRing S'] [Field K] [Field K']
    [Algebra S S'] [Algebra S K] [Algebra S' K'] [Algebra K K'] [Algebra S K']
    [IsScalarTower S S' K'] [IsScalarTower S K K']
    {M : Type*} [AddCommGroup M] [Module S M] {N : Type*} [AddCommGroup N] [Module S' N]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι S' N) (e : S' ⊗[S] M ≃ₗ[S'] N) :
    Module.finrank K (K ⊗[S] M) = Fintype.card ι := by
  have h1 : Module.finrank K' (K' ⊗[S'] N) = Fintype.card ι :=
    Module.finrank_eq_card_basis (b.baseChange K')
  let e1 : K' ⊗[S'] N ≃ₗ[K'] K' ⊗[S] M :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K' K') e.symm) ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange S S' K' K' M)
  let e2 : K' ⊗[S] M ≃ₗ[K'] K' ⊗[K] (K ⊗[S] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S K K' K' M).symm
  have h2 := Module.finrank_baseChange (R := K') (S := K) (M' := K ⊗[S] M)
  rw [← h1, e1.finrank_eq, e2.finrank_eq, h2]

private lemma finiteDimensional_addMonoidHom_quotient {A : Type*} [AddCommGroup A]
    [Module.Free ℤ A] [Module.Finite ℤ A] (S : AddSubgroup A) (K : Type*) [Field K] :
    FiniteDimensional K ((A ⧸ S) →+ K) := by
  classical
  let b := Module.Free.chooseBasis ℤ A
  let L : ((A ⧸ S) →+ K) →ₗ[K] (Module.Free.ChooseBasisIndex ℤ A → K) :=
    { toFun := fun φ i => φ (QuotientAddGroup.mk (b i))
      map_add' := fun φ ψ => by ext i; rfl
      map_smul' := fun c φ => by ext i; rfl }
  have hLinj : Function.Injective L := by
    intro φ ψ h
    refine QuotientAddGroup.addMonoidHom_ext S ?_
    have := b.ext (f₁ := (φ.comp (QuotientAddGroup.mk' S)).toIntLinearMap)
      (f₂ := (ψ.comp (QuotientAddGroup.mk' S)).toIntLinearMap) (fun i => congrFun h i)
    ext x
    exact DFunLike.congr_fun this x
  exact Module.Finite.of_injective L hLinj

/-- Over an affine open lying over an affine open of the base, the boundary of an étale
`U`-scheme has the same ideal as its radical. -/
private lemma radical_comap_ideal_eq {k : Type u} [Field k] {B W U : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (φ : U ⟶ W) [Etale φ] (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) (X : U.affineOpens) (hX : X.1 ≤ φ ⁻¹ᵁ A.1) :
    ((DW.comap φ).radical).ideal X = (DW.comap φ).ideal X := by
  obtain ⟨hNoeth, -⟩ := LogDerEtaleAux.finiteness hW R A hA
  haveI : IsNoetherianRing Γ(W, A.1) := hNoeth
  letI : Algebra Γ(W, A.1) Γ(U, X.1) := (φ.appLE A.1 X.1 hX).hom.toAlgebra
  haveI : Algebra.Etale Γ(W, A.1) Γ(U, X.1) :=
    RingHom.Etale.toAlgebra
      (HasRingHomProperty.appLE @Etale φ inferInstance ⟨A.1, A.2⟩ ⟨X.1, X.2⟩ hX)
  have hJrad : (DW.ideal A).IsRadical :=
    LogDerEtaleAux.isRadical_ideal_of_isReduced DW hW.isReduced A
  rw [Scheme.IdealSheafData.radical_ideal, Stacks.IdealSheaf.ideal_comap_appLE DW φ A X hX]
  exact Ideal.radical_eq_iff.2 (LogDerEtaleAux.isRadical_map_of_etale _ hJrad)

/-- The action of the restriction of a derivation to an open is the derivation. -/
private lemma act_restrict {U S : Scheme.{u}} (U₁ : U.Opens) (g : U ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation g.c)
    (R : Der g U₁)
    (hR : ∀ (Y : U.Opens) (a : Γ(U, Y)),
        R.d (X := op (U₁.ι ⁻¹ᵁ Y)) (U₁.ι.app Y a) = U₁.ι.app Y (D.d (X := op Y) a))
    (V : U.Opens) (hV : V ≤ U₁) (a : Γ(U, V)) :
    act R V hV a = D.d (X := op V) a := by
  apply app_injective U₁ V hV
  rw [app_act]
  exact hR V a

/-- Ideal of the boundary of an affine open of `U₁` after pullback along `ι ≫ φ`. -/
private lemma ideal_comap_comp_eq {k : Type u} [Field k] {B W U : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (φ : U ⟶ W) [Etale φ] (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) (U₁ : U.Opens) (hU₁ : U₁ ≤ φ ⁻¹ᵁ A.1)
    (V : U₁.toScheme.affineOpens) :
    (DW.comap (U₁.ι ≫ φ)).ideal V = (((DW.comap φ).radical).comap U₁.ι).ideal V := by
  ext a
  rw [Scheme.IdealSheafData.comap_comp, mem_comap_iff, mem_comap_iff,
    radical_comap_ideal_eq hW φ R A hA (imgAff U₁ V) ((image_le U₁ V.1).trans hU₁)]

/-- A logarithmic derivation restricts to a logarithmic derivation along the radical of the
boundary. -/
private lemma logFD_toFD_of_restrict {k : Type u} [Field k] {B W U : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (φ : U ⟶ W) [Etale φ] (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) (U₁ : U.Opens) (hU₁ : U₁ ≤ φ ⁻¹ᵁ A.1)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c)
    (hD : IsLogDerivation (DW.comap φ) D) (Rd : Der (φ ≫ f) U₁)
    (hR : ∀ (Y : U.Opens) (a : Γ(U, Y)),
        Rd.d (X := op (U₁.ι ⁻¹ᵁ Y)) (U₁.ι.app Y a) = U₁.ι.app Y (D.d (X := op Y) a)) :
    LogFD ((DW.comap φ).radical) (toFD Rd) := by
  intro X hX a ha
  show act Rd X.1 hX a ∈ _
  rw [act_restrict U₁ (φ ≫ f) D Rd hR X.1 hX a]
  rw [radical_comap_ideal_eq hW φ R A hA X (hX.trans hU₁)] at ha ⊢
  exact hD X a ha

/-- The derivations `∂/∂z_j`, `δ_ℓ` restrict to a basis of the logarithmic derivations of the
boundary `φ⁻¹(D_W)_red` over an affine open of `U` lying over `Spec A`. -/
private theorem exists_basis_logDerivations_of_chart {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (R : B.affineOpens) (A : W.affineOpens)
    (hA : A.1 ≤ f ⁻¹ᵁ R.1) (A' : c.U.affineOpens) (hA' : A'.1 ≤ c.φ ⁻¹ᵁ A.1) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = c.relativeLogDimension ∧
      Nonempty (Module.Basis ι Γ(c.U, A'.1)
        (logSpan ((DW.comap c.φ).radical) (c.φ ≫ f) A'.1)) := by
  haveI := c.etale_φ
  obtain ⟨dz, dℓ, hlz, hlℓ, h1, h2, h3, h4⟩ := c.exists_coordDerivation_weightDerivation
  obtain ⟨hfin, hfree⟩ := free_finite_grothendieck c.Q
  haveI := hfin
  haveI := hfree
  haveI : FiniteDimensional k
      ((Algebra.GrothendieckAddGroup c.Q ⧸ (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k) :=
    finiteDimensional_addMonoidHom_quotient _ k
  let b := Module.finBasis k ((Algebra.GrothendieckAddGroup c.Q ⧸ (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
  have hrank := c.m_add_finrank_addMonoidHom_eq_relativeLogDimension k
  let n := Module.finrank k ((Algebra.GrothendieckAddGroup c.Q ⧸ (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
  let U₁ : c.U.Opens := A'.1
  have hU₁ : U₁ ≤ c.φ ⁻¹ᵁ A.1 := hA'
  choose Rz hRz1 hRz2 using fun j : Fin c.m =>
    ChartMain.exists_restrict_app U₁ (c.φ ≫ f) (dz j)
  choose Rℓ hRℓ1 hRℓ2 using fun i : Fin n =>
    ChartMain.exists_restrict_app U₁ (c.φ ≫ f) (dℓ (b i))
  have hlogz : ∀ j, LogFD ((DW.comap c.φ).radical) (toFD (Rz j)) := fun j =>
    logFD_toFD_of_restrict hW c.φ R A hA U₁ hU₁ (dz j) (hlz j) (Rz j) (hRz1 j)
  have hlogℓ : ∀ i, LogFD ((DW.comap c.φ).radical) (toFD (Rℓ i)) := fun i =>
    logFD_toFD_of_restrict hW c.φ R A hA U₁ hU₁ (dℓ (b i)) (hlℓ (b i)) (Rℓ i) (hRℓ1 i)
  let Dz : Fin c.m → Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁) :=
    fun j => derOf (toFD (Rz j)) U₁ le_rfl
  let Dℓ : Fin n → Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁) :=
    fun i => derOf (toFD (Rℓ i)) U₁ le_rfl
  have hDz : ∀ j a, Dz j a = (dz j).d (X := op U₁) a := fun j a =>
    act_restrict U₁ (c.φ ≫ f) (dz j) (Rz j) (hRz1 j) U₁ le_rfl a
  have hDℓ : ∀ i a, Dℓ i a = (dℓ (b i)).d (X := op U₁) a := fun i a =>
    act_restrict U₁ (c.φ ≫ f) (dℓ (b i)) (Rℓ i) (hRℓ1 i) U₁ le_rfl a
  let v : Fin c.m ⊕ Fin n → logSpan ((DW.comap c.φ).radical) (c.φ ≫ f) U₁ :=
    Sum.elim (fun j => ⟨Dz j, derOf_mem_logSpan (hlogz j)⟩)
      (fun i => ⟨Dℓ i, derOf_mem_logSpan (hlogℓ i)⟩)
  have hli : LinearIndependent Γ(c.U, U₁) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hs : ∀ s : Γ(c.U, U₁), ∑ j, g (Sum.inl j) • (dz j).d (X := op U₁) s +
        ∑ i, g (Sum.inr i) • (dℓ (b i)).d (X := op U₁) s = 0 := by
      intro s
      have := congrArg (fun z : logSpan ((DW.comap c.φ).radical) (c.φ ≫ f) U₁ =>
        (z : Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁)) s) hg
      simp only [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum,
        Submodule.coe_smul] at this
      simp only [Derivation.add_apply, _root_.sum_apply, Derivation.smul_apply, v, Sum.elim_inl,
        Sum.elim_inr, hDz, hDℓ, Submodule.coe_zero, Derivation.zero_apply] at this
      exact this
    obtain ⟨ha, he⟩ := c.eq_zero_of_sum_smul_derivation_eq_zero (c.φ ≫ f) b b.linearIndependent
      dz (fun i => dℓ (b i)) h1 h2 (fun i q => h3 (b i) q) (fun i j => h4 (b i) j) U₁
      (fun j => g (Sum.inl j)) (fun i => g (Sum.inr i)) hs
    intro i
    rcases i with j | i
    · exact congrFun ha j
    · exact congrFun he i
  have hsp : ⊤ ≤ Submodule.span Γ(c.U, U₁) (Set.range v) := by
    intro d _
    obtain ⟨δA, hlogA, hd⟩ := exists_FD_of_mem_logSpan d.2
    let δ : Der (c.φ ≫ f) U₁ := ofFD δA
    have hδ : IsLogDerivation (((DW.comap c.φ).radical).comap U₁.ι) δ :=
      isLog_ofFD _ δA hlogA
    have hhyp : ∀ V : U₁.toScheme.affineOpens, ∀ a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V,
        δ.d (X := op V.1) a ∈ (DW.comap (U₁.ι ≫ c.φ)).ideal V := by
      intro V a ha
      rw [ideal_comap_comp_eq hW c.φ R A hA U₁ hU₁ V] at ha ⊢
      exact hδ V a ha
    have gen := c.exists_derivation_eq_sum_coord_add_sum (ι := Fin n)
    dsimp only at gen
    obtain ⟨e, he⟩ := gen b dz (fun i => dℓ (b i)) h1 h2 (fun i q => h3 (b i) q)
      (fun i j => h4 (b i) j) U₁ δ hhyp
    obtain ⟨cz, hcz⟩ : ∃ cz : Fin c.m → Γ(U₁.toScheme, ⊤), ∀ s : Γ(U₁.toScheme, ⊤),
        dd δ ⊤ s = ∑ j, cz j * dd (Rz j) ⊤ s + ∑ i, e i * dd (Rℓ i) ⊤ s := by
      refine ⟨fun j => δ.d (X := op ⊤)
        (U₁.ι.appTop (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩))), fun s => ?_⟩
      have := he ⊤ s
      simp only [← hRz2, ← hRℓ2, ChartMain.map_refl] at this
      refine this.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (· * (dd (Rz j) ⊤ s)) (ChartMain.map_refl _)
    have hdexp : (d : Derivation ℤ Γ(c.U, U₁) Γ(c.U, U₁)) =
        ∑ j, (U₁.topIso.hom (cz j)) • Dz j + ∑ i, (U₁.topIso.hom (e i)) • Dℓ i := by
      ext a
      have h0 : d.1 a = U₁.topIso.hom (δ.d (X := op ⊤) (U₁.topIso.inv a)) := by
        rw [topIso_act, hd, act_ofFD]
      have h5 : δ.d (X := op ⊤) (U₁.topIso.inv a) =
          ∑ j, cz j * dd (Rz j) ⊤ (U₁.topIso.inv a) + ∑ i, e i * dd (Rℓ i) ⊤ (U₁.topIso.inv a) :=
        hcz _
      rw [h0, h5]
      simp only [map_add, map_sum, map_mul, Derivation.add_apply, _root_.sum_apply,
        Derivation.smul_apply, smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact topIso_act U₁ (Rz j) a
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact topIso_act U₁ (Rℓ i) a
    have hd_eq : d = ∑ j, (U₁.topIso.hom (cz j)) • v (Sum.inl j) +
        ∑ i, (U₁.topIso.hom (e i)) • v (Sum.inr i) := by
      apply Subtype.ext
      rw [hdexp]
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, v, Sum.elim_inl,
        Sum.elim_inr]
    rw [hd_eq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl j, rfl⟩))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr i, rfl⟩))
  exact ⟨Fin c.m ⊕ Fin n, inferInstance,
    by rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin], ⟨Module.Basis.mk hli hsp⟩⟩

/-- The fibre rank of the logarithmic derivations over an affine open lying over an affine open
of the base. -/
private theorem relativeLogDimension_eq_finrank_of_le {k : Type u}
    [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (R : B.affineOpens) (A : W.affineOpens)
    (hA : A.1 ≤ f ⁻¹ᵁ R.1) (hw : w ∈ A.1) :
    letI : Algebra Γ(W, A.1) (W.residueField w) := (W.evaluation A.1 w hw).hom.toAlgebra
    c.relativeLogDimension = Module.finrank (W.residueField w)
      (W.residueField w ⊗[Γ(W, A.1)]
        Submodule.span Γ(W, A.1)
          {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
                (A.1.ι ≫ f).c,
              IsLogDerivation (DW.comap A.1.ι) δ ∧
                ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}) := by
  haveI := c.etale_φ
  suffices key : ∀ (w' : W) (hw' : w' ∈ A.1) (x : c.U) (_ : c.φ.base x = w'),
      letI : Algebra Γ(W, A.1) (W.residueField w') := (W.evaluation A.1 w' hw').hom.toAlgebra
      c.relativeLogDimension = Module.finrank (W.residueField w')
        (W.residueField w' ⊗[Γ(W, A.1)] logSpan DW f A.1) by
    obtain ⟨x, hx⟩ := c.mem_range
    exact key w hw x hx
  intro w' hw' x hxw
  subst hxw
  have hxA : x ∈ c.φ ⁻¹ᵁ A.1 := hw'
  obtain ⟨A'v, hA'aff, hxA', hA'le⟩ := exists_isAffineOpen_mem_and_subset hxA
  let A' : c.U.affineOpens := ⟨A'v, hA'aff⟩
  obtain ⟨ι, hιfin, hcard, ⟨b⟩⟩ := exists_basis_logDerivations_of_chart hW c R A hA A' hA'le
  letI algS' : Algebra Γ(W, A.1) Γ(c.U, A'.1) := (c.φ.appLE A.1 A'.1 hA'le).hom.toAlgebra
  obtain ⟨e, -⟩ := hW.exists_linearEquiv_tensorProduct_logDerivations c.φ R A hA A' hA'le
  letI algK : Algebra Γ(W, A.1) (W.residueField (c.φ.base x)) :=
    (W.evaluation A.1 (c.φ.base x) hw').hom.toAlgebra
  letI algK' : Algebra Γ(c.U, A'.1) (c.U.residueField x) :=
    (c.U.evaluation A'.1 x hxA').hom.toAlgebra
  letI algKK' : Algebra (W.residueField (c.φ.base x)) (c.U.residueField x) :=
    (c.φ.residueFieldMap x).hom.toAlgebra
  letI algSK' : Algebra Γ(W, A.1) (c.U.residueField x) :=
    ((algebraMap Γ(c.U, A'.1) (c.U.residueField x)).comp
      (algebraMap Γ(W, A.1) Γ(c.U, A'.1))).toAlgebra
  haveI : IsScalarTower Γ(W, A.1) Γ(c.U, A'.1) (c.U.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Γ(W, A.1) (W.residueField (c.φ.base x)) (c.U.residueField x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    show (c.U.evaluation A'.1 x hxA').hom ((c.φ.appLE A.1 A'.1 hA'le).hom a) =
      (c.φ.residueFieldMap x).hom ((W.evaluation A.1 (c.φ.base x) hw').hom a)
    have h := Scheme.evaluation_naturality c.φ (V := A.1) x hw'
    have h' := congrArg (fun g => g.hom a) h
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h'
    rw [h']
    simp [Scheme.Hom.appLE, Scheme.evaluation]
  have := finrank_core (S := Γ(W, A.1)) (S' := Γ(c.U, A'.1))
    (K := W.residueField (c.φ.base x)) (K' := c.U.residueField x)
    (M := logSpan DW f A.1) (N := logSpan ((DW.comap c.φ).radical) (c.φ ≫ f) A'.1) b e
  exact hcard.symm.trans this.symm

/-- Localisation of the logarithmic derivations of an arbitrary affine open at a basic open lying
over an affine open of the base. -/
private theorem exists_isBaseChange_logDerivations_basicOpen {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (R : B.affineOpens) (A : W.affineOpens) (g : Γ(W, A.1))
    (hg : W.basicOpen g ≤ f ⁻¹ᵁ R.1) :
    letI : Algebra Γ(W, A.1) Γ(W, W.basicOpen g) :=
      (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom.toAlgebra
    ∃ (r : Submodule.span Γ(W, A.1)
          {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
                (A.1.ι ≫ f).c,
              IsLogDerivation (DW.comap A.1.ι) δ ∧
                ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))} →ₗ[Γ(W, A.1)]
        Submodule.span Γ(W, W.basicOpen g)
          {d : Derivation ℤ Γ(W, W.basicOpen g) Γ(W, W.basicOpen g) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit
                (W.basicOpen g).toScheme.presheaf).Derivation
                ((W.basicOpen g).ι ≫ f).c,
              IsLogDerivation (DW.comap (W.basicOpen g).ι) δ ∧
                ∀ a, d a = (W.basicOpen g).topIso.hom
                  (δ.d (X := op ⊤) ((W.basicOpen g).topIso.inv a))}),
      IsBaseChange Γ(W, W.basicOpen g) r := by
  letI inst : Algebra Γ(W, A.1) Γ(W, W.basicOpen g) :=
    (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom.toAlgebra
  change ∃ r : logSpan DW f A.1 →ₗ[Γ(W, A.1)] logSpan DW f (W.basicOpen g),
    IsBaseChange Γ(W, W.basicOpen g) r
  let α : Γ(W, A.1) →+* Γ(W, W.basicOpen g) := rs (W.basicOpen_le g)
  have hα : α.Etale :=
    Helpers_lem_tzn1_etale_derivations.etale_res A.2 (A.2.basicOpen g) (W.basicOpen_le g)
  haveI : IsLocalization.Away g Γ(W, W.basicOpen g) := A.2.isLocalization_basicOpen g
  have hmem : ∀ m ∈ logSpan DW f A.1, extDer α hα m ∈ logSpan DW f (W.basicOpen g) := by
    intro m hm
    obtain ⟨δA, hδA, hmδ⟩ := exists_FD_of_mem_logSpan hm
    have : extDer α hα m = derOf (δA.restrict (W.basicOpen_le g)) (W.basicOpen g) le_rfl := by
      refine (extDer_eq α hα _ _ fun a => ?_).symm
      show δA.d (W.basicOpen g) _ (α a) = α (m a)
      rw [hmδ]
      exact δA.res le_rfl (W.basicOpen_le g) a
    rw [this]
    exact derOf_mem_logSpan (logFD_restrict hδA _)
  let r : logSpan DW f A.1 →ₗ[Γ(W, A.1)] logSpan DW f (W.basicOpen g) :=
    { toFun := fun m => ⟨extDer α hα m.1, hmem m.1 m.2⟩
      map_add' := fun m₁ m₂ => by
        apply Subtype.ext
        symm
        refine extDer_eq α hα _ _ (fun a => ?_)
        show extDer α hα m₁.1 (α a) + extDer α hα m₂.1 (α a) = α ((m₁.1 + m₂.1) a)
        rw [extDer_apply, extDer_apply, ← map_add]
        rfl
      map_smul' := fun c m => by
        apply Subtype.ext
        symm
        refine extDer_eq α hα _ _ (fun a => ?_)
        show c • extDer α hα m.1 (α a) = α ((c • m.1) a)
        rw [extDer_apply, Algebra.smul_def]
        show α c * α (m.1 a) = α (c * m.1 a)
        rw [map_mul] }
  refine ⟨r, ?_⟩
  haveI : IsLocalizedModule (Submonoid.powers g) r :=
    { map_units := fun s => by
        have hu : IsUnit (algebraMap Γ(W, A.1) Γ(W, W.basicOpen g) (s : Γ(W, A.1))) :=
          IsLocalization.map_units _ s
        have hu2 := (Module.End.isUnit_iff _).1 (hu.map (algebraMap Γ(W, W.basicOpen g)
          (Module.End Γ(W, W.basicOpen g) (logSpan DW f (W.basicOpen g)))))
        refine (Module.End.isUnit_iff _).2 ?_
        convert hu2 using 1
      surj := fun y => by
        obtain ⟨δ'', hδ'', hy⟩ := exists_FD_of_mem_logSpan y.2
        obtain ⟨n, δ, hδ, hEq⟩ := exists_FD_pow hW A.2 g δ'' hδ''
        refine ⟨(⟨derOf δ A.1 le_rfl, derOf_mem_logSpan hδ⟩, ⟨g ^ n, n, rfl⟩), ?_⟩
        apply Subtype.ext
        show _ = extDer α hα (derOf δ A.1 le_rfl)
        refine extDer_eq α hα _ _ (fun a => ?_)
        show (g ^ n) • (y.1 (α a)) = α (δ.d A.1 le_rfl a)
        rw [hy, Algebra.smul_def, map_pow]
        have h1 := hEq (W.basicOpen g) le_rfl (α a)
        have h2 := δ.res le_rfl (W.basicOpen_le g) a
        exact h1.trans h2
      exists_of_eq := fun {x₁ x₂} h => by
        have h0 : r (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
        obtain ⟨ε, hε, hmε⟩ := exists_FD_of_mem_logSpan (x₁ - x₂).2
        have h00 : ∀ a : Γ(W, A.1), α ((x₁ - x₂).1 a) = 0 := by
          intro a
          have := congrArg (fun z : logSpan DW f (W.basicOpen g) => z.1 (α a)) h0
          rw [← extDer_apply α hα]
          exact this
        have hz : ∀ (X : W.Opens) (hX : X ≤ W.basicOpen g) (a : Γ(W, X)),
            ε.d X (hX.trans (W.basicOpen_le g)) a = 0 := by
          intro X hX a
          exact FD.eq_of_affine ε (FD.zero f A.1) A.2 (W.basicOpen_le g) (W.basicOpen_le g)
            (fun a => by rw [ε.res le_rfl (W.basicOpen_le g) a, ← hmε]; exact h00 a) X hX a
        obtain ⟨m, hm⟩ := exists_pow_killed hW A.2 g ε hε hz
        refine ⟨⟨g ^ m, m, rfl⟩, ?_⟩
        rw [← sub_eq_zero, ← smul_sub]
        apply Subtype.ext
        ext a
        have := hm A.1 le_rfl a
        rwa [rs_self, ← hmε] at this }
  exact IsLocalizedModule.isBaseChange (Submonoid.powers g) Γ(W, W.basicOpen g) r

/-- **The relative logarithmic dimension is the fibre rank of the logarithmic derivations.** Let
`(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero and `c` a toroidal
chart at `w`. For every affine open `Spec A ∋ w` of `W`, the relative logarithmic dimension of `c`
is `dim_{κ(w)} κ(w) ⊗_A 𝒟_{W/B}(Spec A)`, the dimension of the fibre `𝒟_{W/B,w} ⊗ κ(w)`. In
particular it does not depend on the chart at `w`. -/
@[mmp "lem_tzn1_al_chart_dimension_rank"]
public theorem ToroidalChartOverBase.relativeLogDimension_eq_finrank_logDerivations {k : Type u}
    [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (A : W.affineOpens) (hw : w ∈ A.1) :
    letI : Algebra Γ(W, A.1) (W.residueField w) := (W.evaluation A.1 w hw).hom.toAlgebra
    c.relativeLogDimension = Module.finrank (W.residueField w)
      (W.residueField w ⊗[Γ(W, A.1)]
        Submodule.span Γ(W, A.1)
          {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
                (A.1.ι ≫ f).c,
              IsLogDerivation (DW.comap A.1.ι) δ ∧
                ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}) := by
  obtain ⟨Rv, hRv, hfw, -⟩ := exists_isAffineOpen_mem_and_subset (X := B) (U := ⊤)
    (x := f.base w) trivial
  let R : B.affineOpens := ⟨Rv, hRv⟩
  obtain ⟨g, hgle, hwg⟩ := IsAffineOpen.exists_basicOpen_le A.2
    (V := f ⁻¹ᵁ R.1) ⟨w, hfw⟩ hw
  have hgA : w ∈ W.basicOpen g := hwg
  obtain ⟨r, hr⟩ := exists_isBaseChange_logDerivations_basicOpen hW R A g hgle
  have h2 := relativeLogDimension_eq_finrank_of_le hW c R ⟨W.basicOpen g, A.2.basicOpen g⟩ hgle hgA
  letI algA : Algebra Γ(W, A.1) (W.residueField w) := (W.evaluation A.1 w hw).hom.toAlgebra
  letI algA₀ : Algebra Γ(W, W.basicOpen g) (W.residueField w) :=
    (W.evaluation (W.basicOpen g) w hgA).hom.toAlgebra
  letI alg01 : Algebra Γ(W, A.1) Γ(W, W.basicOpen g) :=
    (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom.toAlgebra
  haveI : IsScalarTower Γ(W, A.1) Γ(W, W.basicOpen g) (W.residueField w) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    show (W.evaluation A.1 w hw).hom a =
      (W.evaluation (W.basicOpen g) w hgA).hom
        ((W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom a)
    simp [Scheme.evaluation]
  rw [h2]
  exact ((TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(W, A.1) Γ(W, W.basicOpen g)
    (W.residueField w) (W.residueField w) _).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) hr.equiv).finrank_eq.symm

end MMP
