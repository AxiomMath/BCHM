module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogClean
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.WeightedMonomialPart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux

/-!
# Transport of the invariants of ideals along isomorphisms of log smooth schemes

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `B` lying over a field `k`, and
let `α : W' ⟶ W` be an isomorphism of `k`-schemes with `α⁻¹(D_W) = D_{W'}` and `f ∘ α = f'`, so
that `α` is an isomorphism of log smooth `B`-schemes `(W', D_{W'}, f') ≅ (W, D_W, f)`. For an ideal
sheaf `ℒ ⊆ 𝒪_W`, all the invariants used in the order reduction of Abramovich, Temkin and
Włodarczyk are transported by `α^*`:

* the logarithmic orders, `logord_{α^*ℒ/B}(x') = logord_{ℒ/B}(α(x'))` for all `x' ∈ W'`, hence
  their suprema over `W'` and over `W` agree in `ℕ∞`;
* the monomial saturation, `ℳ(α^*ℒ) = α^*ℳ(ℒ)`, hence the weighted monomial parts,
  `𝒲(α^*ℒ, a) = (α^*ℳ(ℒ), a)`, and the clean parts, `(α^*ℒ)^cln = α^*(ℒ^cln)`;
* log cleanness and balancedness: `α^*ℒ` is logarithmically clean, resp. balanced, iff `ℒ` is;
* the ideals of sections, `J_e(α^*K, d) = α^*J_e(K, d)` for every ideal sheaf `K`, `d ≥ 1` and
  `e ∈ ℤ`;
* stability under a group action: if a monoid `k`-scheme `G` acts on `W` and on `W'` and `α` is
  `G`-equivariant, then `α^*ℒ` is `G`-stable iff `ℒ` is.

## Main results

* `IsLogSmoothOver.invariants_comap_of_isIso`: the conjunction of these transport statements.

## Implementation notes

* The isomorphism `α` is a morphism of `k`-schemes `Over.mk (f' ≫ s_B) ⟶ Over.mk (f ≫ s_B)`, so
  that its `G`-equivariance is `CategoryTheory.IsModHom G α`; pulled-back ideals are
  `Scheme.IdealSheafData.comap` along `α.left`.
* Log smoothness of `(W', D_{W'}, f')` follows from that of `(W, D_W, f)` and is not assumed.
* Abramovich, Temkin and Włodarczyk consider coherent ideals; coherence is not needed. The clean
  part `cleanPart` is defined for every ideal sheaf, and its transport holds without assuming `ℒ`
  balanced. The weighted monomial part is transported for every marking `a`, not only `a ≥ 1`.
* A `G`-action is a `CategoryTheory.ModObj` structure, as in `IsLogAction`, and `G`-stability of
  `ℒ` is `ℒ.comap act = ℒ.comap pr`; the compatibility of the actions with the boundaries and the
  maps to `B` is not needed. Abramovich, Temkin and Włodarczyk treat a split torus.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here `k` is any field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section IsoTransport

variable {X Y : Scheme.{u}} (φ : Y ⟶ X) [IsIso φ]

private theorem comap_comap_inv (J : X.IdealSheafData) : (J.comap φ).comap (inv φ) = J := by
  rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem comap_inv_comap (J : Y.IdealSheafData) : (J.comap (inv φ)).comap φ = J := by
  rw [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem le_comap_iff (A : Y.IdealSheafData) (B : X.IdealSheafData) :
    A ≤ B.comap φ ↔ A.comap (inv φ) ≤ B :=
  ⟨fun h => (Scheme.IdealSheafData.comap_mono (inv φ) h).trans_eq (comap_comap_inv φ B),
    fun h => (comap_inv_comap φ A).symm.trans_le (Scheme.IdealSheafData.comap_mono φ h)⟩

private theorem comap_le_comap_iff (A B : X.IdealSheafData) : A.comap φ ≤ B.comap φ ↔ A ≤ B := by
  rw [le_comap_iff, comap_comap_inv]

private theorem comap_injective : Function.Injective fun J : X.IdealSheafData => J.comap φ :=
  fun A B h => by
    have := congrArg (fun J => J.comap (inv φ)) h
    simpa only [comap_comap_inv] using this

private theorem comap_iSup_of_isIso {ι : Sort*} (A : ι → X.IdealSheafData) :
    (⨆ i, A i).comap φ = ⨆ i, (A i).comap φ := by
  refine eq_of_forall_ge_iff fun J => ?_
  rw [← comap_inv_comap φ J, comap_le_comap_iff, iSup_le_iff, iSup_le_iff]
  exact forall_congr' fun i => (comap_le_comap_iff φ _ _).symm

/-- `J ≤ (A : D)` exactly when `J · D ≤ A`. -/
private theorem le_idealColon_iff (A D J : X.IdealSheafData) :
    J ≤ Resolution.idealColon A D ↔ J * D ≤ A := by
  unfold Resolution.idealColon
  rw [Scheme.IdealSheafData.le_ofIdeals_iff, Scheme.IdealSheafData.le_def]
  refine forall_congr' fun V => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.mul_le]
  refine ⟨fun h r hr t ht => ?_, fun h r hr => ?_⟩
  · exact Submodule.mem_colon.1 (h hr) t ht
  · exact Submodule.mem_colon.2 fun t ht => h r hr t ht

/-- The ideal quotient commutes with pull-back along an isomorphism. -/
private theorem idealColon_comap_of_isIso (A D : X.IdealSheafData) :
    Resolution.idealColon (A.comap φ) (D.comap φ) = (Resolution.idealColon A D).comap φ := by
  refine eq_of_forall_le_iff fun J => ?_
  rw [le_idealColon_iff, le_comap_iff, le_comap_iff, le_idealColon_iff,
    Stacks.IdealSheaf.comap_mul, comap_comap_inv]

end IsoTransport

section Derivations

variable {k : Type u} [Field k]

/-- The conjugate `e⁻¹ ∘ δ ∘ e` of a derivation `δ` of `A'` by an isomorphism `e : A ≃ₐ[k] A'`. -/
private def conjDerivation {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A']
    (e : A ≃ₐ[k] A') (δ : Derivation k A' A') : Derivation k A A :=
  Derivation.mk' ((e.symm.toLinearMap.comp δ.toLinearMap).comp e.toLinearMap) fun a b => by
    simp [Derivation.leibniz, smul_eq_mul]

private theorem conjDerivation_apply {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A]
    [Algebra k A'] (e : A ≃ₐ[k] A') (δ : Derivation k A' A') (a : A) :
    conjDerivation e δ a = e.symm (δ (e a)) := rfl

private theorem foldr_conjDerivation {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A]
    [Algebra k A'] (e : A ≃ₐ[k] A') (l : List (Derivation k A' A')) (a : A) :
    e ((l.map (conjDerivation e)).foldr (fun δ h ↦ δ h) a) = l.foldr (fun δ h ↦ δ h) (e a) := by
  induction l with
  | nil => rfl
  | cons δ l ih =>
    simp only [List.map_cons, List.foldr_cons, conjDerivation_apply, AlgEquiv.apply_symm_apply, ih]

end Derivations

section MonomialSaturation

variable {k : Type u} [Field k]

/-- The pull-back along an isomorphism of an ideal sheaf closed under absolute logarithmic
derivations is closed under absolute logarithmic derivations. -/
private theorem comap_mem_monomialSaturation_set {B W W' : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {f : W ⟶ B} {DW I J : W.IdealSheafData} (φ : W' ⟶ W) [IsIso φ]
    (hJ : ∀ V : W.affineOpens,
      letI := MMP.Mori.sectionAlgebra (f ≫ sB) V.1
      ∀ l : List (Derivation k Γ(W, V) Γ(W, V)),
        (∀ δ ∈ l, δ ∈ absoluteLogDerivations sB f DW V) →
        ∀ g ∈ I.ideal V, l.foldr (fun δ h ↦ δ h) g ∈ J.ideal V) :
    ∀ V' : W'.affineOpens,
      letI := MMP.Mori.sectionAlgebra ((φ ≫ f) ≫ sB) V'.1
      ∀ l : List (Derivation k Γ(W', V') Γ(W', V')),
        (∀ δ ∈ l, δ ∈ absoluteLogDerivations sB (φ ≫ f) (DW.comap φ) V') →
        ∀ g ∈ (I.comap φ).ideal V', l.foldr (fun δ h ↦ δ h) g ∈ (J.comap φ).ideal V' := by
  intro V' l hl g hg
  let U : W.affineOpens := ⟨φ ''ᵁ V'.1, V'.2.image_of_isOpenImmersion φ⟩
  have hU : V'.1 ≤ φ ⁻¹ᵁ U.1 := (φ.preimage_image_eq V'.1).ge
  haveI : IsIso (φ.appLE U.1 V'.1 hU) := by
    rw [← Scheme.Hom.appIso_hom']; infer_instance
  let ε : Γ(W, U.1) ≃+* Γ(W', V'.1) := (asIso (φ.appLE U.1 V'.1 hU)).commRingCatIsoToRingEquiv
  have hε : ∀ x, ε x = (φ.appLE U.1 V'.1 hU).hom x := fun _ => rfl
  have hmem : ∀ (K : W.IdealSheafData) (y : Γ(W', V'.1)),
      y ∈ (K.comap φ).ideal V' ↔ ∃ x ∈ K.ideal U, ε x = y := by
    intro K y
    rw [Stacks.IdealSheaf.ideal_comap_appLE K φ U V' hU]
    exact Ideal.mem_map_iff_of_surjective _ ε.surjective
  letI := MMP.Mori.sectionAlgebra (f ≫ sB) U.1
  letI := MMP.Mori.sectionAlgebra ((φ ≫ f) ≫ sB) V'.1
  have hcomm : ∀ c : k, ε (algebraMap k Γ(W, U.1) c) = algebraMap k Γ(W', V'.1) c := by
    intro c
    rw [hε]
    change (φ.appLE U.1 V'.1 hU).hom (((Scheme.ΓSpecIso (.of k)).inv ≫
        (f ≫ sB).appLE ⊤ U.1 (by simp)).hom c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ ((φ ≫ f) ≫ sB).appLE ⊤ V'.1 (by simp)).hom c
    rw [← CommRingCat.comp_apply]
    have e : (f ≫ sB).appLE ⊤ U.1 (by simp) ≫ φ.appLE U.1 V'.1 hU =
        ((φ ≫ f) ≫ sB).appLE ⊤ V'.1 (by simp) := by
      refine (Scheme.Hom.appLE_comp_appLE φ (f ≫ sB) ⊤ U.1 V'.1 _ hU).trans ?_
      congr 1
    rw [Category.assoc, e]
  let εa : Γ(W, U.1) ≃ₐ[k] Γ(W', V'.1) := AlgEquiv.ofRingEquiv (f := ε) hcomm
  have hεa : ∀ x, εa x = ε x := fun _ => rfl
  have hlW : ∀ δ ∈ l.map (conjDerivation εa), δ ∈ absoluteLogDerivations sB f DW U := by
    intro δ hδ
    obtain ⟨δ', hδ', rfl⟩ := List.mem_map.1 hδ
    intro a ha
    have h1 : ε a ∈ (DW.comap φ).ideal V' := (hmem DW _).2 ⟨a, ha, rfl⟩
    obtain ⟨x, hx, hxe⟩ := (hmem DW _).1 (hl δ' hδ' _ h1)
    rw [conjDerivation_apply, hεa, ← hxe]
    simpa [εa] using hx
  obtain ⟨x, hx, rfl⟩ := (hmem I g).1 hg
  refine (hmem J _).2 ⟨_, hJ U _ hlW x hx, ?_⟩
  rw [← hεa, foldr_conjDerivation]
  rfl

private theorem monomialSaturation_comap_le {B W W' : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (f : W ⟶ B) (DW I : W.IdealSheafData) (φ : W' ⟶ W) [IsIso φ] :
    monomialSaturation sB (φ ≫ f) (DW.comap φ) (I.comap φ) ≤
      (monomialSaturation sB f DW I).comap φ := by
  rw [le_comap_iff]
  refine le_sInf fun J hJ => ?_
  rw [← le_comap_iff]
  exact sInf_le (comap_mem_monomialSaturation_set sB φ hJ)

/-- The monomial saturation commutes with pull-back along an isomorphism. -/
private theorem monomialSaturation_comap_of_isIso {B W W' : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {f : W ⟶ B} {f' : W' ⟶ B} (DW I : W.IdealSheafData) (φ : W' ⟶ W) [IsIso φ]
    (hf : φ ≫ f = f') :
    monomialSaturation sB f' (DW.comap φ) (I.comap φ) =
      (monomialSaturation sB f DW I).comap φ := by
  subst hf
  refine le_antisymm (monomialSaturation_comap_le sB f DW I φ) ?_
  have h := monomialSaturation_comap_le sB (φ ≫ f) (DW.comap φ) (I.comap φ) (inv φ)
  rw [IsIso.inv_hom_id_assoc, comap_comap_inv, comap_comap_inv] at h
  exact (Scheme.IdealSheafData.comap_mono φ h).trans_eq (comap_inv_comap φ _)

end MonomialSaturation

private theorem isEffectiveCartierDivisor_comap_iff {X Y : Scheme.{u}} (φ : Y ⟶ X) [IsIso φ]
    (N : X.IdealSheafData) :
    Stacks.Divisors.IsEffectiveCartierDivisor (N.comap φ) ↔
      Stacks.Divisors.IsEffectiveCartierDivisor N := by
  refine ⟨fun h => ?_, fun h => Stacks.Divisors.isPullbackDefined_of_flat φ N h⟩
  have h' : Stacks.Divisors.IsEffectiveCartierDivisor ((N.comap φ).comap (inv φ)) :=
    Stacks.Divisors.isPullbackDefined_of_flat (inv φ) _ h
  rwa [comap_comap_inv] at h'

section LogSmooth

variable {k : Type u} [Field k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem radical_comap_of_isIso (hW : IsLogSmoothOver sB DB f DW) (φ : W' ⟶ W)
    [IsIso φ] : (DW.comap φ).radical = DW.comap φ :=
  Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hW.isReduced φ

private theorem radical_eq_self (hW : IsLogSmoothOver sB DB f DW) : DW.radical = DW := by
  simpa only [Scheme.IdealSheafData.comap_id] using radical_comap_of_isIso hW (𝟙 W)

private theorem logOrder_comap_of_isIso [CharZero k] (hW : IsLogSmoothOver sB DB f DW)
    (φ : W' ⟶ W) [IsIso φ] {f' : W' ⟶ B} (hf : φ ≫ f = f') (L : W.IdealSheafData) (x' : W') :
    logOrder f' (DW.comap φ) (L.comap φ) x' = logOrder f DW L (φ.base x') := by
  subst hf
  rw [← hW.logOrder_comap_of_smooth φ L x', radical_comap_of_isIso hW φ]

private theorem logDifferentialSaturation_comap_of_isIso [CharZero k]
    (hW : IsLogSmoothOver sB DB f DW) (φ : W' ⟶ W) [IsIso φ] {f' : W' ⟶ B} (hf : φ ≫ f = f')
    (L : W.IdealSheafData) :
    logDifferentialSaturation f' (DW.comap φ) (L.comap φ) =
      (logDifferentialSaturation f DW L).comap φ := by
  subst hf
  unfold logDifferentialSaturation
  rw [comap_iSup_of_isIso]
  refine iSup_congr fun a => ?_
  rw [← hW.logDerivativeIdeal_comap_of_smooth φ L a, radical_comap_of_isIso hW φ]

private theorem isMonomialIdeal_comap_iff (hW : IsLogSmoothOver sB DB f DW) (φ : W' ⟶ W)
    [IsIso φ] {f' : W' ⟶ B} (hf : φ ≫ f = f') (N : W.IdealSheafData) :
    IsMonomialIdeal sB DB f' (DW.comap φ) (N.comap φ) ↔ IsMonomialIdeal sB DB f DW N := by
  subst hf
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.comap_of_smooth (inv φ)
    rwa [IsIso.inv_hom_id_assoc, comap_comap_inv, comap_comap_inv, radical_eq_self hW] at h'
  · have h' := h.comap_of_smooth φ
    rwa [radical_comap_of_isIso hW φ] at h'

end LogSmooth

/-- **Transport along isomorphisms of log smooth schemes.** Let `(W, D_W, f)` be a log smooth
`B`-scheme and `α : W' ⟶ W` an isomorphism of `k`-schemes with `α⁻¹(D_W) = D_{W'}` and
`f ∘ α = f'`, and let `ℒ` be an ideal sheaf on `W`. Then `logord_{α^*ℒ/B}(x') = logord_{ℒ/B}(α x')`
for every `x' ∈ W'`, and the suprema of these log orders over `W'` and `W` agree;
`ℳ(α^*ℒ) = α^*ℳ(ℒ)`; `α^*ℒ` is log clean, resp. balanced, iff `ℒ` is;
`(α^*ℒ)^cln = α^*(ℒ^cln)`; `𝒲(α^*ℒ, a) = (α^*ℳ(ℒ), a)`; `J_e(α^*K, d) = α^*J_e(K, d)` for every
ideal sheaf `K` on `W`, `d ≥ 1` and `e ∈ ℤ`; and if `α` is equivariant for actions of a monoid
`k`-scheme `G` on `W` and `W'`, then `α^*ℒ` is `G`-stable iff `ℒ` is. -/
@[mmp "prop_tzn1_al_general_case_iso_invariants"]
public theorem IsLogSmoothOver.invariants_comap_of_isIso {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B} {DW' : W'.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW)
    -- the isomorphism `α : W' ⟶ W` of `k`-schemes over `B`, matching the boundaries
    (α : Over.mk (f' ≫ sB) ⟶ Over.mk (f ≫ sB)) [IsIso α]
    (hf : α.left ≫ f = f') (hD : DW.comap α.left = DW')
    (L : W.IdealSheafData) :
    -- log orders, pointwise and their suprema
    (∀ x' : W', logOrder f' DW' (L.comap α.left) x' = logOrder f DW L (α.left.base x')) ∧
    (⨆ x' : W', logOrder f' DW' (L.comap α.left) x') = (⨆ x : W, logOrder f DW L x) ∧
    -- monomial saturation
    monomialSaturation sB f' DW' (L.comap α.left) =
      (monomialSaturation sB f DW L).comap α.left ∧
    -- log cleanness and balancedness
    (IsLogClean sB f' DW' (L.comap α.left) ↔ IsLogClean sB f DW L) ∧
    (IsBalanced sB DB f' DW' (L.comap α.left) ↔ IsBalanced sB DB f DW L) ∧
    -- clean part
    cleanPart sB f' DW' (L.comap α.left) = (cleanPart sB f DW L).comap α.left ∧
    -- weighted monomial part
    (∀ a : ℕ, MarkedIdeal.weightedMonomialPart sB f' DW' ⟨L.comap α.left, a⟩ =
      ⟨(monomialSaturation sB f DW L).comap α.left, a⟩) ∧
    -- ideals of sections
    (∀ (K : W.IdealSheafData) (d : ℕ), 0 < d → ∀ e : ℤ,
      weightedSectionIdeal (K.comap α.left) d e = (weightedSectionIdeal K d e).comap α.left) ∧
    -- stability under an equivariant action
    (∀ (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
      [ModObj G (Over.mk (f' ≫ sB))] [IsModHom G α],
      ((L.comap α.left).comap (ModObj.smul (M := G) (X := Over.mk (f' ≫ sB))).left =
          (L.comap α.left).comap (snd G (Over.mk (f' ≫ sB))).left ↔
        L.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
          L.comap (snd G (Over.mk (f ≫ sB))).left)) := by
  subst hD
  have hM := monomialSaturation_comap_of_isIso sB DW L α.left hf
  have hD' := logDifferentialSaturation_comap_of_isIso hW α.left hf L
  have hclean : IsLogClean sB f' (DW.comap α.left) (L.comap α.left) ↔ IsLogClean sB f DW L := by
    unfold IsLogClean
    rw [hM]
    exact ⟨fun h => comap_injective α.left (hD'.symm.trans h), fun h => hD'.trans (by rw [h])⟩
  refine ⟨fun x' => logOrder_comap_of_isIso hW α.left hf L x', ?_, hM, hclean, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [logOrder_comap_of_isIso hW α.left hf L]
    exact α.left.surjective.iSup_comp (fun x => logOrder f DW L x)
  · unfold IsBalanced
    rw [hclean, hM, isMonomialIdeal_comap_iff hW α.left hf, isEffectiveCartierDivisor_comap_iff]
  · show Resolution.idealColon _ _ = (Resolution.idealColon _ _).comap _
    rw [hM, idealColon_comap_of_isIso]
  · intro a
    simp only [MarkedIdeal.weightedMonomialPart, hM]
  · intro K d hd e
    exact weightedSectionIdeal_comap_of_smooth α.left K hd e
  · intro G _ _ _ _
    have h1 : (ModObj.smul (M := G) (X := Over.mk (f' ≫ sB))).left ≫ α.left =
        (G ◁ α).left ≫ (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := by
      have h := congrArg (fun h => h.left) (IsModHom.smul_hom (A := G) (f := α))
      simp only [Over.comp_left] at h
      exact h
    have h2 : (snd G (Over.mk (f' ≫ sB))).left ≫ α.left =
        (G ◁ α).left ≫ (snd G (Over.mk (f ≫ sB))).left := by
      simpa only [Over.comp_left] using congrArg (fun h => h.left) (whiskerLeft_snd G α).symm
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1, h2,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact (comap_injective (G ◁ α).left).eq_iff

end MMP
