module
public import MMP.RingTheory.MonoidAlgebra.MonomialIdeal
public import MMP.AlgebraicGeometry.Resolution.Blowup.AffineCharts

/-!
# Charts of the blow-up of a monomial ideal

Let `P` be an additive submonoid of an abelian group `M`, let `k` be a commutative ring and let
`A ⊆ P`. The blow-up of `Spec k[P]` along the monomial ideal `I_A = (χ^a : a ∈ A)` is covered by
open subschemes `W_a`, `a ∈ A`. Each `W_a` is identified over `Spec k[P]` with `Spec k[S_a]` for
the submonoid `S_a = P + ∑_{b ∈ A} ℕ (b - a)` of `M`, the map `Spec k[S_a] → Spec k[P]` being
induced by `k[P] ⊆ k[S_a]`, and for every `b ∈ A` the isomorphism `W_a ≅ Spec k[S_a]` carries
`W_a ∩ W_b` onto the principal open subset `D(χ^{b - a})` of `Spec k[S_a]`.

For a cone `σ`, `P = toricMonoid ℝ p σ` and `k = ℂ`, the scheme `Spec k[P]` is
`affineToricVariety ℂ ℝ p σ`, and the open subschemes `W_a` are the charts of the blow-up of the
affine toric variety `affineToricVariety ℂ ℝ p σ` along the monomial ideal `I_A`.

## Main results

* `exists_opens_iso_spec_supportedSubalgebra_of_blowUp_monomialIdeal`: the charts
  `W_a ≅ Spec k[S_a]`, their covering property, their compatibility with the structure morphisms
  to `Spec k[P]`, and the overlaps `W_a ∩ W_b ≅ D(χ^{b - a})` for `a, b ∈ A`.

## Implementation notes

No finiteness or nonemptiness of `A` is needed. The chart ring `k[P][I_A/χ^a] ⊆ k[P]_{χ^a}`
embeds into `k[M]`, since `χ^a` is a unit of `k[M]` and `k[P] → k[M]` is injective, and its image
is `k[S_a]`.

The submonoid `S_a` is `P ⊔ AddSubmonoid.closure {b - a | b ∈ A}`, and `k[S_a]` is
`supportedSubalgebra k S_a`. The ideal sheaf `I_A` on `Spec k[P]` is
`AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop` applied to the image of `monomialIdeal k P A`
under the inverse of `AlgebraicGeometry.Scheme.ΓSpecIso`, and the blow-up is
`AlgebraicGeometry.blowUp`. The image of `W_a ∩ W_b` under the isomorphism
`γ_a : W_a ≅ Spec k[S_a]` is written as the preimage of `W_a ∩ W_b` under `γ_a⁻¹`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal embeddings I*][KKMS73], I.2
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

universe u v w

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- Applying `Localization.Away.lift` to the fraction `x / a` gives `g x * c` when
`g a * c = 1`. -/
theorem lift_away_mk_of_mul_eq_one {S K : Type*} [CommRing S] [CommRing K] (g : S →+* K) (a : S)
    (c : K) (hu : IsUnit (g a)) (hac : g a * c = 1) (x : S) :
    IsLocalization.Away.lift (S := Localization.Away a) a hu
      (Localization.mk x ⟨a, Submonoid.mem_powers _⟩) = g x * c := by
  have hl : ∀ y, IsLocalization.Away.lift (S := Localization.Away a) a hu
      (algebraMap _ (Localization.Away a) y) = g y := fun y ↦ IsLocalization.lift_eq _ y
  have h1 : IsLocalization.Away.lift (S := Localization.Away a) a hu
      (Localization.mk x ⟨a, Submonoid.mem_powers _⟩) * g a = g x := by
    rw [← hl, ← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec, hl]
  calc _ = IsLocalization.Away.lift (S := Localization.Away a) a hu
        (Localization.mk x ⟨a, Submonoid.mem_powers _⟩) * (g a * c) := by rw [hac, mul_one]
    _ = _ := by rw [← mul_assoc, h1]

/-- The lift of an injective ring map to `Localization.Away a` is injective. -/
theorem injective_lift_away {S K : Type*} [CommRing S] [CommRing K] (g : S →+* K)
    (hg : Function.Injective g) (a : S) (hu : IsUnit (g a)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away a) a hu) := by
  have hl : ∀ y, IsLocalization.Away.lift (S := Localization.Away a) a hu
      (algebraMap _ (Localization.Away a) y) = g y := fun y ↦ IsLocalization.lift_eq _ y
  refine (IsLocalization.lift_injective_iff _).mpr fun x y ↦ ?_
  have hinj : Function.Injective (algebraMap S (Localization.Away a)) := fun x y h ↦
    hg (by rw [← hl x, ← hl y, h])
  exact ⟨fun h ↦ congrArg g (hinj h), fun h ↦ congrArg _ (hg h)⟩

/-- The lift to `K` of an element of the affine blow-up algebra `B[J/a]` lies in the image of `T`
when `T` contains the quotients `g (f j) * c` of the generators of `J`. -/
theorem lift_affineBlowup_mem_range {R B K T : Type*} [CommRing R] [CommRing B] [CommRing K]
    [CommRing T] {ι : Type*} (f : ι → R) (ψ : R →+* B) (φ : B →+* R) (g : R →+* K) (g' : B →+* K)
    (hg' : ∀ b, g' b = g (φ b)) (hgψ : ∀ r, g' (ψ r) = g r) (J : Ideal B)
    (hJ : J = Ideal.span (Set.range fun i ↦ ψ (f i))) (t : T →+* K) (ρ : R →+* T)
    (hρt : ∀ r, t (ρ r) = g r) (m : ι → T) (a : B) (c : K) (hu : IsUnit (g' a))
    (hac : g' a * c = 1) (hm : ∀ j, t (m j) = g (f j) * c) (z : affineBlowup J a) :
    IsLocalization.Away.lift (S := Localization.Away a) a hu (z : Localization.Away a) ∈
      t.range := by
  have hl : ∀ y, IsLocalization.Away.lift (S := Localization.Away a) a hu
      (algebraMap _ (Localization.Away a) y) = g' y := fun y ↦ IsLocalization.lift_eq _ y
  have hdiv : ∀ y ∈ J, g' y * c ∈ t.range := by
    intro y hy
    rw [hJ] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [hgψ]
      exact ⟨m j, hm j⟩
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
    | smul b y _ hy =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact mul_mem ⟨ρ (φ b), (hρt _).trans (hg' b).symm⟩ hy
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [lift_away_mk_of_mul_eq_one g' a c hu hac]
    exact hdiv y hy
  | algebraMap b =>
    rw [hl]
    exact ⟨ρ (φ b), (hρt _).trans (hg' b).symm⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- Every element of the subring generated by `g(R)` and the quotients `g (f j) * inv i` is the
lift of an element of the affine blow-up algebra `B[J/ψ (f i)]`. -/
theorem exists_lift_affineBlowup_eq_of_mem_closure {R B K : Type*} [CommRing R] [CommRing B]
    [CommRing K] {ι : Type*} (f : ι → R) (inv : ι → K) (ψ : R →+* B) (g : R →+* K) (g' : B →+* K)
    (hgψ : ∀ r, g' (ψ r) = g r) (J : Ideal B) (ha : ∀ j, ψ (f j) ∈ J) (i : ι)
    (hu : IsUnit (g' (ψ (f i)))) (hac : g' (ψ (f i)) * inv i = 1) {y : K}
    (hy : y ∈ Subring.closure (Set.range g ∪ Set.range fun j ↦ g (f j) * inv i)) :
    ∃ z : affineBlowup J (ψ (f i)),
      IsLocalization.Away.lift (S := Localization.Away (ψ (f i))) (ψ (f i)) hu
        (z : Localization.Away (ψ (f i))) = y := by
  have hlam_alg : ∀ b, IsLocalization.Away.lift (S := Localization.Away (ψ (f i))) (ψ (f i)) hu
      (algebraMap _ (Localization.Away (ψ (f i))) b) = g' b := fun b ↦ IsLocalization.lift_eq _ b
  induction hy using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨r, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨algebraMap _ _ (ψ r), by
        change IsLocalization.Away.lift (ψ (f i)) hu (algebraMap _ (Localization.Away (ψ (f i)))
          (ψ r)) = _
        rw [hlam_alg, hgψ]⟩
    · refine ⟨⟨Localization.mk (ψ (f j)) ⟨ψ (f i), Submonoid.mem_powers _⟩,
        Algebra.subset_adjoin ⟨ψ (f j), ha j, rfl⟩⟩, ?_⟩
      change IsLocalization.Away.lift (ψ (f i)) hu (Localization.mk _ _) = _
      rw [lift_away_mk_of_mul_eq_one g' _ _ hu hac, hgψ]
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := hz
    exact ⟨z + w, by simp⟩
  | neg y _ hy =>
    obtain ⟨z, rfl⟩ := hy
    exact ⟨-z, by simp⟩
  | mul y z _ _ hy hz =>
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := hz
    exact ⟨z * w, by simp⟩

/-- The affine blow-up algebra `B[J/ψ (f i)]` is isomorphic to a subring `T i` of `K` containing
`g(R)` and the quotients `g (f j) * inv i` and generated by them, compatibly with `R` and sending
`f j / f i` to `m i j`. -/
theorem exists_ringEquiv_affineBlowup_of_closure {R B K : Type*} [CommRing R] [CommRing B]
    [CommRing K] (g : R →+* K) (hg : Function.Injective g) {ι : Type*} (f : ι → R)
    (inv : ι → K) (hinv : ∀ i, g (f i) * inv i = 1) (ψ : R →+* B) (φ : B →+* R)
    (hφψ : ∀ r, φ (ψ r) = r) (hψφ : ∀ b, ψ (φ b) = b) (J : Ideal B)
    (hJ : J = Ideal.span (Set.range fun i ↦ ψ (f i))) (T : ι → Type*) [∀ i, CommRing (T i)]
    (t : ∀ i, T i →+* K) (ht : ∀ i, Function.Injective (t i)) (ρ : ∀ i, R →+* T i)
    (hρt : ∀ i r, t i (ρ i r) = g r) (m : ∀ i, ι → T i)
    (hm : ∀ i j, t i (m i j) = g (f j) * inv i)
    (hgen : ∀ i y, (∃ x, t i x = y) →
      y ∈ Subring.closure (Set.range g ∪ Set.range fun j ↦ g (f j) * inv i)) :
    ∃ θ : ∀ i, affineBlowup J (ψ (f i)) ≃+* T i,
      (∀ i r, θ i (algebraMap _ _ (ψ r)) = ρ i r) ∧
      ∀ i j (z : affineBlowup J (ψ (f i))),
        (z : Localization.Away (ψ (f i))) =
          algebraMap _ (Localization.Away (ψ (f i))) (ψ (f j)) *
            IsLocalization.Away.invSelf (ψ (f i)) → θ i z = m i j := by
  let g' : B →+* K := g.comp φ
  have hg' : ∀ b, g' b = g (φ b) := fun _ ↦ rfl
  have hgψ : ∀ r, g' (ψ r) = g r := fun r ↦ by rw [hg', hφψ]
  have hg_inj : Function.Injective g' :=
    hg.comp (fun x y h ↦ by
      rw [← hψφ x, ← hψφ y]; exact congrArg ψ h)
  have hinv' : ∀ i, g' (ψ (f i)) * inv i = 1 := fun i ↦ by rw [hgψ]; exact hinv i
  have hu : ∀ i, IsUnit (g' (ψ (f i))) := fun i ↦ IsUnit.of_mul_eq_one _ (hinv' i)
  have ha : ∀ i, ψ (f i) ∈ J := fun i ↦ hJ ▸ Ideal.subset_span ⟨i, rfl⟩
  let lam : ∀ i, Localization.Away (ψ (f i)) →+* K := fun i ↦
    IsLocalization.Away.lift (ψ (f i)) (hu i)
  have hlam_alg : ∀ i c, lam i (algebraMap _ (Localization.Away (ψ (f i))) c) = g' c := fun i c ↦
    IsLocalization.lift_eq _ c
  have hlam_inj : ∀ i, Function.Injective (lam i) := fun i ↦
    injective_lift_away g' hg_inj _ (hu i)
  have hmem : ∀ i (z : affineBlowup J (ψ (f i))), lam i z ∈ (t i).range := fun i z ↦
    lift_affineBlowup_mem_range f ψ φ g g' hg' hgψ J hJ (t i) (ρ i) (hρt i) (m i) _ (inv i)
      (hu i) (hinv' i) (hm i) z
  let θf : ∀ i, affineBlowup J (ψ (f i)) → T i := fun i z ↦ Classical.choose (hmem i z)
  have hθf : ∀ i z, t i (θf i z) = lam i z := fun i z ↦ Classical.choose_spec (hmem i z)
  let θhom : ∀ i, affineBlowup J (ψ (f i)) →+* T i := fun i ↦
    { toFun := θf i
      map_one' := ht i (by rw [hθf, map_one]; simp)
      map_mul' := fun x y ↦ ht i (by rw [hθf, map_mul, hθf, hθf]; simp)
      map_zero' := ht i (by rw [hθf, map_zero]; simp)
      map_add' := fun x y ↦ ht i (by rw [hθf, map_add, hθf, hθf]; simp) }
  have hθhom : ∀ i z, t i (θhom i z) = lam i z := hθf
  have hθ_bij : ∀ i, Function.Bijective (θhom i) := fun i ↦
    ⟨fun x y h ↦ Subtype.ext (hlam_inj i (by rw [← hθhom, ← hθhom, h])), fun y' ↦ by
      obtain ⟨z, hz⟩ := exists_lift_affineBlowup_eq_of_mem_closure f inv ψ g g' hgψ J ha i
        (hu i) (hinv' i) (hgen i (t i y') ⟨y', rfl⟩)
      exact ⟨z, ht i (by rw [hθhom]; exact hz)⟩⟩
  let θ : ∀ i, affineBlowup J (ψ (f i)) ≃+* T i := fun i ↦ RingEquiv.ofBijective _ (hθ_bij i)
  have hθ_val : ∀ i z, t i (θ i z) = lam i z := fun i z ↦ hθf i z
  refine ⟨θ, fun i r ↦ ht i (by
      rw [hθ_val, hρt]
      exact (hlam_alg i _).trans (hgψ r)), fun i j z hz ↦ ht i ?_⟩
  have hinvl : lam i (IsLocalization.Away.invSelf (ψ (f i))) = inv i := by
    calc _ = lam i (IsLocalization.Away.invSelf (ψ (f i))) *
          (g' (ψ (f i)) * inv i) := by rw [hinv', mul_one]
      _ = (lam i (IsLocalization.Away.invSelf (ψ (f i))) * g' (ψ (f i))) * inv i := by
        rw [mul_assoc]
      _ = _ := by
        rw [← hlam_alg, ← map_mul, mul_comm (IsLocalization.Away.invSelf _),
          IsLocalization.Away.mul_invSelf, map_one, one_mul]
  rw [hθ_val, hz, hm, map_mul, hlam_alg, hinvl, hgψ]

/-- Charts of the blow-up of `Spec R` along `I = (f i)ᵢ`, for an injective ring map `g : R → K`
with `g (f i)` invertible in `K` with inverse `inv i`. If `T i ⊆ K` is generated over `g(R)` by
the elements `g (f j) * inv i`, then `Bl_I (Spec R)` is covered by opens `W_i ≅ Spec (T i)`. -/
private theorem exists_opens_iso_spec_of_blowUp_of_closure_gen {R : Type w} [CommRing R] {K : Type*}
    [CommRing K] (g : R →+* K) (hg : Function.Injective g) {ι : Type*} (f : ι → R)
    (inv : ι → K) (hinv : ∀ i, g (f i) * inv i = 1) (I : Ideal R)
    (hI : I = Ideal.span (Set.range f)) (T : ι → Type w) [∀ i, CommRing (T i)]
    (t : ∀ i, T i →+* K) (ht : ∀ i, Function.Injective (t i)) (ρ : ∀ i, R →+* T i)
    (hρt : ∀ i r, t i (ρ i r) = g r) (m : ∀ i, ι → T i)
    (hm : ∀ i j, t i (m i j) = g (f j) * inv i)
    (hgen : ∀ i y, (∃ x, t i x = y) →
      y ∈ Subring.closure (Set.range g ∪ Set.range fun j ↦ g (f j) * inv i)) :
    let ℐ := Scheme.IdealSheafData.ofIdealTop
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
    ∃ (W : ι → (blowUp ℐ).Opens) (γ : ∀ i, (W i).toScheme ≅ Spec (.of (T i))),
      ⨆ i, W i = ⊤ ∧
      (∀ i, (γ i).hom ≫ Spec.map (CommRingCat.ofHom (ρ i)) =
        (W i).ι ≫ blowUpToBase ℐ) ∧
      ∀ i j, (γ i).inv ⁻¹ᵁ ((W i).ι ⁻¹ᵁ W j) = PrimeSpectrum.basicOpen (m i j) := by
  subst hI
  intro ℐ
  set e := Scheme.ΓSpecIso (CommRingCat.of R)
  set ψ : R →+* Γ(Spec (CommRingCat.of R), ⊤) := e.inv.hom
  set φ : Γ(Spec (CommRingCat.of R), ⊤) →+* R := e.hom.hom
  have hφψ : ∀ r, φ (ψ r) = r := fun r ↦ e.inv_hom_id_apply r
  have hψφ : ∀ r, ψ (φ r) = r := fun r ↦ e.hom_inv_id_apply r
  set U : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  set J := ℐ.ideal U
  have hJ : J = Ideal.span (Set.range fun i ↦ ψ (f i)) := ofIdealTop_ideal_top f
  have ha : ∀ i, ψ (f i) ∈ J := fun i ↦ hJ ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨θ, hθ_alg, hθ_div⟩ := exists_ringEquiv_affineBlowup_of_closure g hg f inv hinv ψ φ hφψ
    hψφ J hJ T t ht ρ hρt m hm hgen
  have hιiso : IsIso U.1.ι := by
    change IsIso (Scheme.topIso _).hom
    infer_instance
  choose δ hδh hδi using fun i ↦ exists_iso_spec_hom_eq_map_symm (θ i)
  let c : ∀ i, Spec (CommRingCat.of (affineBlowup J (ψ (f i)))) ⟶ blowUp ℐ := fun i ↦
    Stacks.Blowup.specAffineBlowupι J (ψ (f i)) (ha i) ≫
      Stacks.Blowup.blowUpChart ℐ U ≫ (Stacks.Blowup.blowUpOverIso ℐ).hom.left
  refine ⟨fun i ↦ (c i).opensRange, fun i ↦ (c i).isoOpensRange.symm ≪≫ δ i, ?_, ?_, ?_⟩
  · exact iSup_opensRange_specAffineBlowupι_comp_eq_top ℐ U hιiso (fun i ↦ ψ (f i)) ha hJ
  · intro i
    have hκ : (Stacks.RelativeProj.isAffineOpen U).isoSpec.inv ≫ U.1.ι = Spec.map e.inv :=
      isoSpec_inv_comp_ι_top _
    have hc := specAffineBlowupι_comp_blowUpChart_comp_blowUpToBase ℐ U _ (ha i)
    rw [hκ] at hc
    refine isoOpensRange_symm_trans_hom_comp (c i) (δ i) _ _ ?_
    rw [hδh, show c i ≫ blowUpToBase ℐ = _ from hc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact congrArg Subtype.val ((θ i).symm_apply_eq.mpr (hθ_alg i r).symm)
  · intro i j
    refine (preimage_isoOpensRange_symm_trans_inv (c i) (δ i) _).trans ?_
    rw [show c i ⁻¹ᵁ (c j).opensRange = _ from
        preimage_opensRange_specAffineBlowupι_comp ℐ U hιiso _ _ (ha i) (ha j),
      preimage_specAffineBlowupι_basicOpen J _ _ (ha i) (ha j), hδi, SpecMap_preimage_basicOpen]
    congr 1
    exact hθ_div i j _ (coe_reesAwayEquivAffineBlowup_isLocalizationElem J _ _ (ha i) (ha j))

/-- The product of the characters `χ^x` and `χ^y` is `χ^{x + y}`. -/
private theorem of'_mul_of' {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] (x y : M) :
    AddMonoidAlgebra.of' k M x * AddMonoidAlgebra.of' k M y =
      AddMonoidAlgebra.of' k M (x + y) := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

/-- The character `χ^0` is the unit of the monoid algebra. -/
private theorem of'_zero_eq_one {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] :
    AddMonoidAlgebra.of' k M 0 = 1 := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]

/-- The character `χ^x` of an element `x ∈ N` lies in `k[N]`. -/
private theorem of'_mem_supportedSubalgebra {k : Type u} [CommRing k] {M : Type v}
    [AddCommGroup M] {N : AddSubmonoid M} {x : M} (hx : x ∈ N) :
    AddMonoidAlgebra.of' k M x ∈ supportedSubalgebra k N := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
  rw [Finset.coe_singleton, Set.singleton_subset_iff]
  exact hx

/-- Every element of `k[P + ∑_{b ∈ A} ℕ (b - a)]` lies in the subring of `k[M]` generated by `k[P]`
and the characters `χ^b * χ^{-a}`, `b ∈ A`. -/
private theorem mem_closure_of_mem_supportedSubalgebra_sup_closure {k : Type u} [CommRing k]
    {M : Type v} [AddCommGroup M] (P : AddSubmonoid M) (A : Set M) (a : M)
    (y : AddMonoidAlgebra k M)
    (hy : ∃ x : supportedSubalgebra k (P ⊔ AddSubmonoid.closure ((fun b ↦ b - a) '' A)),
      (supportedSubalgebra k (P ⊔ AddSubmonoid.closure ((fun b ↦ b - a) '' A))).val.toRingHom x =
        y) :
    y ∈ Subring.closure (Set.range (supportedSubalgebra k P).val.toRingHom ∪
      Set.range fun b : A ↦ AddMonoidAlgebra.of' k M (b : M) * AddMonoidAlgebra.of' k M (-a)) := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := hy
  let C := Subring.closure (Set.range (supportedSubalgebra k P).val.toRingHom ∪
    Set.range fun b : A ↦ AddMonoidAlgebra.of' k M (b : M) * AddMonoidAlgebra.of' k M (-a))
  let Tm : AddSubmonoid M :=
    { carrier := {m | AddMonoidAlgebra.of' k M m ∈ C}
      zero_mem' := by
        change AddMonoidAlgebra.of' k M 0 ∈ C
        rw [of'_zero_eq_one]
        exact one_mem _
      add_mem' := by
        intro x z hx hz
        change AddMonoidAlgebra.of' k M (x + z) ∈ C
        rw [← of'_mul_of']
        exact mul_mem hx hz }
  have hP : P ≤ Tm := fun p hp ↦
    Subring.subset_closure
      (Or.inl ⟨⟨AddMonoidAlgebra.of' k M p, of'_mem_supportedSubalgebra hp⟩, rfl⟩)
  have hD : AddSubmonoid.closure ((fun b ↦ b - a) '' A) ≤ Tm := by
    refine AddSubmonoid.closure_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    refine Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, ?_⟩)
    change AddMonoidAlgebra.of' k M b * AddMonoidAlgebra.of' k M (-a) = _
    rw [of'_mul_of', ← sub_eq_add_neg]
  have key : ∀ y ∈ Submodule.span k ((fun m ↦ AddMonoidAlgebra.single m (1 : k)) ''
      ((P ⊔ AddSubmonoid.closure ((fun b ↦ b - a) '' A) : AddSubmonoid M) : Set M)), y ∈ C := by
    intro y hy'
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      exact (sup_le hP hD) hm
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Subring.subset_closure (Or.inl ?_)) hy
      exact ⟨algebraMap k (supportedSubalgebra k P) c, rfl⟩
  exact key y (by rw [← AddMonoidAlgebra.supported_eq_span_single]; exact hy)

/-- **Charts of the blow-up of a monomial ideal.** Let `P` be a submonoid of an abelian group
`M`, `A ⊆ P`, `I_A = (χ^a : a ∈ A) ⊆ k[P]` and `S_a = P + ∑_{b ∈ A} ℕ (b - a)`. Then the blow-up
of `Spec k[P]` along `I_A` is covered by opens `W_a`, `a ∈ A`, with isomorphisms
`γ_a : W_a ≅ Spec k[S_a]` over `Spec k[P]` such that `γ_a(W_a ∩ W_b) = D(χ^{b - a})`. -/
@[mmp "lem_tsr_blowup_chart"]
public theorem exists_opens_iso_spec_supportedSubalgebra_of_blowUp_monomialIdeal
    {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] (P : AddSubmonoid M)
    (A : Set M) (hA : A ⊆ P) :
    let ℐ := Scheme.IdealSheafData.ofIdealTop
      (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k P))).inv.hom
        (monomialIdeal k P A))
    let S : M → AddSubmonoid M := fun a ↦ P ⊔ AddSubmonoid.closure ((fun b ↦ b - a) '' A)
    ∃ (W : A → (blowUp ℐ).Opens)
      (γ : ∀ a : A, (W a).toScheme ≅ Spec (.of (supportedSubalgebra k (S a)))),
      ⨆ a, W a = ⊤ ∧
      (∀ a : A, (γ a).hom ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
          (show supportedSubalgebra k P ≤ supportedSubalgebra k (S a) from
            AddMonoidAlgebra.supported_mono (SetLike.coe_subset_coe.mpr le_sup_left))).toRingHom) =
        (W a).ι ≫ blowUpToBase ℐ) ∧
      ∀ a b : A, (γ a).inv ⁻¹ᵁ ((W a).ι ⁻¹ᵁ W b) =
        PrimeSpectrum.basicOpen (⟨AddMonoidAlgebra.of' k M (b - a), by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
          rw [Finset.coe_singleton, Set.singleton_subset_iff]
          exact le_sup_right (a := P)
            (AddSubmonoid.subset_closure ⟨b, b.2, rfl⟩)⟩ : supportedSubalgebra k (S a)) := by
  intro ℐ S
  classical
  have hP_le : ∀ a : A, supportedSubalgebra k P ≤ supportedSubalgebra k (S a) := fun a ↦
    AddMonoidAlgebra.supported_mono (SetLike.coe_subset_coe.mpr le_sup_left)
  let f : A → supportedSubalgebra k P := fun a ↦
    ⟨AddMonoidAlgebra.of' k M a, of'_mem_supportedSubalgebra (hA a.2)⟩
  have hmon : monomialIdeal k P A = Ideal.span (Set.range f) := by
    unfold monomialIdeal
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_range]
    refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext h⟩, ?_⟩
    rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  have hdiff : ∀ i j : A,
      AddMonoidAlgebra.of' k M ((j : M) - i) ∈ supportedSubalgebra k (S i) := fun i j ↦
    of'_mem_supportedSubalgebra (N := S i)
      (le_sup_right (a := P) (AddSubmonoid.subset_closure ⟨j, j.2, rfl⟩))
  have hinv : ∀ i : A, (supportedSubalgebra k P).val.toRingHom (f i) *
      AddMonoidAlgebra.of' k M (-(i : M)) = 1 := fun i ↦ by
    change AddMonoidAlgebra.of' k M (i : M) * AddMonoidAlgebra.of' k M (-(i : M)) = 1
    rw [of'_mul_of', add_neg_cancel, of'_zero_eq_one]
  exact exists_opens_iso_spec_of_blowUp_of_closure_gen (supportedSubalgebra k P).val.toRingHom
    Subtype.val_injective f (fun i ↦ AddMonoidAlgebra.of' k M (-(i : M))) hinv
    (monomialIdeal k P A) hmon (fun i ↦ supportedSubalgebra k (S i))
    (fun i ↦ (supportedSubalgebra k (S i)).val.toRingHom) (fun i ↦ Subtype.val_injective)
    (fun i ↦ (Subalgebra.inclusion (hP_le i)).toRingHom) (fun _ _ ↦ rfl)
    (fun i j ↦ ⟨AddMonoidAlgebra.of' k M ((j : M) - i), hdiff i j⟩)
    (fun i j ↦ by
      change AddMonoidAlgebra.of' k M ((j : M) - i) =
        AddMonoidAlgebra.of' k M (j : M) * AddMonoidAlgebra.of' k M (-(i : M))
      rw [of'_mul_of', ← sub_eq_add_neg])
    (fun i y hy ↦ mem_closure_of_mem_supportedSubalgebra_sup_closure P A i y hy)

end MMP
