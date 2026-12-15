module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.LinearAlgebra.LatticePairing
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Normalization.SmoothBaseChange
import all MMP.AlgebraicGeometry.Toric.LatticeBaseChangeNormalization
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.BaseChange

/-!
# Normalizing a toroidal chart pulled back by a Kummer map

Let `k` be an algebraically closed field of characteristic zero, let `N` be a lattice, let
`σ ⊆ N_ℝ` be a rational polyhedral cone with affine toric variety `X_σ`, and let `φ : N → ℤ^n` be
a homomorphism with `φ_ℝ(σ) ⊆ ℝ^n_{≥0}` and `φ ⊗ ℚ` surjective, inducing the toric morphism
`X_φ : X_σ → 𝔸^n`. Write `e_1^*, …, e_n^*` for the coordinate functionals on `ℤ^n`. Let
`m_1, …, m_n` be positive integers and `[m] : 𝔸^n → 𝔸^n`, `(t_l)_l ↦ (t_l^{m_l})_l`. Let
`N^♭ = {x ∈ N : m_j ∣ ⟨e_j^*, φ(x)⟩ for all j}`, let `φ^♭ : N^♭ → ℤ^n` be
`x ↦ (⟨e_j^*, φ(x)⟩ / m_j)_j`, and let `X_{σ, N^♭}` be the affine toric variety of `σ` regarded
as a cone in `N^♭_ℝ`, with toric morphism `X_{φ^♭} : X_{σ, N^♭} → 𝔸^n`. Let `V'` be a
`k`-scheme with a smooth morphism `z' : V' → 𝔸^n`, and let `c' : W' → X_σ ×_{𝔸^n} V'` be étale,
the fibre product being formed with `X_φ` and `[m] ∘ z'`. Then the normalization `W'^ν` of `W'`
admits an étale morphism of `V'`-schemes `c^ν : W'^ν → ∐_{γ ∈ C} X_{σ, N^♭} ×_{𝔸^n} V'` for a
finite nonempty set `C`, each fibre product being formed with `X_{φ^♭}` and `z'`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_etale_normalizationScheme_sigma_pullback`: the
  normalization of `W'` admits an étale morphism of `V'`-schemes to a finite nonempty coproduct of
  copies of `X_{σ, N^♭} ×_{𝔸^n} V'`.

## Implementation notes

* Abramovich–Karu work over `ℂ`; here the base field is any algebraically closed field `k` of
  characteristic zero.
* The coordinates `{1, …, n}` are `Fin n`. The lattice `N` lies in `Type`, its dual lattice is
  `Module.Dual ℤ N` with the evaluation pairing, `ℝ^n_{≥0}` is cut out by the coordinate
  functionals `LinearMap.proj j`, and `X_φ : X_σ → 𝔸^n` is `toricMorphism` of `φ` followed by the
  identification `X_{ℝ^n_{≥0}} ≅ 𝔸^n` given by the characters `χ^{e_j^*}`.
* `N^♭` is `Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j})`, and `φ^♭` is any
  linear map with `m_j * φ^♭(n)_j = φ(n)_j`, which determines it; the cone `σ`, regarded in
  `N^♭_ℝ`, is its preimage under the real extension of the inclusion `N^♭ ⊆ N`.
* `V'` is a `k`-scheme through `s_{V'}`, and `z'` is `AffineSpace.homOfVector` of its coordinates;
  `[m] ∘ z'` is the morphism with coordinates `z'_j ^ m_j`.
* The normalization is `AlgebraicGeometry.Scheme.normalizationScheme`, which takes a proof that
  every quasi-compact open of `W'` has finitely many irreducible components; the statement is
  quantified over such a proof. The hypotheses of Abramovich–Karu that `V'` and `W'` are of
  finite type over `k` serve only to provide this; they are omitted (local finiteness of type is
  in any case implied by the smoothness of `z'` and the étaleness of `c'`).
* The disjoint union is the coproduct of schemes, mapping to `V'` by `Sigma.desc` of the second
  projections.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], §5
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

/-- Fibre products commute with finite coproducts. -/
private theorem exists_iso_sigma_pullback {S V : Scheme.{u}} {κ : Type u} [Finite κ]
    {X : κ → Scheme.{u}} (f : ∀ i, X i ⟶ S) (z : V ⟶ S) :
    ∃ e : (∐ fun i => pullback (f i) z) ≅ pullback (Sigma.desc f) z,
      e.hom ≫ pullback.snd (Sigma.desc f) z = Sigma.desc (fun i => pullback.snd (f i) z) := by
  classical
  let c0 : Cofan X := Cofan.mk (∐ X) (fun i => Sigma.ι X i)
  have hc0 : IsColimit c0 := coproductIsCoproduct X
  have hU := FinitaryPreExtensive.isUniversal_finiteCoproducts (c := c0) hc0
  let c' : Cofan (fun i => pullback (f i) z) := Cofan.mk (pullback (Sigma.desc f) z)
    (fun i => pullback.lift (pullback.fst (f i) z ≫ Sigma.ι X i) (pullback.snd (f i) z)
      (by rw [Category.assoc, Sigma.ι_desc, pullback.condition]))
  let α : Discrete.functor (fun i => pullback (f i) z) ⟶ Discrete.functor X :=
    Discrete.natTrans (fun i => pullback.fst (f i.as) z)
  have hα : α ≫ c0.ι = c'.ι ≫ (Functor.const _).map (pullback.fst (Sigma.desc f) z) := by
    ext ⟨i⟩
    simp [α, c0, c']
  have hpb : ∀ j : Discrete κ, IsPullback (c'.ι.app j) (α.app j) (pullback.fst (Sigma.desc f) z)
      (c0.ι.app j) := by
    rintro ⟨i⟩
    have h1 : IsPullback (pullback.snd (f i) z) (pullback.fst (f i) z) z
        (Sigma.ι X i ≫ Sigma.desc f) := by
      rw [Sigma.ι_desc]
      exact (IsPullback.of_hasPullback (f i) z).flip
    have h2 : IsPullback (pullback.snd (Sigma.desc f) z) (pullback.fst (Sigma.desc f) z) z
        (Sigma.desc f) := (IsPullback.of_hasPullback (Sigma.desc f) z).flip
    have := IsPullback.of_right (h₁₁ := pullback.lift (pullback.fst (f i) z ≫ Sigma.ι X i)
        (pullback.snd (f i) z) (by rw [Category.assoc, Sigma.ι_desc, pullback.condition]))
      (h₁₂ := pullback.snd (Sigma.desc f) z) (v₁₁ := pullback.fst (f i) z)
      (v₁₂ := pullback.fst (Sigma.desc f) z) (h₂₁ := Sigma.ι X i) (h₂₂ := Sigma.desc f)
      (by simpa using h1) (by simp) h2
    exact this
  obtain ⟨hcol⟩ := hU c' α (pullback.fst (Sigma.desc f) z) hα
    (NatTrans.Equifibered.of_discrete α) hpb
  refine ⟨IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) hcol, ?_⟩
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_desc]
  have := IsColimit.comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct (fun i => pullback (f i) z)) hcol ⟨i⟩
  rw [← Category.assoc]
  erw [this]
  exact pullback.lift_snd _ _ _

/-- If the normalization of `Y = X_σ ×_O O` is a disjoint union of copies of `Xt` over `O`, then,
since normalization commutes with the smooth base changes along `z` and `c'`, the normalization of
`W` admits an étale morphism over `V` to a disjoint union of copies of `Xt ×_A V`. -/
private theorem exists_etale_normalization_sigma_pullback_abstract
    {Xs O A V W Xt : Scheme.{u}} (Θ : O ⟶ A) [IsIso Θ] (Xφ : Xs ⟶ O) (Xm : O ⟶ O) (μ : A ⟶ A)
    (hXm : Xm ≫ Θ = Θ ≫ μ) (z zm : V ⟶ A) [Smooth z] (hzm : zm = z ≫ μ) (Xφ' : Xt ⟶ O)
    (hLat : ∃ hY : ∀ U : (pullback Xφ Xm).Opens,
        IsCompact (U : Set (pullback Xφ Xm : Scheme.{u})) → (irreducibleComponents U).Finite,
      ∃ (κ : Type u) (_ : Finite κ) (_ : Nonempty κ)
        (e : (pullback Xφ Xm).normalizationScheme hY ≅ ∐ fun _ : κ => Xt),
        e.hom ≫ Sigma.desc (fun _ => Xφ') =
          (pullback Xφ Xm).normalization hY ≫ pullback.snd Xφ Xm)
    (c' : W ⟶ pullback (Xφ ≫ Θ) zm) [Etale c']
    (hW : ∀ U : W.Opens, IsCompact (U : Set W) → (irreducibleComponents U).Finite) :
    ∃ (C : Type u) (_ : Finite C) (_ : Nonempty C)
      (cν : W.normalizationScheme hW ⟶ ∐ fun _ : C => pullback (Xφ' ≫ Θ) z),
      Etale cν ∧ cν ≫ Sigma.desc (fun _ => pullback.snd _ _) =
        W.normalization hW ≫ c' ≫ pullback.snd _ _ := by
  subst hzm
  obtain ⟨hY, κ, hκ, hn, e, he⟩ := hLat
  let π₂ : pullback Xφ Xm ⟶ A := pullback.snd Xφ Xm ≫ Θ
  have hS1 : IsPullback (pullback.fst Xφ Xm) π₂ (Xφ ≫ Θ) μ := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback Xφ Xm) (Iso.refl _) (Iso.refl _)
      (asIso Θ) (asIso Θ) ?_ ?_ ?_ ?_
    · simp
    · simp [π₂]
    · simp
    · simpa using hXm
  have hS2 : IsPullback (pullback.fst π₂ z ≫ pullback.fst Xφ Xm) (pullback.snd π₂ z)
      (Xφ ≫ Θ) (z ≫ μ) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback π₂ z) hS1
  let ρ : pullback π₂ z ≅ pullback (Xφ ≫ Θ) (z ≫ μ) := hS2.isoPullback
  have hρ : ρ.hom ≫ pullback.snd (Xφ ≫ Θ) (z ≫ μ) = pullback.snd π₂ z := hS2.isoPullback_hom_snd
  have hP := finite_irreducibleComponents_of_smooth (pullback.fst π₂ z) hY
  let c'' : W ⟶ pullback π₂ z := c' ≫ ρ.inv
  haveI : Etale c'' := inferInstance
  obtain ⟨e1, he1⟩ := exists_iso_pullback_normalization_of_smooth (pullback.fst π₂ z) hY hP
  obtain ⟨e2, he2⟩ := exists_iso_pullback_normalization_of_smooth c'' hP hW
  let cν₁ : W.normalizationScheme hW ⟶
      pullback (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY) :=
    e2.inv ≫ pullback.snd c'' ((pullback π₂ z).normalization hP) ≫ e1.inv
  haveI : Etale cν₁ := inferInstance
  have hR : IsPullback (pullback.snd (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY))
      (pullback.fst (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY) ≫ pullback.snd π₂ z)
      ((pullback Xφ Xm).normalization hY ≫ π₂) z :=
    IsPullback.paste_vert
      (IsPullback.of_hasPullback (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY)).flip
      (IsPullback.of_hasPullback π₂ z)
  have hdesc : Sigma.desc (fun _ : κ => Xφ' ≫ Θ) = Sigma.desc (fun _ : κ => Xφ') ≫ Θ :=
    Sigma.hom_ext _ _ fun i => by simp
  have hR2 : IsPullback
      (pullback.snd (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY) ≫ e.hom)
      (pullback.fst (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY) ≫ pullback.snd π₂ z)
      (Sigma.desc (fun _ : κ => Xφ' ≫ Θ)) z := by
    refine IsPullback.of_iso hR (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · rw [hdesc]
      simp only [Iso.refl_hom, Category.comp_id]
      rw [← Category.assoc e.hom, he]
      simp [π₂]
    · simp
  let τ := hR2.isoPullback
  have hτ : τ.hom ≫ pullback.snd (Sigma.desc (fun _ : κ => Xφ' ≫ Θ)) z =
      pullback.fst (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY) ≫
        pullback.snd π₂ z := hR2.isoPullback_hom_snd
  obtain ⟨eD, heD⟩ := exists_iso_sigma_pullback (fun _ : κ => Xφ' ≫ Θ) z
  refine ⟨κ, hκ, hn, cν₁ ≫ τ.hom ≫ eD.inv, inferInstance, ?_⟩
  have h1 : eD.inv ≫ Sigma.desc (fun _ : κ => pullback.snd (Xφ' ≫ Θ) z) =
      pullback.snd (Sigma.desc (fun _ : κ => Xφ' ≫ Θ)) z := (Iso.inv_comp_eq eD).2 heD.symm
  have h2 : e1.inv ≫ pullback.fst (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY) =
      (pullback π₂ z).normalization hP := (Iso.inv_comp_eq e1).2 he1.symm
  have h3 : e2.inv ≫ pullback.fst c'' ((pullback π₂ z).normalization hP) =
      W.normalization hW := (Iso.inv_comp_eq e2).2 he2.symm
  have h4 : ρ.inv ≫ pullback.snd π₂ z = pullback.snd (Xφ ≫ Θ) (z ≫ μ) :=
    (Iso.inv_comp_eq ρ).2 hρ.symm
  have h5 : cν₁ ≫ pullback.fst (pullback.fst π₂ z) ((pullback Xφ Xm).normalization hY) =
      W.normalization hW ≫ c'' := by
    show (e2.inv ≫ pullback.snd c'' _ ≫ e1.inv) ≫ pullback.fst _ _ = _
    rw [Category.assoc, Category.assoc, h2, ← pullback.condition, ← Category.assoc, h3]
  simp only [Category.assoc]
  rw [h1, hτ, ← Category.assoc cν₁, h5]
  show W.normalization hW ≫ (c' ≫ ρ.inv) ≫ pullback.snd π₂ z = _
  rw [Category.assoc, h4]

/-- The coordinates `z_j ^ m_j` define the composite of the coordinates `z_j` with the Kummer map
of `𝔸^n`. -/
private theorem homOfVector_pow_eq_comp_monomialMap {k : Type u} [Field k] {n : ℕ}
    {V : Scheme.{u}} (s : V ⟶ Spec (.of k)) (z : Fin n → Γ(V, ⊤)) (m : Fin n → ℕ) :
    AffineSpace.homOfVector s (fun j : ULift.{u} (Fin n) => z j.down ^ m j.down) =
      AffineSpace.homOfVector s (fun j : ULift.{u} (Fin n) => z j.down) ≫
        monomialMap k (Fin n) (Fin n)
          (fun j l => (Matrix.diagonal (fun j : Fin n => (m j : ℤ))) j l) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [AffineSpace.homOfVector_over, Category.assoc, monomialMap, AffineSpace.homOfVector_over,
      AffineSpace.homOfVector_over]
  · intro i
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [monomialMap, AffineSpace.homOfVector_appTop_coord]
    simp only [map_prod, map_pow, AffineSpace.homOfVector_appTop_coord]
    rw [Finset.prod_eq_single i]
    · simp
    · intro l _ hl
      have : (Matrix.diagonal (fun j : Fin n => (m j : ℤ))) i.down l.down = 0 :=
        Matrix.diagonal_apply_ne _ (fun h => hl (ULift.ext h.symm))
      rw [this, Int.toNat_zero, pow_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- **Normalizing a toroidal chart pulled back by a Kummer map.** Let `σ ⊆ N_ℝ` be a cone and
`φ : N → ℤ^n` with `φ_ℝ(σ) ⊆ ℝ^n_{≥0}` and `φ ⊗ ℚ` surjective, let `m` be positive,
`N^♭ = {x ∈ N : m_j ∣ φ(x)_j}` and `φ^♭ : N^♭ → ℤ^n` with `m_j * φ^♭(x)_j = φ(x)_j`. Let
`z' : V' → 𝔸^n` be smooth and `c' : W' → X_σ ×_{𝔸^n} V'` étale, the fibre product formed with
`X_φ` and `[m] ∘ z'`. Then there are a finite nonempty `C` and an étale
`c^ν : W'^ν → ∐_{γ ∈ C} X_{σ, N^♭} ×_{𝔸^n} V'`, the fibre products formed with `X_{φ^♭}` and
`z'`, such that `pr_{V'} ∘ c^ν = pr_{V'} ∘ c' ∘ ν` for the normalization `ν : W'^ν → W'`. -/
@[mmp "lem_tsr_ak_reduced_fibres_given_cover_toric_normalization"]
public theorem PointedCone.IsRationalPolyhedral.exists_etale_normalizationScheme_sigma_pullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (hφ : Function.Surjective (φ.baseChange ℚ))
    {m : Fin n → ℕ} (hm : ∀ j, 0 < m j)
    {φ' : Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {(m j : ℤ)}) →ₗ[ℤ]
      (Fin n → ℤ)}
    (hφ' : ∀ x j, (m j : ℤ) * φ' x j = φ x j)
    {V' : Scheme.{u}} (sV' : V' ⟶ Spec (.of k)) (z' : Fin n → Γ(V', ⊤))
    (hz' : Smooth (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down))
    {W' : Scheme.{u}}
    (c' : W' ⟶ pullback
      (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
          (fun _ _ => rfl) hφσ ≫
        AffineSpace.homOfVector
          (Spec.map (CommRingCat.ofHom (algebraMap k _)))
          (fun j : ULift.{u} (Fin n) =>
            (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              rw [AddMonoidAlgebra.coeff_single]
              refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
              simp only [Finset.coe_singleton, Set.singleton_subset_iff]
              exact fun _ hu => hu j.down⟩))
      (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down ^ m j.down))
    (hc' : Etale c')
    (hW' : ∀ U : W'.Opens, IsCompact (U : Set W') → (irreducibleComponents U).Finite) :
    ∃ (C : Type u) (_ : Finite C) (_ : Nonempty C)
      (cν : W'.normalizationScheme hW' ⟶ ∐ fun _ : C => pullback
        (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ' φ'.dualMap
            (fun _ _ => rfl)
            (σ := ((Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {(m j : ℤ)})).subtype.baseChange
              ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)))
            (σ' := {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
              (1 ⊗ₜ LinearMap.proj j)})
            (by
              intro u hu j
              have key : ∀ v,
                  pairingBaseChange ℝ
                    (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
                    (φ.baseChange ℝ ((Submodule.comap φ
                      (Submodule.pi Set.univ fun j => Ideal.span {(m j : ℤ)})).subtype.baseChange ℝ v))
                    (1 ⊗ₜ LinearMap.proj j) =
                  ((m j : ℤ) : ℝ) * pairingBaseChange ℝ
                    (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
                    (φ'.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) := by
                intro v
                induction v using TensorProduct.induction_on with
                | zero => simp
                | tmul a c => simp [← hφ']; ring
                | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
              have h := hφσ hu j
              rw [key] at h
              exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm j)).1 h) ≫
          AffineSpace.homOfVector
            (Spec.map (CommRingCat.ofHom (algebraMap k _)))
            (fun j : ULift.{u} (Fin n) =>
              (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
                classical
                rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
                rw [AddMonoidAlgebra.coeff_single]
                refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
                simp only [Finset.coe_singleton, Set.singleton_subset_iff]
                exact fun _ hu => hu j.down⟩))
        (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down)),
      Etale cν ∧
        cν ≫ Sigma.desc (fun _ => pullback.snd _ _) = W'.normalization hW' ≫ c' ≫ pullback.snd _ _ := by
  classical
  haveI : Etale c' := hc'
  haveI : Smooth (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down) := hz'
  have hm' : ∀ j, 0 < (m j : ℤ) := fun j => by exact_mod_cast hm j
  have hLat := PointedCone.IsRationalPolyhedral.exists_normalizationScheme_pullback_iso_sigma
    (k := k) (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)) (ψ := φ.dualMap) hσ hσs
    hφ (fun _ _ => rfl) hφσ (m := fun j => (m j : ℤ)) hm' (φ' := φ') hφ'
  have hdiag : ∀ j l, 0 ≤ (Matrix.diagonal (fun j : Fin n => (m j : ℤ))) j l := by
    intro j l
    by_cases h : j = l
    · subst h; simpa using (hm' j).le
    · simp [Matrix.diagonal_apply_ne _ h]
  have hcomm := thetaOrth_comm k (ι := Fin n) (κ := Fin n)
    (Matrix.diagonal (fun j : Fin n => (m j : ℤ))) hdiag (mapsTo_diag _ hm')
  haveI := isIso_thetaOrth k (Fin n)
  have key := exists_etale_normalization_sigma_pullback_abstract (W := W')
    (thetaOrth k (Fin n)) _ _ _ hcomm
    (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down)
    (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down ^ m j.down)
    (homOfVector_pow_eq_comp_monomialMap sV' z' m) _ hLat c' hW'
  obtain ⟨C, hC, hne, cν, het, hcomp⟩ := key
  exact ⟨C, hC, hne, cν, het, hcomp⟩

end MMP
