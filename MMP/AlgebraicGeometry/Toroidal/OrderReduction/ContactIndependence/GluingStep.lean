module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.GluingNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# Reduced pullbacks along two smooth morphisms with a common blow-up tower

Let `k` be a field, let `(B, D_B)` be a log smooth scheme over `k`, let `f : Y ⟶ B` be a log smooth
scheme over `B` with boundary `D_Y`, let `ψ, χ : W̄ ⟶ Y` be two smooth morphisms, and let `σ` be a
cobordant sequence of length `n` on `Y` with stages `Y = Y_0, …, Y_n`, centres `(K_i, d_i)` on
`Y_i` and exceptional coordinates `s_{i+1}` on `Y_{i+1}`, such that `K_i = J_{d_i}(K_i, d_i)` for
every `i < n`, where `J_e(K, d)` is `weightedSectionIdeal`. Suppose that `σ` carries a tower of
schemes `W̄_i` with morphisms `ψ_i, χ_i : W̄_i ⟶ Y_i` and `π_i : W̄_i ⟶ W̄`, such that `π_0` is an
isomorphism, `ψ_0 = π_0 ψ`, `χ_0 = π_0 χ`, and `W̄_{i+1}` is the cobordant blow-up of `W̄_i` along
`(ψ_i^* K_i)^{1/d_i}`, cartesian over both `ψ_i` and `χ_i`, with exceptional coordinate
`ψ_{i+1}^* s_{i+1} = χ_{i+1}^* s_{i+1}`, and with `J_e(ψ_i^* K_i, d_i) = J_e(χ_i^* K_i, d_i)` for
all `e`.

Let `λ` be a labelling of the indices of `σ`, and let `(τ, λ')` be a reduced pullback of `(σ, λ)`
along `χ` (`CobordantSequence.IsReducedPullback`), with stages `Y^{(0)}, …, Y^{(n)}` and morphisms
`h^χ_i : Y^{(i)} ⟶ Y_i`. Then there are morphisms `ε_i : Y^{(i)} ⟶ W̄_i` with `χ_i ε_i = h^χ_i`,
and `(τ, λ')` is also a reduced pullback of `(σ, λ)` along `ψ`, with morphisms `ψ_i ε_i`. The key
identity is `ψ_i^* K_i = J_{d_i}(ψ_i^* K_i, d_i) = J_{d_i}(χ_i^* K_i, d_i) = χ_i^* K_i`, which
holds because `ψ_i` and `χ_i` are smooth.

## Main results

* `CobordantSequence.IsReducedPullback.exists_isReducedPullback_of_gluingNeighbourhood`: a reduced
  pullback `(τ, λ')` of `(σ, λ)` along `χ` with last morphism `h^χ_n` is a reduced pullback along
  `ψ`, with last morphism `ψ_n ε_n`, where `χ_n ε_n = h^χ_n`.

## Implementation notes

* The tower `(W̄_i, ψ_i, χ_i, π_i)` is stated by recursion on `σ` as a predicate on its last
  stage. Maximal contacts and admissibility of `σ` are not assumed, and `ψ, χ` are only assumed
  smooth.
* The condition `K_i = J_{d_i}(K_i, d_i)` on all centres of `σ` is stated by recursion on `σ`: it
  is `True` on the empty sequence and adds the condition for the last centre at each step.
* `CobordantSequence.IsReducedPullback` records only the last morphism `Y^{(n)} ⟶ Y_n`; accordingly
  the conclusion records only `ε_n`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace CobordantSequence

namespace IsReducedPullback

/-- Let `ψ, χ : W̄ ⟶ Y` be smooth and `S` a cobordant sequence on `Y` whose centres `(K_i, d_i)`
satisfy `K_i = J_{d_i}(K_i, d_i)`, with a tower `(W̄_i, ψ_i, χ_i, π_i)` of cobordant blow-ups of
`W̄` along the pulled-back centres, cartesian over both `ψ_i` and `χ_i`, whose last stage is
`(Z, ψZ, χZ, πZ)`. If `(τ, l')` is the reduced pullback of `(S, l)` along `χ` with last morphism
`hχ : Z' ⟶ X` from the last stage `Z'` of `τ`, then there is `ε : Z' ⟶ Z` with `ε ≫ χZ = hχ`,
and `(τ, l')` is also the reduced pullback of `(S, l)` along `ψ`, with last morphism `ε ≫ ψZ`. -/
@[mmp "lem_tzn1_al_contact_independence_gluing_step"]
public theorem exists_isReducedPullback_of_gluingNeighbourhood {k : Type u} [Field k]
    {B Y W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {ψ χ : W ⟶ Y} [Smooth ψ] [Smooth χ]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DY n X fX DX act s}
    -- every centre `(K, d)` of `S` satisfies `K = J_d(K, d)`
    (hS : CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
      (fun {_ _ _ _ _ _} _ K d _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦
        ih ∧ K = weightedSectionIdeal K d d) S)
    -- the last stage `(Z, ψZ, χZ, πZ)` of the tower of the gluing neighbourhood for `S`
    {Z : Scheme.{u}} {ψZ χZ : Z ⟶ X} {πZ : Z ⟶ W}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk ((ψZ ≫ fX) ≫ sB))}
    (hT : CobordantSequence.rec
      (motive := fun n X fX _ _ _ _ ↦ (Z : Scheme.{u}) → (ψZ χZ : Z ⟶ X) → (Z ⟶ W) →
        ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
          (Over.mk ((ψZ ≫ fX) ≫ sB)) → Prop)
      (fun _ _ ψ₀ χ₀ π₀ _ ↦ IsIso π₀ ∧ ψ₀ = π₀ ≫ ψ ∧ χ₀ = π₀ ≫ χ)
      (fun {n₀ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ act₁ _ _ _ _ _ ih Z₁ ψ₁ χ₁ π₁ a₁ ↦
        ∃ (Z₀ : Scheme.{u}) (ψ₀ χ₀ : Z₀ ⟶ X₀) (π₀ : Z₀ ⟶ W)
          (a₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₀).X
            (Over.mk ((ψ₀ ≫ fX₀) ≫ sB)))
          (σ' : Z₁ ⟶ Z₀) (s' : Γ(Z₁, ⊤))
          (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ' ≫ (ψ₀ ≫ fX₀) ≫ sB))),
          ih Z₀ ψ₀ χ₀ π₀ a₀ ∧
          (∀ e : ℤ, weightedSectionIdeal (K₀.comap χ₀) d₀ e =
            weightedSectionIdeal (K₀.comap ψ₀) d₀ e) ∧
          IsCobordantBlowup ((ψ₀ ≫ fX₀) ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
          π₁ = σ' ≫ π₀ ∧ IsPullback ψ₁ σ' σ ψ₀ ∧ IsPullback χ₁ σ' σ χ₀ ∧
          ψ₁.appTop s₁ = s' ∧ χ₁.appTop s₁ = s' ∧
          a₁.smul.left ≫ ψ₁ = (_ ◁ Over.homMk ψ₁ ≫ act₁.smul).left ∧
          (∃ h : χ₁ ≫ σ ≫ fX₀ = ψ₁ ≫ σ ≫ fX₀,
            a₁.smul.left ≫ χ₁ = (_ ◁ Over.homMk (V := Over.mk ((σ ≫ fX₀) ≫ sB)) χ₁
              (by simp [reassoc_of% h]) ≫ act₁.smul).left) ∧
          a₁.smul.left ≫ π₁ = (snd _ (Over.mk ((ψ₁ ≫ σ ≫ fX₀) ≫ sB))).left ≫ π₁)
      S Z ψZ χZ πZ actZ)
    -- a reduced pullback `(τ, l')` of `(S, l)` along `χ`, with last morphism `hχ`
    {B' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fW : W ⟶ B'}
    {DW : W.IdealSheafData} {l : Fin n → Label}
    {m : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B'} {DZ' : Z'.IdealSheafData}
    {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ' ≫ sB'))}
    {t : Fin m → Γ(Z', ⊤)} {τ : CobordantSequence sB' DB' fW DW m Z' fZ' DZ' actZ' t}
    {l' : Fin m → Label} {hχ : Z' ⟶ X}
    (H : IsReducedPullback χ S l τ l' hχ) :
    ∃ ε : Z' ⟶ Z, ε ≫ χZ = hχ ∧ IsReducedPullback ψ S l τ l' (ε ≫ ψZ) := by
  suffices key : (Smooth ψZ ∧ Smooth χZ) ∧
      ∃ ε : Z' ⟶ Z, ε ≫ χZ = hχ ∧ IsReducedPullback ψ S l τ l' (ε ≫ ψZ) from key.2
  induction H generalizing Z πZ with
  | nil hW hY =>
    obtain ⟨hπ, rfl, rfl⟩ := hT
    refine ⟨⟨inferInstance, inferInstance⟩, inv πZ, by simp, ?_⟩
    rw [IsIso.inv_hom_id_assoc]
    exact .nil hW hY
  | @keep n₀ X₀ fX₀ DX₀ act₀ s₀ S₀ l₀ m₀ Zτ fZτ DZτ actZτ t₀ τ₀ l₀' h K d hK cK cW X₁ σ s act₁
      iCB sσ ss hX₁ hact₁ hK' cK' cW' Zτ' στ sτ actZτ' iCB' sσ' ss' hZτ' hactZτ' H₀ hne μ h'
      comp_σ appTop_s ih =>
    obtain ⟨hS₀, hKd⟩ := hS
    obtain ⟨Z₀, ψ₀, χ₀, π₀, a₀, σ', s', -, hT₀, hJ, -, -, hpbψ, hpbχ, hψs, hχs, -⟩ := hT
    obtain ⟨⟨hψ₀, hχ₀⟩, ε₀, rfl, H₀'⟩ := ih hS₀ hT₀
    have hψZ : Smooth ψZ := MorphismProperty.of_isPullback (P := @Smooth) hpbψ.flip hψ₀
    have hχZ : Smooth χZ := MorphismProperty.of_isPullback (P := @Smooth) hpbχ.flip hχ₀
    have hKψχ : K.comap ψ₀ = K.comap χ₀ := by
      rw [hKd, ← weightedSectionIdeal_comap_of_smooth ψ₀ K hK.pos,
        ← weightedSectionIdeal_comap_of_smooth χ₀ K hK.pos, hJ]
    have heq : K.comap (ε₀ ≫ χ₀) = K.comap (ε₀ ≫ ψ₀) := by
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hKψχ]
    let ε := hpbχ.lift h' (στ ≫ ε₀) (by rw [comp_σ, Category.assoc])
    have hε₁ : ε ≫ χZ = h' := hpbχ.lift_fst _ _ _
    have hε₂ : ε ≫ σ' = στ ≫ ε₀ := hpbχ.lift_snd _ _ _
    refine ⟨⟨hψZ, hχZ⟩, ε, hε₁, ?_⟩
    revert hK' cK' cW' iCB' hne
    rw [heq]
    intro hK' cK' cW' iCB' hne
    refine IsReducedPullback.keep H₀' hne μ (ε ≫ ψZ)
      (by rw [Category.assoc, hpbψ.w, ← Category.assoc, hε₂, Category.assoc]) ?_
    rw [← appTop_s, ← hε₁]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψs, hχs]
  | @delete n₀ X₀ fX₀ DX₀ act₀ s₀ S₀ l₀ m₀ Zτ fZτ DZτ actZτ t₀ τ₀ l₀' h K d hK cK cW X₁ σ s act₁
      iCB sσ ss hX₁ hact₁ H₀ hne μ h' comp_σ appTop_s ih =>
    obtain ⟨hS₀, hKd⟩ := hS
    obtain ⟨Z₀, ψ₀, χ₀, π₀, a₀, σ', s', -, hT₀, hJ, -, -, hpbψ, hpbχ, hψs, hχs, -⟩ := hT
    obtain ⟨⟨hψ₀, hχ₀⟩, ε₀, rfl, H₀'⟩ := ih hS₀ hT₀
    have hψZ : Smooth ψZ := MorphismProperty.of_isPullback (P := @Smooth) hpbψ.flip hψ₀
    have hχZ : Smooth χZ := MorphismProperty.of_isPullback (P := @Smooth) hpbχ.flip hχ₀
    have hKψχ : K.comap ψ₀ = K.comap χ₀ := by
      rw [hKd, ← weightedSectionIdeal_comap_of_smooth ψ₀ K hK.pos,
        ← weightedSectionIdeal_comap_of_smooth χ₀ K hK.pos, hJ]
    have heq : K.comap (ε₀ ≫ χ₀) = K.comap (ε₀ ≫ ψ₀) := by
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hKψχ]
    let ε := hpbχ.lift h' ε₀ comp_σ
    have hε₁ : ε ≫ χZ = h' := hpbχ.lift_fst _ _ _
    have hε₂ : ε ≫ σ' = ε₀ := hpbχ.lift_snd _ _ _
    refine ⟨⟨hψZ, hχZ⟩, ε, hε₁, ?_⟩
    refine IsReducedPullback.delete H₀' (heq ▸ hne) μ (ε ≫ ψZ)
      (by rw [Category.assoc, hpbψ.w, ← Category.assoc, hε₂]) ?_
    rw [← appTop_s, ← hε₁]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψs, hχs]

end IsReducedPullback

end CobordantSequence

end MMP

end
