module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.AdmissibleSequenceSections
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.LiftCobordantBlowup

/-!
# Taylor pairs and the pullbacks of an admissible sequence

Let `(ψ, χ, ∂, h, ∂⁻, h⁻)` be a Taylor pair for the marked ideal `(ℐ, a)` on the log smooth
`B`-scheme `W` (`IsTaylorPair`), with `ψ, χ : W̄ ⟶ W` étale, and let `W_n → ⋯ → W_0 = W` be an
`(ℐ, a)`-admissible cobordant sequence (`CobordantSequence.IsAdmissible`) with centres
`K_k^{1/d_k}`, and `π : W_n ⟶ W` the composite of its blow-ups. Put `W̄_0 = W̄`, `ψ_0 = ψ`,
`χ_0 = χ`, let `W̄_{k+1}` be the cobordant blow-up of `W̄_k` along `(ψ_k^* K_k)^{1/d_k}` and
`ψ_{k+1}, χ_{k+1} : W̄_{k+1} ⟶ W_{k+1}` the morphisms induced by `ψ_k, χ_k`, and let
`π_k : W̄_k ⟶ W̄` be the composite of the blow-down maps. Then the pullbacks of the sequence along
`ψ` and along `χ` are the same cobordant sequence on `W̄`: the squares
`W̄_n ⟶ W_n`, `W̄_n ⟶ W̄` over `W` given by `(ψ_n, π_n)` and by `(χ_n, π_n)` are both fibre
products, and the centres `ψ_n^* K`, `χ_n^* K` of the two pulled-back sequences have the same
ideals of sections.

## Main results

* `IsTaylorPair.isPullback_of_isAdmissible`: `W̄_n ≅ W̄ ×_{ψ, W} W_n` and
  `W̄_n ≅ W̄ ×_{χ, W} W_n` through `(π_n, ψ_n)` and `(π_n, χ_n)`, and an admissible centre on `W_n`
  pulls back along `ψ_n` and `χ_n` to centres with the same ideals of sections.

## Implementation notes

* The tower `(W̄_k, ψ_k, χ_k, π_k)` is a hypothesis, a predicate on `(W̄_n, ψ_n, χ_n, π_n)`
  defined by recursion on the sequence, which records the composite `π_n` of the blow-down
  maps: for the empty sequence `π_0 : W̄_0 ⟶ W̄` is an isomorphism with `π_0 ≫ ψ = ψ_0` and
  `π_0 ≫ χ = χ_0`; at a blow-up `σ̄ : W̄_{n+1} ⟶ W̄_n`, `π_{n+1} = σ̄ ≫ π_n`.
* The fibre products are recorded as pullback squares `CategoryTheory.IsPullback`. The statement
  is made for the last stage of the sequence; the `k`-th stage is the last stage of the truncation
  of length `k`, whose tower is part of the tower hypothesis. Compatibility with the blow-down maps
  holds by construction: `π_{k+1} = σ̄ ≫ π_k` and `ψ_{k+1} ≫ σ = σ̄ ≫ ψ_k`,
  `χ_{k+1} ≫ σ = σ̄ ≫ χ_k`.
* The centre of the `k`-th blow-up of the pulled-back sequence is the pullback of `K_k` along the
  projection to `W_k`, which is `ψ_k^* K_k` (resp. `χ_k^* K_k`) under the isomorphism; the claim on
  the centres is stated for any centre `K^{1/d}` on `W_n` that is `a`-admissible for the running
  ideal `ℐ_n`, as `J_e(ψ_n^* K, d) = J_e(χ_n^* K, d)` (`weightedSectionIdeal`).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace GluingSeqAux

/-- The composite `X ⟶ W` of the blow-downs of a cobordant sequence. -/
private noncomputable abbrev seqPi {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The tower `(W̄_k, ψ_k, χ_k, π_k)` of the statement. -/
private abbrev TowerPi {k : Type u} [Field k] {B W W' : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (ψ χ : W' ⟶ W) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (Y : Scheme.{u}) (ψn χn : Y ⟶ X) (πn : Y ⟶ W') : Prop :=
  CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦
        (Y : Scheme.{u}) → (Y ⟶ X) → (Y ⟶ X) → (Y ⟶ W') → Prop)
      (fun _ Y₀ ψ₀ χ₀ π₀ ↦ IsIso π₀ ∧ π₀ ≫ ψ = ψ₀ ∧ π₀ ≫ χ = χ₀)
      (fun {_ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ _ _ _ _ _ _ ih Y₁ ψ₁ χ₁ π₁ ↦
        ∃ (Y₀ : Scheme.{u}) (ψ₀ χ₀ : Y₀ ⟶ X₀) (π₀ : Y₀ ⟶ W') (σ' : Y₁ ⟶ Y₀) (s' : Γ(Y₁, ⊤))
          (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ' ≫ ψ₀ ≫ fX₀ ≫ sB))),
          ih Y₀ ψ₀ χ₀ π₀ ∧ IsCobordantBlowup (ψ₀ ≫ fX₀ ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
            ψ₁ ≫ σ = σ' ≫ ψ₀ ∧ ψ₁.appTop s₁ = s' ∧ χ₁ ≫ σ = σ' ≫ χ₀ ∧ χ₁.appTop s₁ = s' ∧
            π₁ = σ' ≫ π₀)
      S Y ψn χn πn

/-- The tower `(W̄_k, ψ_k, χ_k)` of
`IsTaylorPair.comap_weightedSectionIdeal_eq_of_isAdmissible`. -/
private abbrev Tower {k : Type u} [Field k] {B W W' : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (ψ χ : W' ⟶ W) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (Y : Scheme.{u}) (ψn χn : Y ⟶ X) : Prop :=
  CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ (Y : Scheme.{u}) → (Y ⟶ X) → (Y ⟶ X) → Prop)
      (fun _ Y₀ ψ₀ χ₀ ↦ ∃ e : Y₀ ≅ W', e.hom ≫ ψ = ψ₀ ∧ e.hom ≫ χ = χ₀)
      (fun {_ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ _ _ _ _ _ _ ih Y₁ ψ₁ χ₁ ↦
        ∃ (Y₀ : Scheme.{u}) (ψ₀ χ₀ : Y₀ ⟶ X₀) (σ' : Y₁ ⟶ Y₀) (s' : Γ(Y₁, ⊤))
          (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ' ≫ ψ₀ ≫ fX₀ ≫ sB))),
          ih Y₀ ψ₀ χ₀ ∧ IsCobordantBlowup (ψ₀ ≫ fX₀ ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
            ψ₁ ≫ σ = σ' ≫ ψ₀ ∧ ψ₁.appTop s₁ = s' ∧ χ₁ ≫ σ = σ' ≫ χ₀ ∧ χ₁.appTop s₁ = s')
      S Y ψn χn

private theorem main {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B} {DW' : W'.IdealSheafData}
    {𝔞 : MarkedIdeal W} {ψ χ : W' ⟶ W}
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h : Γ(W, ⊤)}
    {D' : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h' : Γ(W, ⊤)}
    (hB : IsSNCBase sB DB) (ha : 1 ≤ 𝔞.m)
    (hT : IsTaylorPair f DW f' DW' 𝔞 ψ χ D h D' h')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐn : X.IdealSheafData} (hS : S.IsAdmissible 𝔞.I 𝔞.m ℐn) :
    ∀ (Y : Scheme.{u}) (ψn χn : Y ⟶ X) (πn : Y ⟶ W'), TowerPi sB ψ χ S Y ψn χn πn →
      Tower sB ψ χ S Y ψn χn ∧ ψn ≫ fX = χn ≫ fX ∧
        IsPullback ψn πn (seqPi S) ψ ∧ IsPullback χn πn (seqPi S) χ := by
  haveI := hT.etale_left
  haveI := hT.etale_right
  induction hS with
  | nil hW =>
    intro Y ψn χn πn htow
    obtain ⟨hiso, h1, h2⟩ := htow
    subst h1 h2
    refine ⟨⟨asIso πn, rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hT.comp_left, hT.comp_right]
    · exact IsPullback.of_vert_isIso (f := 𝟙 W) ⟨by simp⟩
    · exact IsPullback.of_vert_isIso (f := 𝟙 W) ⟨by simp⟩
  | @snoc n₀ X₀ fX₀ DX₀ act₀ s₀ S₀ K₀ d₀ hK₀ cK cW X₁ σ s₁ act₁ isCB sc ss hX' hact' ℐ₀ hS₀
      hadm ih =>
    intro Y₁ ψ₁ χ₁ πn htow
    obtain ⟨Y₀, ψ₀, χ₀, π₀, σ', s', inst, htow₀, hσb, h1, h2, h3, h4, h5⟩ := htow
    obtain ⟨tow₀, hfib₀, pbψ₀, pbχ₀⟩ := ih Y₀ ψ₀ χ₀ π₀ htow₀
    obtain ⟨instσ, -, hσ⟩ := isCB
    haveI : Etale ψ₀ := MorphismProperty.of_isPullback (P := @Etale) pbψ₀.flip hT.etale_left
    haveI : Etale χ₀ := MorphismProperty.of_isPullback (P := @Etale) pbχ₀.flip hT.etale_right
    haveI : Smooth ψ₀ := inferInstance
    haveI : Smooth χ₀ := inferInstance
    have hsec : ∀ e : ℤ, weightedSectionIdeal (K₀.comap ψ₀) d₀ e =
        weightedSectionIdeal (K₀.comap χ₀) d₀ e := fun e => by
      rw [weightedSectionIdeal_comap_of_smooth ψ₀ K₀ hK₀.pos,
        weightedSectionIdeal_comap_of_smooth χ₀ K₀ hK₀.pos]
      exact IsTaylorPair.comap_weightedSectionIdeal_eq_of_isAdmissible hB ha hT hS₀ hK₀ hadm ψ₀ χ₀
        tow₀ e
    have pbψ₁ : IsPullback ψ₁ σ' σ ψ₀ :=
      GluingLiftAux.isPullback_of_isCobordantBlowup hK₀.pos hσ ψ₀ hσb h1 h2
    have pbχ₁ : IsPullback χ₁ σ' σ χ₀ :=
      GluingLiftAux.isPullback_of_isCobordantBlowup_of_sections hK₀.pos hσ ψ₀ χ₀ hfib₀ hsec hσb
        h3 h4
    subst h5
    refine ⟨⟨Y₀, ψ₀, χ₀, σ', s', inst, tow₀, hσb, h1, h2, h3, h4⟩, ?_, ?_, ?_⟩
    · calc ψ₁ ≫ σ ≫ fX₀ = (ψ₁ ≫ σ) ≫ fX₀ := (Category.assoc _ _ _).symm
        _ = σ' ≫ ψ₀ ≫ fX₀ := by rw [h1, Category.assoc]
        _ = σ' ≫ χ₀ ≫ fX₀ := by rw [hfib₀]
        _ = (χ₁ ≫ σ) ≫ fX₀ := by rw [h3, Category.assoc]
        _ = χ₁ ≫ σ ≫ fX₀ := Category.assoc _ _ _
    · exact pbψ₁.paste_vert pbψ₀
    · exact pbχ₁.paste_vert pbχ₀

end GluingSeqAux

/-- **Admissible sequences pull back equally along a Taylor pair.** Let `(ψ, χ, ∂, h, ∂⁻, h⁻)` be
a Taylor pair for `𝔞 = (ℐ, a)`, `a ≥ 1`, `S` a cobordant sequence `W_n → ⋯ → W_0 = W` that is
`a`-admissible for `ℐ` with running ideal `ℐ_n`, and `π : W_n ⟶ W` the composite of its blow-ups.
Let `ψ_n, χ_n : W̄_n ⟶ W_n` be obtained from `ψ, χ` by lifting along the blow-ups of `S`
(`W̄_{k+1}` is the cobordant blow-up of `W̄_k` along `ψ_k^* K_k`, and `ψ_{k+1}, χ_{k+1}` lie over
`ψ_k, χ_k` and pull the exceptional coordinate back to that of `W̄_{k+1}`), and `π_n : W̄_n ⟶ W̄`
the composite of the blow-down maps. Then `(ψ_n, π_n)` and `(χ_n, π_n)` exhibit `W̄_n` as the
fibre products `W_n ×_{π, W, ψ} W̄` and `W_n ×_{π, W, χ} W̄`, and every centre `K^{1/d}` on `W_n`
that is `a`-admissible for `ℐ_n` pulls back along `ψ_n` and `χ_n` to centres with the same ideals
of sections. -/
@[mmp "lem_tzn1_mk_gluing_sequences"]
public theorem IsTaylorPair.isPullback_of_isAdmissible {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B} {DW' : W'.IdealSheafData}
    {𝔞 : MarkedIdeal W} {ψ χ : W' ⟶ W}
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h : Γ(W, ⊤)}
    {D' : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h' : Γ(W, ⊤)}
    (hB : IsSNCBase sB DB) (ha : 1 ≤ 𝔞.m)
    (hT : IsTaylorPair f DW f' DW' 𝔞 ψ χ D h D' h')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐn : X.IdealSheafData} (hS : S.IsAdmissible 𝔞.I 𝔞.m ℐn)
    {Y : Scheme.{u}} (ψn χn : Y ⟶ X) (πn : Y ⟶ W')
    (htower : CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦
        (Y : Scheme.{u}) → (Y ⟶ X) → (Y ⟶ X) → (Y ⟶ W') → Prop)
      (fun _ Y₀ ψ₀ χ₀ π₀ ↦ IsIso π₀ ∧ π₀ ≫ ψ = ψ₀ ∧ π₀ ≫ χ = χ₀)
      (fun {_ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ _ _ _ _ _ _ ih Y₁ ψ₁ χ₁ π₁ ↦
        ∃ (Y₀ : Scheme.{u}) (ψ₀ χ₀ : Y₀ ⟶ X₀) (π₀ : Y₀ ⟶ W') (σ' : Y₁ ⟶ Y₀) (s' : Γ(Y₁, ⊤))
          (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ' ≫ ψ₀ ≫ fX₀ ≫ sB))),
          ih Y₀ ψ₀ χ₀ π₀ ∧ IsCobordantBlowup (ψ₀ ≫ fX₀ ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
            ψ₁ ≫ σ = σ' ≫ ψ₀ ∧ ψ₁.appTop s₁ = s' ∧ χ₁ ≫ σ = σ' ≫ χ₀ ∧ χ₁.appTop s₁ = s' ∧
            π₁ = σ' ≫ π₀)
      S Y ψn χn πn) :
    let π : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    IsPullback ψn πn π ψ ∧ IsPullback χn πn π χ ∧
      ∀ {K : X.IdealSheafData} {d : ℕ}, IsToroidalCentre sB DB fX DX K d →
        IsAdmissibleFor K d ℐn 𝔞.m → ∀ e : ℤ,
          weightedSectionIdeal (K.comap ψn) d e = weightedSectionIdeal (K.comap χn) d e := by
  intro π
  obtain ⟨tow, -, pbψ, pbχ⟩ := GluingSeqAux.main hB ha hT hS Y ψn χn πn htower
  refine ⟨pbψ, pbχ, fun {K d} hK hadm e => ?_⟩
  haveI : Etale ψn := MorphismProperty.of_isPullback (P := @Etale) pbψ.flip hT.etale_left
  haveI : Etale χn := MorphismProperty.of_isPullback (P := @Etale) pbχ.flip hT.etale_right
  haveI : Smooth ψn := inferInstance
  haveI : Smooth χn := inferInstance
  rw [weightedSectionIdeal_comap_of_smooth ψn K hK.pos,
    weightedSectionIdeal_comap_of_smooth χn K hK.pos]
  exact IsTaylorPair.comap_weightedSectionIdeal_eq_of_isAdmissible hB ha hT hS hK hadm ψn χn
    tow e

end MMP

end
