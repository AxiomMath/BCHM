module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Morphisms.IdealSheafFlatDescent

/-!
# Ideals on two stages agreeing along a smooth cover

Let `S` and `S'` be cobordant sequences of the same length `n` on a log smooth `B`-scheme
`(W, D_W, f)`, with last stages `X = W_n` and `X' = W'_n`, both acted on by the torus
`T_n = 𝔾ₘ^n`, and let `φ : X' → X` be a `T_n`-equivariant morphism. Let `g_j : Y_j → W` be a
jointly surjective family of smooth morphisms, `Y_j` carrying the structure `g_j ≫ f` and the
boundary `g_j⁻¹(D_W)_red`, and for every `j` let `h_j : Z_j → X` and `h'_j : Z'_j → X'` be the last
morphisms of reduced pullbacks of `S` and `S'` along `g_j`, together with `ψ_j : Z'_j → Z_j` such
that `h_j ∘ ψ_j = φ ∘ h'_j`. If `L ⊆ 𝒪_X` and `L' ⊆ 𝒪_{X'}` are `T_n`-stable ideals with
`ψ_j^*(L 𝒪_{Z_j}) = L' 𝒪_{Z'_j}` for every `j`, then `φ^* L = L'`.

## Main results

* `CobordantSequence.comap_eq_of_isReducedPullback_of_cover`: two `T_n`-stable ideals on the last
  stages of two cobordant sequences agree through an equivariant `φ` as soon as their extensions to
  the reduced pullbacks along a jointly surjective smooth family agree.

## Implementation notes

* The stage `W_i` of a cobordant sequence is the last stage of its truncation of length `i`, and a
  reduced pullback of `S` up to stage `i`, with the defining conditions holding at every kept index
  `< i`, is a reduced pullback of that truncation (`CobordantSequence.IsReducedPullback`).
* Extensions of ideals are `AlgebraicGeometry.Scheme.IdealSheafData.comap`; `T_n`-stability of an
  ideal `L` is the equation `L.comap act = L.comap pr`, as for the centres of a cobordant sequence.
* In [Włodarczyk] cobordant sequences are labelled and `L`, `L'` are coherent; here the labels are
  arbitrary and `L`, `L'` are quasi-coherent ideal sheaves. The morphism `φ` is only required to be
  a morphism of `k`-schemes, which is what `T_n`-equivariance needs.

## References

* [Włodarczyk] J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Ideals on two stages agreeing along a smooth cover.** Let `S`, `S'` be cobordant sequences
of length `n` on `(W, D_W, f)` with last stages `X`, `X'`, and `φ : X' ⟶ X` a `T_n`-equivariant
morphism of `k`-schemes. Let `g j : Y j ⟶ W` be a jointly surjective family of smooth morphisms,
and suppose that for every `j` there are reduced pullbacks of `S` and `S'` along `g j` with last
morphisms `h : Z ⟶ X`, `h' : Z' ⟶ X'` and a morphism `ψ : Z' ⟶ Z` with `ψ ≫ h = h' ≫ φ` and
`ψ^*(L 𝒪_Z) = L' 𝒪_{Z'}`, for `T_n`-stable ideals `L` of `X` and `L'` of `X'`. Then
`φ^* L = L'`. -/
@[mmp "lem_tzn1_al_contact_independence_local_sections"]
public theorem CobordantSequence.comap_eq_of_isReducedPullback_of_cover
    {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    -- the sequence `(S, l)` on `W`, with last stage `X = W_n`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    -- the sequence `(S', l')` on `W` of the same length, with last stage `X' = W'_n`
    {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX' ≫ sB))}
    {s' : Fin n → Γ(X', ⊤)} {S' : CobordantSequence sB DB f DW n X' fX' DX' act' s'}
    {l' : Fin n → Label}
    -- the `T_n`-equivariant morphism `φ : X' ⟶ X` of `k`-schemes
    (φ : X' ⟶ X) (hφ : φ ≫ fX ≫ sB = fX' ≫ sB)
    (hequiv : act'.smul ≫ Over.homMk (U := Over.mk (fX' ≫ sB)) (V := Over.mk (fX ≫ sB)) φ hφ =
      (_ ◁ Over.homMk (U := Over.mk (fX' ≫ sB)) (V := Over.mk (fX ≫ sB)) φ hφ) ≫ act.smul)
    -- the `T_n`-stable ideals `L` and `L'`
    (L : X.IdealSheafData) (L' : X'.IdealSheafData)
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hL' : L'.comap act'.smul.left = L'.comap (snd _ (Over.mk (fX' ≫ sB))).left)
    -- the jointly surjective family of smooth morphisms `g j : Y j ⟶ W`
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    -- along every `g j`, reduced pullbacks of `S` and `S'` with last morphisms `h`, `h'`, and `ψ`
    (hpb : ∀ j, ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB)))
      (t : Fin m → Γ(Z, ⊤))
      (τ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m Z fZ DZ actZ t)
      (lτ : Fin m → Label) (h : Z ⟶ X)
      (m' : ℕ) (Z' : Scheme.{u}) (fZ' : Z' ⟶ B) (DZ' : Z'.IdealSheafData)
      (actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fZ' ≫ sB)))
      (t' : Fin m' → Γ(Z', ⊤))
      (τ' : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical m' Z' fZ' DZ' actZ' t')
      (lτ' : Fin m' → Label) (h' : Z' ⟶ X') (ψ : Z' ⟶ Z),
      CobordantSequence.IsReducedPullback (g j) S l τ lτ h ∧
        CobordantSequence.IsReducedPullback (g j) S' l' τ' lτ' h' ∧
        ψ ≫ h = h' ≫ φ ∧ (L.comap h).comap ψ = L'.comap h') :
    L.comap φ = L' := by
  have hφL : (L.comap φ).comap act'.smul.left =
      (L.comap φ).comap (snd _ (Over.mk (fX' ≫ sB))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    have e1 : act'.smul.left ≫ φ = (_ ◁ Over.homMk (U := Over.mk (fX' ≫ sB))
        (V := Over.mk (fX ≫ sB)) φ hφ).left ≫ act.smul.left := by
      have := congrArg Over.Hom.left hequiv
      rw [Over.comp_left, Over.comp_left] at this
      exact this
    have e2 := congrArg Over.Hom.left (whiskerLeft_snd
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.homMk (U := Over.mk (fX' ≫ sB)) (V := Over.mk (fX ≫ sB)) φ hφ))
    rw [Over.comp_left, Over.comp_left] at e2
    simp only [Over.homMk_left] at e2
    rw [e1, ← e2, Scheme.IdealSheafData.comap_comp, hL, ← Scheme.IdealSheafData.comap_comp]
  set cS' := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S' with hcS'
  have hloc : ∀ j, (L.comap φ).comap (Limits.pullback.fst cS' (g j)) =
      L'.comap (Limits.pullback.fst cS' (g j)) := by
    intro j
    obtain ⟨m, Z, fZ, DZ, actZ, t, τ, lτ, h, m', Z', fZ', DZ', actZ', t', τ', lτ', h', ψ,
      -, H', hψ, hLL'⟩ := hpb j
    obtain ⟨-, e, -, κ, δ, α, -, -, -, -, -, -, -, -, hK⟩ :=
      H'.exists_iso_pullback_of_smooth (Limits.pullback.fst cS' (g j))
        (Limits.pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    have h1 := hK _ hφL
    have h2 := hK _ hL'
    have h3 : (L.comap φ).comap h' = L'.comap h' := by
      rw [← Scheme.IdealSheafData.comap_comp, ← hψ, Scheme.IdealSheafData.comap_comp, hLL']
    rw [h3, ← h2] at h1
    have h4 := congrArg (fun K => K.comap α.inv) h1
    simpa only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc] using h4
  refine Scheme.IdealSheafData.eq_of_comap_eq_of_flat
    (fun j => Limits.pullback.fst cS' (g j)) (fun x => ?_) hloc
  obtain ⟨j, y, hy⟩ := hg (cS'.base x)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
  exact ⟨j, z, hz⟩

end MMP

end
