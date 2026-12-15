module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatDescent

/-!
# Reduced pullbacks along smooth surjective morphisms

The reduced pullback of a labelled cobordant sequence along a smooth surjective morphism deletes
no index, keeps the labels, and its stages are fibre products.

Precisely, consider a cobordant sequence `σ = (W_i, T_i, K_i^{1/d_i}, λ_i)_{i<n}`
(`CobordantSequence`) with a labelling (`CobordantSequence.IsLabelling`) on a log smooth
`B`-scheme `(W, D_W, f)`, and a smooth surjective morphism `g : Y → W`, with `Y` carrying the
boundary `g⁻¹(D_W)_red` and the structure morphism `g ≫ f`. Suppose that the reduced pullback
`g^*σ` (`CobordantSequence.IsReducedPullback`) is defined. Since no centre `K_i` is the unit ideal
and every `h_i : Y^{(i)} → W_i` is surjective, `g^*σ` has length `n` and the labels `λ_i`, and its
`i`-th step is the cobordant blow-up along `(K_i 𝒪_{Y^{(i)}})^{1/d_i}`. Moreover
`(π^Y_i, h_i) : Y^{(i)} → Y ×_W W_i` is an isomorphism for every `i`.

## Main results

* `CobordantSequence.IsReducedPullback.length_eq_and_isPullback_of_surjective`: along a smooth
  surjective morphism the reduced pullback of a labelled cobordant sequence deletes no index, keeps
  the labels, and its last stage is the fibre product `Y ×_W W_n`.

## Implementation notes

* The reduced pullback `(S', l')` of the truncation `σ_{<i}` is given as
  `IsReducedPullback g S l S' l' h`, with `S` of length `n` (the index `i` of the source) and `S'`
  of length `m`; as the relation holds for every truncation, the statement for all `i ≤ n` is the
  statement for the last stage of an arbitrary sequence.
* A deleted index leaves the length of the reduced pullback unchanged and a kept one raises it by
  one, so `m = n` says that every step of the relation is a kept step: the `i`-th step of `S'` is
  the cobordant blow-up along `(K_i.comap h_i)^{1/d_i}` with `h_{i+1} ≫ σ_{i+1} = σ'_{i+1} ≫ h_i`
  and `h_{i+1}^* s_{i+1} = s'_{i+1}`, as in the constructor `IsReducedPullback.keep`.
* The isomorphism `(π^Y_n, h_n) : Y^{(n)} ≅ Y ×_W W_n` is the statement that the square formed by
  `h_n`, the composite `π^Y_n` of the blow-ups of `S'`, the composite `π_n` of the blow-ups of `S`,
  and `g` is a pullback square (`CategoryTheory.IsPullback`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- No centre of `S` is the unit ideal. -/
private def NoTopCentres {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → Prop
  | .nil _ => True
  | .snoc S K _ _ _ _ _ _ _ _ _ _ _ _ => NoTopCentres S ∧ K ≠ ⊤

private theorem noTopCentres_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (h : S.IsLabelling l) : NoTopCentres S := by
  induction h with
  | nil hW => trivial
  | snoc h hKtop μ hμ ih => exact ⟨ih, hKtop⟩

section Aux

open Limits

private theorem isIso_lift_id_one {C : Type*} [Category C] [CartesianMonoidalCategory C] (Z E : C)
    [MonObj E] (hE : IsIso (toUnit E)) :
    IsIso (lift (𝟙 Z) (toUnit Z ≫ MonObj.one (X := E))) := by
  have key : ∀ (T : C) (a b : T ⟶ E), a = b := fun T a b => by
    rw [← cancel_mono (toUnit E)]
    exact toUnit_unique _ _
  refine ⟨⟨fst Z E, by simp, ?_⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simpa using key _ _ _

variable {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}

private theorem isPullback_aux {Zo E : Over (Spec (.of k))} [MonObj E] (hE : IsIso (toUnit E))
    {P X' Y' W' : Scheme.{u}} (α : (Zo ⊗ E).left ≅ P) (q : P ⟶ X') (p : P ⟶ Y') (a : X' ⟶ W')
    (g' : Y' ⟶ W') (hP : IsPullback q p a g') (h' : Zo.left ⟶ X') (πZ : Zo.left ⟶ Y')
    (hp : α.hom ≫ p = (fst Zo E).left ≫ πZ)
    (hlift : (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left ≫ α.hom ≫ q = h') :
    IsPullback h' πZ a g' := by
  haveI := isIso_lift_id_one Zo E hE
  haveI : IsIso (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left := inferInstance
  have hfst : (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left ≫ (fst Zo E).left = 𝟙 _ := by
    rw [← Over.comp_left]; simp
  set ι := (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one (X := E))).left with hιdef
  haveI : IsIso (ι ≫ α.hom) := inferInstance
  refine IsPullback.of_iso hP (asIso (ι ≫ α.hom)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id]
    rw [IsIso.eq_inv_comp, Category.assoc]
    exact hlift
  · simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id]
    rw [IsIso.eq_inv_comp, Category.assoc, hp, ← Category.assoc, hfst, Category.id_comp]

/-- When no index has been deleted, the last stage of the reduced pullback is the fibre product. -/
private theorem isPullback_of_eq [Smooth g] [Surjective g]
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hmn : m = n) :
    IsPullback h
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
          (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S')
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S)
        g := by
  subst hmn
  obtain ⟨P, q, p, hP⟩ : ∃ (P : Scheme.{u}) (q : P ⟶ X) (p : P ⟶ Y),
      IsPullback q p
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g :=
    ⟨_, _, _, IsPullback.of_hasPullback _ g⟩
  obtain ⟨hfZ, e, hme, κ, δ, α, -, -, -, -, hp, hq, hlift, hbd, -⟩ :=
    H.exists_iso_pullback_of_smooth q p hP
  obtain rfl : e = 0 := by omega
  have hE : IsIso (toUnit (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) 0).X) :=
    ⟨⟨𝟙 _, toUnit_unique _ _, toUnit_unique _ _⟩⟩
  exact isPullback_aux hE α q p _ g hP h _ hp hlift

private theorem comap_eq_top_iff_of_surjective {X Z : Scheme.{u}} (h : Z ⟶ X) [Flat h]
    [Surjective h] {K : X.IdealSheafData} : K.comap h = ⊤ → K = ⊤ := fun hK => by
  rw [eq_top_iff]
  refine MMP.Resolution.Kollar.le_of_comap_le_of_flat_of_surjective h ?_
  rw [Scheme.IdealSheafData.comap_top, hK]

/-- At a stage in which no index has been deleted, `h` is surjective. -/
private theorem surjective_of_eq [Smooth g] [Surjective g]
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hmn : m = n) :
    Smooth h ∧ Surjective h := by
  subst hmn
  obtain ⟨P, q, p, hP⟩ : ∃ (P : Scheme.{u}) (q : P ⟶ X) (p : P ⟶ Y),
      IsPullback q p
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g :=
    ⟨_, _, _, IsPullback.of_hasPullback _ g⟩
  obtain ⟨hfZ, e, hme, κ, δ, α, -, -, -, -, hp, hq, hlift, hbd, -⟩ :=
    H.exists_iso_pullback_of_smooth q p hP
  obtain rfl : e = 0 := by omega
  haveI : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hP.flip inferInstance
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hP.flip inferInstance
  have hE : IsIso (toUnit (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) 0).X) :=
    ⟨⟨𝟙 _, toUnit_unique _ _, toUnit_unique _ _⟩⟩
  haveI := isIso_lift_id_one (Over.mk (fZ ≫ sB)) _ hE
  haveI : IsIso (lift (𝟙 (Over.mk (fZ ≫ sB))) (toUnit _ ≫ MonObj.one (X :=
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) 0).X))).left :=
    inferInstance
  rw [← hlift]
  exact ⟨inferInstance, inferInstance⟩

/-- No index is deleted in the reduced pullback of a labelled sequence along a smooth surjective
morphism, and the labels are kept. -/
private theorem length_labels_aux [Smooth g] [Surjective g]
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hNT : NoTopCentres S) :
    ∃ hmn : m = n, ∀ i : Fin m, l' i = l (Fin.cast hmn i) := by
  induction H with
  | nil hW hY => exact ⟨rfl, fun i => i.elim0⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    obtain ⟨hNT₀, hKne⟩ := hNT
    obtain ⟨hmn, hl⟩ := ih hNT₀
    subst hmn
    have hll : l' = l := funext fun i => by simpa using hl i
    subst hll
    exact ⟨rfl, fun i => by simp⟩
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    exfalso
    obtain ⟨hNT₀, hKne⟩ := hNT
    obtain ⟨hmn, -⟩ := ih hNT₀
    obtain ⟨hs, hsurj⟩ := surjective_of_eq H hmn
    haveI := hs
    haveI := hsurj
    exact hKne (comap_eq_top_iff_of_surjective h comap_eq_top)

end Aux

/-- **No index is deleted along a smooth surjective morphism.** Let `(S, l)` be a labelled
cobordant sequence of length `n` on `(W, D_W, f)` ending at `X = W_n`, `g : Y ⟶ W` smooth and
surjective, and `IsReducedPullback g S l S' l' h` its reduced pullback, a sequence `S'` of length
`m` on `(Y, g⁻¹(D_W)_red, g ≫ f)` ending at `Z = Y^{(n)}` with `h : Z ⟶ X`. Then `m = n`, the
labels of `S'` are those of `S`, and the square formed by `h`, the composite `π^Y_n : Z ⟶ Y` of
the blow-ups of `S'`, the composite `π_n : X ⟶ W` of the blow-ups of `S` and `g` is a pullback
square, i.e. `(π^Y_n, h) : Z ⟶ Y ×_W X` is an isomorphism. -/
@[mmp "lem_tzn1_al_descent_no_delete"]
public theorem CobordantSequence.IsReducedPullback.length_eq_and_isPullback_of_surjective
    {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g] [Surjective g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : IsReducedPullback g S l S' l' h) :
    ∃ hmn : m = n, (∀ i : Fin m, l' i = l (Fin.cast hmn i)) ∧
      IsPullback h
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
          (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S')
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S)
        g := by
  obtain ⟨hmn, hl'⟩ := length_labels_aux H (noTopCentres_of_isLabelling hl)
  exact ⟨hmn, hl', isPullback_of_eq H hmn⟩

end MMP

end
