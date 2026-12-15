module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Label

/-!
# Reduced pullbacks of labelled cobordant sequences

Let `(W, D_W, f)` be a log smooth `B`-scheme and `σ = (W_i, T_i, K_i^{1/d_i}, λ_i)_{i<n}` a
labelled cobordant sequence on it (`CobordantSequence`, `CobordantSequence.IsLabelling`): stages
`W_0 = W, …, W_n` with actions of the tori `T_i = 𝔾ₘ^i`, centres `J^{(i)} = K_i^{1/d_i}` on `W_i`,
labels `λ_i`, cobordant blow-ups `σ_{i+1} : W_{i+1} → W_i` and exceptional coordinates `s` on
`W_{i+1}`. Let `(Y, D_Y, f_Y)` be a log smooth `B'`-scheme and `g : Y → W` a morphism. For a centre
`J = K^{1/d}` write `J_e` for its ideal of sections of weight `e ∈ ℤ` (`weightedSectionIdeal`) and
`A(J) = ⨁_{e ∈ ℤ} J_e s^{-e}` for its Rees algebra (`weightedReesAlgebra`). The *reduced pullback*
`g^*σ` is the labelled sequence on `Y` built recursively over `i = 0, …, n`: one constructs a log
smooth `B'`-scheme `Y^{(i)}` with an action of the torus `T^Y_i`, the product of the factors of
`T_i` belonging to the kept indices `j < i`, and a morphism `h_i : Y^{(i)} → W_i`, starting from
`Y^{(0)} = Y` and `h_0 = g`. Put `K'_i = K_i 𝒪_{Y^{(i)}}`, the extension along `h_i`.

* If `K'_i ≠ 𝒪_{Y^{(i)}}`, the index `i` is *kept*: the next step of `g^*σ` is `(K'_i)^{1/d_i}`
  with label `λ_i`, `Y^{(i+1)}` is the cobordant blow-up of `Y^{(i)}` along it with the lifted
  action of `T^Y_{i+1} = T^Y_i × 𝔾ₘ`, and `h_{i+1}` is the morphism induced by the graded
  homomorphism `A(J^{(i)}) → A((K'_i)^{1/d_i})`, `a s^{-e} ↦ (h_i^* a) s^{-e}` for
  `a ∈ J^{(i)}_e`, of Rees algebras.
* If `K'_i = 𝒪_{Y^{(i)}}`, the index `i` is *deleted*: there is no new step, `Y^{(i+1)} = Y^{(i)}`,
  `T^Y_{i+1} = T^Y_i`, and `h_{i+1}(y)` is the point of `σ_{i+1}^{-1}(W_i ∖ V(K_i))` over `h_i(y)`
  at which `s = 1`.

The reduced pullback is *defined* if at every kept index `(K'_i, d_i)` is a centre on `Y^{(i)}`,
`K'_i` and all the ideals of sections `((K'_i)^{1/d_i})_e` are `T^Y_i`-stable, and `h_{i+1}` lands
in `W_{i+1}`, the complement of the vertex `V_+(J^{(i)})` in `Spec_{W_i} A(J^{(i)})`. Then `g^*σ`
is a labelled cobordant sequence on `Y`.

## Main definitions

* `CobordantSequence.IsReducedPullback g S l S' l' h`: the reduced pullback of the labelled
  cobordant sequence `(S, l)` on `W` along `g : Y ⟶ W` is defined and is `(S', l')`, a cobordant
  sequence on `Y` with labels `l'`, and `h : Y^{(n)} ⟶ W_n` is the last morphism `h_n`.

## Implementation notes

* Cobordant sequences are inductive families built by `CobordantSequence.snoc`, and the cobordant
  blow-up is a characterising predicate (`IsCobordantBlowup`), so the reduced pullback is an
  inductive relation, with one constructor for the empty sequence, one for a kept index and one for
  a deleted index. The relation records, besides the two sequences and their labels, the morphism
  `h_i : Y^{(i)} ⟶ W_i`; the stage `Y^{(i)}` is the last scheme of the sequence on `Y`, whose
  length `m` is the number of kept indices `j < i`, so its torus `𝔾ₘ^m` is `T^Y_i`.
* The conditions under which the reduced pullback is defined are the data of
  `CobordantSequence.snoc` for the extension of the sequence on `Y` by the centre `(K.comap h, d)`:
  that it is a centre (`IsToroidalCentre`), that it and its ideals of sections
  `weightedSectionIdeal` are stable under the action of `T^Y_i`, and that its cobordant blow-up
  carries the lifted action. The landing condition is that `h_{i+1}` is a morphism into `W_{i+1}`,
  the cobordant blow-up `Spec_{W_i} A(J^{(i)}) ∖ V_+(J^{(i)})`.
* At a kept index, where `σ'_{i+1} : Y^{(i+1)} ⟶ Y^{(i)}` is the cobordant blow-up with
  exceptional coordinate `s'`, the morphism `h_{i+1} : Y^{(i+1)} ⟶ W_{i+1}` induced by
  `a s^{-e} ↦ (h_i^* a) s^{-e}` is characterised by `h_{i+1} ≫ σ_{i+1} = σ'_{i+1} ≫ h_i` and
  `h_{i+1}^* s = s'`: these hold for the induced morphism, and conversely a morphism over `h_i`
  pulling `s` back to `s'` is determined by them, since over `W_i ∖ V(s)` the blow-up is
  `(W_i ∖ V(K_i)) × 𝔾ₘ` with coordinate `s⁻¹`, `W_{i+1}` is separated over `W_i` and `s'` is a
  non-zero-divisor on `Y^{(i+1)}`. Then the pullback of a homogeneous section `a s^{-e}` is the
  section `(h_i^* a) s'^{-e}`, as `s'` is a non-zero-divisor.
* At a deleted index the morphism `h_{i+1}`, `y ↦ (h_i(y), s = 1)`, is likewise characterised by
  `h_{i+1} ≫ σ_{i+1} = h_i` and `h_{i+1}^* s = 1`, since over `W_i ∖ V(K_i)` the blow-up is
  `(W_i ∖ V(K_i)) × 𝔾ₘ` with coordinate `s`.
* The relation is defined for any family of labels `l`; when `S.IsLabelling l`, the labels `l'` of
  the reduced pullback are those of the kept indices, and `S'.IsLabelling l'` holds since every
  kept centre `K.comap h` is not the unit ideal.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- `(S', l')` is the *reduced pullback* of the cobordant sequence `S` on `W` with labels `l` along
`g : Y ⟶ W`, and it is defined, with `h : Y^{(n)} ⟶ W_n` the last morphism `h_n`. It is built
recursively: starting from the empty sequence on `Y` and `h_0 = g`, at each step of `S` with centre
`K^{1/d}` on `W_i` the index is *kept* if `K 𝒪_{Y^{(i)}} = K.comap h ≠ ⊤`, the sequence on `Y`
being extended by the centre `(K.comap h)^{1/d}` with the same label and `h_{i+1}` lying over `h_i`
and pulling the exceptional coordinate `s` of `S` back to that of the sequence on `Y`, and
*deleted* if `K.comap h = ⊤`, the sequence on `Y` being unchanged and `h_{i+1}` lying over `h_i`
with `h_{i+1}^* s = 1`. -/
@[mmp "def_tzn1_al_reduced_pullback"]
public inductive CobordantSequence.IsReducedPullback {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    (g : Y ⟶ W) :
    {n : ℕ} → {X : Scheme.{u}} → {fX : X ⟶ B} → {DX : X.IdealSheafData} →
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))} →
    {s : Fin n → Γ(X, ⊤)} →
    CobordantSequence sB DB f DW n X fX DX act s → (Fin n → Label) →
    {m : ℕ} → {Z : Scheme.{u}} → {fZ : Z ⟶ B'} → {DZ : Z.IdealSheafData} →
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))} →
    {t : Fin m → Γ(Z, ⊤)} →
    CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t → (Fin m → Label) → (Z ⟶ X) → Prop
  /-- The reduced pullback of the empty sequence on `W` is the empty sequence on `Y`, with
  `h_0 = g`. -/
  | nil (hW : IsLogSmoothOver sB DB f DW) (hY : IsLogSmoothOver sB' DB' fY DY) :
      IsReducedPullback g (.nil hW) Fin.elim0 (.nil hY) Fin.elim0 g
  /-- A *kept* index: the extension `K.comap h` of the centre `K` along `h` is not the unit ideal,
  the reduced pullback is extended by the cobordant blow-up `σ'` along `(K.comap h)^{1/d}` with the
  label `μ` of the step, and the next morphism `h'` lies over `h` and pulls the exceptional
  coordinate `s` back to the exceptional coordinate `s'`. -/
  | keep {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s₀ : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s₀}
      {l : Fin n → Label}
      {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
      {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB'))}
      {t₀ : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t₀}
      {l' : Fin m → Label} {h : Z ⟶ X}
      -- the step of `S`
      {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
      {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
      {comap_weightedSectionIdeal : ∀ e : ℤ,
        (weightedSectionIdeal K d e).comap act.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
      {X' : Scheme.{u}} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
      {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
        (Over.mk ((σ ≫ fX) ≫ sB))}
      {isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ ≫ fX ≫ sB)),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ fX ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
        IsCobordantBlowup (fX ≫ sB) K d σ s}
      {smul_comp_σ : act'.smul.left ≫ σ =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
          act.smul).left}
      {smul_s : act'.smul.left.appTop s =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
      {hX' : IsLogSmoothOver sB DB (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
      {hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
          (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
      -- the step of the reduced pullback, along the centre `(K.comap h)^{1/d}`
      {hK' : IsToroidalCentre sB' DB' fZ DZ (K.comap h) d}
      {comap_K' : (K.comap h).comap actZ.smul.left =
        (K.comap h).comap (snd _ (Over.mk (fZ ≫ sB'))).left}
      {comap_weightedSectionIdeal' : ∀ e : ℤ,
        (weightedSectionIdeal (K.comap h) d e).comap actZ.smul.left =
          (weightedSectionIdeal (K.comap h) d e).comap (snd _ (Over.mk (fZ ≫ sB'))).left}
      {Z' : Scheme.{u}} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
      {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
        (Over.mk ((σ' ≫ fZ) ≫ sB'))}
      {isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ' ≫ fZ ≫ sB')),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ' ≫ fZ ≫ sB')) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actZ'.smul ∧
        IsCobordantBlowup (fZ ≫ sB') (K.comap h) d σ' s'}
      {smul_comp_σ' : actZ'.smul.left ≫ σ' =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
          actZ.smul).left}
      {smul_s' : actZ'.smul.left.appTop s' =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ' ≫ fZ) ≫ sB'))).left.appTop s'}
      {hZ' : IsLogSmoothOver sB' DB' (σ' ≫ fZ)
        (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
      {hactZ' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X sB'
          (σ' ≫ fZ)
        (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
      (H : IsReducedPullback g S l S' l' h) (comap_ne_top : K.comap h ≠ ⊤) (μ : Label)
      (h' : Z' ⟶ X') (comp_σ : h' ≫ σ = σ' ≫ h) (appTop_s : h'.appTop s = s') :
      IsReducedPullback g
        (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
          smul_comp_σ smul_s hX' hact')
        (Fin.snoc (α := fun _ ↦ Label) l μ)
        (.snoc S' (K.comap h) d hK' comap_K' comap_weightedSectionIdeal' σ' s' actZ'
          isCobordantBlowup' smul_comp_σ' smul_s' hZ' hactZ')
        (Fin.snoc (α := fun _ ↦ Label) l' μ) h'
  /-- A *deleted* index: the extension `K.comap h` of the centre `K` along `h` is the unit ideal,
  the reduced pullback is unchanged, and the next morphism `h'` lies over `h` with `h'^* s = 1`,
  i.e. `h'(y) = (h(y), s = 1)`. -/
  | delete {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s₀ : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s₀}
      {l : Fin n → Label}
      {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
      {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB'))}
      {t₀ : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t₀}
      {l' : Fin m → Label} {h : Z ⟶ X}
      {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
      {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
      {comap_weightedSectionIdeal : ∀ e : ℤ,
        (weightedSectionIdeal K d e).comap act.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
      {X' : Scheme.{u}} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
      {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
        (Over.mk ((σ ≫ fX) ≫ sB))}
      {isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ ≫ fX ≫ sB)),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ fX ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
        IsCobordantBlowup (fX ≫ sB) K d σ s}
      {smul_comp_σ : act'.smul.left ≫ σ =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
          act.smul).left}
      {smul_s : act'.smul.left.appTop s =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
      {hX' : IsLogSmoothOver sB DB (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
      {hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
          (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
      (H : IsReducedPullback g S l S' l' h) (comap_eq_top : K.comap h = ⊤) (μ : Label)
      (h' : Z ⟶ X') (comp_σ : h' ≫ σ = h) (appTop_s : h'.appTop s = 1) :
      IsReducedPullback g
        (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
          smul_comp_σ smul_s hX' hact')
        (Fin.snoc (α := fun _ ↦ Label) l μ) S' l' h'

end MMP

end
