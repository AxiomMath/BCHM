module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.LogOrder

/-!
# Maximal logarithmic orders along smooth covers

Let `(S, l)` be a labelled cobordant sequence of length `n` on a log smooth `B`-scheme
`(W, D_W, f)`, with last stage `(W_n, D_{W_n})`, composite of stage morphisms `π : W_n ⟶ W`, and
torus `T_n = 𝔾ₘ^n` acting on `W_n`. Let `𝒥` be a `T_n`-stable ideal sheaf on `W_n`. Let
`g_j : Y_j ⟶ W` be a jointly surjective family of smooth morphisms, each `Y_j` carrying the log
smooth structure `(Y_j, g_j⁻¹(D_W)_red, f ∘ g_j)`. For each `j` let `(S'_j, l'_j)` be a reduced
pullback of `(S, l)` along `g_j` (`CobordantSequence.IsReducedPullback`), with last stage
`Y_j^{(n)}` and last morphism `h_j : Y_j^{(n)} ⟶ W_n`. Write `logord_{𝒥}` for the relative
logarithmic order (`logOrder`) of `𝒥` over `B`. Then
`⨆ w, logord_{𝒥}(w) = ⨆ j, ⨆ y, logord_{h_j^* 𝒥}(y)` in `ℕ∞`, where `w` ranges over `W_n` and `y`
over `Y_j^{(n)}`.

For every `j` and every `y ∈ Y_j^{(n)}` one has `logord_{h_j^* 𝒥}(y) = logord_{𝒥}(h_j(y))`, so
`⨆ j, ⨆ y, logord_{h_j^* 𝒥}(y) ≤ ⨆ w, logord_{𝒥}(w)`. Conversely, every point `w ∈ W_n` lifts to a
point of the fibre product `Y_j ×_W W_n` of `g_j` and `π` for some `j`. The reduced pullback
provides an isomorphism `Y_j ×_W W_n ≅ Y_j^{(n)} × 𝔾ₘ^e` for some `e : ℕ`, under which
`w = u · h_j(y)` for some `y ∈ Y_j^{(n)}` and some point `u` of a subtorus of `T_n`. Since `𝒥` is
`T_n`-stable, `logord_{𝒥}` is invariant under the action of `T_n`. Therefore
`logord_{𝒥}(w) = logord_{h_j^* 𝒥}(y)` and `⨆ w, logord_{𝒥}(w) ≤ ⨆ j, ⨆ y, logord_{h_j^* 𝒥}(y)`.

## Main results

* `CobordantSequence.iSup_logOrder_eq_iSup_iSup_logOrder_comap`: the equality of suprema
  `⨆ w, logord_{𝒥}(w) = ⨆ j, ⨆ y, logord_{h_j^* 𝒥}(y)`.

## Implementation notes

* Abramovich, Temkin and Włodarczyk take `(g_j)_{j < r}` to be a finite étale cover and the
  maximum over `j`, which is `0` for `r = 0`. In
  `CobordantSequence.iSup_logOrder_eq_iSup_iSup_logOrder_comap` the family `g` is indexed by an
  arbitrary type and each morphism `g j` is only assumed smooth; the supremum in `ℕ∞` over the
  empty family is `0`.
* The pullback `h_j^* 𝒥` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and `T_n`-stability
  of `𝒥` is the equation `𝒥.comap act = 𝒥.comap pr` on `T_n × W_n`.
* `CobordantSequence.iSup_logOrder_eq_iSup_iSup_logOrder_comap` assumes neither that `𝒥` is
  coherent nor that `l` is a labelling of `S`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u v

namespace MMP

section NumberDescendsAux

open CategoryTheory.Limits

/-- Every point of the fibre product `X ×_W Y` along a smooth `g : Y ⟶ W` has the logarithmic
order of `𝒥` of some point of the last stage of the reduced pullback, for the pulled back ideal. -/
private theorem exists_logOrder_comap_eq_of_isPullback {k : Type u} [Field k] [CharZero k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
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
    {l' : Fin m → Label} {h : Z ⟶ X} (hpb : CobordantSequence.IsReducedPullback g S l S' l' h)
    (J : X.IdealSheafData)
    (hJ : J.comap act.smul.left = J.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    (hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g)
    (x : P) :
    ∃ z : Z, logOrder fZ DZ (J.comap h) z = logOrder fX DX J (q.base x) := by
  have hXs := seq_isLogSmoothOver_lo S
  have hZs := seq_isLogSmoothOver_lo S'
  obtain ⟨hfZ, e, hme, κ, δ, α, hκ, hδ, hiso, hsm, hp, hq, hι, hbd, hstable⟩ :=
    hpb.exists_iso_pullback_of_smooth q p hP
  haveI : Smooth q := MorphismProperty.of_isPullback hP.flip inferInstance
  haveI := smooth_tor_hom_lo (k := k) e
  haveI := smooth_tor_hom_lo (k := k) n
  obtain ⟨μ, hμ1, hμ2⟩ : ∃ μ : Over.mk (fZ ≫ sB) ⊗
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X ⟶ Over.mk (fX ≫ sB),
      α.hom ≫ q = μ.left ∧ μ = lift (snd (Over.mk (fZ ≫ sB))
        (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X ≫ δ)
        (fst (Over.mk (fZ ≫ sB)) (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X ≫
          Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫
          act.smul := ⟨_, hq, rfl⟩
  haveI : Smooth μ.left := by
    rw [← hμ1]
    infer_instance
  haveI : Smooth (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left := by
    change Smooth (pullback.fst (fZ ≫ sB)
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X.hom)
    infer_instance
  have hXact := seq_isLogAction_lo S
  have hμf : μ.left ≫ fX = (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left ≫ fZ := by
    rw [hμ2, Over.comp_left, Category.assoc, hXact.smul_comp, ← Category.assoc,
      ← Over.comp_left, lift_snd, Over.comp_left, Category.assoc]
    simp [hfZ]
  have hμD : (DX.comap μ.left).radical = (DZ.comap (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left).radical := by
    rw [← hμ1, Scheme.IdealSheafData.comap_comp, ← radical_comap_radical_lo (DX.comap q) α.hom,
      hbd]
  have hL' : J.comap μ.left = (J.comap h).comap (fst (Over.mk (fZ ≫ sB))
      (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left := by
    rw [← hμ1, Scheme.IdealSheafData.comap_comp]
    exact hstable J hJ
  refine ⟨(fst (Over.mk (fZ ≫ sB))
    (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left.base (α.inv.base x), ?_⟩
  have key1 := hZs.logOrder_comap_of_smooth (fst (Over.mk (fZ ≫ sB))
    (Helpers_lem_tzn1_cb_simple_stabilizers.torusMon k e).X).left (J.comap h) (α.inv.base x)
  have key2 := hXs.logOrder_comap_of_smooth μ.left J (α.inv.base x)
  rw [hμf, hμD, hL'] at key2
  have hx : μ.left.base (α.inv.base x) = q.base x := by
    rw [← hμ1]
    change q.base (α.hom.base (α.inv.base x)) = q.base x
    congr 1
    exact congrArg (fun φ : P ⟶ P => φ.base x) α.inv_hom_id
  rw [hx] at key2
  exact key1.symm.trans key2

end NumberDescendsAux

/-- **Maximal logarithmic orders along smooth covers.** Let `(S, l)` be a cobordant sequence on the
log smooth `B`-scheme `(W, D_W, f)` with last stage `(X, D_X, f_X)` and torus action `act`, let
`𝒥` be an `act`-stable ideal sheaf on `X`, let `g j : Y j ⟶ W` be a jointly surjective family of
smooth morphisms, and for each `j` let `h j : Z j ⟶ X` be the last morphism of a reduced pullback
`(S' j, l' j)` of `(S, l)` along `g j`. Then
`⨆ x, logord_{𝒥/B}(x) = ⨆ j, ⨆ y, logord_{(h j)^* 𝒥/B}(y)` in `ℕ∞`. -/
@[mmp "prop_tzn1_al_general_case_number_descends"]
public theorem CobordantSequence.iSup_logOrder_eq_iSup_iSup_logOrder_comap {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {ι : Type v} {Y : ι → Scheme.{u}} (g : ∀ j, Y j ⟶ W) [∀ j, Smooth (g j)]
    (hg : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    {m : ι → ℕ} {Z : ι → Scheme.{u}} {fZ : ∀ j, Z j ⟶ B} {DZ : ∀ j, (Z j).IdealSheafData}
    {actZ : ∀ j, ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m j)).X
      (Over.mk (fZ j ≫ sB))}
    {t : ∀ j, Fin (m j) → Γ(Z j, ⊤)}
    {S' : ∀ j, CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical (m j) (Z j) (fZ j)
      (DZ j) (actZ j) (t j)}
    {l' : ∀ j, Fin (m j) → Label} {h : ∀ j, Z j ⟶ X}
    (H : ∀ j, IsReducedPullback (g j) S l (S' j) (l' j) (h j))
    (J : X.IdealSheafData)
    (hJ : J.comap act.smul.left = J.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    ⨆ x : X, logOrder fX DX J x = ⨆ j, ⨆ y : Z j, logOrder (fZ j) (DZ j) (J.comap (h j)) y := by
  refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun j => iSup_le fun y => ?_)
  · let πX : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    obtain ⟨j, y, hy⟩ := hg (πX.base x)
    obtain ⟨p₀, hp₀, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := πX) (g := g j) x y hy.symm
    have hP := IsPullback.of_hasPullback
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) (g j)
    obtain ⟨z, hz⟩ := exists_logOrder_comap_eq_of_isPullback (H j) J hJ hP p₀
    rw [hp₀] at hz
    exact le_iSup₂_of_le (f := fun j (y : Z j) => logOrder (fZ j) (DZ j) (J.comap (h j)) y) j z
      hz.ge
  · rw [smooth_case_lo (H j) J hJ y]
    exact le_iSup (fun x : X => logOrder fX DX J x) _

end MMP

end
