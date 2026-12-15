module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs

/-!
# Stable ideals along reduced pullbacks by smooth morphisms

Let $k$ be a field, $B$ a $k$-scheme with a divisor $D_B$, and $W$ a $B$-scheme with a divisor
$D_W$ such that $(W, D_W)$ is log smooth over $(B, D_B)$ (`IsLogSmoothOver`). Let $S$ be a
cobordant sequence (`CobordantSequence`) of length $n$ on $W$, ending at $X$ with its action of
the torus $T_n = \mathbb{G}_m^n$ over $k$, where $\mathbb{G}_m = \operatorname{Spec} k[T, T^{-1}]$.
Let $g : Y \to W$ be smooth, and let $S'$, ending at $Z$ with $h : Z \to X$, be the reduced
pullback of $S$ along $g$ (`CobordantSequence.IsReducedPullback`). Let $P = Y \times_W X$ with
projection $q : P \to X$, and for some $e$ let $\alpha : Z \times \mathbb{G}_m^e \cong P$ be an
isomorphism which is equivariant for a morphism $\delta : \mathbb{G}_m^e \to T_n$ (with
$\mathbb{G}_m^e$ acting by translation on $Z \times \mathbb{G}_m^e$) and satisfies
$q(\alpha(z, 1)) = h(z)$. Then for every $T_n$-stable ideal $L$ on $X$,
$(q \alpha)^* L = \mathrm{pr}_1^* h^* L$, where $\mathrm{pr}_1 : Z \times \mathbb{G}_m^e \to Z$ is
the first projection.

## Main results

* `CobordantSequence.IsReducedPullback.comap_comap_eq_of_comap_smul_eq`: for a $T_n$-stable
  ideal $L$ of $X$, the pullback of $L$ along $q \alpha$ equals the pullback of $L$ along
  $h \circ \mathrm{pr}_1$.

## Implementation notes

* Closed subschemes are ideal sheaves (`AlgebraicGeometry.Scheme.IdealSheafData`) and the
  extension of an ideal $L$ along $\varphi$ is its pullback
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
  Stability of $L$ is the equality of its pullbacks along the action and the projection
  $T_n \times X \to X$.
* Products and tori are taken in the over category of $\operatorname{Spec} k$, and
  $\mathbb{G}_m^e$ is the $e$-fold product of $\operatorname{Spec} k[T, T^{-1}]$, as is $T_n$. The
  composite $q \circ \alpha$ is given by a morphism $\mu$ over $\operatorname{Spec} k$ with
  $\mu = q \circ \alpha$ on underlying schemes. The $\mathbb{G}_m^e$-equivariance of $\alpha$ is
  the equation $\mu(z, u' u) = \delta(u') \cdot \mu(z, u)$.
* Only equivariance of $\alpha$ along $\delta$, the normalisation $q(\alpha(z, 1)) = h(z)$ and
  stability of $L$ are assumed: $\alpha$ need not lie over $Y$, $\delta$ need not be a monoid
  morphism, and $L$ is an arbitrary ideal sheaf rather than a coherent one.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Limits

universe u

namespace MMP

/-- An equivariant morphism out of `Zo ⊗ E` is determined by its restriction to `Zo ⊗ {1}`. -/
private lemma reducedPullback_aux {S₀ : Scheme.{u}} {Zo E T Xo : Over S₀} [MonObj E] [MonObj T]
    (act : ModObj T Xo) (δ : E ⟶ T) (μ : Zo ⊗ E ⟶ Xo)
    (hμ : lift (snd _ _ ≫ fst Zo E) (lift (fst _ _) (snd _ _ ≫ snd Zo E) ≫ MonObj.mul) ≫ μ =
      (δ ⊗ₘ μ) ≫ act.smul) :
    μ = lift (snd _ _ ≫ δ)
      (fst _ _ ≫ (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one : Zo ⟶ E) ≫ μ)) ≫ act.smul := by
  have := congrArg
    (fun x => lift (snd Zo E) (lift (fst Zo E) (toUnit (Zo ⊗ E) ≫ MonObj.one)) ≫ x) hμ
  simp only [← Category.assoc, lift_map] at this
  simp at this
  have h1 : lift (snd Zo E) (lift (fst Zo E) (toUnit (Zo ⊗ E) ≫ MonObj.one)) ≫
      lift (fst E (Zo ⊗ E)) (snd E (Zo ⊗ E) ≫ snd Zo E) ≫ MonObj.mul = snd Zo E := by
    rw [← Category.assoc, comp_lift]
    simp
  have h2 : lift (fst Zo E) (toUnit (Zo ⊗ E) ≫ MonObj.one) =
      fst Zo E ≫ lift (𝟙 Zo) (toUnit Zo ≫ (MonObj.one : 𝟙_ _ ⟶ E)) := by
    rw [comp_lift]; simp
  rw [h1, h2, Category.assoc, lift_fst_snd, Category.id_comp] at this
  exact this

/-- **Stable ideals along reduced pullbacks by smooth morphisms.** Let `S` be a cobordant sequence
of length `n` with labels `l` on `(W, D_W, f)` ending at `X`, `g : Y ⟶ W` smooth, and
`IsReducedPullback g S l S' l' h` its reduced pullback, ending at `Z` with `h : Z ⟶ X`. Let `P` be
a fibre product `Y ×_W X` with projection `q : P ⟶ X`, and `α : Z × 𝔾ₘ^e ≅ P` an isomorphism such
that `μ = q ∘ α` satisfies `μ (z, u' u) = δ(u') · μ (z, u)` for a morphism `δ : 𝔾ₘ^e ⟶ T_n` and
`μ (z, 1) = h(z)`. Then for every `T_n`-stable ideal `L` on `X`,
`α^*(L 𝒪_P) = pr₁^*(h^* L 𝒪_Z)`. -/
@[mmp "lem_tzn1_al_reduced_pullback_stable_ideal"]
public theorem CobordantSequence.IsReducedPullback.comap_comap_eq_of_comap_smul_eq
    {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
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
    (H : IsReducedPullback g S l S' l' h)
    {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    (hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g)
    {e : ℕ}
    (δ : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⟶
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X)
    (α : (Over.mk (fZ ≫ sB) ⊗ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ≅ P)
    (μ : Over.mk (fZ ≫ sB) ⊗ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⟶
      Over.mk (fX ≫ sB))
    (hμ : μ.left = α.hom ≫ q)
    (hμ_smul :
      lift (snd _ _ ≫ fst (Over.mk (fZ ≫ sB)) (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
          (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X)
        (lift (fst _ _) (snd _ _ ≫ snd (Over.mk (fZ ≫ sB))
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X) ≫
          MonObj.mul) ≫ μ =
      (δ ⊗ₘ μ) ≫ act.smul)
    (hι : (lift (𝟙 (Over.mk (fZ ≫ sB))) (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) :
        Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ≫
        α.hom ≫ q = h)
    (L : X.IdealSheafData)
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    (L.comap q).comap α.hom = (L.comap h).comap (fst (Over.mk (fZ ≫ sB))
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left := by
  have key := reducedPullback_aux act δ μ hμ_smul
  have hιμ : (lift (𝟙 (Over.mk (fZ ≫ sB))) (toUnit (Over.mk (fZ ≫ sB)) ≫ MonObj.one) ≫ μ).left
      = h := by
    rw [Over.comp_left, hμ]
    exact hι
  rw [← Scheme.IdealSheafData.comap_comp, ← hμ]
  conv_lhs => rw [key]
  rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, hL, ← Scheme.IdealSheafData.comap_comp,
    ← Over.comp_left, lift_snd, Over.comp_left, hιμ, Scheme.IdealSheafData.comap_comp]

end MMP

end
