module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.CoarseDatum
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Factorization
public import MMP.AlgebraicGeometry.GoodQuotient.Categorical
public import MMP.AlgebraicGeometry.Toroidal.Torification.ActionInvariantMorphism

/-!
# The equivariant log smooth coarse model

Consider a cobordant sequence over a field `k` of characteristic zero, with total space `W_n`,
base `W_0` and composite of blow-ups `σ_{n,0} : W_n → W_0`, a closed subscheme `Z ⊆ W_n` stable
under the torus action, and a coarse datum `d` for `Z`
(`CobordantSequence.CoarseDatum`). The datum `d` consists of schemes `Z^tor` and `Y^tor`, a
morphism `b : Z^tor → Z` and a morphism `π^tor : Z^tor → Y^tor`. Its log smooth coarse model
(`CobordantSequence.CoarseDatum.logSmoothCoarseModel`) has underlying scheme `Y^tor` and a
morphism `q : Y^tor → W_0`.
Let a group `G` act on `W_0` by `ρ0` and on `W_n` by `ρn` so that `σ_{n,0}` is equivariant, the
action on `W_n` mapping `Z` onto itself; let `G` act on `Z` by the restriction `ρZ` of `ρn`, on
`Z^tor` by `ρtor` so that `b` is equivariant, and on `Y^tor` by `ρY` so that `π^tor` is
equivariant. Then `q` is `G`-equivariant.

## Main results

* `CobordantSequence.CoarseDatum.logSmoothCoarseModel_snd_snd_equivariant`: the morphism
  `q : Y^tor → W_0` of the log smooth coarse model is `G`-equivariant.

## Implementation notes

* An action of `G` on a scheme `V` is a group homomorphism `G →* Aut V`; in `Aut V` the product
  `a * b` has underlying morphism `b.asIso.hom ≫ a.asIso.hom`. Equivariance of a morphism
  `h : V → V'` is `(ρ g).asIso.hom ≫ h = h ≫ (ρ' g).asIso.hom` for every `g`.
* The closed subscheme `Z` is the subscheme `AlgebraicGeometry.Scheme.IdealSheafData.subscheme`
  cut out by an ideal sheaf `H` on `W_n`, with inclusion
  `j = AlgebraicGeometry.Scheme.IdealSheafData.subschemeι`. That the action on `W_n` maps `Z`
  onto itself is recorded by an action `ρZ` on `Z` with `(ρZ g) ∘ j = j ∘ (ρn g)`; as `j` is a
  monomorphism, `ρZ` is the restriction of `ρn`, and it exists exactly when every element of `G`
  maps `Z` onto itself.
* `G` need not be finite, and its action on `W_n` need not commute with the torus action. The
  automorphisms are those of the underlying schemes, not required to lie over the base scheme or
  `Spec k`.
* The field `k` has characteristic zero, the setting in which good quotients are categorical
  quotients.

## References

* D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*
* J. Włodarczyk, *Cobordant blow-ups*, arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u v

namespace MMP

/-- **The log smooth coarse model is equivariant.** Let `d` be a coarse datum for the
closed subscheme `Z`, and let `q = d.logSmoothCoarseModel.2.2 : Y^tor → W_0` be the morphism of
its log smooth coarse model. Let a group `G` act on `W_0` by `ρ0` and on `W_n` by `ρn`, with
`σ_{n,0}` equivariant; on `Z` by `ρZ`, the restriction of `ρn`; on `Z^tor` by `ρtor`, with
`b : Z^tor → Z` equivariant; and on `Y^tor` by `ρY`, with `π^tor` equivariant. Then `q` is
equivariant: `(ρY g) ≫ q = q ≫ (ρ0 g)` for every `g ∈ G`. -/
@[mmp "thm_tzn1_lg_equivariant_coarse_model"]
public theorem CobordantSequence.CoarseDatum.logSmoothCoarseModel_snd_snd_equivariant
    {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H)
    {G : Type v} [Group G] (ρ0 : G →* Aut W) (ρn : G →* Aut X)
    (hσ : ∀ g : G, (ρn g).asIso.hom ≫
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S =
      CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S ≫
        (ρ0 g).asIso.hom)
    (ρZ : G →* Aut H.subscheme)
    (hZ : ∀ g : G, (ρZ g).asIso.hom ≫ H.subschemeι = H.subschemeι ≫ (ρn g).asIso.hom)
    (ρtor : G →* Aut (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l))
      d.finite_irreducibleComponents))
    (hb : ∀ g : G, (ρtor g).asIso.hom ≫
        normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
          d.finite_irreducibleComponents =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
          d.finite_irreducibleComponents ≫ (ρZ g).asIso.hom)
    (ρY : G →* Aut d.Ytor)
    (hπtor : ∀ g : G, (ρtor g).asIso.hom ≫ d.πtor = d.πtor ≫ (ρY g).asIso.hom) (g : G) :
    (ρY g).asIso.hom ≫ d.logSmoothCoarseModel.2.2 =
      d.logSmoothCoarseModel.2.2 ≫ (ρ0 g).asIso.hom := by
  letI := d.actTor
  haveI := d.isModHom_b
  set σ := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S with hσdef
  have hfac : d.πtor ≫ d.logSmoothCoarseModel.2.2 =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
      d.finite_irreducibleComponents ≫ H.subschemeι ≫ σ :=
    d.πtor_comp_logSmoothCoarseModel_snd_snd
  have hjσ : H.subschemeι ≫ σ = d.πZ ≫ d.ι ≫ d.ρn := by
    symm
    rw [← Category.assoc, d.πZ_comp_ι, Category.assoc, d.πn_comp_ρn]
  have hπZ := d.isGoodQuotient_πZ.2.1
  have hf : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Over.mk (H.subschemeι ≫ fX ≫ sB))).left ≫
        (d.πZ ≫ d.ι ≫ d.ρn ≫ (ρ0 g).asIso.hom) =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (H.subschemeι ≫ fX ≫ sB))).left ≫
        (d.πZ ≫ d.ι ≫ d.ρn ≫ (ρ0 g).asIso.hom) := by
    have h := congrArg (fun t => t ≫ d.ι ≫ d.ρn ≫ (ρ0 g).asIso.hom) hπZ
    simp only [Category.assoc] at h ⊢
    exact h
  letI : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
        d.finite_irreducibleComponents ≫ (Over.mk (H.subschemeι ≫ fX ≫ sB)).hom)) := d.actTor
  have hinv := normalizedBlowUp_torificIdeal_smul_comp (Over.mk (H.subschemeι ≫ fX ≫ sB))
    d.πZ d.l d.finite_irreducibleComponents
    (d.πZ ≫ d.ι ≫ d.ρn ≫ (ρ0 g).asIso.hom) hf
  obtain ⟨g0, -, huniq⟩ := IsGoodQuotient.existsUnique_comp_eq d.isGoodQuotient_πtor
    (normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
      d.finite_irreducibleComponents ≫ d.πZ ≫ d.ι ≫ d.ρn ≫ (ρ0 g).asIso.hom) hinv
  have h1 : d.πtor ≫ (ρY g).asIso.hom ≫ d.logSmoothCoarseModel.2.2 =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
      d.finite_irreducibleComponents ≫ d.πZ ≫ d.ι ≫ d.ρn ≫ (ρ0 g).asIso.hom := by
    rw [← Category.assoc d.πtor, ← hπtor g, Category.assoc, hfac,
      ← Category.assoc (ρtor g).asIso.hom, hb g, Category.assoc,
      ← Category.assoc (ρZ g).asIso.hom H.subschemeι σ, hZ g,
      Category.assoc H.subschemeι (ρn g).asIso.hom σ, hσ g,
      ← Category.assoc H.subschemeι σ, hjσ]
    simp only [Category.assoc]
  have h2 : d.πtor ≫ d.logSmoothCoarseModel.2.2 ≫ (ρ0 g).asIso.hom =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
      d.finite_irreducibleComponents ≫ d.πZ ≫ d.ι ≫ d.ρn ≫ (ρ0 g).asIso.hom := by
    rw [← Category.assoc d.πtor, hfac, Category.assoc, hjσ]
    simp only [Category.assoc]
  rw [huniq _ h1, huniq _ h2]

end MMP

end
