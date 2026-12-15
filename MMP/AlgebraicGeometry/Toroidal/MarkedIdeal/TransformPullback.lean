module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform

/-!
# Transforms of marked ideals pull back

Let `σ : W_n → ⋯ → W_0 = W` be a cobordant sequence (`CobordantSequence`) which is admissible for
the marked ideal `𝔞 = (ℐ, a)` (`MarkedIdeal.IsAdmissible`), with blow-ups
`σ_{k+1} : W_{k+1} → W_k`, exceptional coordinates `s_{k+1}` and running transforms `ℐ_k`. Let
`τ : Y_m → ⋯ → Y_0` be a cobordant sequence on a log smooth scheme `Y_0`, and let
`h_k : Y'_k → W_k` be morphisms, where `Y'_k` is a stage of `τ`, such that each step `k < n` of `σ`
is either *kept* or *deleted*:

* kept: `Y'_{k+1} → Y'_k` is the next blow-up `σ^Y` of `τ`, with exceptional coordinate `t`, and
  `σ_{k+1} ∘ h_{k+1} = h_k ∘ σ^Y`, `h_{k+1}^* s_{k+1} = t`;
* deleted: `Y'_{k+1} = Y'_k`, `σ_{k+1} ∘ h_{k+1} = h_k` and `h_{k+1}^* s_{k+1} = 1`,

all steps of `τ` arising as kept steps. Then the transform of `h_0^*𝔞 = (h_0^*ℐ, a)` along `τ` is
`(h_n^*ℐ_n, a)` (`MarkedIdeal.transform`).

## Main results

* `MarkedIdeal.IsAdmissible.transform_comap`: transforms of marked ideals along cobordant
  sequences commute with pullback along compatible morphisms of the stages.

## Implementation notes

* The compatibility of `τ` with `σ` along the `h_k` is the relation obtained by recursion on `σ`
  (`CobordantSequence.rec`), relating a sequence `τ` ending at `Y'` and a morphism `h : Y' ⟶ X` to
  the sequence `σ` ending at `X`. For the length-`0` sequence it says that `τ` has length `0` and
  `h = h_0`. For `σ` extended by `σ' : X' ⟶ X` with exceptional coordinate `s'`, and
  `h' : Y' ⟶ X'`, it says that either the step is deleted (`h'^* s' = 1` and the relation holds for
  `σ`, `τ` and `h' ≫ σ'`), or the step is kept (`τ` is a sequence `τ₀` extended by `σ^Y` with
  exceptional coordinate `t`, and there is `h` with the relation for `σ`, `τ₀`, `h`, and with
  `h' ≫ σ' = σ^Y ≫ h` and `h'^* s' = t`).
* No condition is imposed on the centres of the blow-ups of `τ`, and `τ` is not assumed to be
  `h_0^*𝔞`-admissible: at a kept step, `t^a · h_{k+1}^* ℐ_{k+1} = (σ^Y)^* h_k^* ℐ_k` and `t` is a
  non-zero-divisor on the cobordant blow-up `Y_{k+1}`, whatever its centre, so `h_{k+1}^* ℐ_{k+1}`
  is the controlled transform of `h_k^* ℐ_k`; at a deleted step `h_{k+1}^* ℐ_{k+1} = h_k^* ℐ_k`
  since `h_{k+1}^* s_{k+1} = 1`.
* The base of `τ` is an arbitrary `k`-scheme `B'`, possibly different from that of `σ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

open Stacks.Divisors

private lemma mem_nonZeroDivisors_of_flat {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (hψ : ψ.Flat) {x : A} (hx : x ∈ nonZeroDivisors A) : ψ x ∈ nonZeroDivisors B := by
  letI := ψ.toAlgebra
  haveI : Module.Flat A B := hψ
  have hreg : IsSMulRegular B x := Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  apply hreg
  show x • b = x • (0 : B)
  rwa [Algebra.smul_def, smul_zero, mul_comm]

private lemma mem_nonZeroDivisors_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (he : Function.Bijective e) {r : R} (hr : r ∈ nonZeroDivisors R) :
    e r ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  obtain ⟨z, rfl⟩ := he.2 y
  have h1 : z * r = 0 := he.1 (by rw [map_mul, map_zero]; exact hy)
  have h2 := (mem_nonZeroDivisors_iff_right.1 hr) z h1
  rw [h2, map_zero]

private lemma flat_appTop_comp_ΓSpecIso {A : CommRingCat.{u}} (V : Scheme.{u}) [IsAffine V]
    (j : V ⟶ Spec A) [IsOpenImmersion j] :
    RingHom.Flat ((Scheme.ΓSpecIso A).inv ≫ j.appTop).hom := by
  have : Flat j := inferInstance
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv))
    (HasRingHomProperty.appTop @Flat j this)

private lemma T_one_mem_nonZeroDivisors {R : Type*} [CommRing R]
    (A : Subalgebra R R[T;T⁻¹]) (x : A) (hx : (x : R[T;T⁻¹]) = T 1) : x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have h1 : (y : R[T;T⁻¹]) * T 1 = 0 := by
    have := congrArg (fun z : A => (z : R[T;T⁻¹])) hy
    simpa [hx] using this
  exact Subtype.ext ((isUnit_T 1).mul_left_eq_zero.1 h1)

private lemma restrict_comp_apply' {X : Scheme.{u}} {A B C : X.Opens} (f : A ⟶ B) (g : B ⟶ C)
    (x : Γ(X, C)) :
    X.presheaf.map f.op (X.presheaf.map g.op x) = X.presheaf.map (f ≫ g).op x := by
  rw [op_comp, Functor.map_comp]; rfl

private lemma topIso_hom_ι_appTop' {W' : Scheme.{u}} (V : W'.Opens) (s : Γ(W', ⊤)) :
    V.topIso.hom (V.ι.appTop s) = W'.presheaf.map (homOfLE le_top).op s := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (restrict_comp_apply' _ _ s).trans (by
    congr 2)

/-- On an affine open of `σ⁻¹(U)`, the exceptional coordinate of a cobordant blow-up is a
non-zero-divisor: it is the image of the non-zero-divisor `T` of the Rees algebra under the flat
ring map of an open immersion. -/
private lemma restrict_mem_nonZeroDivisors {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (U : W.affineOpens) (V : W'.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ σ ⁻¹ᵁ U.1) :
    W'.presheaf.map (homOfLE le_top).op s ∈ nonZeroDivisors Γ(W', V) := by
  obtain ⟨j, hj, -, hcomm, ⟨x, hx, hxs⟩, -⟩ := hσ.exists_chart U
  let A := Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])
  haveI : IsAffine V.toScheme := hV
  let f := Scheme.homOfLE W' hVU ≫ j
  haveI : IsOpenImmersion f := inferInstance
  have h1 := mem_nonZeroDivisors_of_flat _ (flat_appTop_comp_ΓSpecIso V f)
    (T_one_mem_nonZeroDivisors A x hx)
  have h2 : ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom x = V.ι.appTop s := by
    have e1 : f.appTop = j.appTop ≫ (Scheme.homOfLE W' hVU).appTop := Scheme.Hom.comp_appTop _ _
    have e2 : V.ι.appTop = (σ ⁻¹ᵁ U.1).ι.appTop ≫ (Scheme.homOfLE W' hVU).appTop := by
      rw [← Scheme.Hom.comp_appTop, Scheme.homOfLE_ι]
    rw [CommRingCat.comp_apply, e1, CommRingCat.comp_apply, hxs, e2, CommRingCat.comp_apply]
  rw [h2] at h1
  have h3 := mem_nonZeroDivisors_of_bijective V.topIso.hom.hom
    (ConcreteCategory.bijective_of_isIso V.topIso.hom) h1
  rwa [topIso_hom_ι_appTop'] at h3

/-- The exceptional coordinate of a cobordant blow-up is a non-zero-divisor: `V(s^a)` is an
effective Cartier divisor. -/
private theorem isEffectiveCartierDivisor_exceptional {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (a : ℕ) :
    IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})) := by
  refine isEffectiveCartierDivisor_of_forall_mem_support _ fun x _ => ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := σ x) (U := (⊤ : W.Opens)) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := σ ⁻¹ᵁ U) hxU
  refine ⟨⟨V, hV⟩, W'.presheaf.map (homOfLE le_top).op s ^ a, hxV, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton, map_pow]
  · exact pow_mem (restrict_mem_nonZeroDivisors hσ ⟨U, hU⟩ V hV hVU) a

private theorem idealColon_eq_colon {X : Scheme.{u}} (A B : X.IdealSheafData)
    (hB : IsEffectiveCartierDivisor B) :
    Resolution.idealColon A B = A.colon B (fg_ideal_of_isEffectiveCartierDivisor B hB) :=
  Scheme.IdealSheafData.ofIdeals_ideal (A.colon B _)

private theorem idealColon_mul_cancel_left {X : Scheme.{u}} (D J : X.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) : Resolution.idealColon (D * J) D = J := by
  rw [idealColon_eq_colon _ _ hD]
  choose U hU hxU b hb hgen using
    fun x : X => exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD x
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun x : X => (⟨U x, hU x⟩ : X.affineOpens))
    (top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxU z⟩) fun x => ?_
  rw [Scheme.IdealSheafData.ideal_colon, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hgen x]
  ext d
  rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨z, hz, hzd⟩ => ((hb x).left (show b x * d = b x * z by rw [hzd]; ring)) ▸ hz,
    fun hd => ⟨d, hd, mul_comm _ _⟩⟩

/-- The quotient by an effective Cartier divisor `D ⊇ A` commutes with pulling back along any
morphism `f` for which `f⁻¹D` is again an effective Cartier divisor. -/
private theorem idealColon_comap {X Y : Scheme.{u}} (f : Y ⟶ X) {A D : X.IdealSheafData}
    (hD : IsEffectiveCartierDivisor D) (hfD : IsEffectiveCartierDivisor (D.comap f))
    (hAD : A ≤ D) : Resolution.idealColon (A.comap f) (D.comap f) =
      (Resolution.idealColon A D).comap f := by
  conv_lhs => rw [← mul_colon_eq_of_isEffectiveCartierDivisor D A hD hAD,
    AlgebraicGeometry.comap_mul, idealColon_mul_cancel_left _ _ hfD]
  rw [idealColon_eq_colon _ _ hD]

/-- The inverse image of the ideal sheaf generated by `s ^ a` is generated by `h^* s ^ a`. -/
private theorem comap_ofIdealTop_span_pow {X Z : Scheme.{u}} (h : Z ⟶ X) (s : Γ(X, ⊤))
    (a : ℕ) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})).comap h =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {h.appTop s ^ a}) := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {V : Z.affineOpens // ∃ U : X.affineOpens, V.1 ≤ h ⁻¹ᵁ U.1}) (fun V => V.1) ?_ ?_
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := h x) (U := (⊤ : X.Opens)) trivial
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := h ⁻¹ᵁ U) hxU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, hVU⟩
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ h U V hVU, Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal]
    simp only [Ideal.map_span, Set.image_singleton, map_pow]
    congr 3
    have e1 := congrArg (fun φ => φ.hom s)
      (Scheme.Hom.map_appLE h hVU (homOfLE (le_top : U.1 ≤ ⊤)).op)
    refine e1.trans ?_
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, CommRingCat.comp_apply]
    rfl

/-- Pulling back the controlled transform along a morphism `h'` with `h'^* s' = 1`
(a deleted step). -/
private theorem comap_cobordantControlledTransform_of_appTop_eq_one {X X' Z : Scheme.{u}}
    (σ' : X' ⟶ X) (s' : Γ(X', ⊤)) (ℐ : X.IdealSheafData) (a : ℕ)
    (hD : IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})))
    (hle : ℐ.comap σ' ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a}))
    (h' : Z ⟶ X') (hs : h'.appTop s' = 1) :
    (cobordantControlledTransform σ' s' ℐ a).comap h' = ℐ.comap (h' ≫ σ') := by
  have hDc : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})).comap h' = ⊤ := by
    rw [comap_ofIdealTop_span_pow, hs, one_pow, Ideal.span_singleton_one]
    ext U
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top]
    simp
  have h1 := idealColon_comap h' hD (hDc ▸ isEffectiveCartierDivisor_top) hle
  rw [hDc, ← Scheme.IdealSheafData.comap_comp] at h1
  rw [← h1]
  have hone : IsEffectiveCartierDivisor (1 : Z.IdealSheafData) := isEffectiveCartierDivisor_top
  have h2 := idealColon_mul_cancel_left (1 : Z.IdealSheafData) (ℐ.comap (h' ≫ σ')) hone
  rw [one_mul] at h2
  exact h2

/-- Pulling back the controlled transform along a morphism `h'` with `h'^* s' = t` (a kept
step). -/
private theorem comap_cobordantControlledTransform_of_appTop_eq {X X' Z₀ Z₁ : Scheme.{u}}
    (σ' : X' ⟶ X) (s' : Γ(X', ⊤)) (ℐ : X.IdealSheafData) (a : ℕ)
    (hD : IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})))
    (hle : ℐ.comap σ' ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a}))
    (σY : Z₁ ⟶ Z₀) (tY : Γ(Z₁, ⊤))
    (hY : IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {tY ^ a})))
    (h₁ : Z₀ ⟶ X) (h' : Z₁ ⟶ X') (hcomm : h' ≫ σ' = σY ≫ h₁) (hs : h'.appTop s' = tY) :
    cobordantControlledTransform σY tY (ℐ.comap h₁) a =
      (cobordantControlledTransform σ' s' ℐ a).comap h' := by
  have hDc : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})).comap h' =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {tY ^ a}) := by
    rw [comap_ofIdealTop_span_pow, hs]
  have h1 := idealColon_comap h' hD (hDc ▸ hY) hle
  rw [hDc, ← Scheme.IdealSheafData.comap_comp] at h1
  rw [← h1, hcomm, Scheme.IdealSheafData.comap_comp]

/-- The running ideal of an admissible sequence is its transform. -/
private theorem eq_transform_of_isAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {I : W.IdealSheafData} {a : ℕ}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {σ : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ' : X.IdealSheafData} (h : σ.IsAdmissible I a ℐ') : ℐ' = σ.transform I a := by
  induction h with
  | nil hW => rfl
  | @snoc n X fX DX act s₀ S K d hK cK cW X' σ' s' act' hcb sc ss hX' hact' ℐn hS hadm ih =>
    rw [ih]
    rfl

/-- Induction on an admissible sequence `σ`, generalizing over the sequence `τ` it is lifted to. -/
private theorem transform_comap_aux {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {I : W.IdealSheafData} {a : ℕ}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {σ : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ' : X.IdealSheafData}
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {g : Y ⟶ B'}
    {DY : Y.IdealSheafData} {h₀ : Y ⟶ W}
    (hσ : σ.IsAdmissible I a ℐ') :
    ∀ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB')))
      (t : Fin m → Γ(Z, ⊤)) (τ : CobordantSequence sB' DB' g DY m Z fZ DZ actZ t) (h : Z ⟶ X),
      CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ ∀ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B')
        (DZ : Z.IdealSheafData)
        (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fZ ≫ sB')))
        (t : Fin m → Γ(Z, ⊤)), CobordantSequence sB' DB' g DY m Z fZ DZ actZ t →
          (Z ⟶ X) → Prop)
      (fun _ _ _ _ _ _ _ τ h ↦
        CobordantSequence.rec (motive := fun _ Z _ _ _ _ _ ↦ (Z ⟶ W) → Prop)
          (fun _ h ↦ h = h₀) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False)
          τ h)
      (fun {_ _ _ _ _ _} _ _ _ _ _ _ {X'} σ' s' _ _ _ _ _ _ ih ↦
        fun _ _ _ _ _ _ τ h' ↦
          (h'.appTop s' = 1 ∧ ih _ _ _ _ _ _ τ (h' ≫ σ')) ∨
          CobordantSequence.rec (motive := fun _ Z _ _ _ _ _ ↦ (Z ⟶ X') → Prop)
            (fun _ _ ↦ False)
            (fun {_ _ _ _ _ _} τ₀ _ _ _ _ _ {_} σY tY _ _ _ _ _ _ _ h' ↦
              ∃ h₁, ih _ _ _ _ _ _ τ₀ h₁ ∧ h' ≫ σ' = σY ≫ h₁ ∧ h'.appTop s' = tY)
            τ h')
      σ m Z fZ DZ actZ t τ h →
      τ.transform (I.comap h₀) a = (σ.transform I a).comap h := by
  induction hσ with
  | nil hW =>
    intro m Z fZ DZ actZ t τ h
    cases τ with
    | nil hY =>
      intro hτ
      have e : h = h₀ := hτ
      subst e
      rfl
    | snoc => intro hτ; exact hτ.elim
  | @snoc n X fX DX act s₀ S K d hK cK cW X' σ' s' act' hcb sc ss hX' hact' ℐn hS hadm ih =>
    intro m Z fZ DZ actZ t τ h' hτ
    have hℐn := eq_transform_of_isAdmissible hS
    subst hℐn
    obtain ⟨inst, -, hcb'⟩ := id hcb
    have hD := isEffectiveCartierDivisor_exceptional hcb' a
    have hle := hcb'.comap_le_ofIdealTop_span_pow hadm
    rcases hτ with ⟨hs, hrel⟩ | hτ'
    · have e := ih m Z fZ DZ actZ t τ (h' ≫ σ') hrel
      rw [e]
      show _ = (cobordantControlledTransform σ' s' (S.transform I a) a).comap h'
      rw [comap_cobordantControlledTransform_of_appTop_eq_one σ' s' _ a hD hle h' hs]
    · revert hτ'
      cases τ with
      | nil hY => intro hτ'; exact hτ'.elim
      | @snoc n₁ X₁ fX₁ DX₁ act₁ s₁ τ₀ K₁ d₁ hK₁ cK₁ cW₁ Z₁ σY tY act'Y hcbY scY ssY hX'Y hact'Y =>
        intro hτ'
        obtain ⟨h₁, hrel₁, hcomm, hs⟩ := hτ'
        have e := ih _ _ _ _ _ _ τ₀ h₁ hrel₁
        obtain ⟨instY, -, hcbY'⟩ := id hcbY
        have hY := isEffectiveCartierDivisor_exceptional hcbY' a
        show cobordantControlledTransform σY tY (τ₀.transform (I.comap h₀) a) a = _
        rw [e]
        exact comap_cobordantControlledTransform_of_appTop_eq σ' s' _ a hD hle σY tY hY h₁ h'
          hcomm hs

/-- **Transforms pull back.** Let `σ` be a cobordant sequence on `(W, D_W, f)` ending at `X`,
admissible for the marked ideal `𝔞 = (ℐ, a)`, let `τ` be a cobordant sequence on `(Y, D_Y, g)`
ending at `Z`, and let `h₀ : Y ⟶ W`, `h : Z ⟶ X`. Suppose that `τ` arises from `σ` along
morphisms `h_k` of the stages, from `h₀` to `h`, by keeping or deleting each step of `σ`: a kept
step `σ_{k+1}` corresponds to a step `σ^Y` of `τ` with `σ_{k+1} ∘ h_{k+1} = h_k ∘ σ^Y` and
`h_{k+1}^* s_{k+1} = t`, the exceptional coordinate of `σ^Y`; a deleted step has
`σ_{k+1} ∘ h_{k+1} = h_k` and `h_{k+1}^* s_{k+1} = 1`. Then `τ^c(h₀^*ℐ, a) = (h^*ℐ_n, a)`. -/
@[mmp "lem_tzn1_mk_functorial_transform"]
public theorem IsAdmissible.transform_comap {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {𝔞 : MarkedIdeal W} {σ : CobordantSequence sB DB f DW n X fX DX act s}
    (hσ : 𝔞.IsAdmissible σ)
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {g : Y ⟶ B'}
    {DY : Y.IdealSheafData} {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} (τ : CobordantSequence sB' DB' g DY m Z fZ DZ actZ t)
    (h₀ : Y ⟶ W) (h : Z ⟶ X)
    (hτ : CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ ∀ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B')
        (DZ : Z.IdealSheafData)
        (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fZ ≫ sB')))
        (t : Fin m → Γ(Z, ⊤)), CobordantSequence sB' DB' g DY m Z fZ DZ actZ t →
          (Z ⟶ X) → Prop)
      (fun _ _ _ _ _ _ _ τ h ↦
        CobordantSequence.rec (motive := fun _ Z _ _ _ _ _ ↦ (Z ⟶ W) → Prop)
          (fun _ h ↦ h = h₀) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False)
          τ h)
      (fun {_ _ _ _ _ _} _ _ _ _ _ _ {X'} σ' s' _ _ _ _ _ _ ih ↦
        fun _ _ _ _ _ _ τ h' ↦
          (h'.appTop s' = 1 ∧ ih _ _ _ _ _ _ τ (h' ≫ σ')) ∨
          CobordantSequence.rec (motive := fun _ Z _ _ _ _ _ ↦ (Z ⟶ X') → Prop)
            (fun _ _ ↦ False)
            (fun {_ _ _ _ _ _} τ₀ _ _ _ _ _ {_} σY tY _ _ _ _ _ _ _ h' ↦
              ∃ h₁, ih _ _ _ _ _ _ τ₀ h₁ ∧ h' ≫ σ' = σY ≫ h₁ ∧ h'.appTop s' = tY)
            τ h')
      σ m Z fZ DZ actZ t τ h) :
    transform (⟨𝔞.I.comap h₀, 𝔞.m⟩ : MarkedIdeal Y) τ = ⟨(𝔞.transform σ).I.comap h, 𝔞.m⟩ := by
  obtain ⟨ℐ', hℐ'⟩ := hσ
  have key := transform_comap_aux (h₀ := h₀) hℐ' m Z fZ DZ actZ t τ h hτ
  show (⟨τ.transform (𝔞.I.comap h₀) 𝔞.m, 𝔞.m⟩ : MarkedIdeal Z) =
    ⟨(σ.transform 𝔞.I 𝔞.m).comap h, 𝔞.m⟩
  rw [key]

end MarkedIdeal

end MMP

end
