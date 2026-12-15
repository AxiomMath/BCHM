module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs

/-!
# Morphisms into a cobordant blow-up

Let `W` be a scheme over a field `k`, let `K` be an ideal sheaf on `W` and `d` a natural number,
and let `σ : W' → W` be the cobordant blow-up of `W` along `K^{1/d}` (`IsCobordantBlowup`),
with exceptional coordinate `s`. Over an affine open `U ⊆ W`, `σ⁻¹(U)` is an open subscheme of
`Spec A`, where `A` is a subalgebra of `𝒪_W(U)[s, s⁻¹]` each element `a` of which satisfies
`s^N a ∈ 𝒪_W(U)[s]` for `N` large. Hence, for a scheme `X`, a morphism `f : X → W'` is determined
by `σ ∘ f` and `f^* s`, as long as `f^* s` is a non-zero-divisor on every open subset of `X`.

## Main results

* `IsCobordantBlowup.hom_ext`: if `f₁, f₂ : X ⟶ W'` satisfy `f₁ ≫ σ = f₂ ≫ σ` and
  `f₁^* s = f₂^* s`, and the restriction of `f₁^* s` to every open `O ⊆ X` is a non-zero-divisor of
  `𝒪_X(O)`, then `f₁ = f₂`.

## Implementation notes

* The result holds for the cobordant blow-up of any scheme `W` over a field `k` along any
  `K^{1/d}`: neither log smoothness of `W` nor any condition on `(K, d)` is needed. The action of
  `𝔾ₘ` on `W'` is part of the data of `IsCobordantBlowup` but plays no role.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private lemma aeval_T_one {R : Type u} [CommRing R] (f : Polynomial R) :
    Polynomial.aeval (T 1 : R[T;T⁻¹]) f = Polynomial.toLaurent f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [T_pow]

private lemma exists_pow_mul_eq_aeval {R : Type u} [CommRing R] (A : Subalgebra R R[T;T⁻¹])
    (x : A) (hx : (x : R[T;T⁻¹]) = T 1) (a : A) :
    ∃ (N : ℕ) (q : Polynomial R), x ^ N * a = Polynomial.aeval x q := by
  obtain ⟨n, f, hf⟩ := exists_T_pow (a : R[T;T⁻¹])
  refine ⟨n, f, Subtype.ext ?_⟩
  have h1 : ((Polynomial.aeval x f : A) : R[T;T⁻¹]) = Polynomial.toLaurent f := by
    have := Polynomial.aeval_algHom_apply A.val x f
    have h2 : ((Polynomial.aeval x f : A) : R[T;T⁻¹]) = Polynomial.aeval (T 1 : R[T;T⁻¹]) f := by
      rw [← hx]; exact this.symm
    rw [h2]
    exact aeval_T_one f
  rw [h1, hf]
  simp [hx, mul_comm, T_pow]

private lemma ringHom_eq_of_pow_mul {R S : Type*} [CommRing R] [CommRing S]
    (A : Subalgebra R R[T;T⁻¹]) (x : A) (hx : (x : R[T;T⁻¹]) = T 1) (φ₁ φ₂ : A →+* S)
    (hR : ∀ c : R, φ₁ (algebraMap R A c) = φ₂ (algebraMap R A c)) (hxφ : φ₁ x = φ₂ x)
    (hreg : φ₁ x ∈ nonZeroDivisors S) : φ₁ = φ₂ := by
  ext a
  obtain ⟨N, q, h⟩ := exists_pow_mul_eq_aeval A x hx a
  have key : ∀ φ : A →+* S, φ (Polynomial.aeval x q) =
      Polynomial.eval₂ (φ.comp (algebraMap R A)) (φ x) q := by
    intro φ
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have h₁ : φ₁ x ^ N * φ₁ a = φ₁ x ^ N * φ₂ a := by
    calc φ₁ x ^ N * φ₁ a = φ₁ (x ^ N * a) := by simp
      _ = φ₂ (x ^ N * a) := by
        rw [h, key, key]
        congr 1
        ext c; exact hR c
      _ = φ₁ x ^ N * φ₂ a := by simp [hxφ]
  have := (mem_nonZeroDivisors_iff.mp (pow_mem hreg N)).1 (φ₁ a - φ₂ a)
    (by rw [mul_sub, h₁, sub_self])
  exact sub_eq_zero.mp this

private lemma hom_ext_spec_aux {R : Type u} [CommRing R] (A : Subalgebra R R[T;T⁻¹])
    (x : A) (hx : (x : R[T;T⁻¹]) = T 1) {V : Scheme.{u}} (t₁ t₂ : V ⟶ Spec (.of A))
    (hR : t₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      t₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hxt : t₁.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = t₂.appTop ((Scheme.ΓSpecIso (.of A)).inv x))
    (hreg : t₁.appTop ((Scheme.ΓSpecIso (.of A)).inv x) ∈ nonZeroDivisors Γ(V, ⊤)) : t₁ = t₂ := by
  refine ext_to_Spec ?_
  have key := ringHom_eq_of_pow_mul A x hx
    ((Scheme.ΓSpecIso (.of A)).inv ≫ t₁.appTop).hom ((Scheme.ΓSpecIso (.of A)).inv ≫ t₂.appTop).hom
    (fun c => ?_) hxt hreg
  · exact CommRingCat.hom_ext key
  · have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) c)
    have h2 := congr($(congrArg Scheme.Hom.appTop hR) ((Scheme.ΓSpecIso (.of R)).inv c))
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at this h2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [show (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of A)).inv) ((algebraMap R A) c) = _ from this]
    exact h2

/-- **Morphisms into a cobordant blow-up.** Let `σ : W' ⟶ W` be the cobordant blow-up of `W`
along `K^{1/d}`, with exceptional coordinate `s`. If `f₁ f₂ : X ⟶ W'` satisfy `f₁ ≫ σ = f₂ ≫ σ`
and `f₁^* s = f₂^* s`, and the restriction of `f₁^* s` to every open `O ⊆ X` is a non-zero-divisor
of `𝒪_X(O)`, then `f₁ = f₂`. -/
@[mmp "lem_tzn1_al_full_pullback_hom_ext"]
public theorem IsCobordantBlowup.hom_ext {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {X : Scheme.{u}} {f₁ f₂ : X ⟶ W'}
    (hσf : f₁ ≫ σ = f₂ ≫ σ) (hs : f₁.appTop s = f₂.appTop s)
    (hreg : ∀ O : X.Opens, (f₁.appTop s |_ O) ∈ nonZeroDivisors Γ(X, O)) :
    f₁ = f₂ := by
  refine Scheme.hom_ext_of_forall f₁ f₂ fun x => ?_
  obtain ⟨U, hxU⟩ : ∃ U : W.affineOpens, (f₁ ≫ σ) x ∈ (U : W.Opens) := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((f₁ ≫ σ) x)) isOpen_univ
    exact ⟨⟨U, hU⟩, hx⟩
  obtain ⟨j, hj, -, hjσ, ⟨xA, hxA, hxs⟩, -⟩ := hσ.exists_chart U
  haveI := hj
  obtain ⟨V, hV⟩ : ∃ V : X.Opens, V = (f₁ ≫ σ) ⁻¹ᵁ U.1 := ⟨_, rfl⟩
  refine ⟨V, by rw [hV]; exact hxU, ?_⟩
  have hlift : ∀ f : X ⟶ W', f ≫ σ = f₁ ≫ σ → ∃ g : V.toScheme ⟶ (σ ⁻¹ᵁ U.1).toScheme,
      g ≫ (σ ⁻¹ᵁ U.1).ι = V.ι ≫ f := by
    intro f hf
    refine ⟨IsOpenImmersion.lift (σ ⁻¹ᵁ U.1).ι (V.ι ≫ f) ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1 : σ (f y) = (f₁ ≫ σ) y := by rw [← hf]; rfl
    have h2 : (f₁ ≫ σ) y ∈ U.1 := by
      rw [hV] at hy
      exact hy
    show σ (f y) ∈ U.1
    rw [h1]; exact h2
  obtain ⟨g₁, hg₁⟩ := hlift f₁ rfl
  obtain ⟨g₂, hg₂⟩ := hlift f₂ hσf.symm
  have hres : ∀ a : Γ(X, ⊤), V.topIso.hom (V.ι.appTop a) = (a |_ V) := by
    intro a
    rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
    exact (TopCat.Presheaf.restrict_restrict ..)
  have hreg' : f₁.appTop s |_ V ∈ nonZeroDivisors Γ(X, V) := hreg V
  have hreg'' : V.ι.appTop (f₁.appTop s) ∈ nonZeroDivisors Γ(V, ⊤) := by
    rw [← hres] at hreg'
    exact mem_nonZeroDivisors_of_injective (f := V.topIso.hom.hom)
      (V.topIso.commRingCatIsoToRingEquiv.injective) hreg'
  have hxt : ∀ (g : V.toScheme ⟶ (σ ⁻¹ᵁ U.1).toScheme) (f : X ⟶ W'),
      g ≫ (σ ⁻¹ᵁ U.1).ι = V.ι ≫ f →
      (g ≫ j).appTop ((Scheme.ΓSpecIso (.of _)).inv xA) = V.ι.appTop (f.appTop s) := by
    intro g f hgf
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hxs, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, hgf, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hg : g₁ = g₂ := by
    have hU : g₁ ≫ σ ∣_ U.1 = g₂ ≫ σ ∣_ U.1 := by
      rw [← cancel_mono U.1.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        ← Category.assoc g₁, hg₁, ← Category.assoc g₂, hg₂, Category.assoc, Category.assoc, hσf]
    rw [← cancel_mono j]
    refine hom_ext_spec_aux _ xA hxA _ _ ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, ← hjσ, ← Category.assoc, ← Category.assoc, hU]
    · rw [hxt g₁ f₁ hg₁, hxt g₂ f₂ hg₂, hs]
    · rw [hxt g₁ f₁ hg₁]; exact hreg''
  rw [← hg₁, ← hg₂, hg]

end MMP

end
