module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.UntouchedLocus
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre

/-!
# A cobordant sequence is a torus bundle over its untouched locus

Let `(W_n, T_n) → ⋯ → (W_0, T_0 = 1)` be a cobordant sequence (`CobordantSequence`) with blow-ups
`σ_{i+1} : W_{i+1} → W_i`, composite `σ_{n,0} = σ_1 ∘ ⋯ ∘ σ_n : W_n → W_0`, and untouched locus
`U = W_0 ∖ ⋃_{i < n} σ_{i,0}(V(K_i))` (`CobordantSequence.untouchedLocus`). Then `U` is open in
`W_0`, and over `U` the sequence is the trivial torus bundle: `σ_{n,0}⁻¹(U) ≅ U × T_n` over `U`,
with `T_n` acting by translation on the second factor.

## Main results

* `CobordantSequence.exists_isOpenImmersion_untouchedLocus_tensor`: the untouched locus `U` is
  open, and there is a `T_n`-equivariant open immersion `U × T_n ⟶ W_n` over `U`, with image
  `σ_{n,0}⁻¹(U)`, for the action of `T_n` on `U × T_n` by translation on the second factor.

## Implementation notes

* The isomorphism `σ_{n,0}⁻¹(U) ≅ U × T_n` is recorded as an open immersion `j : U × T_n ⟶ W_n`
  whose image is `σ_{n,0}⁻¹(U)`, so that the action of `T_n` on `W_n` need not be restricted to
  the open subscheme `σ_{n,0}⁻¹(U)`. The product `U × T_n` is the product over `Spec k`, i.e. the
  tensor product in the cartesian monoidal category `Over (Spec k)`, `U` being an open subscheme
  of `W_0` over `Spec k` through `f ≫ s_B`; `j` is a morphism over `Spec k`.
* "Over `U`" is the equation `j ≫ σ_{n,0} = pr_1 ≫ ι_U`.
* Translation on the second factor is the action `(t, (u, t')) ↦ (u, t t')`, and equivariance of
  `j` is `act ∘ (id_{T_n} × j) = j ∘ translation`. It is proved in the equivalent form on
  generalised elements: `z • j(y) = j(y_U, z · y_T)` for all `z : Z ⟶ T_n`, `y : Z ⟶ U × T_n`.
* The composite `σ_{n,0}` is obtained by recursion on the sequence, as in
  `CobordantSequence.untouchedLocus`.
* The statement is proved by induction on the sequence. For the extension by a blow-up
  `σ : W_{n+1} ⟶ W_n` with centre `K`, the closed set `V(K) ∩ σ_{n,0}⁻¹(U)` is `T_n`-stable, hence
  of the form `Z × T_n` with `Z ⊆ U` closed, so that the new untouched locus is the open set
  `U ∖ Z`. Over it, the trivialisation of the blow-up off `V(K)`
  (`IsCobordantBlowup.exists_iso_pullback_off_support`, the exceptional coordinate being the
  inverse of the coordinate of `𝔾ₘ`) gives the open immersion `(U ∖ Z) × (T_n × 𝔾ₘ) ⟶ W_{n+1}`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*](https://arxiv.org/abs/2203.03090)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

attribute [local instance] Hom.monoid

section Generic

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {T U X : C} [MonObj T] [ModObj T X]

private lemma equivariant_iff (j : U ⊗ T ⟶ X) :
    (T ◁ j ≫ ModObj.smul (M := T) (X := X) =
      lift (snd T (U ⊗ T) ≫ fst U T) (T ◁ snd U T ≫ MonObj.mul) ≫ j) ↔
    ∀ {Z : C} (z : Z ⟶ T) (y : Z ⟶ U ⊗ T),
      lift z (y ≫ j) ≫ ModObj.smul (M := T) (X := X) =
        lift (y ≫ fst U T) (z * (y ≫ snd U T)) ≫ j := by
  constructor
  · intro h Z z y
    have e1 : lift z (y ≫ j) = lift z y ≫ T ◁ j := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have e2 : lift z y ≫ lift (snd T (U ⊗ T) ≫ fst U T) (T ◁ snd U T ≫ MonObj.mul) =
        lift (y ≫ fst U T) (z * (y ≫ snd U T)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [Hom.mul_def]
    rw [e1, Category.assoc, h, ← Category.assoc, e2]
  · intro h
    have := h (fst T (U ⊗ T)) (snd T (U ⊗ T))
    have e1 : lift (fst T (U ⊗ T)) (snd T (U ⊗ T) ≫ j) = T ◁ j := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [e1] at this
    rw [this]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [lift_snd, Hom.mul_def]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma unit_equivariant {U X : C} (act : ModObj (𝟙_ C) X)
    (hact : act.smul = (λ_ X).hom) (j : U ⊗ 𝟙_ C ⟶ X) {Z : C} (z : Z ⟶ 𝟙_ C)
    (y : Z ⟶ U ⊗ 𝟙_ C) :
    lift z (y ≫ j) ≫ act.smul = lift (y ≫ fst U _) (z * (y ≫ snd U _)) ≫ j := by
  have hw' : z * (y ≫ snd U (𝟙_ C)) = y ≫ snd U _ := toUnit_unique _ _
  have e1 : lift z (y ≫ j) ≫ act.smul = y ≫ j := by
    refine (congrArg (fun t => lift z (y ≫ j) ≫ t) hact).trans ?_
    rw [leftUnitor_hom, lift_snd]
  rw [e1, hw']
  have : lift (y ≫ fst U (𝟙_ C)) (y ≫ snd U (𝟙_ C)) = y := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [this]

end Generic

section Gm

/-- The multiplicative group over `Spec k`. -/
private noncomputable abbrev Gm (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The coordinate `T` of `𝔾ₘ` as a global section. -/
private noncomputable abbrev tG (k : Type u) [Field k] : Γ(Spec (.of k[T;T⁻¹]), ⊤) :=
  (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)

/-- The inverse `T⁻¹` of the coordinate of `𝔾ₘ`, as a section over `(Gm k).left`. -/
private noncomputable abbrev cInv (k : Type u) [Field k] : Γ((Gm k).left, ⊤) :=
  (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))

/-- The coordinate `T` of `𝔾ₘ`, as a section over `(Gm k).left`. -/
private noncomputable abbrev tGm (k : Type u) [Field k] : Γ((Gm k).left, ⊤) :=
  (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)

private lemma appTop_specMap_inv' {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B) (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

private lemma appTop_comp_specMap_inv' {A B : Type u} [CommRing A] [CommRing B] (Φ : B →+* A)
    {Y : Scheme.{u}} (j : Y ⟶ Spec (.of A)) (r : B) :
    (j ≫ Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of B)).inv r) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv (Φ r)) := by
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, appTop_specMap_inv']

/-- The coordinate of a product in `𝔾ₘ` is the product of the coordinates. -/
private lemma gm_mul_appTop {k : Type u} [Field k] {Z : Over (Spec (.of k))}
    (a b : Z ⟶ Gm k) :
    (a * b).left.appTop (tGm k) = a.left.appTop (tGm k) * b.left.appTop (tGm k) := by
  have hmul : (a * b).left = ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom) := by
    rw [Hom.mul_def, Over.comp_left]
    show _ = _
    rw [mul_spec_asOver_spec_left]
    exact (Category.assoc _ _ _).symm
  have lfst : (lift a b).left ≫ Limits.pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) = a.left := by
    rw [Over.lift_left]
    exact Limits.pullback.lift_fst _ _ _
  have lsnd : (lift a b).left ≫ Limits.pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) = b.left := by
    rw [Over.lift_left]
    exact Limits.pullback.lift_snd _ _ _
  have hL : ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := k[T;T⁻¹])
          (B := k[T;T⁻¹]))) = a.left :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (lift a b).left ≫ t) (pullbackSpecIso_hom_fst k k[T;T⁻¹]
        k[T;T⁻¹])).trans lfst
  have hR : ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹])
          (B := k[T;T⁻¹])).toRingHom) = b.left :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (lift a b).left ≫ t) (pullbackSpecIso_hom_snd k k[T;T⁻¹]
        k[T;T⁻¹])).trans lsnd
  generalize ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) = Q at hL hR hmul
  have e0 : (a * b).left.appTop (tGm k) = (Q ≫ Spec.map (CommRingCat.ofHom
      (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom)).appTop (tG k) :=
    congrArg (fun F => F.appTop (tG k)) hmul
  have e1 := appTop_comp_specMap_inv' (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom Q (T 1)
  have eL := congrArg (fun F => F.appTop (tG k)) hL
  have eR := congrArg (fun F => F.appTop (tG k)) hR
  have e2 := appTop_comp_specMap_inv'
    (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := k[T;T⁻¹]) (B := k[T;T⁻¹])) Q (T 1)
  have e3 := appTop_comp_specMap_inv'
    (Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹]) (B := k[T;T⁻¹])).toRingHom
    Q (T 1)
  have hc : (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom (T 1) =
      Algebra.TensorProduct.includeLeftRingHom (T 1) *
        (Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹])
          (B := k[T;T⁻¹])).toRingHom (T 1) := by
    have h1 : (T 1 : k[T;T⁻¹]) = AddMonoidAlgebra.of' k ℤ 1 := by
      rw [AddMonoidAlgebra.of'_apply]; rfl
    rw [h1]
    simp [AddMonoidAlgebra.of'_apply, Algebra.TensorProduct.tmul_mul_tmul]
  have fL : Q.appTop ((Scheme.ΓSpecIso (.of (TensorProduct k k[T;T⁻¹] k[T;T⁻¹]))).inv
      (Algebra.TensorProduct.includeLeftRingHom (T 1))) = a.left.appTop (tG k) :=
    e2.symm.trans eL
  have fR : Q.appTop ((Scheme.ΓSpecIso (.of (TensorProduct k k[T;T⁻¹] k[T;T⁻¹]))).inv
      ((Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹])
        (B := k[T;T⁻¹])).toRingHom (T 1))) = b.left.appTop (tG k) :=
    e3.symm.trans eR
  refine e0.trans (e1.trans ?_)
  rw [hc, map_mul, map_mul, fL, fR]

/-- The coordinate and its inverse multiply to `1` on every point of `𝔾ₘ`. -/
private lemma gm_cInv_mul {k : Type u} [Field k] {Z : Over (Spec (.of k))} (a : Z ⟶ Gm k) :
    a.left.appTop (cInv k) * a.left.appTop (tGm k) = 1 := by
  have h : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)) *
      (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1) = 1 := by
    rw [← map_mul, ← T_add]; simp
  have h' : cInv k * tGm k = 1 := h
  rw [← map_mul, h', map_one]

end Gm

section LaurentExt

private lemma laurent_ringHom_ext {k B : Type*} [CommRing k] [CommRing B]
    (f g : k[T;T⁻¹] →+* B) (h1 : ∀ a, f (C a) = g (C a)) (h2 : f (T 1) = g (T 1)) : f = g := by
  have hinv : f (T (-1)) = g (T (-1)) := by
    have e1 : f (T (-1)) * f (T 1) = 1 := by rw [← map_mul, ← T_add]; simp
    have e2 : g (T (-1)) * g (T 1) = 1 := by rw [← map_mul, ← T_add]; simp
    calc f (T (-1)) = f (T (-1)) * (g (T 1) * g (T (-1))) := by
          rw [mul_comm (g (T 1)), e2, mul_one]
      _ = (f (T (-1)) * f (T 1)) * g (T (-1)) := by rw [← h2]; ring
      _ = g (T (-1)) := by rw [e1, one_mul]
  have hT : ∀ n : ℤ, f (T n) = g (T n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i hi =>
      have : (T ((i : ℤ) + 1) : k[T;T⁻¹]) = T i * T 1 := by rw [T_add]
      rw [this, map_mul, map_mul, hi, h2]
    | pred i hi =>
      have : (T (-(i : ℤ) - 1) : k[T;T⁻¹]) = T (-i) * T (-1) := by
        rw [← T_add]; congr 1
      rw [this, map_mul, map_mul, hi, hinv]
  apply AddMonoidAlgebra.ringHom_ext
  · intro b; exact h1 b
  · intro x; exact hT x

private lemma hom_ext_spec_appTop' {A : Type u} [CommRing A] {P : Scheme.{u}}
    {f g : P ⟶ Spec (.of A)}
    (h : ∀ a : A, f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      g.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) : f = g := by
  apply ext_to_Spec
  ext a
  exact h a

/-- Morphisms to `𝔾ₘ` over `Spec k` are determined by the pullback of `T`. -/
private lemma spec_laurent_ext' {k : Type u} [CommRing k] {X : Scheme.{u}}
    (f g : X ⟶ Spec (.of k[T;T⁻¹]))
    (h1 : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
    (h2 : f.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) =
      g.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) : f = g := by
  apply hom_ext_spec_appTop'
  intro a
  have := laurent_ringHom_ext (k := k)
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom)
    (g.appTop.hom.comp (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom) ?_ h2
  · exact RingHom.congr_fun this a
  · intro a
    have h3 := congrArg (fun F : X ⟶ Spec (.of k) => F.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) h1
    simp only at h3
    rw [appTop_comp_specMap_inv', appTop_comp_specMap_inv'] at h3
    exact h3

end LaurentExt

section Pairing

variable {k : Type u} [Field k] {X X' : Scheme.{u}}

/-- The data of the trivialisation of a cobordant blow-up `σ : X' ⟶ X` off the centre: over the
open `Wo ⊆ X`, `σ⁻¹ Wo = Wo ×_k 𝔾ₘ`, with the inverse `s⁻¹` of the exceptional coordinate the
coordinate `u` of `𝔾ₘ`. -/
private structure OffCentre (σ : X' ⟶ X) (Wo : X.Opens) (p : X ⟶ Spec (.of k))
    (s : Γ(X', ⊤)) where
  u : (σ ⁻¹ᵁ Wo).toScheme ⟶ Spec (.of k[T;T⁻¹])
  hpb : IsPullback (σ ∣_ Wo) u (Wo.ι ≫ p)
    (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  hs : (σ ⁻¹ᵁ Wo).ι.appTop s * u.appTop (tG k) = 1

variable {σ : X' ⟶ X} {Wo : X.Opens} {p : X ⟶ Spec (.of k)} {s : Γ(X', ⊤)}
  (O : OffCentre σ Wo p s)

include O in
/-- The morphism `Z ⟶ σ⁻¹ Wo` with coordinates `(b, q)` in `Wo × 𝔾ₘ ≅ σ⁻¹ Wo`. -/
private noncomputable def OffCentre.liftY {Zs : Scheme.{u}} {zh : Zs ⟶ Spec (.of k)}
    (b : Zs ⟶ Wo.toScheme) (ql : Zs ⟶ Spec (.of k[T;T⁻¹]))
    (hq : ql ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = zh)
    (hb : b ≫ Wo.ι ≫ p = zh) : Zs ⟶ (σ ⁻¹ᵁ Wo).toScheme :=
  O.hpb.lift b ql (hb.trans hq.symm)

include O in
/-- The morphism `Z ⟶ X'` with coordinates `(b, q)` in `Wo × 𝔾ₘ ≅ σ⁻¹ Wo`. -/
private noncomputable def OffCentre.pairL {Zs : Scheme.{u}} {zh : Zs ⟶ Spec (.of k)}
    (b : Zs ⟶ Wo.toScheme) (ql : Zs ⟶ Spec (.of k[T;T⁻¹]))
    (hq : ql ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = zh)
    (hb : b ≫ Wo.ι ≫ p = zh) : Zs ⟶ X' :=
  O.liftY b ql hq hb ≫ (σ ⁻¹ᵁ Wo).ι

private lemma OffCentre.pairL_σ {Zs : Scheme.{u}} {zh : Zs ⟶ Spec (.of k)}
    (b : Zs ⟶ Wo.toScheme) (ql : Zs ⟶ Spec (.of k[T;T⁻¹]))
    (hq : ql ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = zh)
    (hb : b ≫ Wo.ι ≫ p = zh) : O.pairL b ql hq hb ≫ σ = b ≫ Wo.ι := by
  unfold OffCentre.pairL OffCentre.liftY
  rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, O.hpb.lift_fst]

private lemma OffCentre.pairL_s {Zs : Scheme.{u}} {zh : Zs ⟶ Spec (.of k)}
    (b : Zs ⟶ Wo.toScheme) (ql : Zs ⟶ Spec (.of k[T;T⁻¹]))
    (hq : ql ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = zh)
    (hb : b ≫ Wo.ι ≫ p = zh) :
    (O.pairL b ql hq hb).appTop s * ql.appTop (tG k) = 1 := by
  unfold OffCentre.pairL OffCentre.liftY
  have hL := O.hpb.lift_snd b ql (hb.trans hq.symm)
  generalize O.hpb.lift b ql (hb.trans hq.symm) = L at hL ⊢
  have h := congrArg (fun z => L.appTop z) O.hs
  simp only [map_mul, map_one] at h
  rw [← hL, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  exact h

private lemma OffCentre.pairL_unique {Zs : Scheme.{u}} {zh : Zs ⟶ Spec (.of k)}
    (b : Zs ⟶ Wo.toScheme) (ql : Zs ⟶ Spec (.of k[T;T⁻¹]))
    (hq : ql ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = zh)
    (hb : b ≫ Wo.ι ≫ p = zh) (F : Zs ⟶ X')
    (hF1 : F ≫ σ = b ≫ Wo.ι) (hF2 : F.appTop s * ql.appTop (tG k) = 1) :
    F = O.pairL b ql hq hb := by
  obtain ⟨F₀, hF₀2, hF₀1⟩ : ∃ F₀ : Zs ⟶ (σ ⁻¹ᵁ Wo).toScheme,
      F₀ ≫ σ ∣_ Wo = b ∧ F₀ ≫ (σ ⁻¹ᵁ Wo).ι = F :=
    ⟨(isPullback_morphismRestrict σ Wo).lift b F hF1.symm,
      (isPullback_morphismRestrict σ Wo).lift_fst _ _ _,
      (isPullback_morphismRestrict σ Wo).lift_snd _ _ _⟩
  have hF₀u : F₀ ≫ O.u = ql := by
    apply spec_laurent_ext'
    · rw [Category.assoc, ← O.hpb.w, ← Category.assoc, hF₀2, hb, hq]
    · have h := congrArg (fun z => F₀.appTop z) O.hs
      simp only [map_mul, map_one] at h
      have e1 : F.appTop s = F₀.appTop ((σ ⁻¹ᵁ Wo).ι.appTop s) := by
        rw [← hF₀1, Scheme.Hom.comp_appTop]; rfl
      rw [← e1] at h
      rw [Scheme.Hom.comp_appTop]
      show F₀.appTop (O.u.appTop (tG k)) = _
      calc F₀.appTop (O.u.appTop (tG k))
          = (F.appTop s * ql.appTop (tG k)) * F₀.appTop (O.u.appTop (tG k)) := by
            rw [hF2, one_mul]
        _ = ql.appTop (tG k) * (F.appTop s * F₀.appTop (O.u.appTop (tG k))) := by ring
        _ = ql.appTop (tG k) := by rw [h, mul_one]
  unfold OffCentre.pairL OffCentre.liftY
  rw [← hF₀1]
  exact congrArg (· ≫ (σ ⁻¹ᵁ Wo).ι) (O.hpb.hom_ext (hF₀2.trans (O.hpb.lift_fst _ _ _).symm)
    (hF₀u.trans (O.hpb.lift_snd _ _ _).symm))

private lemma isPullback_tensor {S : Scheme.{u}} (A B : Over S) :
    IsPullback (fst A B).left (snd A B).left A.hom B.hom := by
  exact IsPullback.of_hasPullback A.hom B.hom

include O in
/-- The coordinates `(a₀ ∘ fst, snd)` of `A₀ ⊗ 𝔾ₘ → σ⁻¹ Wo`. -/
private noncomputable def OffCentre.liftT (A₀ : Over (Spec (.of k))) (a₀ : A₀.left ⟶ Wo.toScheme)
    (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) : (A₀ ⊗ Gm k).left ⟶ (σ ⁻¹ᵁ Wo).toScheme :=
  O.liftY ((fst A₀ (Gm k)).left ≫ a₀) (snd A₀ (Gm k)).left
    (Over.w (snd A₀ (Gm k))) (by rw [Category.assoc, ha₀]; exact Over.w (fst A₀ (Gm k)))

private lemma OffCentre.liftT_fst (A₀ : Over (Spec (.of k))) (a₀ : A₀.left ⟶ Wo.toScheme)
    (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) :
    O.liftT A₀ a₀ ha₀ ≫ σ ∣_ Wo = (fst A₀ (Gm k)).left ≫ a₀ :=
  O.hpb.lift_fst _ _ _

private lemma OffCentre.liftT_snd (A₀ : Over (Spec (.of k))) (a₀ : A₀.left ⟶ Wo.toScheme)
    (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) :
    O.liftT A₀ a₀ ha₀ ≫ O.u = (snd A₀ (Gm k)).left :=
  O.hpb.lift_snd _ _ _

/-- The square exhibiting `A₀ ⊗ 𝔾ₘ → σ⁻¹ Wo` as the base change of `a₀ : A₀ → Wo` along
`σ ∣ Wo`. -/
private lemma OffCentre.isPullback_liftT (A₀ : Over (Spec (.of k))) (a₀ : A₀.left ⟶ Wo.toScheme)
    (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) :
    IsPullback (O.liftT A₀ a₀ ha₀) (fst A₀ (Gm k)).left (σ ∣_ Wo) a₀ := by
  refine IsPullback.of_right (h₁₂ := O.u) (h₂₂ := Wo.ι ≫ p) (v₁₃ := (Gm k).hom) ?_
    (O.liftT_fst A₀ a₀ ha₀) O.hpb.flip
  have h := (isPullback_tensor A₀ (Gm k)).flip
  rw [← ha₀] at h
  rw [O.liftT_snd]
  exact h

include O in
/-- Two morphisms into `X'` with the same `σ`-image in `Wo` and the same coordinate agree. -/
private lemma OffCentre.ext_of {Zs : Scheme.{u}} {zh : Zs ⟶ Spec (.of k)}
    (b : Zs ⟶ Wo.toScheme) (ql : Zs ⟶ Spec (.of k[T;T⁻¹]))
    (hq : ql ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = zh)
    (hb : b ≫ Wo.ι ≫ p = zh) {F₁ F₂ : Zs ⟶ X'}
    (h1 : F₁ ≫ σ = b ≫ Wo.ι) (h2 : F₁.appTop s * ql.appTop (tG k) = 1)
    (h3 : F₂ ≫ σ = b ≫ Wo.ι) (h4 : F₂.appTop s * ql.appTop (tG k) = 1) : F₁ = F₂ :=
  (O.pairL_unique b ql hq hb F₁ h1 h2).trans (O.pairL_unique b ql hq hb F₂ h3 h4).symm

private lemma OffCentre.isOpenImmersion_pairT (A₀ : Over (Spec (.of k)))
    (a₀ : A₀.left ⟶ Wo.toScheme) [IsOpenImmersion a₀] (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) :
    IsOpenImmersion (O.liftT A₀ a₀ ha₀ ≫ (σ ⁻¹ᵁ Wo).ι) := by
  haveI : IsOpenImmersion (O.liftT A₀ a₀ ha₀) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (O.isPullback_liftT A₀ a₀ ha₀).flip
      ‹_›
  infer_instance

private lemma OffCentre.pairT_σ (A₀ : Over (Spec (.of k)))
    (a₀ : A₀.left ⟶ Wo.toScheme) (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) :
    (O.liftT A₀ a₀ ha₀ ≫ (σ ⁻¹ᵁ Wo).ι) ≫ σ = (fst A₀ (Gm k)).left ≫ a₀ ≫ Wo.ι := by
  rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, O.liftT_fst, Category.assoc]

private lemma OffCentre.range_pairT (A₀ : Over (Spec (.of k)))
    (a₀ : A₀.left ⟶ Wo.toScheme) (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) :
    Set.range (O.liftT A₀ a₀ ha₀ ≫ (σ ⁻¹ᵁ Wo).ι).base =
      σ.base ⁻¹' Set.range (a₀ ≫ Wo.ι).base := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have e := O.pairT_σ A₀ a₀ ha₀
    exact ⟨(fst A₀ (Gm k)).left.base z, (congrArg (fun F => F.base z) e).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw1, hw2⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_morphismRestrict σ Wo) (a₀.base y) x hy
    obtain ⟨z, hz1, hz2⟩ := Scheme.exists_preimage_of_isPullback
      (O.isPullback_liftT A₀ a₀ ha₀) w y hw1
    exact ⟨z, by
      show (σ ⁻¹ᵁ Wo).ι.base ((O.liftT A₀ a₀ ha₀).base z) = x
      rw [hz1]; exact hw2⟩

private lemma OffCentre.pairT_s (A₀ : Over (Spec (.of k)))
    (a₀ : A₀.left ⟶ Wo.toScheme) (ha₀ : a₀ ≫ Wo.ι ≫ p = A₀.hom) :
    (O.liftT A₀ a₀ ha₀ ≫ (σ ⁻¹ᵁ Wo).ι).appTop s * (snd A₀ (Gm k)).left.appTop (tG k) = 1 :=
  O.pairL_s ((fst A₀ (Gm k)).left ≫ a₀) (snd A₀ (Gm k)).left (Over.w (snd A₀ (Gm k)))
    (by rw [Category.assoc, ha₀]; exact Over.w (fst A₀ (Gm k)))

end Pairing

section OverLevel

variable {k : Type u} [Field k]

private lemma isPullback_whiskerRight_left {S : Scheme.{u}} {Q X : Over S} (j : Q ⟶ X)
    (G : Over S) : IsPullback (j ▷ G).left (fst Q G).left (fst X G).left j.left := by
  refine IsPullback.of_right (h₁₂ := (snd X G).left) (v₁₃ := G.hom) (h₂₂ := X.hom) ?_ ?_
    (isPullback_tensor X G).flip
  · have h1 : (j ▷ G).left ≫ (snd X G).left = (snd Q G).left :=
      congrArg Over.Hom.left (whiskerRight_snd j G)
    rw [h1, Over.w j]
    exact (isPullback_tensor Q G).flip
  · exact congrArg Over.Hom.left (whiskerRight_fst j G)

section Smul

variable {Tg Tg' XO X'O : Over (Spec (.of k))} [MonObj Tg] [MonObj Tg']

/-- Equivariance of a map of modules over a monoid, in terms of generalised elements. -/
private lemma smul_comp_sigma (act : ModObj Tg XO)
    (act' : ModObj (Tg ⊗ Tg') X'O) (σO : X'O ⟶ XO)
    (hσ : act'.smul ≫ σO = (fst Tg Tg' ⊗ₘ σO) ≫ act.smul)
    {Z : Over (Spec (.of k))} (z : Z ⟶ Tg ⊗ Tg') (w : Z ⟶ X'O) :
    (lift z w ≫ act'.smul) ≫ σO = lift (z ≫ fst Tg Tg') (w ≫ σO) ≫ act.smul := by
  have : lift z w ≫ (fst Tg Tg' ⊗ₘ σO) = lift (z ≫ fst Tg Tg') (w ≫ σO) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [Category.assoc, hσ, ← Category.assoc, this]

private lemma appTop_comp_over' {S : Scheme.{u}} {Z A B : Over S} (g : Z ⟶ A) (h : A ⟶ B)
    (c : Γ(B.left, ⊤)) : (g ≫ h).left.appTop c = g.left.appTop (h.left.appTop c) := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop]; rfl

/-- The value of the lifted action on the exceptional coordinate, on generalised elements. -/
private lemma smul_appTop_s {TT : Over (Spec (.of k))} [MonObj TT] {X'O : Over (Spec (.of k))}
    (act' : ModObj (TT ⊗ Gm k) X'O) (s : Γ(X'O.left, ⊤))
    (hs : act'.smul.left.appTop s =
      (fst (TT ⊗ Gm k) X'O ≫ snd TT (Gm k)).left.appTop (cInv k) *
        (snd (TT ⊗ Gm k) X'O).left.appTop s)
    {Z : Over (Spec (.of k))} (z : Z ⟶ TT ⊗ Gm k) (w : Z ⟶ X'O) :
    (lift z w ≫ act'.smul).left.appTop s =
      (z ≫ snd TT (Gm k)).left.appTop (cInv k) * w.left.appTop s := by
  rw [appTop_comp_over', hs, map_mul, ← appTop_comp_over', ← appTop_comp_over', lift_fst_assoc,
    lift_snd]

end Smul

end OverLevel

section Support

variable {k : Type u} [Field k] {Tg U XO : Over (Spec (.of k))} [MonObj Tg]

/-- The section `u ↦ (u, 1)` of the projection `U ⊗ T ⟶ U`. -/
private noncomputable abbrev secU (Tg U : Over (Spec (.of k))) [MonObj Tg] : U ⟶ U ⊗ Tg :=
  lift (𝟙 U) (toUnit U ≫ MonObj.one)

private lemma secU_fst : secU Tg U ≫ fst U Tg = 𝟙 U := by simp

private lemma secU_snd : secU Tg U ≫ snd U Tg = toUnit U ≫ MonObj.one := by simp

/-- A closed subset of `X` stable under the action of `T` is the preimage of its restriction to
the slice `U × {1}`. -/
private lemma mem_support_iff_sec (act : ModObj Tg XO) (j : U ⊗ Tg ⟶ XO)
    (hj : ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ U ⊗ Tg),
      lift z (y ≫ j) ≫ act.smul = lift (y ≫ fst U Tg) (z * (y ≫ snd U Tg)) ≫ j)
    (K : XO.left.IdealSheafData)
    (hK : K.comap act.smul.left = K.comap (snd Tg XO).left) (y : (U ⊗ Tg).left) :
    j.left.base y ∈ K.support ↔
      j.left.base ((fst U Tg ≫ secU Tg U).left.base y) ∈ K.support := by
  have h1 := hj (snd U Tg) (fst U Tg ≫ secU Tg U)
  have e1 : (fst U Tg ≫ secU Tg U) ≫ fst U Tg = fst U Tg := by simp
  have e2 : (fst U Tg ≫ secU Tg U) ≫ snd U Tg = 1 := by
    rw [Category.assoc, secU_snd, Hom.one_def, ← Category.assoc]
    congr 1
  rw [e1, e2, mul_one] at h1
  have e3 : lift (fst U Tg) (snd U Tg) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [e3, Category.id_comp] at h1
  have hsnd := lift_snd (snd U Tg) ((fst U Tg ≫ secU Tg U) ≫ j)
  generalize lift (snd U Tg) ((fst U Tg ≫ secU Tg U) ≫ j) = w at h1 hsnd
  have p1 : j.left.base y = act.smul.left.base (w.left.base y) :=
    congrArg (fun F => F.left.base y) h1.symm
  have p2 : j.left.base ((fst U Tg ≫ secU Tg U).left.base y) =
      (snd Tg XO).left.base (w.left.base y) :=
    (congrArg (fun F => F.left.base y) hsnd).symm
  have mc : ∀ {A B : Scheme.{u}} (I : B.IdealSheafData) (f : A ⟶ B) (x : A),
      x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
    intro A B I f x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have a1 := mc K act.smul.left (w.left.base y)
  have a2 := mc K (snd Tg XO).left (w.left.base y)
  rw [p1, p2, ← a1, ← a2, hK]

end Support

section Topology

/-- The untouched part of the base after one more centre: `U ∖ π(V) = ι (U ∖ Z)`. -/
private lemma diff_image_eq {W X P : Scheme.{u}} (Un : W.Opens) (π : X ⟶ W)
    (fp : P ⟶ Un.toScheme) (jp : P ⟶ X) (sec : Un.toScheme ⟶ P) (hsec : sec ≫ fp = 𝟙 _)
    (hj2 : Set.range jp.base = π.base ⁻¹' (Un : Set W)) (hj3 : jp ≫ π = fp ≫ Un.ι)
    (V : Set X)
    (hV : ∀ y : P, jp.base y ∈ V ↔ jp.base (sec.base (fp.base y)) ∈ V) :
    (Un : Set W) \ π.base '' V = Un.ι.base '' {u | jp.base (sec.base u) ∈ V}ᶜ := by
  have hfp : ∀ u, fp.base (sec.base u) = u := fun u =>
    congrArg (fun F => F.base u) hsec
  have hπ : ∀ y, π.base (jp.base y) = Un.ι.base (fp.base y) := fun y =>
    congrArg (fun F => F.base y) hj3
  have hrange : ∀ w : W, w ∈ (Un : Set W) ↔ w ∈ Set.range Un.ι.base := by
    intro w; rw [Scheme.Opens.range_ι]
  ext w
  constructor
  · rintro ⟨hw, hnot⟩
    obtain ⟨u, rfl⟩ := (hrange w).1 hw
    refine ⟨u, ?_, rfl⟩
    intro hu
    apply hnot
    refine ⟨_, hu, ?_⟩
    rw [hπ, hfp]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(hrange _).2 ⟨u, rfl⟩, ?_⟩
    rintro ⟨x, hxV, hx⟩
    have hxU : x ∈ π.base ⁻¹' (Un : Set W) := by
      show π.base x ∈ (Un : Set W)
      rw [hx]; exact (hrange _).2 ⟨u, rfl⟩
    rw [← hj2] at hxU
    obtain ⟨y, rfl⟩ := hxU
    rw [hπ] at hx
    have : fp.base y = u := Un.ι.isOpenEmbedding.injective hx
    apply hu
    rw [← this]
    exact (hV y).1 hxV

end Topology

section Extension

variable {k : Type u} [Field k]

private lemma range_comp_of_isIso {P Q R : Scheme.{u}} (g : P ⟶ Q) [IsIso g] (ι : Q ⟶ R) :
    Set.range (g ≫ ι).base = Set.range ι.base := by
  have hg : Function.Surjective g.base := (ConcreteCategory.bijective_of_isIso g.base).2
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hg.range_eq, Set.image_univ]

private lemma mul_lift_aux' {S : Scheme.{u}} {G N Z : Over S} [MonObj G] [MonObj N]
    (a a' : Z ⟶ G) (b b' : Z ⟶ N) :
    lift a b * lift a' b' = lift (a * a') (b * b') := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.mul_def]

private lemma mul_comp_fst_aux' {S : Scheme.{u}} {G N Z : Over S} [MonObj G] [MonObj N]
    (a b : Z ⟶ G ⊗ N) : (a * b) ≫ fst G N = (a ≫ fst G N) * (b ≫ fst G N) := by
  have ha : a = lift (a ≫ fst G N) (a ≫ snd G N) := by simp
  have hb : b = lift (b ≫ fst G N) (b ≫ snd G N) := by simp
  rw [ha, hb, mul_lift_aux']
  simp

private lemma mul_comp_snd_aux' {S : Scheme.{u}} {G N Z : Over S} [MonObj G] [MonObj N]
    (a b : Z ⟶ G ⊗ N) : (a * b) ≫ snd G N = (a ≫ snd G N) * (b ≫ snd G N) := by
  have ha : a = lift (a ≫ fst G N) (a ≫ snd G N) := by simp
  have hb : b = lift (b ≫ fst G N) (b ≫ snd G N) := by simp
  rw [ha, hb, mul_lift_aux']
  simp

private lemma assoc_inv_fst {S : Scheme.{u}} (A B C : Over S) :
    (α_ A B C).inv ≫ fst (A ⊗ B) C = A ◁ fst B C := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma assoc_inv_snd {S : Scheme.{u}} (A B C : Over S) :
    (α_ A B C).inv ≫ snd (A ⊗ B) C = snd A (B ⊗ C) ≫ snd B C := by
  simp

variable {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} {σ : X' ⟶ X} {s : Γ(X', ⊤)} {Wo : X.Opens}

/-- **The extension of the torus bundle over the blow-up.** If `j₀ : U' × T ⟶ X` is an equivariant
open immersion landing in `Wo = X ∖ V(K)`, then the trivialisation `σ⁻¹ Wo = Wo × 𝔾ₘ` of the
blow-up gives an equivariant open immersion `U' × (T × 𝔾ₘ) ⟶ X'` over `j₀`. -/
private theorem exists_extension (O : OffCentre σ Wo p s)
    {Tg U' : Over (Spec (.of k))} [MonObj Tg]
    (act : ModObj Tg (Over.mk p)) (act' : ModObj (Tg ⊗ Gm k) (Over.mk (σ ≫ p)))
    (σO : Over.mk (σ ≫ p) ⟶ Over.mk p) (hσO : σO.left = σ)
    (hσ : act'.smul ≫ σO = (fst Tg (Gm k) ⊗ₘ σO) ≫ act.smul)
    (hs : act'.smul.left.appTop s =
      (fst (Tg ⊗ Gm k) (Over.mk (σ ≫ p)) ≫ snd Tg (Gm k)).left.appTop (cInv k) *
        (snd (Tg ⊗ Gm k) (Over.mk (σ ≫ p))).left.appTop s)
    (j₀ : U' ⊗ Tg ⟶ Over.mk p) [IsOpenImmersion j₀.left]
    (a₀ : (U' ⊗ Tg).left ⟶ Wo.toScheme) (ha₀ : a₀ ≫ Wo.ι = j₀.left)
    (hj₀ : ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ U' ⊗ Tg),
      lift z (y ≫ j₀) ≫ act.smul = lift (y ≫ fst U' Tg) (z * (y ≫ snd U' Tg)) ≫ j₀) :
    ∃ j' : U' ⊗ (Tg ⊗ Gm k) ⟶ Over.mk (σ ≫ p),
      IsOpenImmersion j'.left ∧
      Set.range j'.left.base = σ.base ⁻¹' Set.range j₀.left.base ∧
      j'.left ≫ σ = ((U' ◁ fst Tg (Gm k)) ≫ j₀).left ∧
      ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg ⊗ Gm k) (y : Z ⟶ U' ⊗ (Tg ⊗ Gm k)),
        lift z (y ≫ j') ≫ act'.smul =
          lift (y ≫ fst U' (Tg ⊗ Gm k)) (z * (y ≫ snd U' (Tg ⊗ Gm k))) ≫ j' := by
  haveI : IsOpenImmersion a₀ := by
    haveI : IsOpenImmersion (a₀ ≫ Wo.ι) := by rw [ha₀]; infer_instance
    exact IsOpenImmersion.of_comp a₀ Wo.ι
  have ha₀' : a₀ ≫ Wo.ι ≫ p = (U' ⊗ Tg).hom := by
    rw [← Category.assoc, ha₀]; exact Over.w j₀
  have hJ : (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι) ≫ (Over.mk (σ ≫ p)).hom =
      ((U' ⊗ Tg) ⊗ Gm k).hom := by
    show _ ≫ σ ≫ p = _
    rw [← Category.assoc, O.pairT_σ (U' ⊗ Tg) a₀ ha₀', Category.assoc, Category.assoc, ha₀']
    exact Over.w (fst (U' ⊗ Tg) (Gm k))
  let Jp : (U' ⊗ Tg) ⊗ Gm k ⟶ Over.mk (σ ≫ p) :=
    Over.homMk (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι) hJ
  have hJp : Jp.left = O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι := rfl
  have hJσ : Jp ≫ σO = fst (U' ⊗ Tg) (Gm k) ≫ j₀ := by
    ext
    show Jp.left ≫ σO.left = (fst (U' ⊗ Tg) (Gm k)).left ≫ j₀.left
    rw [hσO, hJp, O.pairT_σ, ← ha₀]
  have hJs : Jp.left.appTop s * (snd (U' ⊗ Tg) (Gm k)).left.appTop (tGm k) = 1 :=
    O.pairT_s (U' ⊗ Tg) a₀ ha₀'
  let j' : U' ⊗ (Tg ⊗ Gm k) ⟶ Over.mk (σ ≫ p) := (α_ U' Tg (Gm k)).inv ≫ Jp
  have hj'σ : j' ≫ σO = (U' ◁ fst Tg (Gm k)) ≫ j₀ := by
    show (α_ U' Tg (Gm k)).inv ≫ Jp ≫ σO = _
    rw [hJσ, ← Category.assoc, assoc_inv_fst]
  have hj's : j'.left.appTop s *
      (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k) = 1 := by
    have e1 : j'.left.appTop s = (α_ U' Tg (Gm k)).inv.left.appTop (Jp.left.appTop s) :=
      appTop_comp_over' (α_ U' Tg (Gm k)).inv Jp s
    have e2 : (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k) =
        (α_ U' Tg (Gm k)).inv.left.appTop ((snd (U' ⊗ Tg) (Gm k)).left.appTop (tGm k)) := by
      rw [← assoc_inv_snd]
      exact appTop_comp_over' (α_ U' Tg (Gm k)).inv (snd (U' ⊗ Tg) (Gm k)) (tGm k)
    rw [e1, e2, ← map_mul, hJs, map_one]
  haveI : IsIso (α_ U' Tg (Gm k)).inv.left := inferInstance
  haveI := O.isOpenImmersion_pairT (U' ⊗ Tg) a₀ ha₀'
  refine ⟨j', ?_, ?_, ?_, ?_⟩
  · show IsOpenImmersion
      ((α_ U' Tg (Gm k)).inv.left ≫ (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι))
    infer_instance
  · show Set.range ((α_ U' Tg (Gm k)).inv.left ≫
      (O.liftT (U' ⊗ Tg) a₀ ha₀' ≫ (σ ⁻¹ᵁ Wo).ι)).base = _
    rw [range_comp_of_isIso, O.range_pairT, ha₀]
  · have := congrArg Over.Hom.left hj'σ
    rw [Over.comp_left, hσO] at this
    exact this
  · intro Z z y
    set Zh : Z ⟶ U' ⊗ (Tg ⊗ Gm k) :=
      lift (y ≫ fst U' (Tg ⊗ Gm k)) (z * (y ≫ snd U' (Tg ⊗ Gm k))) with hZh
    let Pj : Z ⟶ Over.mk p := (Zh ≫ (U' ◁ fst Tg (Gm k))) ≫ j₀
    let b : Z.left ⟶ Wo.toScheme := (Zh ≫ (U' ◁ fst Tg (Gm k))).left ≫ a₀
    let qO : Z ⟶ Gm k := Zh ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)
    have hPjL : Pj.left = b ≫ Wo.ι := by
      show ((Zh ≫ (U' ◁ fst Tg (Gm k))) ≫ j₀).left = _
      rw [Over.comp_left, ← ha₀, Category.assoc]
    have hb : b ≫ Wo.ι ≫ p = Z.hom := by
      rw [← Category.assoc, ← hPjL]
      exact Over.w Pj
    have hq : qO.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = Z.hom :=
      Over.w qO
    have hPj : Zh ≫ (U' ◁ fst Tg (Gm k)) =
        lift ((y ≫ (U' ◁ fst Tg (Gm k))) ≫ fst U' Tg)
          ((z ≫ fst Tg (Gm k)) * ((y ≫ (U' ◁ fst Tg (Gm k))) ≫ snd U' Tg)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hZh]
      · simp [hZh, mul_comp_fst_aux']
    have hL : (lift z (y ≫ j') ≫ act'.smul) ≫ σO = Pj := by
      rw [smul_comp_sigma act act' σO hσ z (y ≫ j'), Category.assoc y j' σO, hj'σ,
        ← Category.assoc y (U' ◁ fst Tg (Gm k)) j₀,
        hj₀ (z ≫ fst Tg (Gm k)) (y ≫ (U' ◁ fst Tg (Gm k)))]
      show _ = (Zh ≫ U' ◁ fst Tg (Gm k)) ≫ j₀
      rw [hPj]
    have hR : (Zh ≫ j') ≫ σO = Pj := by
      rw [Category.assoc, hj'σ, ← Category.assoc]
    have hσL : ∀ F : Z ⟶ Over.mk (σ ≫ p), F ≫ σO = Pj → F.left ≫ σ = b ≫ Wo.ι := by
      intro F hF
      have := congrArg Over.Hom.left hF
      rw [Over.comp_left, hσO, hPjL] at this
      exact this
    have hqO : qO = (z ≫ snd Tg (Gm k)) * (y ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)) := by
      show Zh ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k) = _
      rw [← Category.assoc, hZh, lift_snd, mul_comp_snd_aux', Category.assoc]
    have hy : (y ≫ j').left.appTop s *
        (y ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k) = 1 := by
      rw [appTop_comp_over' y j', appTop_comp_over' y (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)),
        ← map_mul, hj's, map_one]
    have hLs : (lift z (y ≫ j') ≫ act'.smul).left.appTop s * qO.left.appTop (tGm k) = 1 := by
      rw [smul_appTop_s act' s hs z (y ≫ j'), hqO, gm_mul_appTop]
      have h1 := gm_cInv_mul (z ≫ snd Tg (Gm k))
      calc _ = ((z ≫ snd Tg (Gm k)).left.appTop (cInv k) *
            (z ≫ snd Tg (Gm k)).left.appTop (tGm k)) *
            ((y ≫ j').left.appTop s *
              (y ≫ snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k)) := by ring
        _ = 1 := by rw [h1, hy, one_mul]
    have hRs : (Zh ≫ j').left.appTop s * qO.left.appTop (tGm k) = 1 := by
      rw [appTop_comp_over' Zh j' s,
        show qO.left.appTop (tGm k) = Zh.left.appTop
          ((snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)).left.appTop (tGm k)) from
          appTop_comp_over' Zh (snd U' (Tg ⊗ Gm k) ≫ snd Tg (Gm k)) _,
        ← map_mul, hj's, map_one]
    exact Over.OverMorphism.ext (O.ext_of b qO.left hq hb (hσL _ hL) hLs (hσL _ hR) hRs)

end Extension

section Snoc

variable {k : Type u} [Field k]

private lemma restrict_equivariant {Tg U U' XO : Over (Spec (.of k))} [MonObj Tg]
    (act : ModObj Tg XO) (g : U' ⟶ U) (j : U ⊗ Tg ⟶ XO)
    (hj : ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ U ⊗ Tg),
      lift z (y ≫ j) ≫ act.smul = lift (y ≫ fst U Tg) (z * (y ≫ snd U Tg)) ≫ j)
    {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ U' ⊗ Tg) :
    lift z (y ≫ (g ▷ Tg) ≫ j) ≫ act.smul =
      lift (y ≫ fst U' Tg) (z * (y ≫ snd U' Tg)) ≫ (g ▷ Tg) ≫ j := by
  have h := hj z (y ≫ g ▷ Tg)
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at h
  rw [h, ← Category.assoc (lift (y ≫ fst U' Tg) (z * (y ≫ snd U' Tg))) (g ▷ Tg) j]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The morphism `Q × G ⟶ X × G` induced by an open immersion `Q ⟶ X` is an open immersion. -/
private lemma isOpenImmersion_whiskerRight {S : Scheme.{u}} {Q X : Over S} (j : Q ⟶ X)
    [IsOpenImmersion j.left] (G : Over S) : IsOpenImmersion (j ▷ G).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_whiskerRight_left j G).flip
    ‹_›

variable {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : W ⟶ B}

/-- The open subscheme `U ⊆ W` as an object over `Spec k`. -/
private noncomputable abbrev uOver (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (U : W.Opens) :
    Over (Spec (.of k)) := Over.mk (U.ι ≫ f ≫ sB)

/-- If `U × T ⟶ X` is an equivariant open immersion with image `π⁻¹(U)` over `U`, and `σ : X' ⟶ X`
is a cobordant blow-up with centre `K`, then `U ∖ π(V(K))` is open and there is an equivariant open
immersion `(U ∖ π(V(K))) × (T × 𝔾ₘ) ⟶ X'` with image `(σ ≫ π)⁻¹(U ∖ π(V(K)))` over `U ∖ π(V(K))`.
-/
private theorem main_snoc {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} {Tg : Over (Spec (.of k))}
    [MonObj Tg] (π : X ⟶ W) (Un : W.Opens) (act : ModObj Tg (Over.mk p))
    (j : uOver sB f Un ⊗ Tg ⟶ Over.mk p)
    (hj1 : IsOpenImmersion j.left)
    (hj2 : Set.range j.left.base = π.base ⁻¹' (Un : Set W))
    (hj3 : j.left ≫ π = (fst (uOver sB f Un) Tg).left ≫ Un.ι)
    (hj4 : ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ uOver sB f Un ⊗ Tg),
      lift z (y ≫ j) ≫ act.smul = lift (y ≫ fst _ _) (z * (y ≫ snd _ _)) ≫ j)
    (K : X.IdealSheafData) (hK : K.comap act.smul.left = K.comap (snd Tg (Over.mk p)).left)
    {σ : X' ⟶ X} {s : Γ(X', ⊤)} (O : OffCentre σ K.support.compl p s)
    (act' : ModObj (Tg ⊗ Gm k) (Over.mk (σ ≫ p)))
    (σO : Over.mk (σ ≫ p) ⟶ Over.mk p) (hσO : σO.left = σ)
    (hσ : act'.smul ≫ σO = (fst Tg (Gm k) ⊗ₘ σO) ≫ act.smul)
    (hs : act'.smul.left.appTop s =
      (fst (Tg ⊗ Gm k) (Over.mk (σ ≫ p)) ≫ snd Tg (Gm k)).left.appTop (cInv k) *
        (snd (Tg ⊗ Gm k) (Over.mk (σ ≫ p))).left.appTop s)
    (Us : Set W) (hUs : Us = (Un : Set W) \ π.base '' (K.support : Set X)) :
    ∃ hU : IsOpen Us,
      ∃ j' : uOver sB f ⟨Us, hU⟩ ⊗ (Tg ⊗ Gm k) ⟶ Over.mk (σ ≫ p),
        IsOpenImmersion j'.left ∧
        Set.range j'.left.base = (σ ≫ π).base ⁻¹' Us ∧
        j'.left ≫ (σ ≫ π) = (fst (uOver sB f ⟨Us, hU⟩) (Tg ⊗ Gm k)).left ≫
          Scheme.Opens.ι (X := W) ⟨Us, hU⟩ ∧
        ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg ⊗ Gm k)
          (y : Z ⟶ uOver sB f ⟨Us, hU⟩ ⊗ (Tg ⊗ Gm k)),
          lift z (y ≫ j') ≫ act'.smul =
            lift (y ≫ fst _ _) (z * (y ≫ snd _ _)) ≫ j' := by
  subst hUs
  have hsec : (secU Tg (uOver sB f Un)).left ≫ (fst (uOver sB f Un) Tg).left = 𝟙 _ := by
    have := congrArg Over.Hom.left (secU_fst (Tg := Tg) (U := uOver sB f Un))
    simpa using this
  have hV := mem_support_iff_sec act j hj4 K hK
  have hdiff := diff_image_eq Un π (fst (uOver sB f Un) Tg).left j.left
    (secU Tg (uOver sB f Un)).left hsec hj2 hj3 (K.support : Set X) hV
  have hZc : IsClosed {u : Un.toScheme |
      j.left.base ((secU Tg (uOver sB f Un)).left.base u) ∈ (K.support : Set X)} :=
    K.support.isClosed.preimage ((secU Tg (uOver sB f Un)).left ≫ j.left).continuous
  have hU : IsOpen ((Un : Set W) \ π.base '' (K.support : Set X)) := by
    rw [hdiff]; exact Un.ι.isOpenEmbedding.isOpenMap _ hZc.isOpen_compl
  refine ⟨hU, ?_⟩
  let Un' : W.Opens := ⟨(Un : Set W) \ π.base '' (K.support : Set X), hU⟩
  have hUn'Un : (Un' : Set W) ⊆ Un := Set.diff_subset
  have hrange : Set.range Un'.ι.base ⊆ Set.range Un.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hUn'Un
  let ιe : Un'.toScheme ⟶ Un.toScheme := IsOpenImmersion.lift Un.ι Un'.ι hrange
  have hιe : ιe ≫ Un.ι = Un'.ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion ιe := by
    haveI : IsOpenImmersion (ιe ≫ Un.ι) := by rw [hιe]; infer_instance
    exact IsOpenImmersion.of_comp ιe Un.ι
  let ιeO : uOver sB f Un' ⟶ uOver sB f Un := Over.homMk ιe (by
    show ιe ≫ Un.ι ≫ f ≫ sB = Un'.ι ≫ f ≫ sB
    rw [← Category.assoc, hιe])
  haveI : IsOpenImmersion ιeO.left := inferInstanceAs (IsOpenImmersion ιe)
  haveI := isOpenImmersion_whiskerRight ιeO Tg
  let j₀ : uOver sB f Un' ⊗ Tg ⟶ Over.mk p := (ιeO ▷ Tg) ≫ j
  haveI : IsOpenImmersion j₀.left := by
    show IsOpenImmersion ((ιeO ▷ Tg).left ≫ j.left)
    infer_instance
  have hj₀eq : j₀.left = (ιeO ▷ Tg).left ≫ j.left := rfl
  have hfst : (ιeO ▷ Tg).left ≫ (fst (uOver sB f Un) Tg).left =
      (fst (uOver sB f Un') Tg).left ≫ ιe :=
    congrArg Over.Hom.left (whiskerRight_fst ιeO Tg)
  have hmemι : ∀ (U : W.Opens) (z : U.toScheme), U.ι.base z ∈ (U : Set W) := fun U z => by
    rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩
  have hπj : ∀ y'', π.base (j.left.base y'') =
      Un.ι.base ((fst (uOver sB f Un) Tg).left.base y'') :=
    fun y'' => congrArg (fun F => F.base y'') hj3
  have e1 : ∀ y, (fst (uOver sB f Un) Tg).left.base ((ιeO ▷ Tg).left.base y) =
      ιe.base ((fst (uOver sB f Un') Tg).left.base y) :=
    fun y => congrArg (fun F => F.base y) hfst
  have e2 : ∀ v, Un.ι.base (ιe.base v) = Un'.ι.base v :=
    fun v => congrArg (fun F => F.base v) hιe
  have hj₀range : Set.range j₀.left.base = π.base ⁻¹' (Un' : Set W) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      show π.base (j.left.base ((ιeO ▷ Tg).left.base y)) ∈ (Un' : Set W)
      rw [hπj, e1, e2]
      exact hmemι Un' _
    · intro hx
      have hxUn : π.base x ∈ (Un : Set W) := hUn'Un hx
      have hx' : x ∈ Set.range j.left.base := by rw [hj2]; exact hxUn
      obtain ⟨y'', rfl⟩ := hx'
      have hx2 : Un.ι.base ((fst (uOver sB f Un) Tg).left.base y'') ∈ Set.range Un'.ι.base := by
        rw [Scheme.Opens.range_ι, ← hπj]; exact hx
      obtain ⟨v, hv⟩ := hx2
      have hv' : ιe.base v = (fst (uOver sB f Un) Tg).left.base y'' :=
        Un.ι.isOpenEmbedding.injective ((e2 v).trans hv)
      obtain ⟨y, hy1, -⟩ := Scheme.exists_preimage_of_isPullback
        (isPullback_whiskerRight_left ιeO Tg) y'' v hv'.symm
      exact ⟨y, by
        show j.left.base ((ιeO ▷ Tg).left.base y) = _
        rw [hy1]⟩
  have hnot : ∀ y : (uOver sB f Un' ⊗ Tg).left, j₀.left.base y ∉ (K.support : Set X) := by
    intro y hy
    have h1 := (hV ((ιeO ▷ Tg).left.base y)).1 hy
    have h2 : Un'.ι.base ((fst (uOver sB f Un') Tg).left.base y) ∈ (Un' : Set W) := hmemι Un' _
    have h3 : (Un' : Set W) = Un.ι.base '' {u : Un.toScheme |
        j.left.base ((secU Tg (uOver sB f Un)).left.base u) ∈ (K.support : Set X)}ᶜ := hdiff
    rw [h3] at h2
    obtain ⟨u, hu, hu2⟩ := h2
    have : u = ιe.base ((fst (uOver sB f Un') Tg).left.base y) :=
      Un.ι.isOpenEmbedding.injective (hu2.trans (e2 _).symm)
    apply hu
    rw [this]
    have h1' : j.left.base ((secU Tg (uOver sB f Un)).left.base
        ((fst (uOver sB f Un) Tg).left.base ((ιeO ▷ Tg).left.base y))) ∈ (K.support : Set X) := h1
    rw [e1] at h1'
    exact h1'
  let Wo : X.Opens := K.support.compl
  have hsub : Set.range j₀.left.base ⊆ Set.range Wo.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hnot y
  let a₀ : (uOver sB f Un' ⊗ Tg).left ⟶ Wo.toScheme :=
    IsOpenImmersion.lift Wo.ι j₀.left hsub
  have ha₀ : a₀ ≫ Wo.ι = j₀.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨j', hj'1, hj'2, hj'3, hj'4⟩ := exists_extension O act act' σO hσO hσ hs j₀ a₀ ha₀
    (fun z y => restrict_equivariant act ιeO j hj4 z y)
  refine ⟨j', hj'1, ?_, ?_, hj'4⟩
  · rw [hj'2, hj₀range]; rfl
  · have hj₀π : j₀.left ≫ π = (fst (uOver sB f Un') Tg).left ≫ Un'.ι := by
      rw [hj₀eq, Category.assoc, hj3, ← Category.assoc (ιeO ▷ Tg).left, hfst, Category.assoc,
        hιe]
    have hfl : (uOver sB f Un' ◁ fst Tg (Gm k)).left ≫ (fst (uOver sB f Un') Tg).left =
        (fst (uOver sB f Un') (Tg ⊗ Gm k)).left :=
      congrArg Over.Hom.left (whiskerLeft_fst (uOver sB f Un') (fst Tg (Gm k)))
    rw [← Category.assoc, hj'3, Over.comp_left, Category.assoc, hj₀π, ← Category.assoc, hfl]

end Snoc

section Final

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

private lemma nonempty_offCentre {X X' : Scheme.{u}} {σ : X' ⟶ X} {Wo : X.Opens}
    {p : X ⟶ Spec (.of k)} {s : Γ(X', ⊤)}
    (e : (σ ⁻¹ᵁ Wo).toScheme ≅ Limits.pullback (Wo.ι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))
    (h1 : e.hom ≫ Limits.pullback.fst _ _ = σ ∣_ Wo)
    (h2 : (σ ⁻¹ᵁ Wo).ι.appTop s * (e.hom ≫ Limits.pullback.snd _ _).appTop (tG k) = 1) :
    Nonempty (OffCentre σ Wo p s) :=
  ⟨{ u := e.hom ≫ Limits.pullback.snd _ _
     hpb := IsPullback.of_iso_pullback
       ⟨by rw [← h1, Category.assoc, Limits.pullback.condition, Category.assoc]⟩ e h1 rfl
     hs := h2 }⟩

/-- The torus `T_n`. -/
private noncomputable abbrev torus (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The composite `σ_{n,0}`. -/
private noncomputable def piOf {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The composite together with the union of the images of the centres. -/
private noncomputable def recPair {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (X ⟶ W) × Set W :=
  CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Set W)
    (fun _ ↦ (𝟙 W, ∅))
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
      (σ ≫ ih.1, ih.2 ∪ ih.1.base '' (K.support : Set _))) S

private lemma recPair_eq {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    recPair S = (piOf S, S.untouchedLocusᶜ) := by
  induction S with
  | nil hW =>
    ext1
    · rfl
    · simp only [recPair, CobordantSequence.untouchedLocus, compl_compl]
  | snoc S K d hK a b σ s act' c d' e g h ih =>
    show (σ ≫ (recPair S).1, (recPair S).2 ∪ (recPair S).1.base '' (K.support : Set _)) = _
    rw [ih]
    ext1
    · rfl
    · show _ = (((recPair S).2 ∪ (recPair S).1.base '' (K.support : Set _))ᶜ)ᶜ
      rw [ih]
      simp only [compl_compl]

private theorem main_nil (U : W.Opens) (hU : (U : Set W) = Set.univ)
    (act : ModObj (𝟙_ (Over (Spec (.of k)))) (Over.mk (f ≫ sB)))
    (hact : act.smul = (λ_ (Over.mk (f ≫ sB))).hom) :
    ∃ j : uOver sB f U ⊗ 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      IsOpenImmersion j.left ∧
      Set.range j.left.base = (U : Set W) ∧
      j.left ≫ 𝟙 W = (fst (uOver sB f U) (𝟙_ (Over (Spec (.of k))))).left ≫ Scheme.Opens.ι U ∧
      ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ 𝟙_ (Over (Spec (.of k))))
        (y : Z ⟶ uOver sB f U ⊗ 𝟙_ (Over (Spec (.of k)))),
        lift z (y ≫ j) ≫ act.smul =
          lift (y ≫ fst _ _) (z * (y ≫ snd _ _)) ≫ j := by
  haveI : IsIso (fst (uOver sB f U) (𝟙_ (Over (Spec (.of k))))) := by
    rw [← rightUnitor_hom]; infer_instance
  haveI : IsIso (fst (uOver sB f U) (𝟙_ (Over (Spec (.of k))))).left := inferInstance
  refine ⟨Over.homMk ((fst _ (𝟙_ (Over (Spec (.of k))))).left ≫ Scheme.Opens.ι U)
      (by simpa using Over.w (fst (uOver sB f U) (𝟙_ (Over (Spec (.of k)))))), ?_, ?_, ?_, ?_⟩
  · show IsOpenImmersion ((fst (uOver sB f U) (𝟙_ (Over (Spec (.of k))))).left ≫ U.ι)
    infer_instance
  · show Set.range ((fst (uOver sB f U) (𝟙_ (Over (Spec (.of k))))).left ≫ U.ι).base = _
    exact (range_comp_of_isIso _ _).trans (by rw [Scheme.Opens.range_ι])
  · exact Category.comp_id _
  · intro Z z y
    exact unit_equivariant act hact _ z y

/-- The untouched locus `U` of `S` is open, and there is an equivariant open immersion
`U × T_n ⟶ X` with image `(piOf S)⁻¹(U)` lying over `U`. -/
private theorem main {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∃ hU : IsOpen S.untouchedLocus,
      ∃ j : uOver sB f ⟨S.untouchedLocus, hU⟩ ⊗ (torus k n).X ⟶ Over.mk (fX ≫ sB),
        IsOpenImmersion j.left ∧
        Set.range j.left.base = (piOf S).base ⁻¹' S.untouchedLocus ∧
        j.left ≫ piOf S = (fst (uOver sB f ⟨S.untouchedLocus, hU⟩) (torus k n).X).left ≫
          Scheme.Opens.ι (X := W) ⟨S.untouchedLocus, hU⟩ ∧
        ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ (torus k n).X)
          (y : Z ⟶ uOver sB f ⟨S.untouchedLocus, hU⟩ ⊗ (torus k n).X),
          lift z (y ≫ j) ≫ act.smul =
            lift (y ≫ fst _ _) (z * (y ≫ snd _ _)) ≫ j := by
  induction S with
  | nil hW =>
    have hU : IsOpen (CobordantSequence.nil (sB := sB) (DB := DB) (f := f) (DW := DW)
        hW).untouchedLocus := by
      simp only [CobordantSequence.untouchedLocus]
      exact isOpen_compl_iff.2 isClosed_empty
    obtain ⟨j, h1, h2, h3, h4⟩ := main_nil (sB := sB) (f := f) ⟨_, hU⟩ (by
      show (CobordantSequence.nil (sB := sB) (DB := DB) (f := f) (DW := DW) hW).untouchedLocus =
        Set.univ
      simp only [CobordantSequence.untouchedLocus]
      exact Set.compl_empty) _ rfl
    exact ⟨hU, j, h1, h2, h3, h4⟩
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsi X' σ s act' hcb smul_comp_σ smul_s hX'
      hact' ih =>
    obtain ⟨hUn, j, hj1, hj2, hj3, hj4⟩ := ih
    have hcb' := hcb
    obtain ⟨inst, -, hcb''⟩ := hcb'
    letI := inst
    have hd : 0 < d := hK.pos
    obtain ⟨e, he1, he2, -⟩ := hcb''.exists_iso_pullback_off_support hd DX
    obtain ⟨O⟩ := nonempty_offCentre (p := fX ≫ sB) e he1 he2
    let σO : Over.mk (σ ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ rfl
    have hσ : act'.smul ≫ σO = (fst (torus k n).X (Gm k) ⊗ₘ σO) ≫ act.smul :=
      Over.OverMorphism.ext smul_comp_σ
    have hUs : ((recPair S).2 ∪ (recPair S).1.base '' (K.support : Set X))ᶜ =
        ((⟨S.untouchedLocus, hUn⟩ : W.Opens) : Set W) \ (piOf S).base '' (K.support : Set X) := by
      rw [recPair_eq S]
      show (S.untouchedLocusᶜ ∪ (piOf S).base '' (K.support : Set X))ᶜ =
        S.untouchedLocus \ (piOf S).base '' (K.support : Set X)
      rw [Set.compl_union, compl_compl, Set.diff_eq]
    exact main_snoc (piOf S) ⟨S.untouchedLocus, hUn⟩ act j hj1 hj2 hj3 hj4 K comap_K O act' σO rfl
      hσ smul_s _ hUs

end Final

end MMP

public section

namespace MMP

/-- **A cobordant sequence is a torus bundle over its untouched locus.** Let `S` be a cobordant
sequence of length `n` on `W = W_0` ending at `W_n = X`, with the action `act` of `T_n` on `X`,
and let `π = σ_{n,0} : X ⟶ W` be the composite of its blow-ups. Then the untouched locus `U` of `S`
is open in `W`, and there is an open immersion `j : U × T_n ⟶ X` over `Spec k` with image
`π⁻¹(U)`, lying over `U` (`j ≫ π = pr_1 ≫ ι_U`), and equivariant for the action of `T_n` on
`U × T_n` by translation on the second factor. -/
@[mmp "lem_tzn1_qt_untouched_product"]
public theorem CobordantSequence.exists_isOpenImmersion_untouchedLocus_tensor {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    let Tn : Mon (Over (Spec (.of k))) := Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n
    let π : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    ∃ hU : IsOpen S.untouchedLocus,
      let ιU := Scheme.Opens.ι (X := W) ⟨S.untouchedLocus, hU⟩
      let U : Over (Spec (.of k)) := Over.mk (ιU ≫ f ≫ sB)
      ∃ j : U ⊗ Tn.X ⟶ Over.mk (fX ≫ sB),
        IsOpenImmersion j.left ∧
        Set.range j.left.base = π.base ⁻¹' S.untouchedLocus ∧
        j.left ≫ π = (fst U Tn.X).left ≫ ιU ∧
        Tn.X ◁ j ≫ act.smul =
          lift (snd Tn.X (U ⊗ Tn.X) ≫ fst U Tn.X) (Tn.X ◁ snd U Tn.X ≫ Tn.mon.mul) ≫ j := by
  intro Tn π
  obtain ⟨hU, j, h1, h2, h3, h4⟩ := main S
  refine ⟨hU, ?_⟩
  intro ιU U
  letI := act
  exact ⟨j, h1, h2, h3, (equivariant_iff j).2 h4⟩

end MMP

end
