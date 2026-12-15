module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Irreducible

/-!
# Cobordant sequences act freely off their centres

Let `(W_n, T_n) → ⋯ → (W_0, 1)` be a cobordant sequence (`CobordantSequence`) on an
irreducible log smooth `B`-scheme `W_0 = W`, with centres `K_i^{1/d_i}` on `W_i`, such that
`V(K_i) ≠ W_i` whenever `W_i` is irreducible (`0 ≤ i < n`). Then the torus `T_n` acts freely on a
dense open subset of `W_n`.

## Main results

* `CobordantSequence.exists_dense_opens_mono_action`: if the centres of a cobordant sequence on an
  irreducible `W` satisfy `V(K_i) ≠ W_i` whenever `W_i` is irreducible, then the last scheme `W_n`
  has a dense open subset `U` on which `T_n` acts freely.

## Implementation notes

* "`T_n` acts freely on the open `U ⊆ W_n`" is the scheme-theoretic condition that the morphism
  `T_n × U → W_n × W_n`, `(t, u) ↦ (t · u, u)`, is a monomorphism, i.e. every point of `U` has
  trivial stabilizer group scheme. The open `U` is not required to be `T_n`-stable.
* The product `T_n × U` is the pullback of the second projection `T_n × W_n → W_n` along the
  inclusion of `U`, and `(t, w) ↦ (t · w, w)` is the
  `CategoryTheory.CartesianMonoidalCategory.lift` of the action map and the second projection in
  the cartesian monoidal category `Over (Spec k)`.
* The condition `V(K_i) ≠ W_i` for irreducible `W_i` is stated by recursion on the sequence
  (`CobordantSequence.rec`): it is `True` for the empty sequence, and for a sequence extended by a
  cobordant blow-up of `Y` with centre `K` it is the condition for the shorter sequence together
  with the condition that the support of `K` is a proper subset of `Y` whenever `Y` is irreducible.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846][Wlodarczyk]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  LaurentPolynomial

universe u

namespace MMP

section Free

variable {k : Type u} [Field k]

/-- A morphism `sm : T × Y ⟶ Y` acts freely on the open `U ⊆ Y`: for generalised points `y` of
`Y` lying in `U`, the orbit map `t ↦ t · y` is injective on generalised points `t` of `T`. -/
private def FreeOn {T Y : Over (Spec (.of k))} (sm : T ⊗ Y ⟶ Y) (U : Y.left.Opens) : Prop :=
  ∀ {Z : Over (Spec (.of k))} (z₁ z₂ : Z ⟶ T) (y : Z ⟶ Y),
    (∃ v : Z.left ⟶ U.toScheme, v ≫ U.ι = y.left) →
    lift z₁ y ≫ sm = lift z₂ y ≫ sm → z₁ = z₂

private lemma mono_of_freeOn {T Y : Over (Spec (.of k))} (sm : T ⊗ Y ⟶ Y) (U : Y.left.Opens)
    (h : FreeOn sm U) :
    Mono (pullback.fst (snd T Y).left U.ι ≫ (lift sm (snd T Y)).left) := by
  refine ⟨fun {Q} a b hab => ?_⟩
  have hw : (lift sm (snd T Y)).left ≫ (Y ⊗ Y).hom = (T ⊗ Y).hom := Over.w (lift sm (snd T Y))
  have hab' : a ≫ pullback.fst (snd T Y).left U.ι ≫ (lift sm (snd T Y)).left =
      b ≫ pullback.fst (snd T Y).left U.ι ≫ (lift sm (snd T Y)).left := by
    simpa only [Category.assoc] using hab
  let Zo : Over (Spec (.of k)) := Over.mk (a ≫ pullback.fst (snd T Y).left U.ι ≫ (T ⊗ Y).hom)
  have hb : b ≫ pullback.fst (snd T Y).left U.ι ≫ (T ⊗ Y).hom =
      a ≫ pullback.fst (snd T Y).left U.ι ≫ (T ⊗ Y).hom := by
    have e : ∀ c : Q ⟶ pullback (snd T Y).left U.ι,
        c ≫ pullback.fst (snd T Y).left U.ι ≫ (T ⊗ Y).hom =
          (c ≫ pullback.fst (snd T Y).left U.ι ≫ (lift sm (snd T Y)).left) ≫ (Y ⊗ Y).hom :=
      fun c => by rw [Category.assoc, Category.assoc, hw]
    rw [e b, e a, hab']
  let a1 : Zo ⟶ T ⊗ Y := Over.homMk (a ≫ pullback.fst (snd T Y).left U.ι)
    (Category.assoc _ _ _)
  let b1 : Zo ⟶ T ⊗ Y := Over.homMk (b ≫ pullback.fst (snd T Y).left U.ι)
    (by rw [Category.assoc]; exact hb)
  have hab1 : a1 ≫ lift sm (snd T Y) = b1 ≫ lift sm (snd T Y) :=
    Over.OverMorphism.ext (by
      simp only [Over.comp_left, a1, b1, Over.homMk_left, Category.assoc]; exact hab')
  have hs1 : a1 ≫ sm = b1 ≫ sm := by
    have := congrArg (· ≫ fst Y Y) hab1
    simpa using this
  have hs2 : a1 ≫ snd T Y = b1 ≫ snd T Y := by
    have := congrArg (· ≫ snd Y Y) hab1
    simpa using this
  have ea : lift (a1 ≫ fst T Y) (a1 ≫ snd T Y) = a1 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have eb : lift (b1 ≫ fst T Y) (a1 ≫ snd T Y) = b1 := by
    rw [hs2]; apply CartesianMonoidalCategory.hom_ext <;> simp
  have hz : a1 ≫ fst T Y = b1 ≫ fst T Y := by
    refine h (a1 ≫ fst T Y) (b1 ≫ fst T Y) (a1 ≫ snd T Y)
      ⟨a ≫ pullback.snd (snd T Y).left U.ι, ?_⟩ ?_
    · rw [Category.assoc, ← pullback.condition]
      exact (Category.assoc _ _ _).symm
    · rw [ea, eb]; exact hs1
  have hab2 : a1 = b1 := by
    calc a1 = lift (a1 ≫ fst T Y) (a1 ≫ snd T Y) := ea.symm
      _ = lift (b1 ≫ fst T Y) (a1 ≫ snd T Y) := by rw [hz]
      _ = b1 := eb
  have hfst : a ≫ pullback.fst (snd T Y).left U.ι = b ≫ pullback.fst (snd T Y).left U.ι := by
    have := congrArg Over.Hom.left hab2
    simpa [a1, b1] using this
  have hsnd : a ≫ pullback.snd (snd T Y).left U.ι = b ≫ pullback.snd (snd T Y).left U.ι := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc, ← Category.assoc, hfst]
  exact pullback.hom_ext hfst hsnd

end Free

section Gm

/-- The inverse `T⁻¹` of the coordinate of `𝔾ₘ`, as a section over `(𝔾ₘ).left`. -/
private noncomputable abbrev coordInv (k : Type u) [Field k] :
    Γ(((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left, ⊤) :=
  (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))

/-- The coordinate `T` of `𝔾ₘ`, as a section over `(𝔾ₘ).left`. -/
private noncomputable abbrev coordT (k : Type u) [Field k] :
    Γ(((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left, ⊤) :=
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

private lemma appTop_comp_over' {S : Scheme.{u}} {Z A B : Over S} (g : Z ⟶ A) (h : A ⟶ B)
    (c : Γ(B.left, ⊤)) : (g ≫ h).left.appTop c = g.left.appTop (h.left.appTop c) := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop]; rfl

variable {k : Type u} [Field k]

/-- The coordinate and its inverse multiply to `1` on every point of `𝔾ₘ`. -/
private lemma gm_cInv_mul {Z : Over (Spec (.of k))}
    (a : Z ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :
    a.left.appTop (coordInv k) * a.left.appTop (coordT k) = 1 := by
  have h : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)) *
      (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1) = 1 := by
    rw [← map_mul, ← T_add]; simp
  have h' : coordInv k * coordT k = 1 := h
  rw [← map_mul, h', map_one]

/-- Morphisms `Z ⟶ 𝔾ₘ` over `Spec k` with the same coordinate `T⁻¹` are equal. -/
private lemma gm_ext {Z : Over (Spec (.of k))}
    (a b : Z ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (h : a.left.appTop (coordInv k) = b.left.appTop (coordInv k)) : a = b := by
  have ha := gm_cInv_mul a
  have hb := gm_cInv_mul b
  have ht : a.left.appTop (coordT k) = b.left.appTop (coordT k) := by
    rw [h] at ha
    calc a.left.appTop (coordT k)
        = a.left.appTop (coordT k) * (b.left.appTop (coordInv k) * b.left.appTop (coordT k)) := by
          rw [hb, mul_one]
      _ = (b.left.appTop (coordInv k) * a.left.appTop (coordT k)) * b.left.appTop (coordT k) := by
          ring
      _ = b.left.appTop (coordT k) := by rw [ha, one_mul]
  exact Over.OverMorphism.ext (spec_laurent_ext' _ _ ((Over.w a).trans (Over.w b).symm) ht)

end Gm

section Snoc

variable {k : Type u} [Field k] {X X' : Scheme.{u}}

/-- The multiplicative group over `Spec k`. -/
private noncomputable abbrev gmO (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The trivialisation of a cobordant blow-up `σ : X' ⟶ X` off the centre: over the open
`Wo ⊆ X`, `σ⁻¹ Wo = Wo ×_k 𝔾ₘ`, with the inverse of the exceptional coordinate `s` the coordinate
of `𝔾ₘ`. -/
private structure OffCentre (σ : X' ⟶ X) (Wo : X.Opens) (p : X ⟶ Spec (.of k))
    (s : Γ(X', ⊤)) where
  u : (σ ⁻¹ᵁ Wo).toScheme ⟶ Spec (.of k[T;T⁻¹])
  hpb : IsPullback (σ ∣_ Wo) u (Wo.ι ≫ p)
    (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  hs : (σ ⁻¹ᵁ Wo).ι.appTop s * u.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1

private lemma nonempty_offCentre {σ : X' ⟶ X} {Wo : X.Opens}
    {p : X ⟶ Spec (.of k)} {s : Γ(X', ⊤)}
    (e : (σ ⁻¹ᵁ Wo).toScheme ≅ Limits.pullback (Wo.ι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))
    (h1 : e.hom ≫ Limits.pullback.fst _ _ = σ ∣_ Wo)
    (h2 : (σ ⁻¹ᵁ Wo).ι.appTop s * (e.hom ≫ Limits.pullback.snd _ _).appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1) :
    Nonempty (OffCentre σ Wo p s) :=
  ⟨{ u := e.hom ≫ Limits.pullback.snd _ _
     hpb := IsPullback.of_iso_pullback
       ⟨by rw [← h1, Category.assoc, Limits.pullback.condition, Category.assoc]⟩ e h1 rfl
     hs := h2 }⟩

/-- Over the complement of the centre, the blow-up has a section. -/
private lemma OffCentre.exists_section {σ : X' ⟶ X} {Wo : X.Opens}
    {p : X ⟶ Spec (.of k)} {s : Γ(X', ⊤)} (O : OffCentre σ Wo p s) :
    ∃ r : Wo.toScheme ⟶ X', r ≫ σ = Wo.ι := by
  let W0 : Over (Spec (.of k)) := Over.mk (Wo.ι ≫ p)
  let q : W0 ⟶ gmO k := toUnit W0 ≫ MonObj.one
  let q' : Wo.toScheme ⟶ Spec (.of k[T;T⁻¹]) := q.left
  have hq : q' ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = Wo.ι ≫ p :=
    Over.w q
  refine ⟨O.hpb.lift (𝟙 _) q' ((Category.id_comp _).trans hq.symm) ≫ (σ ⁻¹ᵁ Wo).ι, ?_⟩
  rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, O.hpb.lift_fst, Category.id_comp]

private lemma smul_comp_sigma' {Tg Tg' XO X'O : Over (Spec (.of k))}
    (sm : Tg ⊗ XO ⟶ XO) (sm' : (Tg ⊗ Tg') ⊗ X'O ⟶ X'O) (σO : X'O ⟶ XO)
    (hσ : sm' ≫ σO = (fst Tg Tg' ⊗ₘ σO) ≫ sm)
    {Z : Over (Spec (.of k))} (z : Z ⟶ Tg ⊗ Tg') (w : Z ⟶ X'O) :
    (lift z w ≫ sm') ≫ σO = lift (z ≫ fst Tg Tg') (w ≫ σO) ≫ sm := by
  have : lift z w ≫ (fst Tg Tg' ⊗ₘ σO) = lift (z ≫ fst Tg Tg') (w ≫ σO) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [Category.assoc, hσ, ← Category.assoc, this]

/-- The value of the lifted action on the exceptional coordinate, on generalised elements. -/
private lemma smul_appTop_s' {TT X'O : Over (Spec (.of k))}
    (sm' : (TT ⊗ gmO k) ⊗ X'O ⟶ X'O) (s : Γ(X'O.left, ⊤))
    (hs : sm'.left.appTop s =
      (fst (TT ⊗ gmO k) X'O ≫ snd TT (gmO k)).left.appTop (coordInv k) *
        (snd (TT ⊗ gmO k) X'O).left.appTop s)
    {Z : Over (Spec (.of k))} (z : Z ⟶ TT ⊗ gmO k) (w : Z ⟶ X'O) :
    (lift z w ≫ sm').left.appTop s =
      (z ≫ snd TT (gmO k)).left.appTop (coordInv k) * w.left.appTop s := by
  rw [appTop_comp_over', hs, map_mul, ← appTop_comp_over', ← appTop_comp_over', lift_fst_assoc,
    lift_snd]

/-- **The inductive step.** If `T` acts freely on the open `U ⊆ X`, then `T × 𝔾ₘ` acts freely on
the preimage of `U ∖ V(K)` in the blow-up. -/
private lemma freeOn_snoc {p : X ⟶ Spec (.of k)} {Tg : Over (Spec (.of k))} {σ : X' ⟶ X}
    {s : Γ(X', ⊤)} {Wo : X.Opens} (O : OffCentre σ Wo p s) (U : X.Opens)
    (sm : Tg ⊗ Over.mk p ⟶ Over.mk p)
    (sm' : (Tg ⊗ gmO k) ⊗ Over.mk (σ ≫ p) ⟶ Over.mk (σ ≫ p))
    (σO : Over.mk (σ ≫ p) ⟶ Over.mk p) (hσO : σO.left = σ)
    (hσ : sm' ≫ σO = (fst Tg (gmO k) ⊗ₘ σO) ≫ sm)
    (hs : sm'.left.appTop s =
      (fst (Tg ⊗ gmO k) (Over.mk (σ ≫ p)) ≫ snd Tg (gmO k)).left.appTop (coordInv k) *
        (snd (Tg ⊗ gmO k) (Over.mk (σ ≫ p))).left.appTop s)
    (hU : FreeOn sm U) : FreeOn sm' (σ ⁻¹ᵁ (U ⊓ Wo)) := by
  rintro Z z₁ z₂ y ⟨v, hv⟩ heq
  have hA : z₁ ≫ fst Tg (gmO k) = z₂ ≫ fst Tg (gmO k) := by
    refine hU _ _ (y ≫ σO) ⟨v ≫ σ ∣_ (U ⊓ Wo) ≫ X.homOfLE inf_le_left, ?_⟩ ?_
    · rw [Over.comp_left, hσO, ← hv, Category.assoc, Category.assoc, Scheme.homOfLE_ι (U := U ⊓ Wo) (V := U),
        morphismRestrict_ι, Category.assoc]
    · rw [← smul_comp_sigma' sm sm' σO hσ, ← smul_comp_sigma' sm sm' σO hσ, heq]
  have hB : z₁ ≫ snd Tg (gmO k) = z₂ ≫ snd Tg (gmO k) := by
    apply gm_ext
    obtain ⟨v', hv'⟩ : ∃ v' : Z.left ⟶ (σ ⁻¹ᵁ Wo).toScheme, v' ≫ (σ ⁻¹ᵁ Wo).ι = y.left :=
      ⟨v ≫ X'.homOfLE (σ.preimage_mono inf_le_right),
        by rw [Category.assoc, Scheme.homOfLE_ι]; exact hv⟩
    have h1 := congrArg (fun z => v'.appTop z) O.hs
    simp only [map_mul, map_one] at h1
    have h2 : y.left.appTop s = v'.appTop ((σ ⁻¹ᵁ Wo).ι.appTop s) := by
      rw [← hv', Scheme.Hom.comp_appTop]; rfl
    rw [← h2] at h1
    have e1 := smul_appTop_s' sm' s hs z₁ y
    have e2 := smul_appTop_s' sm' s hs z₂ y
    rw [heq] at e1
    have e3 := e1.symm.trans e2
    calc (z₁ ≫ snd Tg (gmO k)).left.appTop (coordInv k)
        = ((z₁ ≫ snd Tg (gmO k)).left.appTop (coordInv k) * y.left.appTop s) *
            v'.appTop (O.u.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) := by
          rw [mul_assoc, h1, mul_one]
      _ = ((z₂ ≫ snd Tg (gmO k)).left.appTop (coordInv k) * y.left.appTop s) *
            v'.appTop (O.u.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) := by
          rw [e3]
      _ = (z₂ ≫ snd Tg (gmO k)).left.appTop (coordInv k) := by
          rw [mul_assoc, h1, mul_one]
  exact CartesianMonoidalCategory.hom_ext _ _ hA hB

end Snoc

section Final

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- The torus `T_n`. -/
private noncomputable abbrev torus (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The statement proved by induction on the cobordant sequence. -/
private theorem main_free [IrreducibleSpace W] {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hK : CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop)
      (fun _ ↦ True)
      (fun {_ Y _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦
        ih ∧ (IrreducibleSpace Y → (K.support : Set Y) ≠ Set.univ)) S) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ FreeOn act.smul U := by
  revert hK
  induction S with
  | nil hW =>
    intro _
    exact ⟨⊤, by simpa using dense_univ, fun z₁ z₂ y _ _ => toUnit_unique z₁ z₂⟩
  | @snoc n X fX DX act s₀ S K d hKc comap_K comap_wsi X' σ s act' isCB smul_comp smul_s hX'
      hact' ih =>
    intro hK'
    have hK'' := hK'
    obtain ⟨hKih, hKX⟩ := hK'
    haveI hXirr := CobordantSequence.irreducibleSpace S hKih
    obtain ⟨U, hUd, hUf⟩ := ih hKih
    haveI hX'irr := CobordantSequence.irreducibleSpace
      (CobordantSequence.snoc S K d hKc comap_K comap_wsi σ s act' isCB smul_comp smul_s hX'
        hact') hK''
    obtain ⟨inst, -, hCB⟩ := isCB
    letI := inst
    have hd : 0 < d := hKc.pos
    obtain ⟨e, he1, he2, -⟩ := hCB.exists_iso_pullback_off_support hd DX
    obtain ⟨O⟩ := nonempty_offCentre (p := fX ≫ sB) e he1 he2
    let σO : Over.mk (σ ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ rfl
    have hσ : act'.smul ≫ σO = (fst (torus k n).X (gmO k) ⊗ₘ σO) ≫ act.smul :=
      Over.OverMorphism.ext smul_comp
    obtain ⟨w₀, hw₀⟩ : ∃ w : _, w ∉ K.support := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hKX hXirr (Set.eq_univ_of_forall h)
    obtain ⟨w, hwWo, hwU⟩ := hUd.inter_open_nonempty (K.support.compl : Scheme.Opens _)
      (K.support.compl).isOpen ⟨w₀, hw₀⟩
    obtain ⟨r, hr⟩ := O.exists_section
    refine ⟨σ ⁻¹ᵁ (U ⊓ K.support.compl), ?_,
      freeOn_snoc O U act.smul act'.smul σO rfl hσ smul_s hUf⟩
    refine IsOpen.dense (σ ⁻¹ᵁ (U ⊓ K.support.compl)).isOpen ⟨r.base ⟨w, hwWo⟩, ?_⟩
    have hrσ : σ.base (r.base ⟨w, hwWo⟩) = w := congrArg (fun F => F.base ⟨w, hwWo⟩) hr
    show σ.base (r.base ⟨w, hwWo⟩) ∈ U ⊓ K.support.compl
    rw [hrσ]
    exact ⟨hwU, hwWo⟩

end Final

/-- **Cobordant sequences act freely off their centres.** Let `S` be a cobordant sequence on an
irreducible log smooth `B`-scheme `W`, ending at `X` with the action `act` of `T_n`, such that each
centre `K^{1/d}` on a stage `W_i` has `V(K) ≠ W_i` whenever `W_i` is irreducible. Then there is a
dense open `U ⊆ X` on which `T_n` acts freely: `T_n × U ⟶ X × X`, `(t, u) ↦ (t · u, u)`, is a
monomorphism. -/
@[mmp "lem_tzn1_free_off_centres"]
public theorem CobordantSequence.exists_dense_opens_mono_action {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} [IrreducibleSpace W] {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hK : CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop)
      (fun _ ↦ True)
      (fun {_ Y _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦
        ih ∧ (IrreducibleSpace Y → (K.support : Set Y) ≠ Set.univ)) S) :
    ∃ U : X.Opens, Dense (U : Set X) ∧
      Mono (pullback.fst
          (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
            (Over.mk (fX ≫ sB))).left
          U.ι ≫
        (lift act.smul (snd _ (Over.mk (fX ≫ sB)))).left) := by
  obtain ⟨U, hUd, hUf⟩ := main_free S hK
  exact ⟨U, hUd, mono_of_freeOn act.smul U hUf⟩

end MMP

end
