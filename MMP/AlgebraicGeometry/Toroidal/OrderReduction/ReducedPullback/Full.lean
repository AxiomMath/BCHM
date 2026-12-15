module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.FullKeptIndex
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre

/-!
# Reduced and full pullbacks along smooth morphisms

Let `σ = (W_i, T_i, K_i^{1/d_i}, λ_i)_{i<n}` be a cobordant sequence with labels on a log smooth
`B`-scheme `(W, D_W, f)`, let `g : Y → W` be smooth, with `Y` the log smooth `B`-scheme
`(Y, g⁻¹(D_W)_red, g ≫ f)`, and let `Y^{(i)}`, `T^Y_i`, `h_i : Y^{(i)} → W_i` be the stages of the
reduced pullback `g^*σ` (`CobordantSequence.IsReducedPullback`). The *full* pullback
`P_i = Y ×_W W_i`, with boundary the preimage of `D_{W_i}`, the action of `T_i` on the factor `W_i`
and projection `q_i : P_i → W_i`, is a cobordant sequence on `Y`
(`CobordantSequence.exists_pullback_of_smooth`). If `e_i` is the number of deleted indices
`j < i`, then `T_i = T^Y_i × 𝔾ₘ^{e_i}` (kept and deleted factors), and the two pullbacks are
related by a `T_i`-equivariant isomorphism `α_i : Y^{(i)} × 𝔾ₘ^{e_i} ≅ P_i` over `Y`, `𝔾ₘ^{e_i}`
acting by translation, which matches the boundaries, satisfies `q_i α_i (y, 1) = h_i(y)`, and pulls
back the extension `K 𝒪_{P_i}` of a `T_i`-stable ideal `K` on `W_i` to `pr₁^*(K 𝒪_{Y^{(i)}})`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`: the isomorphism
  `α : Y^{(i)} × 𝔾ₘ^e ≅ Y ×_W W_i` between the last stage of the reduced pullback along a smooth
  morphism and the fibre product, with the splitting `T^Y_i × 𝔾ₘ^e ≅ T_i` of the torus.

## Implementation notes

* The reduced pullback `(S', l')` of the truncation `σ_{<i}` is given as
  `IsReducedPullback g S l S' l' h`, with `S` of length `n` (playing the role of the index `i`
  above) and `S'` of length `m`; this relation holds exactly when the conditions of the definition
  of the reduced pullback hold at every kept index `j < i`. The number of deleted indices is `e`
  with `m + e = n`.
* The claim on ideals, for the centre `K_i` of the next step, is stated for every `T_i`-stable
  ideal `K` on `W_i`, the only property of `K_i` the argument uses.
* The fibre product `P = Y ×_W W_i` is any pullback square (`CategoryTheory.IsPullback`) of the
  composite `W_i ⟶ W` of the blow-ups of `S` and `g`; the products `Y^{(i)} × 𝔾ₘ^e` and tori are
  taken in `Over (Spec k)`, as in `IsLogAction`.
* The splitting of `T_i` into kept and deleted factors is given by two monoid morphisms
  `κ : T^Y_i ⟶ T_i` and `δ : 𝔾ₘ^e ⟶ T_i` whose product `T^Y_i × 𝔾ₘ^e ⟶ T_i`,
  `(t, u) ↦ κ(t) δ(u)`, is an isomorphism. The isomorphism `α` is described through its two
  components: `p ∘ α = πZ ∘ pr₁` (it lies over `Y`, `πZ : Y^{(i)} ⟶ Y` the composite of the
  blow-ups of `S'`) and `q ∘ α (z, u) = δ(u) · h(z)`, together with the `κ`-equivariance of `h`.
  Since the action of `T_i` on `P` is the one for which `q` is equivariant and `p` invariant, these
  are the `T_i`-equivariance of `α` for the action `(κ(t) δ(u')) · (z, u) = (t · z, u' u)`, and
  they give `q α ι = h` for `ι(z) = (z, 1)` and the pullback of stable ideals.
* That `h` lies over `B`, `h ≫ f_{W_i} = f_{Y^{(i)}}`, holds along the recursion and is recorded in
  the conclusion, since it is needed to view `h` as a morphism over `Spec k`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Limits

universe u

namespace MMP

private theorem isReduced_polynomial_aux {R : Type*} [CommRing R] [IsReduced R] :
    IsReduced (Polynomial R) :=
  ⟨fun p hp => Polynomial.ext fun i => by
    simpa using (Polynomial.isNilpotent_iff.mp hp i).eq_zero⟩

private theorem isReduced_laurent_aux {R : Type*} [CommRing R] [IsReduced R] :
    IsReduced R[T;T⁻¹] := by
  haveI := isReduced_polynomial_aux (R := R)
  refine ⟨fun p hp => ?_⟩
  obtain ⟨n, f, hf⟩ := exists_T_pow p
  have h1 : IsNilpotent (Polynomial.toLaurent f) := by
    rw [hf]; exact (Commute.all p (T n)).isNilpotent_mul_right hp
  have h2 : IsNilpotent f := by
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, Polynomial.toLaurent_injective (by simpa using hm)⟩
  have h3 : f = 0 := h2.eq_zero
  have h4 : p * T n = 0 := by rw [← hf, h3]; simp
  exact (isUnit_T n).mul_left_eq_zero.1 h4

/-- The square exhibiting `R[T;T⁻¹]` as `R ⊗_k k[T;T⁻¹]`. -/
private lemma isPullback_laurent {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  letI : Algebra k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.algebraAddMonoidAlgebra
  haveI : IsScalarTower k k[T;T⁻¹] R[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun x => by
    apply LaurentPolynomial.ext
    intro n
    simp [AddMonoidAlgebra.algebraAddMonoidAlgebra]
    split_ifs <;> simp
  haveI : IsScalarTower k R R[T;T⁻¹] := inferInstance
  haveI : Algebra.IsPushout k R k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.instIsPushout
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k R k[T;T⁻¹] R[T;T⁻¹])

/-- The base change of a reduced scheme to `𝔾ₘ` is reduced. -/
private theorem isReduced_pullback_laurent {k : Type u} [Field k] {Z : Scheme.{u}} [IsReduced Z]
    (f : Z ⟶ Spec (.of k)) :
    IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) := by
  have key : ∀ (W₀ : Scheme.{u}) [IsAffine W₀] [IsReduced W₀] (g₀ : W₀ ⟶ Spec (.of k)),
      IsReduced (pullback g₀ (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) := by
    intro W₀ _ _ g₀
    obtain ⟨θ, hθ⟩ := Spec.map_surjective (W₀.isoSpec.inv ≫ g₀)
    letI : Algebra k Γ(W₀, ⊤) := θ.hom.toAlgebra
    haveI : IsReduced Γ(W₀, ⊤) := inferInstance
    haveI : IsReduced (Γ(W₀, ⊤)[T;T⁻¹]) := isReduced_laurent_aux
    have hP : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₀, ⊤) Γ(W₀, ⊤)[T;T⁻¹])) ≫
        W₀.isoSpec.inv)
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k Γ(W₀, ⊤)))))
        g₀ (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) :=
      (isPullback_laurent (k := k) (R := Γ(W₀, ⊤))).of_iso (Iso.refl _) W₀.isoSpec.symm
        (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]; exact hθ) (by simp)
    haveI : IsReduced (Spec (.of (Γ(W₀, ⊤)[T;T⁻¹]))) := inferInstance
    exact isReduced_of_isOpenImmersion hP.isoPullback.inv
  exact @IsReduced.of_openCover _ (Scheme.Pullback.openCoverOfLeft Z.affineCover f
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) (fun (i : Z.affineCover.I₀) =>
    key (Z.affineCover.X i) (Z.affineCover.f i ≫ f))

/-- The base change of a radical ideal sheaf to `𝔾ₘ` is radical. -/
private theorem comap_fst_radical {k : Type u} [Field k] (A : Over (Spec (.of k)))
    (I : A.left.IdealSheafData) (hI : I.radical = I) :
    (I.comap (fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left).radical =
      I.comap (fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left := by
  obtain ⟨T, hT⟩ : ∃ T, I = Scheme.IdealSheafData.vanishingIdeal T :=
    ⟨I.support, by rw [Scheme.IdealSheafData.vanishingIdeal_support, hI]⟩
  subst hT
  haveI : IsReduced (Scheme.IdealSheafData.vanishingIdeal T).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T
  set I := Scheme.IdealSheafData.vanishingIdeal T with hIdef
  set G := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) with hG
  let Y1 : Over (Spec (.of k)) := Over.mk (I.subschemeι ≫ A.hom)
  let ιo : Y1 ⟶ A := Over.homMk I.subschemeι
  have hsq : IsPullback (ιo ⊗ₘ 𝟙 G).left (fst Y1 G).left (fst A G).left I.subschemeι := by
    refine IsPullback.of_right (h₁₂ := (snd A G).left) (h₂₂ := A.hom) (v₁₃ := G.hom) ?_ ?_ ?_
    · have : (ιo ⊗ₘ 𝟙 G).left ≫ (snd A G).left = (snd Y1 G).left := by
        rw [← Over.comp_left]; simp
      rw [this]
      exact (IsPullback.of_hasPullback Y1.hom G.hom).flip
    · rw [← Over.comp_left]; simp; rfl
    · exact (IsPullback.of_hasPullback _ _).flip
  haveI : IsReduced (pullback (fst A G).left I.subschemeι) := by
    haveI : IsReduced ((Y1 ⊗ G).left) := isReduced_pullback_laurent (Z := I.subscheme) Y1.hom
    exact isReduced_of_isOpenImmersion hsq.isoPullback.inv
  haveI : IsReduced (I.comap (fst A G).left).subscheme :=
    isReduced_of_isOpenImmersion (I.comapIso (fst A G).left).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

private theorem radical_comap_radical {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) :
    (J.radical.comap f).radical = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := J.comap f), Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_radical]

private theorem radical_comap_of_isOpenImmersion {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] : I.radical.comap f = (I.comap f).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.radical_ideal,
    Ideal.comap_radical]

private theorem range_subset_of_comap_eq_top {X Y : Scheme.{u}} (K : Y.IdealSheafData)
    (u : X ⟶ Y) (hK : K.comap u = ⊤) :
    Set.range u ⊆ Set.range (Scheme.Opens.ι (K.support.compl : Y.Opens)) := by
  rintro _ ⟨a, rfl⟩
  rw [Scheme.Opens.range_ι]
  intro h
  have h1 : a ∈ (K.comap u).support := by
    rwa [Scheme.IdealSheafData.support_comap]
  rw [hK, Scheme.IdealSheafData.support_top] at h1
  exact h1

/-- Over the complement of the centre, the cobordant blow-up is trivial: `σ⁻¹(u)` for a morphism
`u` into `X ∖ V(K)` is `u × 𝔾ₘ`. -/
private theorem exists_isPullback_blowup {k : Type u} [Field k] {X X' : Scheme.{u}}
    {ps : X ⟶ Spec (.of k)} {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ ps))]
    (hσ : IsCobordantBlowup ps K d σ s) (hd : 0 < d) (DX : X.IdealSheafData)
    {A : Over (Spec (.of k))} (u : A.left ⟶ X) (hu : u ≫ ps = A.hom) (hK : K.comap u = ⊤) :
    ∃ v : (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left ⟶ X',
      IsPullback v (fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left σ u ∧
      v.appTop s = (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) ∧
      (((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap v).radical
        = (DX.comap (v ≫ σ)).radical := by
  set Wo : X.Opens := K.support.compl with hWo
  obtain ⟨e, he1, he2, -, he4⟩ := hσ.exists_iso_pullback_off_support hd DX
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : A.left ⟶ Wo.toScheme, u₀ ≫ Wo.ι = u :=
    ⟨IsOpenImmersion.lift Wo.ι u (range_subset_of_comap_eq_top K u hK),
      IsOpenImmersion.lift_fac _ _ _⟩
  have hAG := (IsPullback.of_hasPullback A.hom
    ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom)
  have hcond : ((fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫ u₀) ≫
      (Wo.ι ≫ ps) =
      (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) := by
    rw [Category.assoc, ← Category.assoc u₀, hu₀, hu]
    exact hAG.w
  let w₀ : (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left ⟶
      pullback (Wo.ι ≫ ps) (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) :=
    pullback.lift ((fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫ u₀)
      (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left hcond
  have hw₀fst : w₀ ≫ pullback.fst _ _ =
      (fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫ u₀ := pullback.lift_fst _ _ _
  have hw₀snd : w₀ ≫ pullback.snd _ _ =
      (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left := pullback.lift_snd _ _ _
  have P1 : IsPullback w₀ (fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left
      (pullback.fst (Wo.ι ≫ ps) (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) u₀ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := Wo.ι ≫ ps)
      (v₁₃ := Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) ?_ ?_ ?_
    · rw [hw₀snd]
      have : u₀ ≫ Wo.ι ≫ ps = A.hom := by rw [← Category.assoc, hu₀, hu]
      rw [this]
      exact hAG.flip
    · rw [hw₀fst]
    · exact (IsPullback.of_hasPullback _ _).flip
  have hesq : e.inv ≫ σ ∣_ Wo =
      pullback.fst (Wo.ι ≫ ps) (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) :=
    (Iso.inv_comp_eq e).2 he1.symm
  have P2 : IsPullback (w₀ ≫ e.inv) (fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left
      (σ ∣_ Wo) u₀ := by
    refine P1.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom] using hesq.symm
    · simp
  have P3 : IsPullback ((w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι)
      (fst A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left σ (u₀ ≫ Wo.ι) :=
    P2.paste_horiz (isPullback_morphismRestrict σ Wo).flip
  rw [hu₀] at P3
  refine ⟨(w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι, P3, ?_, ?_⟩
  · have hτ : (w₀ ≫ e.inv).appTop ((e.hom ≫ pullback.snd _ _).appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) =
        (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hw₀snd]
      rfl
    have h1 : ((w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι).appTop s *
        (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1 := by
      rw [← hτ, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, ← map_mul, he2, map_one]
    have h2 : (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) *
        (snd A ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
      have hT1 : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1) *
          (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)) = 1 := by
        rw [← map_mul, ← T_add]; simp
      exact map_mul_eq_one (Scheme.Hom.appTop (snd A
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left).hom hT1
    calc ((w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι).appTop s
        = ((w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι).appTop s * (_ * _) := by rw [h2, mul_one]
      _ = (((w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι).appTop s * _) * _ := by rw [mul_assoc]
      _ = _ := by rw [h1, one_mul]
  · calc (((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap
          ((w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι)).radical
        = ((((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap
            (σ ⁻¹ᵁ Wo).ι).comap (w₀ ≫ e.inv)).radical := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = (((DX.comap ((σ ⁻¹ᵁ Wo).ι ≫ σ)).radical).comap (w₀ ≫ e.inv)).radical :=
          congrArg (fun J => (J.comap (w₀ ≫ e.inv)).radical) he4
      _ = ((DX.comap ((σ ⁻¹ᵁ Wo).ι ≫ σ)).comap (w₀ ≫ e.inv)).radical :=
          radical_comap_radical _ _
      _ = (DX.comap (((w₀ ≫ e.inv) ≫ (σ ⁻¹ᵁ Wo).ι) ≫ σ)).radical := by
          rw [← Scheme.IdealSheafData.comap_comp]; simp only [Category.assoc]

private lemma appTop_specMap_inv' {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

private lemma one_appTop {k : Type u} [Field k] :
    (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
  rw [one_spec_asOver_spec_left]
  erw [appTop_specMap_inv']
  simp

private theorem hom_ext_of_isUnit {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {X : Scheme.{u}} {f₁ f₂ : X ⟶ W'}
    (hσf : f₁ ≫ σ = f₂ ≫ σ) (hs : f₁.appTop s = f₂.appTop s) (hu : IsUnit (f₁.appTop s)) :
    f₁ = f₂ :=
  hσ.hom_ext_of_isSMulRegular hσf hs fun O =>
    (hu.map (X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom).isSMulRegular _

/-- The multiplicative group `𝔾ₘ` as an object over `Spec k`. -/
private noncomputable abbrev Gm (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The torus `T_n = 𝔾ₘⁿ` of a cobordant sequence. -/
private noncomputable abbrev Tor (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

private theorem act_appTop_s {k : Type u} [Field k] {X X' : Scheme.{u}}
    {ps : X ⟶ Spec (.of k)} {σ : X' ⟶ X} {s : Γ(X', ⊤)} {Tn : Over (Spec (.of k))}
    [MonObj Tn] {act' : ModObj (Tn ⊗ Gm k) (Over.mk (σ ≫ ps))}
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd Tn (Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ ps))).left.appTop s)
    {A : Over (Spec (.of k))} (φ : A ⟶ (Tn ⊗ Gm k) ⊗ Over.mk (σ ≫ ps)) :
    (φ ≫ act'.smul).left.appTop s =
      (φ ≫ fst _ _ ≫ snd Tn (Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (φ ≫ snd _ _).left.appTop s := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, smul_s, map_mul]
  rfl

private lemma isUnit_tauInv {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k[T;T⁻¹])) :
    IsUnit (f.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) :=
  ((isUnit_T (-1)).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map f.appTop.hom

private theorem smul_comp_h_aux {k : Type u} [Field k] {X X' : Scheme.{u}}
    {ps : X ⟶ Spec (.of k)} {σ : X' ⟶ X} {K : X.IdealSheafData} {d : ℕ} {s : Γ(X', ⊤)}
    [ModObj (Gm k) (Over.mk (σ ≫ ps))] (hσ : IsCobordantBlowup ps K d σ s)
    {Tm Tn Zo : Over (Spec (.of k))} [MonObj Tm] [MonObj Tn]
    {actZ : ModObj Tm Zo} {act : ModObj Tn (Over.mk ps)}
    {act' : ModObj (Tn ⊗ Gm k) (Over.mk (σ ≫ ps))}
    (smul_comp_σ : act'.smul.left ≫ σ = ((fst Tn (Gm k) ⊗ₘ Over.homMk σ) ≫ act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd Tn (Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ ps))).left.appTop s)
    (κ : Tm ⟶ Tn) (h : Zo ⟶ Over.mk ps) (hκ : actZ.smul ≫ h = (κ ⊗ₘ h) ≫ act.smul)
    (h' : Zo ⟶ Over.mk (σ ≫ ps))
    (comp_σ : h' ≫ Over.homMk (U := Over.mk (σ ≫ ps)) (V := Over.mk ps) σ = h)
    (appTop_s : h'.left.appTop s = 1) :
    actZ.smul ≫ h' = (lift κ (toUnit Tm ≫ MonObj.one) ⊗ₘ h') ≫ act'.smul := by
  apply Over.OverMorphism.ext
  have e1 : (lift κ (toUnit Tm ≫ MonObj.one) ⊗ₘ h') ≫ (fst Tn (Gm k) ⊗ₘ
      Over.homMk (U := Over.mk (σ ≫ ps)) (V := Over.mk ps) σ) = κ ⊗ₘ h := by
    rw [tensorHom_comp_tensorHom, lift_fst, comp_σ]
  have hs1 : (actZ.smul ≫ h').left.appTop s = 1 := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, appTop_s, map_one]
  refine hom_ext_of_isUnit hσ ?_ ?_ (by rw [hs1]; exact isUnit_one)
  · calc (actZ.smul ≫ h').left ≫ σ =
          (actZ.smul ≫ h' ≫ Over.homMk (U := Over.mk (σ ≫ ps)) (V := Over.mk ps) σ).left := by
          simp
      _ = ((κ ⊗ₘ h) ≫ act.smul).left := by rw [comp_σ, hκ]
      _ = ((lift κ (toUnit Tm ≫ MonObj.one) ⊗ₘ h') ≫ (fst Tn (Gm k) ⊗ₘ
            Over.homMk (U := Over.mk (σ ≫ ps)) (V := Over.mk ps) σ) ≫
            act.smul).left := by rw [← Category.assoc, e1]
      _ = ((lift κ (toUnit Tm ≫ MonObj.one) ⊗ₘ h') ≫ act'.smul).left ≫ σ := by
          rw [Over.comp_left _ _ _ _ act'.smul, Category.assoc, smul_comp_σ, Over.comp_left,
            Over.comp_left]
  · rw [hs1, act_appTop_s smul_s]
    have e2 : (lift κ (toUnit Tm ≫ MonObj.one) ⊗ₘ h') ≫
        fst (Tn ⊗ Gm k) (Over.mk (σ ≫ ps)) ≫ snd Tn (Gm k) =
        fst Tm Zo ≫ toUnit Tm ≫ MonObj.one := by
      rw [← Category.assoc, tensorHom_fst, Category.assoc, lift_snd]
    have e3 : (lift κ (toUnit Tm ≫ MonObj.one) ⊗ₘ h') ≫
        snd (Tn ⊗ Gm k) (Over.mk (σ ≫ ps)) = snd Tm Zo ≫ h' :=
      tensorHom_snd _ _
    have e4 : (fst Tm Zo ≫ toUnit Tm ≫ MonObj.one : Tm ⊗ Zo ⟶ Gm k).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
      have h1 := one_appTop (k := k)
      show (fst Tm Zo).left.appTop ((toUnit Tm).left.appTop
        ((MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ Gm k).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))))) = 1
      rw [h1, map_one, map_one]
    have e5 : (snd Tm Zo ≫ h').left.appTop s = 1 := by
      show (snd Tm Zo).left.appTop (h'.left.appTop s) = 1
      rw [appTop_s, map_one]
    rw [e2, e3, e4, e5, mul_one]

private theorem hom_comp_q_aux {k : Type u} [Field k] {X X' : Scheme.{u}}
    {ps : X ⟶ Spec (.of k)} {σ : X' ⟶ X} {K : X.IdealSheafData} {d : ℕ} {s : Γ(X', ⊤)}
    [ModObj (Gm k) (Over.mk (σ ≫ ps))] (hσ : IsCobordantBlowup ps K d σ s)
    {Tn Zo E : Over (Spec (.of k))} [MonObj Tn]
    {act : ModObj Tn (Over.mk ps)}
    {act' : ModObj (Tn ⊗ Gm k) (Over.mk (σ ≫ ps))}
    (smul_comp_σ : act'.smul.left ≫ σ = ((fst Tn (Gm k) ⊗ₘ Over.homMk σ) ≫ act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd Tn (Gm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ ps))).left.appTop s)
    (δ : E ⟶ Tn) (h : Zo ⟶ Over.mk ps) (h' : Zo ⟶ Over.mk (σ ≫ ps))
    (comp_σ : h' ≫ Over.homMk (U := Over.mk (σ ≫ ps)) (V := Over.mk ps) σ = h)
    (appTop_s : h'.left.appTop s = 1)
    (v : ((Zo ⊗ E) ⊗ Gm k).left ⟶ X')
    (hv_σ : v ≫ σ = (fst (Zo ⊗ E) (Gm k)).left ≫
      (lift (snd Zo E ≫ δ) (fst Zo E ≫ h) ≫ act.smul).left)
    (hv_s : v.appTop s = (snd (Zo ⊗ E) (Gm k)).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) :
    ((α_ Zo E (Gm k)).inv).left ≫ v =
      (lift (snd Zo (E ⊗ Gm k) ≫ (δ ⊗ₘ 𝟙 (Gm k))) (fst Zo (E ⊗ Gm k) ≫ h') ≫
        act'.smul).left := by
  have hlift : (α_ Zo E (Gm k)).inv ≫ fst (Zo ⊗ E) (Gm k) ≫
      lift (snd Zo E ≫ δ) (fst Zo E ≫ h) =
      lift (snd Zo (E ⊗ Gm k) ≫ (δ ⊗ₘ 𝟙 (Gm k))) (fst Zo (E ⊗ Gm k) ≫ h') ≫
        (fst Tn (Gm k) ⊗ₘ Over.homMk (U := Over.mk (σ ≫ ps)) (V := Over.mk ps) σ) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [comp_σ]
  have hs2 : (((α_ Zo E (Gm k)).inv).left ≫ v).appTop s =
      (snd Zo (E ⊗ Gm k) ≫ snd E (Gm k)).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) := by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hv_s]
    have : (α_ Zo E (Gm k)).inv ≫ snd (Zo ⊗ E) (Gm k) = snd Zo (E ⊗ Gm k) ≫ snd E (Gm k) := by
      simp
    rw [← this]
    rfl
  refine hom_ext_of_isUnit hσ ?_ ?_ ?_
  · calc (((α_ Zo E (Gm k)).inv).left ≫ v) ≫ σ =
          ((α_ Zo E (Gm k)).inv ≫ fst (Zo ⊗ E) (Gm k) ≫
            lift (snd Zo E ≫ δ) (fst Zo E ≫ h) ≫ act.smul).left := by
          rw [Category.assoc, hv_σ]; simp
      _ = (lift (snd Zo (E ⊗ Gm k) ≫ (δ ⊗ₘ 𝟙 (Gm k))) (fst Zo (E ⊗ Gm k) ≫ h') ≫
            (fst Tn (Gm k) ⊗ₘ Over.homMk (U := Over.mk (σ ≫ ps)) (V := Over.mk ps) σ) ≫
              act.smul).left := by
          have h3 := congrArg (· ≫ act.smul) hlift
          simp only [Category.assoc] at h3 ⊢
          exact congrArg Over.Hom.left h3
      _ = (lift (snd Zo (E ⊗ Gm k) ≫ (δ ⊗ₘ 𝟙 (Gm k))) (fst Zo (E ⊗ Gm k) ≫ h') ≫
            act'.smul).left ≫ σ := by
          have h2 := smul_comp_σ
          simp only [Over.comp_left] at h2 ⊢
          rw [Category.assoc, h2]
  · rw [hs2, act_appTop_s smul_s]
    have e1 : lift (snd Zo (E ⊗ Gm k) ≫ (δ ⊗ₘ 𝟙 (Gm k))) (fst Zo (E ⊗ Gm k) ≫ h') ≫
        fst (Tn ⊗ Gm k) (Over.mk (σ ≫ ps)) ≫ snd Tn (Gm k) =
        snd Zo (E ⊗ Gm k) ≫ snd E (Gm k) := by simp
    have e2 : lift (snd Zo (E ⊗ Gm k) ≫ (δ ⊗ₘ 𝟙 (Gm k))) (fst Zo (E ⊗ Gm k) ≫ h') ≫
        snd (Tn ⊗ Gm k) (Over.mk (σ ≫ ps)) = fst Zo (E ⊗ Gm k) ≫ h' := by simp
    have e3 : (fst Zo (E ⊗ Gm k) ≫ h').left.appTop s = 1 := by
      show (fst Zo (E ⊗ Gm k)).left.appTop (h'.left.appTop s) = 1
      rw [appTop_s, map_one]
    rw [e1, e2, e3, mul_one]
  · rw [hs2]
    exact isUnit_tauInv (snd Zo (E ⊗ Gm k) ≫ snd E (Gm k)).left

private theorem radical_radical {X : Scheme.{u}} (J : X.IdealSheafData) :
    J.radical.radical = J.radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical),
    Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.vanishingIdeal_support]

private theorem comap_boundary_aux {k : Type u} [Field k] {X X' P P' W₀ Z : Scheme.{u}}
    (D'' : X'.IdealSheafData) (DX : X.IdealSheafData) (DZ : Z.IdealSheafData) (σ : X' ⟶ X)
    (A : Over (Spec (.of k))) (q : P ⟶ X) (α0 : A.left ≅ P) (πZ : A.left ⟶ Z)
    (hcb : (DX.comap q).radical.comap α0.hom = DZ.comap πZ)
    (a : W₀ ≅ (A ⊗ Gm k).left) (πZ' : W₀ ⟶ Z)
    (hπ : πZ' = a.hom ≫ (fst A (Gm k)).left ≫ πZ)
    (v : (A ⊗ Gm k).left ⟶ X') (hvσ : v ≫ σ = (fst A (Gm k)).left ≫ α0.hom ≫ q)
    (hv3 : (D''.comap v).radical = (DX.comap (v ≫ σ)).radical)
    (β : W₀ ≅ P') (q' : P' ⟶ X') (hβ : β.hom ≫ q' = a.hom ≫ v) :
    (D''.comap q').radical.comap β.hom = DZ.comap πZ' := by
  set R := (DX.comap q).radical with hR
  have hRR : R.radical = R := radical_radical _
  have hI0 : (R.comap α0.hom).radical = R.comap α0.hom := by
    rw [← radical_comap_of_isOpenImmersion, hRR]
  have hI1 := comap_fst_radical A _ hI0
  have hI2 : (((R.comap α0.hom).comap (fst A (Gm k)).left).comap a.hom).radical =
      ((R.comap α0.hom).comap (fst A (Gm k)).left).comap a.hom := by
    rw [← radical_comap_of_isOpenImmersion, hI1]
  have hFq : a.hom ≫ v ≫ σ = (a.hom ≫ (fst A (Gm k)).left ≫ α0.hom) ≫ q := by
    rw [hvσ]; simp only [Category.assoc]
  calc (D''.comap q').radical.comap β.hom
      = ((D''.comap q').comap β.hom).radical := radical_comap_of_isOpenImmersion _ _
    _ = (D''.comap (a.hom ≫ v)).radical := by rw [← Scheme.IdealSheafData.comap_comp, hβ]
    _ = ((D''.comap v).comap a.hom).radical := by rw [Scheme.IdealSheafData.comap_comp]
    _ = ((D''.comap v).radical.comap a.hom).radical := (radical_comap_radical _ _).symm
    _ = ((DX.comap (v ≫ σ)).radical.comap a.hom).radical := by rw [hv3]
    _ = ((DX.comap (v ≫ σ)).comap a.hom).radical := radical_comap_radical _ _
    _ = (DX.comap (a.hom ≫ v ≫ σ)).radical := by rw [← Scheme.IdealSheafData.comap_comp]
    _ = (DX.comap ((a.hom ≫ (fst A (Gm k)).left ≫ α0.hom) ≫ q)).radical := by rw [hFq]
    _ = ((DX.comap q).comap (a.hom ≫ (fst A (Gm k)).left ≫ α0.hom)).radical := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = (R.comap (a.hom ≫ (fst A (Gm k)).left ≫ α0.hom)).radical := by
        rw [hR, radical_comap_radical]
    _ = DZ.comap πZ' := by
        simp only [Scheme.IdealSheafData.comap_comp] at hI2 ⊢
        rw [hI2, hπ, hcb]
        simp only [Scheme.IdealSheafData.comap_comp]

private lemma isPullback_comp_iso {C : Type*} [Category C] {P P' X Y Z : C} {a : P ⟶ X}
    {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (e : P' ≅ P) :
    IsPullback (e.hom ≫ a) (e.hom ≫ b) f g :=
  h.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- At a deleted index, where `K` pulls back to the unit ideal along `h`, a comparison with
`e` free factors extends to the next stage with `e + 1` free factors. -/
private theorem nonempty_snoc_delete
    {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s₀}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {h : Z ⟶ X} {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    {hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g}
    {e : ℕ}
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
    (c : CobordantSequence.PullbackComparison g S S' h hP e)
    (comap_eq_top : K.comap h = ⊤) (h' : Z ⟶ X') (comp_σ : h' ≫ σ = h)
    (appTop_s : h'.appTop s = 1)
    {P' : Scheme.{u}} {q' : P' ⟶ X'} {p' : P' ⟶ Y}
    (hP' : IsPullback q' p'
      (σ ≫ CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g) :
    Nonempty (CobordantSequence.PullbackComparison g
      (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
        smul_comp_σ smul_s hX' hact')
      S' h' hP' (e + 1)) := by
  obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
  have hd : 0 < d := hK.pos
  have hKq : K.comap q = ⊤ := by
    have h1 := c.comap_comap_eq_of_comap_smul_eq K comap_K
    rw [comap_eq_top, Scheme.IdealSheafData.comap_top] at h1
    calc K.comap q = ((K.comap q).comap c.α.hom).comap c.α.inv := by
          rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
            Scheme.IdealSheafData.comap_id]
      _ = ⊤ := by rw [h1, Scheme.IdealSheafData.comap_top]
  have hKu : K.comap (c.α.hom ≫ q) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp, hKq, Scheme.IdealSheafData.comap_top]
  have hu : (c.α.hom ≫ q) ≫ (fX ≫ sB) =
      (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X).hom := by
    rw [c.hom_comp_q]; exact Over.w _
  obtain ⟨v, hv1, hv2, hv3⟩ := exists_isPullback_blowup (ps := fX ≫ sB) hσ hd DX
    (A := Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) (c.α.hom ≫ q) hu hKu
  set cS := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S with hcS
  have hP2 : IsPullback (c.α.hom ≫ q) (c.α.hom ≫ p) cS g :=
    hP.of_iso c.α.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  have Hsq := hv1.paste_vert hP2
  have Hsq' : IsPullback (((α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).inv).left ≫ v)
      (((α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).inv).left ≫
        (fst (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) (Gm k)).left ≫ c.α.hom ≫ p)
      (σ ≫ cS) g :=
    isPullback_comp_iso Hsq
      ((Over.forget _).mapIso (α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).symm)
  obtain ⟨α', hα'q, hα'p⟩ : ∃ α' : (Over.mk (fZ ≫ sB) ⊗ ((Tor k e).X ⊗ Gm k)).left ≅ P',
      α'.hom ≫ q' = ((α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).inv).left ≫ v ∧
      α'.hom ≫ p' = ((α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).inv).left ≫
        (fst (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) (Gm k)).left ≫ c.α.hom ≫ p :=
    ⟨Hsq'.isoIsPullback X' Y hP', Hsq'.isoIsPullback_hom_fst _ _ hP',
      Hsq'.isoIsPullback_hom_snd _ _ hP'⟩
  have he : (α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).inv ≫
      fst (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) (Gm k) ≫ fst (Over.mk (fZ ≫ sB)) (Tor k e).X =
      fst (Over.mk (fZ ≫ sB)) ((Tor k e).X ⊗ Gm k) := by simp
  have he' : (((α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).inv).left ≫
      (fst (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) (Gm k)).left) ≫
      (fst (Over.mk (fZ ≫ sB)) (Tor k e).X).left =
      (fst (Over.mk (fZ ≫ sB)) ((Tor k e).X ⊗ Gm k)).left :=
    congrArg Over.Hom.left he
  have he'' : (fst (Over.mk (fZ ≫ sB)) ((Tor k e).X ⊗ Gm k)).left =
      ((Over.forget _).mapIso (α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).symm).hom ≫
        (fst (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) (Gm k)).left ≫
          (fst (Over.mk (fZ ≫ sB)) (Tor k e).X).left := by
    rw [← he']; simp only [Category.assoc]; rfl
  have hcomp_σ : Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk ((σ ≫ fX) ≫ sB)) h'
      (by simp [← c.comp_fX, ← comp_σ]) ≫
        Over.homMk (U := Over.mk ((σ ≫ fX) ≫ sB)) (V := Over.mk (fX ≫ sB)) σ (by simp) =
      Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h
        (by simp [← c.comp_fX]) :=
    Over.OverMorphism.ext (by simpa using comp_σ)
  refine ⟨{
    comp_fX := by rw [← Category.assoc, comp_σ]; exact c.comp_fX
    κ := (lift c.κ (toUnit _ ≫ MonObj.one) : (Tor k m).X ⟶ (Tor k n).X ⊗ Gm k)
    δ := (c.δ ⊗ₘ 𝟙 (Gm k) : (Tor k e).X ⊗ Gm k ⟶ (Tor k n).X ⊗ Gm k)
    α := α'
    isMonHom_κ := ?_
    isMonHom_δ := ?_
    isIso_mul := ?_
    smul_comp_h := ?_
    hom_comp_p := ?_
    hom_comp_q := ?_
    comap_boundary := ?_ }⟩
  · haveI := c.isMonHom_κ
    exact (inferInstance : IsMonHom (lift c.κ (toUnit _ ≫ MonObj.one) :
      (Tor k m).X ⟶ (Tor k n).X ⊗ Gm k))
  · haveI := c.isMonHom_δ
    exact (inferInstance : IsMonHom (c.δ ⊗ₘ 𝟙 (Gm k) :
      (Tor k e).X ⊗ Gm k ⟶ (Tor k n).X ⊗ Gm k))
  · exact (isIso_tensorHom_mul_tensorObj_of_isIso c.κ c.δ c.isIso_mul).2
  · exact smul_comp_h_aux (ps := fX ≫ sB) hσ smul_comp_σ smul_s c.κ _ c.smul_comp_h _
      hcomp_σ appTop_s
  · rw [hα'p, c.hom_comp_p]
    simp only [← Category.assoc]
    rw [he']
    rfl
  · rw [hα'q]
    have hv_σ : v ≫ σ = (fst (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) (Gm k)).left ≫
        (lift (snd (Over.mk (fZ ≫ sB)) (Tor k e).X ≫ c.δ)
          (fst (Over.mk (fZ ≫ sB)) (Tor k e).X ≫ Over.homMk (U := Over.mk (fZ ≫ sB))
            (V := Over.mk (fX ≫ sB)) h (by simp [← c.comp_fX])) ≫ act.smul).left := by
      rw [hv1.w, c.hom_comp_q]
    exact hom_comp_q_aux (ps := fX ≫ sB) hσ smul_comp_σ smul_s c.δ _ _ hcomp_σ appTop_s v
      hv_σ hv2
  · exact comap_boundary_aux (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {s})).radical DX DZ σ (Over.mk (fZ ≫ sB) ⊗ (Tor k e).X) q c.α
      (fst (Over.mk (fZ ≫ sB)) (Tor k e).X).left c.comap_boundary
      ((Over.forget _).mapIso (α_ (Over.mk (fZ ≫ sB)) (Tor k e).X (Gm k)).symm)
      (fst (Over.mk (fZ ≫ sB)) ((Tor k e).X ⊗ Gm k)).left (he'' ) v hv1.w hv3 α' q' hα'q

private theorem nil_isIso_mul {C : Type*} [Category C] [CartesianMonoidalCategory C] :
    IsIso ((𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ MonObj.mul (X := 𝟙_ C)) := by
  rw [id_tensorHom_id, Category.id_comp]
  show IsIso (λ_ (𝟙_ C)).hom
  infer_instance

private theorem nil_smul_comp {C : Type*} [Category C] [CartesianMonoidalCategory C] {Z X : C}
    (hO : Z ⟶ X) :
    (ModObj.instTensorUnit (C := C) Z).smul ≫ hO =
      (𝟙 (𝟙_ C) ⊗ₘ hO) ≫ (ModObj.instTensorUnit (C := C) X).smul := by
  show (λ_ Z).hom ≫ hO = (𝟙 (𝟙_ C) ⊗ₘ hO) ≫ (λ_ X).hom
  simp

private theorem nil_lift_smul {C : Type*} [Category C] [CartesianMonoidalCategory C] {Z X : C}
    (hO : Z ⟶ X) :
    lift (snd Z (𝟙_ C) ≫ 𝟙 (𝟙_ C)) (fst Z (𝟙_ C) ≫ hO) ≫
      (ModObj.instTensorUnit (C := C) X).smul = fst Z (𝟙_ C) ≫ hO := by
  show _ ≫ (λ_ X).hom = _
  simp

private theorem lift_one_smul_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T E Z X : C} [MonObj T] [MonObj E] (act : ModObj T X) (δ : E ⟶ T) [IsMonHom δ]
    (hO : Z ⟶ X) :
    lift (𝟙 Z) (toUnit Z ≫ MonObj.one) ≫ lift (snd Z E ≫ δ) (fst Z E ≫ hO) ≫ act.smul = hO := by
  have h1 : lift (𝟙 Z) (toUnit Z ≫ MonObj.one) ≫ lift (snd Z E ≫ δ) (fst Z E ≫ hO) =
      hO ≫ lift (toUnit X ≫ MonObj.one) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 : lift (toUnit X ≫ MonObj.one (X := T)) (𝟙 X) ≫ act.smul = 𝟙 X := by
    have : (MonObj.one (X := T) ▷ X) ≫ act.smul = (λ_ X).hom := ModObj.one_smul (M := T) (X := X)
    have h3 : lift (toUnit X ≫ MonObj.one (X := T)) (𝟙 X) = (λ_ X).inv ≫ (MonObj.one ▷ X) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h3, Category.assoc, this]; simp
  rw [← Category.assoc, h1, Category.assoc, h2, Category.comp_id]

/-- Along the reduced pullback there is a comparison with `e` free factors at every stage, `e` the
number of deleted indices. -/
private theorem exists_comparison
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
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    ∃ e : ℕ, m + e = n ∧ ∀ {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
      (hP : IsPullback q p
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g),
      Nonempty (CobordantSequence.PullbackComparison g S S' h hP e) := by
  induction H with
  | nil hW hY =>
    refine ⟨0, rfl, fun {P q p} hP => ?_⟩
    have hP' : IsPullback q p (𝟙 W) g := hP
    haveI : IsIso p := hP'.isIso_snd_of_isIso
    have hqp : q = p ≫ g := by simpa using hP'.w
    obtain ⟨α, hα⟩ : ∃ α : (Over.mk ((g ≫ f) ≫ sB) ⊗ 𝟙_ (Over (Spec (.of k)))).left ≅ P,
        α = ((Over.forget _).mapIso (ρ_ (Over.mk ((g ≫ f) ≫ sB)))) ≪≫ (asIso p).symm :=
      ⟨_, rfl⟩
    have hαp : α.hom ≫ p = (fst (Over.mk ((g ≫ f) ≫ sB)) (𝟙_ (Over (Spec (.of k))))).left := by
      rw [hα]
      simp [rightUnitor_hom]
    have hαq : α.hom ≫ q =
        (fst (Over.mk ((g ≫ f) ≫ sB)) (𝟙_ (Over (Spec (.of k))))).left ≫ g := by
      rw [hqp, ← Category.assoc, hαp]
    haveI : IsIso (fst (Over.mk ((g ≫ f) ≫ sB)) (𝟙_ (Over (Spec (.of k))))).left := by
      rw [← hαp]; infer_instance
    refine ⟨{
      comp_fX := rfl
      κ := 𝟙 _
      δ := 𝟙 _
      α := α
      isMonHom_κ := inferInstance
      isMonHom_δ := inferInstance
      isIso_mul := ?_
      smul_comp_h := ?_
      hom_comp_p := ?_
      hom_comp_q := ?_
      comap_boundary := ?_ }⟩
    · exact nil_isIso_mul
    · exact nil_smul_comp _
    · exact hαp.trans (Category.comp_id _).symm
    · rw [hαq]
      have := nil_lift_smul (X := Over.mk (f ≫ sB)) (Z := Over.mk ((g ≫ f) ≫ sB))
        (Over.homMk g (by simp))
      exact (congrArg Over.Hom.left this).symm.trans (by simp)
    · calc (DW.comap q).radical.comap α.hom = ((DW.comap q).comap α.hom).radical :=
            radical_comap_of_isOpenImmersion _ _
        _ = (DW.comap (α.hom ≫ q)).radical := by rw [Scheme.IdealSheafData.comap_comp]
        _ = ((DW.comap g).comap (fst (Over.mk ((g ≫ f) ≫ sB))
              (𝟙_ (Over (Spec (.of k))))).left).radical := by
            rw [hαq, Scheme.IdealSheafData.comap_comp]
        _ = _ := (radical_comap_of_isOpenImmersion _ _).symm
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    obtain ⟨e, hme, hc⟩ := ih
    refine ⟨e, by omega, fun {P' q' p'} hP' => ?_⟩
    obtain ⟨c⟩ := hc (IsPullback.of_hasPullback _ _)
    exact CobordantSequence.PullbackComparison.nonempty_snoc_snoc c K d hK comap_K
      comap_weightedSectionIdeal σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK'
      comap_K' comap_weightedSectionIdeal' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s'
      hZ' hactZ' h' comp_σ appTop_s q' p' hP'
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    obtain ⟨e, hme, hc⟩ := ih
    refine ⟨e + 1, by omega, fun {P' q' p'} hP' => ?_⟩
    obtain ⟨c⟩ := hc (IsPullback.of_hasPullback _ _)
    exact nonempty_snoc_delete c comap_eq_top h' comp_σ appTop_s hP'

/-- **Reduced and full pullbacks along smooth morphisms.** Let `S` be a cobordant sequence of
length `n` on `(W, D_W, f)` ending at `X = W_n` with labels `l`, `g : Y ⟶ W` smooth, and
`IsReducedPullback g S l S' l' h` its reduced pullback, a sequence `S'` of length `m` on
`(Y, g⁻¹(D_W)_red, g ≫ f)` ending at `Z = Y^{(n)}` with `h : Z ⟶ X`. Let `P` be a fibre product
`Y ×_W X` with projections `q : P ⟶ X`, `p : P ⟶ Y`. Then `h` lies over `B`, `n = m + e` with
`e` the number of deleted indices, and there are monoid morphisms `κ : T_m ⟶ T_n`, `δ : 𝔾ₘ^e ⟶ T_n`
with `(t, u) ↦ κ(t) δ(u)` an isomorphism `T_m × 𝔾ₘ^e ≅ T_n`, `h` is `κ`-equivariant, and an
isomorphism `α : Z × 𝔾ₘ^e ≅ P` over `Y` with `q (α (z, u)) = δ(u) · h(z)`, `q (α (z, 1)) = h(z)`,
`α⁻¹(D_P) = pr₁⁻¹(D_Z)` for `D_P = q⁻¹(D_X)_red`, and `α^*(K 𝒪_P) = pr₁^*(K 𝒪_Z)` for every
`T_n`-stable ideal `K` on `X`. -/
@[mmp "lem_tzn1_al_full_pullback"]
public theorem CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth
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
    {P : Scheme.{u}} (q : P ⟶ X) (p : P ⟶ Y)
    (hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g) :
    let πZ : Z ⟶ Y := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
      (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S'
    let Tor : ℕ → Mon (Over (Spec (.of k))) := fun j ↦
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j
    let Zo : Over (Spec (.of k)) := Over.mk (fZ ≫ sB)
    ∃ (hfZ : h ≫ fX = fZ),
    let hO : Zo ⟶ Over.mk (fX ≫ sB) := Over.homMk h (by simp [Zo, ← hfZ])
    ∃ (e : ℕ) (_ : m + e = n) (κ : (Tor m).X ⟶ (Tor n).X) (δ : (Tor e).X ⟶ (Tor n).X)
      (α : (Zo ⊗ (Tor e).X).left ≅ P),
      IsMonHom κ ∧ IsMonHom δ ∧ IsIso ((κ ⊗ₘ δ) ≫ MonObj.mul) ∧
      actZ.smul ≫ hO = (κ ⊗ₘ hO) ≫ act.smul ∧
      α.hom ≫ p = (fst Zo (Tor e).X).left ≫ πZ ∧
      α.hom ≫ q =
        (lift (snd Zo (Tor e).X ≫ δ) (fst Zo (Tor e).X ≫ hO) ≫ act.smul).left ∧
      (lift (𝟙 Zo) (toUnit Zo ≫ MonObj.one) : Zo ⟶ Zo ⊗ (Tor e).X).left ≫ α.hom ≫ q = h ∧
      (DX.comap q).radical.comap α.hom = DZ.comap (fst Zo (Tor e).X).left ∧
      ∀ K : X.IdealSheafData,
        K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left →
          (K.comap q).comap α.hom = (K.comap h).comap (fst Zo (Tor e).X).left := by
  obtain ⟨e, hme, hc⟩ := exists_comparison H
  obtain ⟨c⟩ := hc hP
  intro πZ Tor Zo
  refine ⟨c.comp_fX, e, hme, c.κ, c.δ, c.α, c.isMonHom_κ, c.isMonHom_δ, c.isIso_mul,
    c.smul_comp_h, c.hom_comp_p, c.hom_comp_q, ?_, c.comap_boundary,
    fun K hK => c.comap_comap_eq_of_comap_smul_eq K hK⟩
  haveI := c.isMonHom_δ
  rw [c.hom_comp_q, ← Over.comp_left]
  exact congrArg Over.Hom.left (lift_one_smul_aux act c.δ _)

end MMP

end
