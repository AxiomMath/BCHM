module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.RingTheory.MonoidAlgebra.MonomialIdeal
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftUnique
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.IdealSheafComapNeBot
public import MMP.AlgebraicGeometry.IdealSheafCosupportNonempty
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents
public import MMP.AlgebraicGeometry.Resolution.Blowup.CoherentIdealBlowup
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Lifting toroidal chart maps to normalized blow-ups

Let `f : X → B` be a dominant morphism from a normal variety to a smooth variety `B` with a
reduced snc divisor `D_B = ∑_{i ∈ I} D_i`, let `A ⊆ ℕ^I` be finite and nonempty, let
`π_B : B_A → B` and `π_X : X_A → X` be the normalized blow-ups of the monomial ideal `𝓘_A` of `A`
and of `f⁻¹𝓘_A · 𝒪_X`, and let `f_A : X_A → B_A` satisfy `π_B ∘ f_A = f ∘ π_X`. Fix a toroidal
chart of `f` with snc chart `(q, b', z, i)` with `k` coordinates, data `(N, σ, φ)`,
`p : W → X ×_B V` and `c : W → X_σ ×_{𝔸^k} V`, and put `g = pr_X ∘ p`, `h = pr_{X_σ} ∘ c`,
`ι : ℤ^k → ℤ^I`, `e_j ↦ e_{i(j)}`, `A' = ι^*A`. Let `I_{φ^*A'}` be the monomial ideal sheaf
of `φ^*A'` on the toric variety `X_σ`, let `π : (X_σ)_{I_{φ^*A'}} → X_σ` be its normalized
blow-up, and let `Φ : (X_σ)_{I_{φ^*A'}} ×_{X_σ} W ≅ X_A ×_X W` be an isomorphism over `W`.

Let `σ'' ⊆ σ` be a cone with an open immersion `j : X_{σ''} → (X_σ)_{I_{φ^*A'}}` such that
`π ∘ j` is the toric morphism `X_{id_N} : X_{σ''} → X_σ`, let `τ' ⊆ ℝ^k_{≥0}` be a cone with
`φ_ℝ(σ'') ⊆ τ'`, `V'' = X_{τ'} ×_{𝔸^k} V` with projection `y : V'' → X_{τ'}`, and
`Q : V'' → B_A` étale with `π_B ∘ Q = q ∘ pr_V`. Let `W_A = X_{σ''} ×_{X_σ} W` and
`α = pr_{X_A} ∘ Φ ∘ (j × id_W) : W_A → X_A`. Then there is an étale morphism
`C : W_A → X_{σ''} ×_{X_{τ'}} V''` over `X_{σ''}` with `f_A ∘ α = Q ∘ pr_{V''} ∘ C`, and
`(α, pr_{V''} ∘ C) : W_A → X_A ×_{B_A} V''` is étale.

## Main results

* `ToroidalChart.exists_etale_lift_of_normalizedBlowUp`: the lift `C` of the chart map to `W_A`
  exists, with `f_A ∘ α = Q ∘ pr_{V''} ∘ C` and `(α, pr_{V''} ∘ C)` étale.

## Implementation notes

* The components `D_i` are indexed by `I = D_B.support`, `𝓘_A` is
  `monomialIdealSheaf Subtype.val A`, `f⁻¹𝓘_A · 𝒪_X` is `Scheme.IdealSheafData.comap`, and
  `ι^*a = ∑_j a_{i(j)} e_j^*`. The monomial ideal sheaf `I_{φ^*A'}` on `X_σ` is
  `Scheme.IdealSheafData.ofIdealTop` of the image of `monomialIdeal` of `φ^*A'`, where
  `φ^* = φ.dualMap`. The arguments `hI`, `hIX` and `hIσ` are the finiteness conditions under
  which the three normalized blow-ups `normalizedBlowUp` are formed.
* `X_{id_N}` and `X_φ` are `toricMorphism`; the inclusion `σ'' ⊆ σ` needed to form `X_{id_N}` is
  the hypothesis `hσσ`, and `τ' ⊆ ℝ^k_{≥0}` is the hypothesis `hτ'` needed to form the toric
  morphism `X_{τ'} → X_{ℝ^k_{≥0}}`, which is followed by the identification `X_{ℝ^k_{≥0}} ≅ 𝔸^k`
  by the coordinates `χ^{e_j^*}`.
* Neither the membership of `σ''` in the fan of `π` nor the rational polyhedrality of `σ''` and
  `τ'` is needed, and neither is assumed; only `σ'' ⊆ σ`, `τ' ⊆ ℝ^k_{≥0}` and `φ_ℝ(σ'') ⊆ τ'`
  enter.
* The fibre products `W_A = X_{σ''} ×_{X_σ} W` and `V'' = X_{τ'} ×_{𝔸^k} V` are arbitrary
  pullback squares (`CategoryTheory.IsPullback`) with projections `pA`, `pW` and `y`, `prV`; the
  remaining fibre products are Mathlib's `CategoryTheory.Limits.pullback`. The morphism `α` is
  the argument `α` with its defining equation `hα`, `j × id_W` being `pullback.lift`.
* The conclusion `(α, pr_{V''} ∘ C)` étale is stated as the existence of an étale
  `P : W_A ⟶ X_A ×_{B_A} V''` with projections `α` and `pr_{V''} ∘ C`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

attribute [local instance] ToroidalChart.addCommGroup

section Aux

private theorem toricMorphism_id_comp_aux {k : Type*} [CommRing k] {N : Type} [AddCommGroup N]
    {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ)) {τ σ : Set (ℝ ⊗[ℤ] N)}
    {σ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))}
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ)
    (h2 : Set.MapsTo (φ.baseChange ℝ) σ σ') (h3 : Set.MapsTo (φ.baseChange ℝ) τ σ') :
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)) LinearMap.id LinearMap.id
      (fun _ _ => rfl) h1 ≫
      toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
        φ φ.dualMap (fun _ _ => rfl) h2 =
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
      φ φ.dualMap (fun _ _ => rfl) h3 := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

private theorem toricMorphism_comp_id_aux {k : Type*} [CommRing k] {N : Type} [AddCommGroup N]
    {n : ℕ} (φ : N →ₗ[ℤ] (Fin n → ℤ)) {σ : Set (ℝ ⊗[ℤ] N)}
    {τ σ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))}
    (h1 : Set.MapsTo (φ.baseChange ℝ) σ τ)
    (h2 : Set.MapsTo ((LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)).baseChange ℝ) τ σ')
    (h3 : Set.MapsTo (φ.baseChange ℝ) σ σ') :
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
      φ φ.dualMap (fun _ _ => rfl) h1 ≫
      toricMorphism k ℝ
        (p := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
        (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
        LinearMap.id LinearMap.id (fun _ _ => rfl) h2 =
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)))
      φ φ.dualMap (fun _ _ => rfl) h3 := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

/-- Base change of an étale morphism along a commutative square of fibre products: if
`V'' = X_τ ×_A V` and `W_A = X_σ'' ×_{X_σ} W` with `c : W → X_σ ×_A V` étale, then
`W_A → X_σ'' ×_{X_τ} V''` is étale. -/
private theorem exists_etale_lift_pullback {Xs' Xs Xt A V V'' W WA : Scheme.{u}}
    (ιs : Xs' ⟶ Xs) (φ'' : Xs' ⟶ Xt) (ε : Xt ⟶ A) (φs : Xs ⟶ A) (hcomm : ιs ≫ φs = φ'' ≫ ε)
    (ζ : V ⟶ A) (y : V'' ⟶ Xt) (prV : V'' ⟶ V) (hV : IsPullback y prV ε ζ)
    (c : W ⟶ pullback φs ζ) [Etale c] (pA : WA ⟶ Xs') (pW : WA ⟶ W)
    (hWA : IsPullback pA pW ιs (c ≫ pullback.fst _ _)) :
    ∃ (C : WA ⟶ pullback φ'' y) (θ : WA ⟶ V''), Etale C ∧ C ≫ pullback.fst _ _ = pA ∧
      C ≫ pullback.snd _ _ = θ ∧ θ ≫ prV = pW ≫ c ≫ pullback.snd _ _ := by
  have hw : (pA ≫ φ'') ≫ ε = (pW ≫ c ≫ pullback.snd _ _) ≫ ζ := by
    rw [Category.assoc, ← hcomm, ← Category.assoc, hWA.w]
    simp [pullback.condition]
  let v : WA ⟶ V'' := hV.lift (pA ≫ φ'') (pW ≫ c ≫ pullback.snd _ _) hw
  have hv1 : v ≫ y = pA ≫ φ'' := hV.lift_fst _ _ _
  have hv2 : v ≫ prV = pW ≫ c ≫ pullback.snd _ _ := hV.lift_snd _ _ _
  let C : WA ⟶ pullback φ'' y := pullback.lift pA v hv1.symm
  have hC1 : C ≫ pullback.fst _ _ = pA := pullback.lift_fst _ _ _
  have hC2 : C ≫ pullback.snd _ _ = v := pullback.lift_snd _ _ _
  let e : pullback φ'' y ⟶ pullback φs ζ :=
    pullback.lift (pullback.fst _ _ ≫ ιs) (pullback.snd _ _ ≫ prV) (by
      rw [Category.assoc, hcomm, ← Category.assoc, pullback.condition, Category.assoc, hV.w,
        Category.assoc])
  have he1 : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ιs := pullback.lift_fst _ _ _
  have he2 : e ≫ pullback.snd _ _ = pullback.snd _ _ ≫ prV := pullback.lift_snd _ _ _
  have hout0 : IsPullback (pullback.snd φ'' y ≫ prV) (pullback.fst φ'' y) ζ (φ'' ≫ ε) :=
    (IsPullback.of_hasPullback φ'' y).flip.paste_horiz hV.flip
  have hout : IsPullback (e ≫ pullback.snd φs ζ) (pullback.fst φ'' y) ζ (ιs ≫ φs) := by
    rw [he2, hcomm]; exact hout0
  have hR : IsPullback (pullback.fst φ'' y) e ιs (pullback.fst φs ζ) :=
    (IsPullback.of_right hout he1.symm.symm (IsPullback.of_hasPullback φs ζ).flip).flip
  have hw2 : C ≫ e = pW ≫ c := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, he1, ← Category.assoc, hC1, Category.assoc, hWA.w]
    · rw [Category.assoc, he2, ← Category.assoc, hC2, hv2, Category.assoc]
  have hL : IsPullback C pW e c := by
    refine IsPullback.of_right (h₁₁ := C) (h₁₂ := pullback.fst φ'' y) ?_ hw2 hR
    rw [hC1]; exact hWA
  exact ⟨C, v, MorphismProperty.of_isPullback hL.flip ‹Etale c›, hC1, hC2, hv2⟩

private theorem etale_lift_comp_iso_fst {S'' S Yn XA X W WA : Scheme.{u}}
    (π : Yn ⟶ S) (πX : XA ⟶ X) (g : W ⟶ X) [Etale g] (j : S'' ⟶ Yn) [IsOpenImmersion j]
    (ιs : S'' ⟶ S) (hj : j ≫ π = ιs) (c1 : W ⟶ S) (pA : WA ⟶ S'') (pW : WA ⟶ W)
    (hWA : IsPullback pA pW ιs c1) (Φ : pullback π c1 ≅ pullback πX g)
    (hΦ : Φ.hom ≫ pullback.snd _ _ = pullback.snd _ _) (h : (pA ≫ j) ≫ π = pW ≫ c1)
    (α : WA ⟶ XA)
    (hα : α = pullback.lift (f := π) (g := c1) (pA ≫ j) pW h ≫ Φ.hom ≫ pullback.fst _ _) :
    Etale α ∧ α ≫ πX = pW ≫ g := by
  have hlift : IsPullback (pullback.lift (f := π) (g := c1) (pA ≫ j) pW h) pA
      (pullback.fst π c1) j := by
    refine IsPullback.of_right (h₁₁ := pullback.lift (f := π) (g := c1) (pA ≫ j) pW h)
      (h₁₂ := pullback.snd π c1) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback π c1).flip
    rw [pullback.lift_snd]
    rw [← hj] at hWA
    exact hWA.flip
  haveI : IsOpenImmersion (pullback.lift (f := π) (g := c1) (pA ≫ j) pW h) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hlift.flip ‹_›
  haveI : Etale (pullback.fst πX g) := inferInstance
  subst hα
  refine ⟨inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Φ.hom, hΦ,
    pullback.lift_snd_assoc]

private theorem comm_aux {X Y Z W A : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ W) (c : X ⟶ Z)
    (d : Z ⟶ W) (e : W ⟶ A) (h : a ≫ b = c ≫ d) : a ≫ (b ≫ e) = c ≫ (d ≫ e) := by
  rw [← Category.assoc, h, Category.assoc]

private theorem cond_aux {X B V W WA V'' XA BA : Scheme.{u}} (f : X ⟶ B) (q : V ⟶ B)
    (p : W ⟶ pullback f q) (cs : W ⟶ V) (hcs : cs = p ≫ pullback.snd f q)
    (α : WA ⟶ XA) (pW : WA ⟶ W) {πX : XA ⟶ X}
    (hαπ : α ≫ πX = pW ≫ p ≫ pullback.fst f q) (θ : WA ⟶ V'') (prV : V'' ⟶ V)
    (hθ : θ ≫ prV = pW ≫ cs) (Q : V'' ⟶ BA) (πB : BA ⟶ B) (hQ : Q ≫ πB = prV ≫ q) :
    α ≫ πX ≫ f = θ ≫ Q ≫ πB := by
  rw [← Category.assoc α, hαπ, hQ, ← Category.assoc θ, hθ, hcs]
  simp [pullback.condition]

private theorem comp_eq_of_isOpenMap {X B : Scheme.{u}} [IsNormal B] [IsLocallyNoetherian B]
    [IsNormal X] [IsIntegral X] {f : X ⟶ B} [IsDominant f] (I : B.IdealSheafData) (hI0 : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (hIX : ∀ U : (blowUp (I.comap f)).Opens, IsCompact (SetLike.coe U) →
      (irreducibleComponents U).Finite)
    [IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX)]
    (fA : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)
    {WA V'' : Scheme.{u}} [IsReduced WA]
    (α : WA ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX)
    (hα : IsOpenMap α.base) (θ : WA ⟶ V'')
    (Q : V'' ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)
    (hfA : fA ≫ normalizedBlowUp _ hI = normalizedBlowUp _ hIX ≫ f)
    (hQ : α ≫ normalizedBlowUp _ hIX ≫ f = θ ≫ Q ≫ normalizedBlowUp _ hI) :
    α ≫ fA = θ ≫ Q := by
  have hJ0 : I.comap f ≠ ⊥ := MMP.Scheme.IdealSheafData.comap_ne_bot f I hI0
  refine ext_of_comp_normalizedBlowUp I hI (α ≫ normalizedBlowUp _ hIX ≫ f) ?_ ?_ ?_
  · have hO : Dense (((normalizedBlowUp _ hIX ≫ f) ⁻¹ᵁ I.support.compl : Scheme.Opens _) :
        Set (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX)) := by
      refine IsOpen.dense (((normalizedBlowUp _ hIX ≫ f) ⁻¹ᵁ I.support.compl).isOpen) ?_
      obtain ⟨x, hx⟩ := (MMP.Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top
        (I.comap f) hJ0).1
      have hiso := isIso_normalizedBlowUp_restrict_compl_support (I.comap f) hIX
      let μ := normalizedBlowUp (I.comap f) hIX
      let U : X.Opens := (I.comap f).support.compl
      let q : U.toScheme := ⟨x, hx⟩
      let p := inv (μ ∣_ U) q
      have h1 : (μ ∣_ U) p = q := by
        show (inv (μ ∣_ U) ≫ μ ∣_ U) q = q
        simp
      have h2 : μ ((μ ⁻¹ᵁ U).ι p) = x := by
        calc μ ((μ ⁻¹ᵁ U).ι p) = U.ι ((μ ∣_ U) p) := by
              rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
          _ = x := by rw [h1]; rfl
      refine ⟨(μ ⁻¹ᵁ U).ι p, ?_⟩
      show f (μ ((μ ⁻¹ᵁ U).ι p)) ∈ ((I.support : Set B)ᶜ)
      rw [h2]
      have hx' : x ∉ (I.comap f).support := hx
      rw [Scheme.IdealSheafData.support_comap] at hx'
      exact hx'
    exact hO.preimage hα
  · rw [Category.assoc, hfA]
  · rw [hQ, Category.assoc]

open TopologicalSpace in
private theorem not_mem_bot_closeds_aux {B : Scheme.{u}} {x : B} (hx : x ∈ (⊥ : Closeds B)) :
    False := by
  have : x ∈ ((⊥ : Closeds B) : Set B) := hx
  rw [Closeds.coe_bot] at this
  exact this

private theorem mem_support_pow_aux {B : Scheme.{u}} (J : B.IdealSheafData) (n : ℕ) {x : B}
    (hx : x ∈ (J ^ n).support) : x ∈ J.support := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds_aux hx).elim
  | succ n ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ih hx
    · exact hx

private theorem exists_mem_support_of_mem_support_prod_aux {B : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (J : ι → B.IdealSheafData) {x : B} (hx : x ∈ (∏ i ∈ s, J i).support) :
    ∃ i ∈ s, x ∈ (J i).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, show (1 : B.IdealSheafData) = ⊤ from rfl,
      Scheme.IdealSheafData.support_top] at hx
    exact (not_mem_bot_closeds_aux hx).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul] at hx
    rcases hx with hx | hx
    · exact ⟨a, Finset.mem_insert_self a s, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

/-- The monomial ideal of a nonempty set of exponents is nonzero on an integral scheme. -/
private theorem monomialIdealSheaf_ne_bot_aux {B : Scheme.{u}} [IsIntegral B] {ι : Type*}
    [Fintype ι] (C : ι → Mori.PrimeDivisor B) (A : Finset (ι → ℕ)) (hA : A.Nonempty) :
    monomialIdealSheaf C A ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have hle : (∏ i, (C i).idealSheaf ^ a i) ≤ monomialIdealSheaf C A :=
    Finset.single_le_sum (f := fun a => ∏ i, (C i).idealSheaf ^ a i) (fun _ _ => bot_le) ha
  have h0 : (∏ i, (C i).idealSheaf ^ a i) = ⊥ := le_bot_iff.mp (h ▸ hle)
  have hξ : genericPoint B ∈ ((∏ i, (C i).idealSheaf ^ a i).support : Set B) := by
    rw [h0]
    simp [Scheme.IdealSheafData.support_bot]
  obtain ⟨i, -, hi⟩ := exists_mem_support_of_mem_support_prod_aux Finset.univ
    (fun i => (C i).idealSheaf ^ a i) hξ
  have hi' := mem_support_pow_aux _ _ hi
  have h1 : (genericPoint B) ∈ (C i).support := hi'
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  have h2 : (C i).genericPoint ⤳ genericPoint B := specializes_iff_mem_closure.2 h1
  have h3 : (C i).genericPoint = genericPoint B :=
    (Specializes.antisymm h2 (genericPoint_specializes _)).eq
  have h4 : Order.coheight (genericPoint B) = 0 :=
    Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
  have h5 := (C i).coheight_genericPoint
  rw [h3, h4] at h5
  exact zero_ne_one h5

end Aux

/-- **Lifting the chart maps to the modification.** In the setting of a toroidal chart `c` of a
dominant `f : X ⟶ B` over an snc pair `(B, D_B)`, with normalized blow-ups `π_B : B_A ⟶ B`,
`π_X : X_A ⟶ X` of `𝓘_A`, `f⁻¹𝓘_A · 𝒪_X` and `f_A` over `f`, let
`Φ : (X_σ)_{I_{φ^*A'}} ×_{X_σ} W ≅ X_A ×_X W` be an isomorphism over `W`, `j : X_{σ''} ⟶
(X_σ)_{I_{φ^*A'}}` an open immersion with `π ∘ j = X_{id_N}`, `τ' ⊆ ℝ^k_{≥0}` with
`φ_ℝ(σ'') ⊆ τ'`, `V'' = X_{τ'} ×_{𝔸^k} V` and `Q : V'' ⟶ B_A` étale with `π_B ∘ Q = q ∘ pr_V`.
For `W_A = X_{σ''} ×_{X_σ} W` and `α = pr_{X_A} ∘ Φ ∘ (j × id_W)`, there is an étale
`C : W_A ⟶ X_{σ''} ×_{X_{τ'}} V''` over `X_{σ''}` with `f_A ∘ α = Q ∘ pr_{V''} ∘ C`, such that
`(α, pr_{V''} ∘ C) : W_A ⟶ X_A ×_{B_A} V''` is étale. -/
@[mmp "lem_tsr_ak_upstairs_chart_lift_maps"]
public theorem ToroidalChart.exists_etale_lift_of_normalizedBlowUp
    {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB)
    {f : X ⟶ B} [IsDominant f] (hX : AlgebraicGeometry.IsVariety k (f ≫ sB)) [IsNormal X]
    (A : Finset (DB.support → ℕ)) (hA : A.Nonempty)
    (hI : ∀ U : (blowUp
        (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A)).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (hIX : ∀ U : (blowUp
        ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (fA : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI)
    (hfA : fA ≫ normalizedBlowUp _ hI = normalizedBlowUp _ hIX ≫ f)
    {DX : Divisor X} {x : X} (c : ToroidalChart sB DB f DX x)
    (hIσ : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (c.σ : Set (ℝ ⊗[ℤ] c.N)))))).inv.hom
          (monomialIdeal k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)))
            (c.φ.dualMap '' ((fun a : DB.support → ℕ ↦ ∑ j : Fin c.n,
              (a ⟨(c.i j).1, (c.i j).2.1⟩ : ℤ) • (LinearMap.proj j : (Fin c.n → ℤ) →ₗ[ℤ] ℤ)) ''
              (A : Set (DB.support → ℕ)))))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (Φ : pullback (normalizedBlowUp _ hIσ) (c.c ≫ pullback.fst _ _) ≅
      pullback (normalizedBlowUp _ hIX) (c.p ≫ pullback.fst f c.q))
    (hΦ : Φ.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (σ'' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N))
    (hσσ : Set.MapsTo ((LinearMap.id : c.N →ₗ[ℤ] c.N).baseChange ℝ) (σ'' : Set (ℝ ⊗[ℤ] c.N))
      (c.σ : Set (ℝ ⊗[ℤ] c.N)))
    (j : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (σ'' : Set (ℝ ⊗[ℤ] c.N)) ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIσ) [IsOpenImmersion j]
    (hj : j ≫ normalizedBlowUp _ hIσ = toricMorphism k ℝ (p := LinearMap.id)
      (p' := LinearMap.id) (LinearMap.id : c.N →ₗ[ℤ] c.N) LinearMap.id (fun _ _ => rfl) hσσ)
    (τ' : _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin c.n → ℤ)))
    (hτ' : Set.MapsTo ((LinearMap.id : (Fin c.n → ℤ) →ₗ[ℤ] (Fin c.n → ℤ)).baseChange ℝ)
      (τ' : Set (ℝ ⊗[ℤ] (Fin c.n → ℤ)))
      {u | ∀ j : Fin c.n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (hφτ : Set.MapsTo (c.φ.baseChange ℝ) (σ'' : Set (ℝ ⊗[ℤ] c.N))
      (τ' : Set (ℝ ⊗[ℤ] (Fin c.n → ℤ))))
    {V'' : Scheme.{u}}
    (y : V'' ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin c.n → ℤ))))
    (prV : V'' ⟶ c.V)
    (hV'' : IsPullback y prV
      (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id)
          (LinearMap.id : (Fin c.n → ℤ) →ₗ[ℤ] (Fin c.n → ℤ)) LinearMap.id (fun _ _ => rfl) hτ' ≫
        AffineSpace.homOfVector
          (Spec.map (CommRingCat.ofHom (algebraMap k _)))
          (fun j : ULift.{u} (Fin c.n) =>
            (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              rw [AddMonoidAlgebra.coeff_single]
              refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
              simp only [Finset.coe_singleton, Set.singleton_subset_iff]
              exact fun _ hu => hu j.down⟩))
      (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down))
    (Q : V'' ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) [Etale Q]
    (hQ : Q ≫ normalizedBlowUp _ hI = prV ≫ c.q)
    {WA : Scheme.{u}}
    (pA : WA ⟶ affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (σ'' : Set (ℝ ⊗[ℤ] c.N)))
    (pW : WA ⟶ c.W)
    (hWA : IsPullback pA pW
      (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id)
        (LinearMap.id : c.N →ₗ[ℤ] c.N) LinearMap.id (fun _ _ => rfl) hσσ)
      (c.c ≫ pullback.fst _ _))
    (α : WA ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX)
    (hα : α = pullback.lift (f := normalizedBlowUp _ hIσ) (g := c.c ≫ pullback.fst _ _)
      (pA ≫ j) pW ((Category.assoc pA j _).trans ((congrArg (pA ≫ ·) hj).trans hWA.w)) ≫ Φ.hom ≫ pullback.fst _ _) :
    ∃ C : WA ⟶ pullback (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id)
        c.φ c.φ.dualMap (fun _ _ => rfl) hφτ) y,
      Etale C ∧ C ≫ pullback.fst _ y = pA ∧ α ≫ fA = (C ≫ pullback.snd _ y) ≫ Q ∧
      ∃ P : WA ⟶ pullback fA Q, Etale P ∧ P ≫ pullback.fst fA Q = α ∧
        P ≫ pullback.snd fA Q = C ≫ pullback.snd _ y := by
  haveI := hB.isVariety
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsIntegral B := hB.isVariety.toIsIntegral
  haveI hsmB : Smooth sB := (isSmoothScheme_iff sB).mp hB.isSmoothScheme
  haveI : IsNormal B := isNormal_of_smooth_over_field sB
  haveI := hX
  haveI : IsIntegral X := hX.toIsIntegral
  have hI0 := monomialIdealSheaf_ne_bot_aux
    (Subtype.val : DB.support → Mori.PrimeDivisor B) A hA
  obtain ⟨hXAvar, hXAnormal⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _
    (MMP.Scheme.IdealSheafData.comap_ne_bot f _ hI0) hIX
  haveI := hXAnormal
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX) :=
    hXAvar.toIsIntegral
  haveI := c.etale_p
  haveI := c.etale_c
  haveI := c.isSNCChart.etale
  have h3 : Set.MapsTo (c.φ.baseChange ℝ) (σ'' : Set (ℝ ⊗[ℤ] c.N))
      {u | ∀ j : Fin c.n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} := by
    intro u hu
    have := hτ' (hφτ hu)
    simpa using this
  have htoric := (toricMorphism_id_comp_aux (k := k) c.φ hσσ c.mapsTo h3).trans
    (toricMorphism_comp_id_aux (k := k) c.φ hφτ hτ' h3).symm
  obtain ⟨C, θ, hCet, hC1, hCθ, hθ⟩ := exists_etale_lift_pullback
    (ιs := toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id)
        (LinearMap.id : c.N →ₗ[ℤ] c.N) LinearMap.id (fun _ _ => rfl) hσσ)
    (φ'' := toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id)
        c.φ c.φ.dualMap (fun _ _ => rfl) hφτ)
    (hcomm := by exact comm_aux _ _ _ _ _ htoric)
    _ _ _ y prV hV'' c.c pA pW hWA
  haveI : Etale (c.p ≫ pullback.fst f c.q) := inferInstance
  obtain ⟨hαet, hαπ⟩ := etale_lift_comp_iso_fst
    (normalizedBlowUp _ hIσ) (normalizedBlowUp _ hIX) (c.p ≫ pullback.fst f c.q) j _ hj
    (c.c ≫ pullback.fst _ _) pA pW hWA Φ hΦ _ α hα
  haveI := hαet
  haveI : IsNormal WA := isNormal_of_etale α
  haveI : IsReduced WA := inferInstance
  have hopen : IsOpenMap α.base := Scheme.Hom.isOpenMap α
  have hcond : α ≫ fA = θ ≫ Q :=
    comp_eq_of_isOpenMap (f := f)
      (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A) hI0 hI hIX fA α hopen
      θ Q hfA (cond_aux f c.q c.p (c.c ≫ pullback.snd _ _) c.c_snd α pW hαπ θ prV hθ Q _ hQ)
  refine ⟨C, hCet, hC1, by rw [hCθ]; exact hcond, pullback.lift α θ hcond, ?_,
    pullback.lift_fst _ _ _, by rw [hCθ]; exact pullback.lift_snd _ _ _⟩
  haveI : Etale (pullback.lift α θ hcond ≫ pullback.fst fA Q) := by
    rw [pullback.lift_fst]; exact hαet
  haveI : Etale (pullback.fst fA Q) := inferInstance
  exact Etale.of_comp (f := pullback.lift α θ hcond) (pullback.fst fA Q)

end MMP
