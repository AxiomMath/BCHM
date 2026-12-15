module
public import MMP.Algebra.Monoid.ToricMonoid
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toric.BoundaryComponentsAux

/-!
# Adjoining free coordinates to a fibre product over `𝔸^E` with `𝔸_Q`

Let `B` be a `k`-scheme, `V ⊆ B` an open, `u_e ∈ 𝒪(V)` for `e ∈ E`, giving
`u : V ⟶ 𝔸^E = Spec k[ℕ^E]`, let `Q` be a toric monoid, `θ : ℕ^E → Q` a homomorphism, `ι` a
finite set, `P = Q ⊕ ℕ^ι` and `θ_P : ℕ^E → P` the composite of `θ` with the inclusion
`Q ⊆ P`. Then `P` is a toric monoid, and there is an isomorphism
`β : V ×_{𝔸^E} 𝔸_Q × 𝔸^ι ≅ V ×_{𝔸^E} 𝔸_P` with `pr_V ∘ β = pr_V` and
`β^* χ^{(q, n)} = χ^q ∏_i z_i^{n_i}`, where the `z_i` are the coordinates of `𝔸^ι`; in
particular `β` commutes with the projections to `𝔸_Q` (on the right through the morphism
`𝔸_P ⟶ 𝔸_Q` induced by `k[Q] ⊆ k[P]`).

If moreover `H = Spec k[N]` acts on `V ×_{𝔸^E} 𝔸_Q × 𝔸^ι` trivially on `V`, with `χ^q` of
degree `χ(q)` for a homomorphism `χ : Q → N` and `z_i` of degree `w_i`, then for any action of
`H` on `V ×_{𝔸^E} 𝔸_P` making `β` equivariant, `H` acts trivially on `V` and `χ^p` has degree
`χ_P(p)`, where `χ_P(q, n) = χ(q) + ∑_i n_i w_i`; and `χ_P ∘ θ_P = χ ∘ θ`.

## Main results

* `exists_iso_affineSpace_pullback_pullback_prod`: `V ×_{𝔸^E} 𝔸_Q × 𝔸^ι` is isomorphic over `V`
  to `V ×_{𝔸^E} 𝔸_{Q × ℕ^ι}`, compatibly with monomials and with actions.

## Implementation notes

* `ℕ^E` is `E →₀ ℕ`, so `𝔸^E = Spec k[ℕ^E]` is the spectrum of `MvPolynomial E k`, and
  `u : V ⟶ 𝔸^E` is given by the ring map sending the variable `X e` to `u_e`. The scheme
  `V ×_{𝔸^E} 𝔸_Q × 𝔸^ι` is `𝔸(ι; V ×_{𝔸^E} Spec k[Q])`, and `P = Q ⊕ ℕ^ι` is `Q × (ι →₀ ℕ)`.
* The statement is made for any open `V` of a `k`-scheme, not necessarily affine, any index type
  `E` and any finite `ι`. Finiteness of `ι` is used only for `P` to be toric; the isomorphism
  exists for any `ι` and any commutative monoid `Q`.
* `H` is the diagonalizable group `Spec k[N]` of a commutative monoid `N`, viewed over `Spec k`,
  and actions are `CategoryTheory.ModObj` structures. That `H` acts trivially on `V` is the
  equality `pr_V ∘ act = pr_V ∘ pr₂`. An action on `V ×_{𝔸^E} 𝔸_P` for which `β` is equivariant
  is unique, so the statement is made for every action on `V ×_{𝔸^E} 𝔸_P` for which `β` is a
  `CategoryTheory.IsModHom`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

private lemma appTop_toSpecΓ_comp_spec {T : Scheme.{u}} {R : CommRingCat.{u}}
    (ψ : R ⟶ Γ(T, ⊤)) (r : R) :
    (T.toSpecΓ ≫ Spec.map ψ).appTop ((Scheme.ΓSpecIso R).inv r) = ψ r := by
  have h3 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality ψ) r
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h4 : (Scheme.Hom.appTop (Spec.map ψ)) ((Scheme.ΓSpecIso R).inv r) =
      (Scheme.ΓSpecIso Γ(T, ⊤)).inv (ψ r) := h3.symm
  rw [h4, Scheme.toSpecΓ_appTop]
  simp

private lemma hom_ext_spec {T : Scheme.{u}} {R : CommRingCat.{u}} (g₁ g₂ : T ⟶ Spec R)
    (h : ∀ r : R, g₁.appTop ((Scheme.ΓSpecIso R).inv r) = g₂.appTop ((Scheme.ΓSpecIso R).inv r)) :
    g₁ = g₂ := by
  apply ext_of_isAffine
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2 x
  exact h r

private lemma appTop_specMap_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) r).symm

private lemma exists_ringEquiv_mvPolynomial (k Q ι : Type*) [CommRing k] [AddCommMonoid Q] :
    ∃ Φ : AddMonoidAlgebra k (Q × (ι →₀ ℕ)) ≃+* MvPolynomial ι (AddMonoidAlgebra k Q),
      (∀ s, Φ (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)) s) =
        MvPolynomial.C s) ∧
      ∀ (q : Q) (n : ι →₀ ℕ), Φ (AddMonoidAlgebra.of' k _ (q, n)) =
        MvPolynomial.monomial n (AddMonoidAlgebra.of' k Q q) := by
  let e : AddMonoidAlgebra k (Q × (ι →₀ ℕ)) ≃+* AddMonoidAlgebra (AddMonoidAlgebra k Q) (ι →₀ ℕ) :=
    (AddMonoidAlgebra.mapDomainRingEquiv k (AddEquiv.prodComm)).trans AddMonoidAlgebra.curryRingEquiv
  have key : ∀ (q : Q) (n : ι →₀ ℕ) (c : k), e (AddMonoidAlgebra.single (q, n) c) =
      AddMonoidAlgebra.single n (AddMonoidAlgebra.single q c) := by
    intro q n c
    simp [e]
  refine ⟨e, fun s => ?_, fun q n => ?_⟩
  · induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add s s' hs hs' => rw [map_add, map_add, hs, hs', map_add]
    | single q c =>
      have : (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)))
          (AddMonoidAlgebra.single q c) = AddMonoidAlgebra.single (q, 0) c := by
        simp [AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single]
      rw [this]
      exact (key q 0 c).trans (by simp [MvPolynomial.C_apply, MvPolynomial.monomial])
  · have : AddMonoidAlgebra.of' k _ (q, n) = AddMonoidAlgebra.single (q, n) (1 : k) := by
      simp [AddMonoidAlgebra.of']
    rw [this]
    refine (key q n 1).trans ?_
    simp [MvPolynomial.monomial, AddMonoidAlgebra.of']

/-- A morphism to `Spec k[Q × ℕ^ι]` is determined by its composite with the projection to
`Spec k[Q]` and the pullbacks of the monomials `χ^{(0, e_i)}`. -/
private lemma hom_ext_prod {k : Type u} [CommRing k] {Q ι : Type u} [AddCommMonoid Q]
    {T : Scheme.{u}}
    (g₁ g₂ : T ⟶ Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))))
    (hres : g₁ ≫ Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)))) =
      g₂ ≫ Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)))))
    (hz : ∀ i : ι, g₁.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
        (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) (0, Finsupp.single i 1))) =
      g₂.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
        (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) (0, Finsupp.single i 1)))) :
    g₁ = g₂ := by
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_ringEquiv_mvPolynomial k Q ι
  apply hom_ext_spec
  intro r
  let ψ₁ : AddMonoidAlgebra k (Q × (ι →₀ ℕ)) →+* Γ(T, ⊤) :=
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv ≫ g₁.appTop).hom
  let ψ₂ : AddMonoidAlgebra k (Q × (ι →₀ ℕ)) →+* Γ(T, ⊤) :=
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv ≫ g₂.appTop).hom
  have key : ψ₁.comp Φ.symm.toRingHom = ψ₂.comp Φ.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      have h1 : Φ.symm (MvPolynomial.C s) =
          AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)) s := by
        rw [Φ.symm_apply_eq, hΦ1]
      have h2 := congrArg (fun g => g.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv s)) hres
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
      rw [appTop_specMap_inv] at h2
      show ψ₁ (Φ.symm (MvPolynomial.C s)) = ψ₂ (Φ.symm (MvPolynomial.C s))
      rw [h1]
      exact h2
    · intro i
      have h1 : Φ.symm (MvPolynomial.X i) =
          AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) (0, Finsupp.single i 1) := by
        rw [Φ.symm_apply_eq, hΦ2]
        have : AddMonoidAlgebra.of' k Q 0 = 1 := by
          simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
        rw [this]
        rfl
      show ψ₁ (Φ.symm (MvPolynomial.X i)) = ψ₂ (Φ.symm (MvPolynomial.X i))
      rw [h1]
      exact hz i
  have key2 : ψ₁ = ψ₂ := by
    refine RingHom.ext fun x => ?_
    have h : ψ₁ (Φ.symm (Φ x)) = ψ₂ (Φ.symm (Φ x)) := congrArg (fun f => f (Φ x)) key
    rwa [Φ.symm_apply_apply] at h
  exact congr($key2 r)

private lemma exists_ringHom_prod {k Q ι R : Type*} [CommRing k] [AddCommMonoid Q] [CommRing R]
    (ρ : AddMonoidAlgebra k Q →+* R) (z : ι → R) :
    ∃ ψ : AddMonoidAlgebra k (Q × (ι →₀ ℕ)) →+* R,
      (∀ s, ψ (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)) s) = ρ s) ∧
      ∀ p : Q × (ι →₀ ℕ), ψ (AddMonoidAlgebra.of' k _ p) =
        ρ (AddMonoidAlgebra.of' k Q p.1) * p.2.prod fun i n ↦ z i ^ n := by
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_ringEquiv_mvPolynomial k Q ι
  refine ⟨(MvPolynomial.eval₂Hom ρ z).comp Φ.toRingHom, fun s => ?_, ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hΦ1,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  · rintro ⟨q, n⟩
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hΦ2,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]

private theorem exists_hom_core {k : Type u} [CommRing k] {Z : Scheme.{u}} {E Q : Type u}
    [AddCommMonoid Q] (θ : (E →₀ ℕ) →+ Q) (ι : Type u)
    (a : Z ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ)))) :
    let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    let θP : (E →₀ ℕ) →+ Q × (ι →₀ ℕ) := (AddMonoidHom.inl Q (ι →₀ ℕ)).comp θ
    let cP : Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))) ⟶
        Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θP))
    let res : Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))) ⟶
        Spec (.of (AddMonoidAlgebra k Q)) :=
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ))))
    let prQ : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    ∃ β0 : 𝔸(ι; pullback a c) ⟶ pullback a cP,
      β0 ≫ pullback.fst a cP = (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ∧
      (∀ p : Q × (ι →₀ ℕ),
        β0.appTop ((pullback.snd a cP).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
              (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) p))) =
          prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
              (AddMonoidAlgebra.of' k Q p.1)) *
            p.2.prod fun i n ↦ AffineSpace.coord (pullback a c) i ^ n) ∧
      β0 ≫ pullback.snd a cP ≫ res = prQ := by
  intro c θP cP res prQ
  let ρQ : AddMonoidAlgebra k Q →+* Γ(𝔸(ι; pullback a c), ⊤) :=
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv ≫ prQ.appTop).hom
  obtain ⟨ψ, hψ_inl, hψ_of⟩ := exists_ringHom_prod ρQ (AffineSpace.coord (pullback a c))
  let gM : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))) :=
    (𝔸(ι; pullback a c)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)
  have hg : ∀ r, gM.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv r) =
      ψ r := fun r => appTop_toSpecΓ_comp_spec (CommRingCat.ofHom ψ) r
  have hc_app : ∀ r, c.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (E →₀ ℕ)))).inv r) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.mapDomainRingHom k θ r) :=
    fun r => appTop_specMap_inv (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)) r
  have hcP_app : ∀ r, cP.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (E →₀ ℕ)))).inv r) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
        (AddMonoidAlgebra.mapDomainRingHom k θP r) :=
    fun r => appTop_specMap_inv (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θP)) r
  have hres_app : ∀ s, res.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv s) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
        (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)) s) :=
    fun s => appTop_specMap_inv
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ)))) s
  have hcond : (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ a = gM ≫ cP := by
    apply hom_ext_spec
    intro r
    rw [pullback.condition]
    have e1 : (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫ c = prQ ≫ c := by
      simp [prQ]
    rw [e1]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [hc_app, hcP_app, hg]
    have e2 : AddMonoidAlgebra.mapDomainRingHom k θP r =
        AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ))
          (AddMonoidAlgebra.mapDomainRingHom k θ r) := by
      rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapDomainRingHom_comp]
    rw [e2, hψ_inl]
    rfl
  let β0 : 𝔸(ι; pullback a c) ⟶ pullback a cP := pullback.lift
    ((𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c) gM (by
      rw [Category.assoc]; exact hcond)
  have hβ : β0 ≫ pullback.fst a cP = (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c :=
    pullback.lift_fst _ _ _
  have hβs : β0 ≫ pullback.snd a cP = gM := pullback.lift_snd _ _ _
  have hb : ∀ p : Q × (ι →₀ ℕ),
      β0.appTop ((pullback.snd a cP).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
            (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) p))) =
        prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q p.1)) *
          p.2.prod fun i n ↦ AffineSpace.coord (pullback a c) i ^ n := by
    intro p
    have h1 : β0.appTop ((pullback.snd a cP).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
          (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) p))) =
        (β0 ≫ pullback.snd a cP).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
          (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) p)) := by
      rw [Scheme.Hom.comp_appTop]; rfl
    rw [h1, hβs, hg, hψ_of]
    rfl
  have hc : β0 ≫ pullback.snd a cP ≫ res = prQ := by
    rw [← Category.assoc, hβs]
    apply hom_ext_spec
    intro r
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [hres_app, hg, hψ_inl]
    rfl
  exact ⟨β0, hβ, hb, hc⟩

private theorem exists_iso_core {k : Type u} [CommRing k] {Z : Scheme.{u}} {E Q : Type u}
    [AddCommMonoid Q] (θ : (E →₀ ℕ) →+ Q) (ι : Type u)
    (a : Z ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ)))) :
    let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    let θP : (E →₀ ℕ) →+ Q × (ι →₀ ℕ) := (AddMonoidHom.inl Q (ι →₀ ℕ)).comp θ
    let cP : Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))) ⟶
        Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θP))
    let res : Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))) ⟶
        Spec (.of (AddMonoidAlgebra k Q)) :=
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ))))
    let prQ : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    ∃ (β : 𝔸(ι; pullback a c) ≅ pullback a cP)
      (_ : β.hom ≫ pullback.fst a cP = (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c),
      (∀ p : Q × (ι →₀ ℕ),
        β.hom.appTop ((pullback.snd a cP).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
              (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) p))) =
          prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
              (AddMonoidAlgebra.of' k Q p.1)) *
            p.2.prod fun i n ↦ AffineSpace.coord (pullback a c) i ^ n) ∧
      β.hom ≫ pullback.snd a cP ≫ res = prQ := by
  intro c θP cP res prQ
  obtain ⟨β0, hβ', hb, hc'⟩ := exists_hom_core (k := k) θ ι a
  have hβ : β0 ≫ pullback.fst a cP = (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c :=
    hβ'
  have hc : β0 ≫ pullback.snd a cP ≫ res = prQ := hc'
  have hcP : cP = res ≫ c := by
    simp only [cP, res, c, θP, ← Spec.map_comp, AddMonoidAlgebra.mapDomainRingHom_comp]
    rfl
  have hcond' : pullback.fst a cP ≫ a = (pullback.snd a cP ≫ res) ≫ c := by
    rw [Category.assoc, ← hcP]; exact pullback.condition
  let δW : pullback a cP ⟶ pullback a c := pullback.lift (pullback.fst a cP)
    (pullback.snd a cP ≫ res) hcond'
  let δ : pullback a cP ⟶ 𝔸(ι; pullback a c) := AffineSpace.homOfVector δW
    fun i => (pullback.snd a cP).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
        (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) (0, Finsupp.single i 1)))
  have hδW_fst : δW ≫ pullback.fst a c = pullback.fst a cP := pullback.lift_fst _ _ _
  have hδW_snd : δW ≫ pullback.snd a c = pullback.snd a cP ≫ res := pullback.lift_snd _ _ _
  have hδ_over : δ ≫ (𝔸(ι; pullback a c) ↘ pullback a c) = δW :=
    AffineSpace.homOfVector_over _ _
  have hδ_coord : ∀ i, δ.appTop (AffineSpace.coord (pullback a c) i) =
      (pullback.snd a cP).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
        (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) (0, Finsupp.single i 1))) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ i
  have hbz : ∀ i, β0.appTop ((pullback.snd a cP).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
        (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) (0, Finsupp.single i 1)))) =
      AffineSpace.coord (pullback a c) i := by
    intro i
    refine (hb _).trans ?_
    have h0 : (AddMonoidAlgebra.of' k Q 0 : AddMonoidAlgebra k Q) = 1 := by
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
    simp only [h0, map_one, one_mul]
    rw [Finsupp.prod_single_index (by simp)]
    exact pow_one _
  refine ⟨⟨β0, δ, ?_, ?_⟩, hβ, hb, hc⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, hδ_over, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hδW_fst, hβ]
      · rw [Category.assoc, hδW_snd, ← Category.assoc, Category.assoc, hc]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hδ_coord, hbz]
      rfl
  · apply pullback.hom_ext
    · rw [Category.assoc, hβ, ← Category.assoc, hδ_over, hδW_fst, Category.id_comp]
    · rw [Category.assoc, Category.id_comp]
      apply hom_ext_prod
      · simp only [Category.assoc]
        rw [hc]
        show δ ≫ ((𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c) = _
        rw [← Category.assoc, hδ_over, hδW_snd]
      · intro i
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        rw [hbz, hδ_coord]

private theorem restr_top_injective' {P : Scheme.{u}} (U : P.Opens) (hU : U = ⊤) :
    Function.Injective (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst hU
  have : (homOfLE (le_top : (⊤ : P.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, P.presheaf.map_id]
  exact fun _ _ h => h

private theorem mem_aux' {P Y : Scheme.{u}} (a pr : P ⟶ Y) (c0 : Γ(P, ⊤)) (x : Γ(Y, ⊤)) :
    ((a.app ⊤ ≫ P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      (P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0) *
        (pr.app ⊤ ≫ P.presheaf.map
          (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x) ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ = ⊤ := by simp
  have e1 : (a.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (a.appTop x) := rfl
  have e2 : (pr.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (pr.appTop x) := rfl
  rw [e1, e2, ← map_mul, (restr_top_injective' _ hO).eq_iff]

private theorem appTop_injective' {P Q : Scheme.{u}} (e : P ≅ Q) :
    Function.Injective (ConcreteCategory.hom e.hom.appTop) := by
  have : IsIso e.hom.appTop := Scheme.Γ.map_isIso e.hom.op
  exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).1

private theorem eq_mul_iff_comp {P Q Y Z : Scheme.{u}} (ψ : P ≅ Q) (S Sn : Q ⟶ Y)
    (F : Q ⟶ Z) (w : Γ(Z, ⊤)) (x : Γ(Y, ⊤)) :
    (ψ.hom ≫ S).appTop x = (ψ.hom ≫ F).appTop w * (ψ.hom ≫ Sn).appTop x ↔
      S.appTop x = F.appTop w * Sn.appTop x := by
  have hinj := appTop_injective' ψ
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [← map_mul, hinj.eq_iff]

private theorem gen_one {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f₁ f₃ : R →+* S) (f₂ : T →+* S) : f₁ 1 = f₂ 1 * f₃ 1 := by
  simp

private theorem gen_mul {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f₁ f₃ : R →+* S) (f₂ : T →+* S) {x y : R} {ca cb : T}
    (hx : f₁ x = f₂ ca * f₃ x) (hy : f₁ y = f₂ cb * f₃ y) :
    f₁ (x * y) = f₂ (ca * cb) * f₃ (x * y) := by
  rw [map_mul, map_mul, map_mul, hx, hy]
  ring

section action

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]

/-- Membership in the homogeneous sections over `⊤`, unfolded. -/
private theorem mem_homogeneousSections_top_iff' (χ : M) (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (x : Γ(X.left, ⊤)) :
    x ∈ homogeneousSections χ X ⊤ ↔
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left.appTop x =
        (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) *
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop x :=
  mem_aux' _ _ _ x

/-- Equivariant isomorphisms reflect homogeneity. -/
private theorem mem_homogeneousSections_of_iso (χ : M) {X Y : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Y] (e : X ≅ Y)
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) e.hom]
    (y : Γ(Y.left, ⊤)) (hy : e.hom.left.appTop y ∈ homogeneousSections χ X ⊤) :
    y ∈ homogeneousSections χ Y ⊤ := by
  let G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
  let ψ : (G ⊗ X).left ≅ (G ⊗ Y).left :=
    (Over.forget _).mapIso (whiskerLeftIso G e)
  have hψ : ψ.hom = (G ◁ e.hom).left := rfl
  have hs : (ModObj.smul (M := G) (X := X)).left ≫ e.hom.left =
      ψ.hom ≫ (ModObj.smul (M := G) (X := Y)).left := by
    have := IsModHom.smul_hom (A := G) (f := e.hom)
    rw [hψ, ← Over.comp_left, ← Over.comp_left, this]
    rfl
  have hsnd : (snd G X).left ≫ e.hom.left = ψ.hom ≫ (snd G Y).left := by
    rw [hψ, ← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have hfst : (fst G X).left = ψ.hom ≫ (fst G Y).left := by
    rw [hψ, ← Over.comp_left, whiskerLeft_fst]
  rw [mem_homogeneousSections_top_iff'] at hy ⊢
  set c0 : Γ(G.left, ⊤) := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
    (AddMonoidAlgebra.of' k M χ) with hc0
  have hy' : ((ModObj.smul (M := G) (X := X)).left ≫ e.hom.left).appTop y =
      (fst G X).left.appTop c0 * ((snd G X).left ≫ e.hom.left).appTop y := by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using hy
  rw [hs, hsnd, hfst] at hy'
  exact (eq_mul_iff_comp ψ _ _ _ c0 y).1 hy'

/-- Equivariant isomorphisms reflect triviality of the action along a morphism. -/
private theorem smul_comp_eq_snd_comp_of_iso {X Y : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Y] (e : X ≅ Y)
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) e.hom]
    {Z : Scheme.{u}} (πX : X.left ⟶ Z) (πY : Y.left ⟶ Z) (h : e.hom.left ≫ πY = πX)
    (ht : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ πX =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ πX) :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Y)).left ≫ πY =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Y).left ≫ πY := by
  let G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
  let ψ : (G ⊗ X).left ≅ (G ⊗ Y).left :=
    (Over.forget _).mapIso (whiskerLeftIso G e)
  have hψ : ψ.hom = (G ◁ e.hom).left := rfl
  have hs : (ModObj.smul (M := G) (X := X)).left ≫ e.hom.left =
      ψ.hom ≫ (ModObj.smul (M := G) (X := Y)).left := by
    have := IsModHom.smul_hom (A := G) (f := e.hom)
    rw [hψ, ← Over.comp_left, ← Over.comp_left, this]
    rfl
  have hsnd : (snd G X).left ≫ e.hom.left = ψ.hom ≫ (snd G Y).left := by
    rw [hψ, ← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  rw [← cancel_epi ψ.hom, ← Category.assoc, ← hs, ← Category.assoc, ← hsnd, Category.assoc,
    Category.assoc, h, ht]

/-- The unit is homogeneous of degree `0`. -/
private theorem one_mem_homogeneousSections (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] :
    (1 : Γ(X.left, ⊤)) ∈ homogeneousSections (0 : M) X ⊤ := by
  rw [mem_homogeneousSections_top_iff']
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
  have e : ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0) :
      Γ(((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).left, ⊤)) = 1 := by
    rw [this]; exact map_one _
  rw [e]
  exact gen_one _ _ _

/-- Products of homogeneous sections are homogeneous of the sum of the degrees. -/
private theorem mul_mem_homogeneousSections {a b : M} (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {x y : Γ(X.left, ⊤)} (hx : x ∈ homogeneousSections a X ⊤)
    (hy : y ∈ homogeneousSections b X ⊤) : x * y ∈ homogeneousSections (a + b) X ⊤ := by
  rw [mem_homogeneousSections_top_iff'] at hx hy ⊢
  have : AddMonoidAlgebra.of' k M (a + b) = AddMonoidAlgebra.of' k M a *
      AddMonoidAlgebra.of' k M b := by
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
  have e : ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M (a + b)) :
      Γ(((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).left, ⊤)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M a) *
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M b) := by
    rw [this]; exact map_mul _ _ _
  rw [e]
  exact gen_mul _ _ _ hx hy

private theorem pow_mem_homogeneousSections {a : M} (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {x : Γ(X.left, ⊤)} (hx : x ∈ homogeneousSections a X ⊤) (m : ℕ) :
    x ^ m ∈ homogeneousSections (m • a) X ⊤ := by
  induction m with
  | zero => simpa using one_mem_homogeneousSections (k := k) (M := M) X
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_homogeneousSections X ih hx

/-- A monomial in homogeneous sections is homogeneous. -/
private theorem mul_prod_pow_mem_homogeneousSections {ι : Type*} {a : M}
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {s : Γ(X.left, ⊤)} (hs : s ∈ homogeneousSections a X ⊤) (z : ι → Γ(X.left, ⊤)) (w : ι → M)
    (hz : ∀ i, z i ∈ homogeneousSections (w i) X ⊤) (n : ι →₀ ℕ) :
    s * n.prod (fun i m => z i ^ m) ∈
      homogeneousSections (a + n.sum fun i m => m • w i) X ⊤ := by
  classical
  have key : ∀ t : Finset ι, ∏ i ∈ t, z i ^ n i ∈
      homogeneousSections (∑ i ∈ t, n i • w i) X ⊤ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_homogeneousSections (k := k) (M := M) X
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_homogeneousSections X (pow_mem_homogeneousSections X (hz i) _) ih
  exact mul_mem_homogeneousSections X hs (key n.support)

end action

open Helpers_lem_tzn1_qt_boundary_components in
/-- The monoid `ι →₀ ℕ` is a toric monoid. -/
private lemma isToricAddMonoid_finsupp_nat (ι : Type*) [Finite ι] :
    IsToricAddMonoid (ι →₀ ℕ) := by
  haveI : IsAddFG (ι →₀ ℕ) :=
    IsAddFG.of_surjective (F := (ι → ℕ) →+ (ι →₀ ℕ))
      ((Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm.toAddMonoidHom)
      (Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm.surjective
  haveI : IsAffineAddMonoid (ι →₀ ℕ) := {}
  refine ⟨fun {n} x hn hx => ?_⟩
  let π : Algebra.GrothendieckAddGroup (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
    Algebra.GrothendieckAddGroup.lift (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have hπ : ∀ m, π (Algebra.GrothendieckAddGroup.of m) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) m := lift_of'_aux _
  have hinj : Function.Injective π :=
    lift_injective_aux _ (Finsupp.mapRange_injective _ (map_zero _) Nat.cast_injective)
  obtain ⟨y, hy⟩ := hx
  have h1 : n • π x = π (Algebra.GrothendieckAddGroup.of y) := by rw [← map_nsmul, hy]
  have hi : ∀ i, (n : ℤ) * π x i = (y i : ℤ) := fun i => by
    have := congrArg (fun z => z i) h1
    rw [hπ] at this
    simpa using this
  have hnn : ∀ i, 0 ≤ π x i := fun i => by
    by_contra h
    rw [not_le] at h
    have h2 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h3 := hi i
    have h4 := mul_neg_of_pos_of_neg h2 h
    have h5 : (0 : ℤ) ≤ (y i : ℤ) := Nat.cast_nonneg _
    linarith
  refine ⟨(π x).mapRange Int.toNat rfl, hinj ?_⟩
  rw [hπ]
  ext i
  simp [Int.toNat_of_nonneg (hnn i)]

open Helpers_lem_tzn1_qt_boundary_components in
/-- A product of two toric monoids is a toric monoid. -/
private lemma isToricAddMonoid_prod (Q N : Type*) [AddCommMonoid Q] [AddCommMonoid N]
    [IsToricAddMonoid Q] [IsToricAddMonoid N] : IsToricAddMonoid (Q × N) := by
  haveI : IsAddFG (Q × N) := inferInstance
  haveI : HasUniqueDiv (Q × N) :=
    ⟨fun n hn a b h => Prod.ext (HasUniqueDiv.nsmul_right_injective hn (congrArg Prod.fst h))
      (HasUniqueDiv.nsmul_right_injective hn (congrArg Prod.snd h))⟩
  haveI : IsAffineAddMonoid (Q × N) := {}
  refine ⟨fun {n} x hn hx => ?_⟩
  let ψ : Algebra.GrothendieckAddGroup (Q × N) →+
      Algebra.GrothendieckAddGroup Q × Algebra.GrothendieckAddGroup N :=
    Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of.comp (AddMonoidHom.fst Q N)).prod
        (Algebra.GrothendieckAddGroup.of.comp (AddMonoidHom.snd Q N)))
  have hψ : ∀ m, ψ (Algebra.GrothendieckAddGroup.of m) =
      (Algebra.GrothendieckAddGroup.of m.1, Algebra.GrothendieckAddGroup.of m.2) :=
    fun m => lift_of'_aux _ m
  have hψinj : Function.Injective ψ := by
    refine lift_injective_aux _ ?_
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    exact Prod.ext (Algebra.GrothendieckAddGroup.of_injective h1)
      (Algebra.GrothendieckAddGroup.of_injective h2)
  obtain ⟨y, hy⟩ := hx
  have h1 : n • ψ x = ψ (Algebra.GrothendieckAddGroup.of y) := by rw [← map_nsmul, hy]
  rw [hψ] at h1
  have h1a : n • (ψ x).1 = Algebra.GrothendieckAddGroup.of y.1 := congrArg Prod.fst h1
  have h1b : n • (ψ x).2 = Algebra.GrothendieckAddGroup.of y.2 := congrArg Prod.snd h1
  obtain ⟨c1, hc1⟩ := IsToricAddMonoid.mem_range_of_nsmul_mem_range (ψ x).1 hn ⟨y.1, h1a.symm⟩
  obtain ⟨c2, hc2⟩ := IsToricAddMonoid.mem_range_of_nsmul_mem_range (ψ x).2 hn ⟨y.2, h1b.symm⟩
  refine ⟨(c1, c2), hψinj ?_⟩
  rw [hψ]
  exact Prod.ext hc1 hc2

/-- Let `V ⊆ B` be an open of a `k`-scheme, `u_e ∈ 𝒪(V)` for `e ∈ E`, `Q` a toric monoid,
`θ : ℕ^E → Q` a homomorphism, `ι` a finite set, `P = Q × ℕ^ι` and `θ_P = (θ, 0)`. Then `P` is
toric, and there is an isomorphism `β : V ×_{𝔸^E} 𝔸_Q × 𝔸^ι ≅ V ×_{𝔸^E} 𝔸_P` over `V` with
`β^* χ^{(q, n)} = χ^q ∏_i z_i^{n_i}`, compatible with the projections to `𝔸_Q`. For an action of
`Spec k[N]` on `V ×_{𝔸^E} 𝔸_Q × 𝔸^ι`, trivial on `V`, with `χ^q` of degree `χ(q)` and `z_i` of
degree `w_i`, and any action on `V ×_{𝔸^E} 𝔸_P` making `β` equivariant, the latter is trivial on
`V` and `χ^p` has degree `χ_P(p)`, where `χ_P(q, n) = χ(q) + ∑_i n_i w_i`; moreover
`χ_P ∘ θ_P = χ ∘ θ`. -/
@[mmp "lem_tzn1_qt_model_torific_model_bridge"]
public theorem exists_iso_affineSpace_pullback_pullback_prod {k : Type u} [Field k]
    {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) {V : B.Opens} {E : Type u} (u : E → Γ(B, V))
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (θ : (E →₀ ℕ) →+ Q)
    (ι : Type u) [Finite ι] :
    -- the morphism `u : V ⟶ 𝔸^E`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun e : E ↦ V.topIso.inv (u e)) :
          CommRingCat.of (AddMonoidAlgebra k (E →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_Q ⟶ 𝔸^E` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- `θ_P : ℕ^E → P = Q × ℕ^ι`, the composite of `θ` with `Q ⊆ P`
    let θP : (E →₀ ℕ) →+ Q × (ι →₀ ℕ) := (AddMonoidHom.inl Q (ι →₀ ℕ)).comp θ
    -- the morphism `𝔸_P ⟶ 𝔸^E` induced by `θ_P`
    let cP : Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))) ⟶
        Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θP))
    -- the morphism `𝔸_P ⟶ 𝔸_Q` induced by `k[Q] ⊆ k[P]`
    let res : Spec (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ)))) ⟶
        Spec (.of (AddMonoidAlgebra k Q)) :=
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl Q (ι →₀ ℕ))))
    -- the projection `pr_V : V ×_{𝔸^E} 𝔸_Q × 𝔸^ι ⟶ V ⊆ B`
    let prV : 𝔸(ι; pullback a c) ⟶ B :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    -- the projection `ϖ : V ×_{𝔸^E} 𝔸_Q × 𝔸^ι ⟶ 𝔸_Q`
    let prQ : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    -- the projection `pr_V : V ×_{𝔸^E} 𝔸_P ⟶ V ⊆ B`
    let prVP : pullback a cP ⟶ B := pullback.fst a cP ≫ V.ι
    IsToricAddMonoid (Q × (ι →₀ ℕ)) ∧
    ∃ (β : 𝔸(ι; pullback a c) ≅ pullback a cP)
      (hβ : β.hom ≫ pullback.fst a cP = (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c),
      -- `β^* χ^{(q, n)} = χ^q z^n`
      (∀ p : Q × (ι →₀ ℕ),
        β.hom.appTop ((pullback.snd a cP).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
              (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) p))) =
          prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
              (AddMonoidAlgebra.of' k Q p.1)) *
            p.2.prod fun i n ↦ AffineSpace.coord (pullback a c) i ^ n) ∧
      -- `β` commutes with the projections to `𝔸_Q`
      β.hom ≫ pullback.snd a cP ≫ res = prQ ∧
      ∀ {N : Type u} [AddCommMonoid N] (χ : Q →+ N) (w : ι → N),
        -- the group `H = Spec k[N]`
        let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
        -- `V ×_{𝔸^E} 𝔸_Q × 𝔸^ι` and `V ×_{𝔸^E} 𝔸_P` as `k`-schemes
        let X : Over (Spec (.of k)) := Over.mk (prV ≫ sB)
        let Y : Over (Spec (.of k)) := Over.mk (prVP ≫ sB)
        -- `χ_P(q, n) = χ(q) + ∑_i n_i w_i`
        let χP : Q × (ι →₀ ℕ) →+ N :=
          χ.coprod (Finsupp.linearCombination ℕ w).toAddMonoidHom
        ∀ [ModObj G X] [ModObj G Y],
          -- `β` is equivariant, i.e. the action on `Y` is transported along `β`
          IsModHom G (Over.homMk β.hom (by
            simp only [X, Y, prV, prVP, Over.mk_hom, ← Category.assoc, hβ]) : X ⟶ Y) →
          -- `H` acts trivially on `V`
          (ModObj.smul (M := G) (X := X)).left ≫
              (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
            (snd G X).left ≫ (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c →
          -- `χ^q` has degree `χ(q)`
          (∀ q : Q, prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
              (AddMonoidAlgebra.of' k Q q)) ∈ homogeneousSections (χ q) X ⊤) →
          -- `z_i` has degree `w_i`
          (∀ i : ι, AffineSpace.coord (pullback a c) i ∈ homogeneousSections (w i) X ⊤) →
          -- `H` acts trivially on `V` in the transported action
          (ModObj.smul (M := G) (X := Y)).left ≫ pullback.fst a cP =
              (snd G Y).left ≫ pullback.fst a cP ∧
          -- `χ^p` has degree `χ_P(p)`
          (∀ p : Q × (ι →₀ ℕ), (pullback.snd a cP).appTop
              ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (Q × (ι →₀ ℕ))))).inv
                (AddMonoidAlgebra.of' k (Q × (ι →₀ ℕ)) p)) ∈
            homogeneousSections (χP p) Y ⊤) ∧
          χP.comp θP = χ.comp θ := by
  intro a c θP cP res prV prQ prVP
  haveI := isToricAddMonoid_finsupp_nat ι
  refine ⟨isToricAddMonoid_prod Q (ι →₀ ℕ), ?_⟩
  obtain ⟨β, hβ, hb, hc⟩ := exists_iso_core (k := k) θ ι a
  refine ⟨β, hβ, hb, hc, ?_⟩
  intro N _ χ w G X Y χP instX instY hmod htriv hq hz
  have hw : β.hom ≫ Y.hom = X.hom := by
    have h := congrArg (· ≫ V.ι ≫ sB) hβ
    simpa only [X, Y, prV, prVP, Over.mk_hom, Category.assoc] using h
  let e : X ≅ Y := Over.isoMk β hw
  haveI : IsModHom G e.hom := hmod
  have hdeg : ∀ p : Q × (ι →₀ ℕ), χP p = χ p.1 + p.2.sum fun i m => m • w i := by
    intro p
    simp [χP, AddMonoidHom.coprod_apply, Finsupp.linearCombination_apply]
  refine ⟨smul_comp_eq_snd_comp_of_iso e _ _ hβ htriv, fun p => ?_, ?_⟩
  · refine mem_homogeneousSections_of_iso (χP p) e _ ?_
    show β.hom.appTop _ ∈ _
    rw [hb p, hdeg p]
    exact mul_prod_pow_mem_homogeneousSections X (hq p.1) _ w hz p.2
  · refine AddMonoidHom.ext fun x => ?_
    simp [χP, θP, AddMonoidHom.coprod_apply]

end MMP
