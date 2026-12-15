module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Changing the model of a toroidal chart along an étale cover

Let `B` be a scheme over a field `k`, `W` a scheme, `D_W ⊆ W` a closed subscheme, `f : W ⟶ B` a
morphism and `w ∈ W`. Let `(V, u, Q, θ, m, φ : U ⟶ W, ψ)` be a toroidal chart
(`ToroidalChartOverBase`) of `(W, D_W, f)` at `w`, with model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` and
model boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m`, and let `x ∈ U` with `φ(x) = w`. Let `M₀ ⊆ M` be
an open subscheme containing `ψ(x)`, `κ : M̃ ⟶ M₀` an étale surjective morphism, and
`ν : M̃ ⟶ M'` an étale morphism to a second model `M' = V' ×_{𝔸^{r'}} 𝔸_{Q'} × 𝔸^{m'}` such
that `pr_{V'} ∘ ν = pr_V ∘ κ` as morphisms to `B` and `ν⁻¹(∂M') = κ⁻¹(∂M)` as closed
subschemes of `M̃`. Put `U' = ψ⁻¹(M₀) ×_{M₀} M̃`, with projections `γ : U' ⟶ U` and `ψ̃ : U' ⟶ M̃`.

Then `γ` is étale, some `x' ∈ U'` lies over `x`, and `(V', u', Q', θ', m', φ ∘ γ, ν ∘ ψ̃)`
satisfies the conditions of a toroidal chart at `w`: `φ ∘ γ` and `ν ∘ ψ̃` are étale,
`w ∈ (φ ∘ γ)(U')`, `f((φ ∘ γ)(U')) ⊆ V'`, `pr_{V'} ∘ ν ∘ ψ̃ = f ∘ φ ∘ γ`, and
`(φ ∘ γ)⁻¹(D_W) = (ν ∘ ψ̃)⁻¹(∂M')`.

## Main results

* `ToroidalChartOverBase.etale_and_isChart_modelChange`: the morphism `γ` is étale, it hits `x`,
  and the new data satisfy the conditions of a toroidal chart.

## Implementation notes

* The models and their boundaries are written exactly as the target of the field `ψ` and the
  boundary in the field `comap_eq` of `ToroidalChartOverBase`. The open `ψ⁻¹(M₀)` is
  `c.ψ ⁻¹ᵁ M₀`, the morphism `ψ⁻¹(M₀) ⟶ M₀` is the restriction `c.ψ ∣_ M₀`, and
  `γ = pullback.fst ≫ (c.ψ ⁻¹ᵁ M₀).ι`, `ψ̃ = pullback.snd`. The boundary `κ⁻¹(∂M)` is the
  scheme-theoretic preimage along `κ` followed by the inclusion `M₀ ⟶ M`.
* The conclusion lists the conditions of `ToroidalChartOverBase` which involve `φ ∘ γ` and
  `ν ∘ ψ̃`, in the form of the corresponding fields. The other conditions — `(V', u')` a base
  chart at `f(w)`, `Q'` toric, `θ'ᵍᵖ` injective, no `θ'(e_i)` a unit — concern only
  `(V', u', Q', θ')` and are not assumed; together with the conclusion they give the toroidal
  chart `(V', u', Q', θ', m', φ ∘ γ, ν ∘ ψ̃)` of `(W, D_W, f)` at `w`. Likewise `Q'` is an
  arbitrary commutative monoid and `θ'` an arbitrary homomorphism.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

private theorem pr_aux {U' U W M₀ M Mt M' B : Scheme.{u}} (γ : U' ⟶ U) (φ : U ⟶ W) (f : W ⟶ B)
    (ψ : U ⟶ M) (a : M ⟶ B) (h : ψ ≫ a = φ ≫ f) (s : U' ⟶ Mt) (ν : Mt ⟶ M') (a' : M' ⟶ B)
    (κ : Mt ⟶ M₀) (ι : M₀ ⟶ M) (hν : ν ≫ a' = κ ≫ ι ≫ a) (hγψ : γ ≫ ψ = s ≫ κ ≫ ι) :
    (s ≫ ν) ≫ a' = (γ ≫ φ) ≫ f := by
  calc (s ≫ ν) ≫ a' = s ≫ κ ≫ ι ≫ a := by rw [Category.assoc, hν]
    _ = (s ≫ κ ≫ ι) ≫ a := by simp only [Category.assoc]
    _ = (γ ≫ ψ) ≫ a := by rw [hγψ]
    _ = (γ ≫ φ) ≫ f := by rw [Category.assoc, h, Category.assoc]

private theorem range_aux {X Y Z B : Scheme.{u}} (V' : B.Opens) (g : X ⟶ Y) (a₁ : Y ⟶ Z)
    (a₂ : Z ⟶ V'.toScheme) (p : X ⟶ B) (e : g ≫ a₁ ≫ a₂ ≫ V'.ι = p) :
    Set.range p.base ⊆ (V' : Set B) := by
  subst e
  rintro b ⟨y, rfl⟩
  exact (a₂.base (a₁.base (g.base y))).2

private theorem comap_aux {U' U W M₀ M Mt M' : Scheme.{u}} (γ : U' ⟶ U) (φ : U ⟶ W)
    (ψ : U ⟶ M) (s : U' ⟶ Mt) (κ : Mt ⟶ M₀) (ι : M₀ ⟶ M) (ν : Mt ⟶ M')
    (DW : W.IdealSheafData) (DM : M.IdealSheafData) (DM' : M'.IdealSheafData)
    (hc : DW.comap φ = DM.comap ψ) (hbd : DM'.comap ν = DM.comap (κ ≫ ι))
    (hγψ : γ ≫ ψ = s ≫ κ ≫ ι) : DW.comap (γ ≫ φ) = DM'.comap (s ≫ ν) := by
  calc DW.comap (γ ≫ φ) = (DW.comap φ).comap γ := Scheme.IdealSheafData.comap_comp _ _ _
    _ = (DM.comap ψ).comap γ := by rw [hc]
    _ = DM.comap (γ ≫ ψ) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
    _ = DM.comap (s ≫ κ ≫ ι) := by rw [hγψ]
    _ = (DM.comap (κ ≫ ι)).comap s := Scheme.IdealSheafData.comap_comp _ _ _
    _ = (DM'.comap ν).comap s := by rw [hbd]
    _ = DM'.comap (s ≫ ν) := (Scheme.IdealSheafData.comap_comp _ _ _).symm

/-- **Changing the model of a toroidal chart.** Let `c` be a toroidal chart at `w` with model
`M`, `x` a point of its source over `w`, `M₀ ⊆ M` an open containing `ψ(x)`, `κ : M̃ ⟶ M₀` étale
surjective and `ν : M̃ ⟶ M'` étale into a second model `M'`, compatible with the projections to
`B` and with `ν⁻¹(∂M') = κ⁻¹(∂M)`. Then on `U' = ψ⁻¹(M₀) ×_{M₀} M̃` the first projection
`γ : U' ⟶ U` is étale and hits `x`, and `φ ∘ γ`, `ν ∘ ψ̃` satisfy the conditions of a toroidal
chart with model `M'`. -/
@[mmp "lem_tzn1_centred_chart_model_change"]
public theorem ToroidalChartOverBase.etale_and_isChart_modelChange {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    (hx : c.φ.base x = w)
    (M₀ : (𝔸(ULift.{u} (Fin c.m); pullback
      (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))).Opens)
    (hx₀ : c.ψ.base x ∈ M₀)
    {M : Scheme.{u}} (κ : M ⟶ M₀) [Etale κ] [Surjective κ]
    (V' : B.Opens) {r' : ℕ} (u' : Fin r' → Γ(B, V'))
    {Q' : Type u} [AddCommMonoid Q'] (θ' : (ULift.{u} (Fin r') →₀ ℕ) →+ Q') (m' : ℕ)
    (ν : M ⟶ 𝔸(ULift.{u} (Fin m'); pullback
      (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r') ↦ V'.topIso.inv (u' i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r') →₀ ℕ)) ⟶
            Γ(V'.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ')))))
    [Etale ν]
    (hν : ν ≫ (𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.fst
      (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r') ↦ V'.topIso.inv (u' i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r') →₀ ℕ)) ⟶
            Γ(V'.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ'))) ≫ V'.ι =
      κ ≫ M₀.ι ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst
      (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) ≫ c.V.ι)
    (hbd : ((monoidToricBoundary k Q').comap
      ((𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.snd
        (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r') ↦ V'.topIso.inv (u' i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r') →₀ ℕ)) ⟶
              Γ(V'.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ'))))).comap ν =
      ((monoidToricBoundary k c.Q).comap
      ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))).comap
        (κ ≫ M₀.ι)) :
    let γ : pullback (c.ψ ∣_ M₀) κ ⟶ c.U := pullback.fst (c.ψ ∣_ M₀) κ ≫ (c.ψ ⁻¹ᵁ M₀).ι
    let ψ' := pullback.snd (c.ψ ∣_ M₀) κ ≫ ν
    Etale γ ∧ (∃ x', γ.base x' = x) ∧
      Etale (γ ≫ c.φ) ∧ w ∈ Set.range (γ ≫ c.φ).base ∧
      Set.range ((γ ≫ c.φ) ≫ f).base ⊆ (V' : Set B) ∧ Etale ψ' ∧
      ψ' ≫ (𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.fst
        (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r') ↦ V'.topIso.inv (u' i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r') →₀ ℕ)) ⟶
              Γ(V'.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ'))) ≫ V'.ι =
        (γ ≫ c.φ) ≫ f ∧
      DW.comap (γ ≫ c.φ) = ((monoidToricBoundary k Q').comap
        ((𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.snd
          (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin r') ↦ V'.topIso.inv (u' i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r') →₀ ℕ)) ⟶
                Γ(V'.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ'))))).comap ψ' := by
  intro γ ψ'
  have hγψ : γ ≫ c.ψ = pullback.snd (c.ψ ∣_ M₀) κ ≫ κ ≫ M₀.ι := by
    simp only [γ, Category.assoc]
    rw [← morphismRestrict_ι, ← Category.assoc, pullback.condition, Category.assoc]
  haveI : Etale (pullback.fst (c.ψ ∣_ M₀) κ) := inferInstance
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI : Etale γ := by simp only [γ]; infer_instance
  haveI : Etale (γ ≫ c.φ) := inferInstance
  haveI : Etale ψ' := by simp only [ψ']; infer_instance
  have hx' : ∃ x', γ.base x' = x := by
    haveI : Surjective (pullback.fst (c.ψ ∣_ M₀) κ) := inferInstance
    obtain ⟨z, hz⟩ := (pullback.fst (c.ψ ∣_ M₀) κ).surjective (⟨x, hx₀⟩ : c.ψ ⁻¹ᵁ M₀)
    refine ⟨z, ?_⟩
    simp only [γ, Scheme.Hom.comp_base, TopCat.comp_app]
    rw [hz]
    rfl
  obtain ⟨x', hx'⟩ := hx'
  have hpr : ψ' ≫ (𝔸(ULift.{u} (Fin m'); _) ↘ _) ≫ pullback.fst
        (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r') ↦ V'.topIso.inv (u' i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r') →₀ ℕ)) ⟶
              Γ(V'.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ'))) ≫ V'.ι =
        (γ ≫ c.φ) ≫ f :=
    pr_aux γ c.φ f c.ψ _ c.pr_comp_ψ _ ν _ κ M₀.ι hν hγψ
  refine ⟨inferInstance, ⟨x', hx'⟩, inferInstance, ⟨x', ?_⟩, ?_, inferInstance, hpr, ?_⟩
  · simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    rw [hx', hx]
  · exact range_aux V' _ _ _ _ hpr
  · exact comap_aux γ c.φ c.ψ _ κ M₀.ι ν _ _ _ c.comap_eq hbd hγψ

end MMP
