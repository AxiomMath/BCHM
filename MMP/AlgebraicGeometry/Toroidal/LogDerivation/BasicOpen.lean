module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenBaseChange
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeDimensionRank
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeDimensionRank

/-!
# Logarithmic derivations on a basic open of an arbitrary affine open

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `Spec A ⊆ W` an affine open and
`g ∈ A`. Then the logarithmic derivations relative to `B` over the basic open `D(g) = Spec A_g` are
the localization at `g` of those over `Spec A`: the map `A_g ⊗_A 𝒟_{W/B}(Spec A) → 𝒟_{W/B}(D(g))`,
`c ⊗ δ ↦ c δ|_{D(g)}`, is an isomorphism. Unlike
`IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations_basicOpen`, the affine open
`Spec A` need not lie over an affine open of `B`.

## Main results

* `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations_basicOpen_of_affine`: the
  logarithmic derivations relative to `B` over `D(g)` are the base change to `A_g` of those over an
  arbitrary affine open `Spec A`.

## Implementation notes

* As in `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations_basicOpen`, a section of
  `𝒟_{W/B}` over an affine open `V ⊆ W` is recorded by the `ℤ`-derivation it induces on `Γ(W, V)`
  through `Scheme.Opens.topIso`, and `A_g = Γ(W, D(g))` is an `A`-algebra through the restriction
  map.
* The map `c ⊗ δ ↦ c δ|_{D(g)}` is pinned down by its values on the image of `A`: the image of
  `c ⊗ δ` sends `a|_{D(g)}` to `c · (δ a)|_{D(g)}`; a derivation of the localization `A_g` is
  determined by these values.
* Abramovich, Temkin and Włodarczyk also assume an affine open `Spec R ⊆ B` with
  `D(g) ⊆ f⁻¹(Spec R)`. Neither side of the isomorphism involves `R`, and the argument covers
  `Spec A` by basic opens lying over affine opens of `B` anyway, so this hypothesis is omitted.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

universe u

namespace MMP

open AffLocAux Helpers_lem_tzn1_mk_derivative_ideal_coherent in
/-- Localisation of the logarithmic derivations of an arbitrary affine open at a basic open,
as a base change, together with the formula for the localisation map. -/
private theorem exists_isBaseChange_logDerivations_basicOpen_of_affine_aux {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (A : W.affineOpens) (g : Γ(W, A.1)) :
    letI : Algebra Γ(W, A.1) Γ(W, W.basicOpen g) :=
      (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom.toAlgebra
    ∃ (r : Submodule.span Γ(W, A.1)
          {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
                (A.1.ι ≫ f).c,
              IsLogDerivation (DW.comap A.1.ι) δ ∧
                ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))} →ₗ[Γ(W, A.1)]
        Submodule.span Γ(W, W.basicOpen g)
          {d : Derivation ℤ Γ(W, W.basicOpen g) Γ(W, W.basicOpen g) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit
                (W.basicOpen g).toScheme.presheaf).Derivation
                ((W.basicOpen g).ι ≫ f).c,
              IsLogDerivation (DW.comap (W.basicOpen g).ι) δ ∧
                ∀ a, d a = (W.basicOpen g).topIso.hom
                  (δ.d (X := op ⊤) ((W.basicOpen g).topIso.inv a))}),
      IsBaseChange Γ(W, W.basicOpen g) r ∧
        ∀ (m : Submodule.span Γ(W, A.1)
          {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
                (A.1.ι ≫ f).c,
              IsLogDerivation (DW.comap A.1.ι) δ ∧
                ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}) (a : Γ(W, A.1)),
          (r m : Derivation ℤ Γ(W, W.basicOpen g) Γ(W, W.basicOpen g))
            (algebraMap _ _ a) =
          algebraMap _ _ ((m : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) := by
  letI inst : Algebra Γ(W, A.1) Γ(W, W.basicOpen g) :=
    (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom.toAlgebra
  change ∃ r : logSpan DW f A.1 →ₗ[Γ(W, A.1)] logSpan DW f (W.basicOpen g),
    IsBaseChange Γ(W, W.basicOpen g) r ∧ _
  let α : Γ(W, A.1) →+* Γ(W, W.basicOpen g) := rs (W.basicOpen_le g)
  have hα : α.Etale :=
    Helpers_lem_tzn1_etale_derivations.etale_res A.2 (A.2.basicOpen g) (W.basicOpen_le g)
  haveI : IsLocalization.Away g Γ(W, W.basicOpen g) := A.2.isLocalization_basicOpen g
  have hmem : ∀ m ∈ logSpan DW f A.1, extDer α hα m ∈ logSpan DW f (W.basicOpen g) := by
    intro m hm
    obtain ⟨δA, hδA, hmδ⟩ := exists_FD_of_mem_logSpan hm
    have : extDer α hα m = derOf (δA.restrict (W.basicOpen_le g)) (W.basicOpen g) le_rfl := by
      symm
      apply extDer_eq
      intro a
      show δA.d (W.basicOpen g) _ (α a) = α (m a)
      rw [hmδ]
      exact δA.res le_rfl (W.basicOpen_le g) a
    rw [this]
    exact derOf_mem_logSpan (logFD_restrict hδA _)
  let r : logSpan DW f A.1 →ₗ[Γ(W, A.1)] logSpan DW f (W.basicOpen g) :=
    { toFun := fun m => ⟨extDer α hα m.1, hmem m.1 m.2⟩
      map_add' := fun m₁ m₂ => by
        apply Subtype.ext
        symm
        refine extDer_eq α hα _ _ (fun a => ?_)
        show extDer α hα m₁.1 (α a) + extDer α hα m₂.1 (α a) = α ((m₁.1 + m₂.1) a)
        rw [extDer_apply, extDer_apply, ← map_add]
        rfl
      map_smul' := fun c m => by
        apply Subtype.ext
        symm
        refine extDer_eq α hα _ _ (fun a => ?_)
        show c • extDer α hα m.1 (α a) = α ((c • m.1) a)
        rw [extDer_apply, Algebra.smul_def]
        show α c * α (m.1 a) = α (c * m.1 a)
        rw [map_mul] }
  refine ⟨r, ?_, fun m a => extDer_apply α hα m.1 a⟩
  haveI : IsLocalizedModule (Submonoid.powers g) r :=
    { map_units := fun s => by
        have hu : IsUnit (algebraMap Γ(W, A.1) Γ(W, W.basicOpen g) (s : Γ(W, A.1))) :=
          IsLocalization.map_units _ s
        have hu2 := (Module.End.isUnit_iff _).1 (hu.map (algebraMap Γ(W, W.basicOpen g)
          (Module.End Γ(W, W.basicOpen g) (logSpan DW f (W.basicOpen g)))))
        refine (Module.End.isUnit_iff _).2 ?_
        convert hu2 using 1
      surj := fun y => by
        obtain ⟨δ'', hδ'', hy⟩ := exists_FD_of_mem_logSpan y.2
        obtain ⟨n, δ, hδ, hEq⟩ := exists_FD_pow hW A.2 g δ'' hδ''
        refine ⟨(⟨derOf δ A.1 le_rfl, derOf_mem_logSpan hδ⟩, ⟨g ^ n, n, rfl⟩), ?_⟩
        apply Subtype.ext
        show _ = extDer α hα (derOf δ A.1 le_rfl)
        refine extDer_eq α hα _ _ (fun a => ?_)
        show (g ^ n) • (y.1 (α a)) = α (δ.d A.1 le_rfl a)
        rw [hy, Algebra.smul_def, map_pow]
        have h1 := hEq (W.basicOpen g) le_rfl (α a)
        have h2 := δ.res le_rfl (W.basicOpen_le g) a
        exact h1.trans h2
      exists_of_eq := fun {x₁ x₂} h => by
        have h0 : r (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
        obtain ⟨ε, hε, hmε⟩ := exists_FD_of_mem_logSpan (x₁ - x₂).2
        have h00 : ∀ a : Γ(W, A.1), α ((x₁ - x₂).1 a) = 0 := by
          intro a
          have := congrArg (fun z : logSpan DW f (W.basicOpen g) => z.1 (α a)) h0
          rw [← extDer_apply α hα]
          exact this
        have hz : ∀ (X : W.Opens) (hX : X ≤ W.basicOpen g) (a : Γ(W, X)),
            ε.d X (hX.trans (W.basicOpen_le g)) a = 0 := by
          intro X hX a
          exact FD.eq_of_affine ε (FD.zero f A.1) A.2 (W.basicOpen_le g) (W.basicOpen_le g)
            (fun a => by
              rw [ε.res le_rfl (W.basicOpen_le g) a, ← hmε]
              exact h00 a) X hX a
        obtain ⟨m, hm⟩ := exists_pow_killed hW A.2 g ε hε hz
        refine ⟨⟨g ^ m, m, rfl⟩, ?_⟩
        rw [← sub_eq_zero, ← smul_sub]
        apply Subtype.ext
        ext a
        have := hm A.1 le_rfl a
        rw [rs_self, ← hmε] at this
        exact this }
  exact IsLocalizedModule.isBaseChange (Submonoid.powers g) Γ(W, W.basicOpen g) r

/-- **Logarithmic derivations on a basic open of an arbitrary affine open.** Let `(W, D_W, f)` be
a log smooth `B`-scheme, `Spec A ⊆ W` an affine open and `g ∈ A`. Then the map
`A_g ⊗_A 𝒟_{W/B}(Spec A) → 𝒟_{W/B}(D(g))`, `c ⊗ δ ↦ c δ|_{D(g)}`, is an isomorphism. Here the
logarithmic derivations over an affine open are recorded by the derivations they induce on the
ring of sections, and `A_g = Γ(W, D(g))`. -/
@[mmp "lem_tzn1_al_chart_dimension_rank_basic_open"]
public theorem IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations_basicOpen_of_affine
    {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (A : W.affineOpens) (g : Γ(W, A.1)) :
    letI : Algebra Γ(W, A.1) Γ(W, W.basicOpen g) :=
      (W.presheaf.map (homOfLE (W.basicOpen_le g)).op).hom.toAlgebra
    let MA : Submodule Γ(W, A.1) (Derivation ℤ Γ(W, A.1) Γ(W, A.1)) := Submodule.span _
      {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
          (A.1.ι ≫ f).c,
        IsLogDerivation (DW.comap A.1.ι) δ ∧
          ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}
    let Mg : Submodule Γ(W, W.basicOpen g)
        (Derivation ℤ Γ(W, W.basicOpen g) Γ(W, W.basicOpen g)) := Submodule.span _
      {d | ∃ δ : (PresheafOfModulesOfCommRing.unit (W.basicOpen g).toScheme.presheaf).Derivation
          ((W.basicOpen g).ι ≫ f).c,
        IsLogDerivation (DW.comap (W.basicOpen g).ι) δ ∧
          ∀ a, d a = (W.basicOpen g).topIso.hom
            (δ.d (X := op ⊤) ((W.basicOpen g).topIso.inv a))}
    ∃ e : Γ(W, W.basicOpen g) ⊗[Γ(W, A.1)] MA ≃ₗ[Γ(W, W.basicOpen g)] Mg,
      ∀ (c : Γ(W, W.basicOpen g)) (d : MA) (a : Γ(W, A.1)),
        (e (c ⊗ₜ d) : Derivation ℤ Γ(W, W.basicOpen g) Γ(W, W.basicOpen g))
            (algebraMap _ _ a) =
          c * algebraMap _ _ ((d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) := by
  intro MA Mg
  obtain ⟨r, hr, hrv⟩ := exists_isBaseChange_logDerivations_basicOpen_of_affine_aux hW A g
  refine ⟨hr.equiv, fun c d a => ?_⟩
  rw [hr.equiv_tmul]
  have h1 : ((c • r d : Mg) : Derivation ℤ Γ(W, W.basicOpen g) Γ(W, W.basicOpen g)) =
      c • (r d : Derivation ℤ Γ(W, W.basicOpen g) Γ(W, W.basicOpen g)) := rfl
  rw [h1, Derivation.smul_apply, smul_eq_mul, hrv d a]

end MMP
