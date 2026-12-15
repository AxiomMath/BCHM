module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toroidal.Resolution.EquivariantSncResolution
public import MMP.AlgebraicGeometry.Toroidal.RemoveHorizontalDivisors
public import MMP.AlgebraicGeometry.Toroidal.EquivariantToroidalization

/-!
# Equivariant toroidalization with smooth source and no horizontal boundary

Let `f : X → B` be a surjective morphism of projective varieties over an algebraically closed
field `k` of characteristic zero, let a finite group `G` act on `X` by automorphisms `γ` with
`f ∘ γ = f`, and let `Z ⊊ B` be a closed subset. Then there are

* a smooth projective variety `B'` with a reduced snc divisor `D_{B'}` (so that `(B', D_{B'})` is
  an snc pair) and a projective birational morphism `m_B : B' → B` with `m_B⁻¹(Z) ⊆ Supp D_{B'}`
  and `Ex(m_B) ⊆ Supp D_{B'}`;
* a smooth projective variety `X'` with an action of `G`, a `G`-equivariant projective birational
  morphism `m_X : X' → X` and a `G`-invariant surjective morphism `f' : X' → B'` with
  `f ∘ m_X = m_B ∘ f'`,

such that every closed point of `X'` has a toroidal chart of `f'` with respect to
`(f'⁻¹(Supp D_{B'})_red, D_{B'})` whose cone `(σ, φ)` satisfies `φ(v_ρ) ≠ 0` for every ray `ρ`
of `σ`. In particular `f'` has no horizontal boundary.

## Main results

* `exists_equivariant_toroidalization_smooth`: equivariant toroidalization of `f` with smooth
  source `X'` and no horizontal boundary.

## Implementation notes

* The varieties are `k`-schemes: `B` has structure morphism `sB`, and `X`, `B'`, `X'` are
  `k`-schemes through `f ≫ sB`, `m_B ≫ sB` and `f' ≫ m_B ≫ sB`. Abramovich and Karu work over `ℂ`;
  the statement is made over any algebraically closed field of characteristic zero.
* Abramovich and Karu also assume that the generic fibre of `f` is geometrically integral over
  `k(B)`. The construction does not use this, so it is not a hypothesis.
* `f` is not assumed projective: this follows from `X` being projective over `k` and `B` being
  separated over `k`.
* An action of `G` on a scheme `V` is a group homomorphism `G →* Aut V`. Equivariance of `m_X`
  is `(ρ' γ) ≫ m_X = m_X ≫ (ρ γ)` and invariance of `f'` is `(ρ' γ) ≫ f' = f'`.
* The ray condition is stated for every `v ∈ N` with `ρ = ℝ_{≥0} (1 ⊗ v)`; the primitive
  generator `v_ρ` is such an element and every other one is a positive multiple of it, so this is
  the same assertion.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], Theorem 2.1 and
  Proposition 3.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u v

namespace MMP

open MMP.Mori

/-- A universally closed dominant morphism is surjective. -/
private theorem tzn2_surjective_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y) [IsDominant f]
    [UniversallyClosed f] : Surjective f :=
  surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range

/-- A proper birational morphism is surjective. -/
private theorem tzn2_surjective_of_isProjective_of_isBirational {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hp : IsProjective f) (hb : Mori.IsBirationalMorphism f) : Surjective f := by
  haveI : IsDominant f := Mori.IsBirationalMorphism.isDominant hb
  haveI : IsProper f := (MMP.isGrothendieckProjective_permanence.2.1 f hp).1
  exact tzn2_surjective_of_isDominant f

/-- A composite of birational morphisms of irreducible schemes is birational. -/
private theorem tzn2_isBirationalMorphism_comp {V X' X : Scheme.{u}} [IrreducibleSpace V]
    [IrreducibleSpace X'] [IrreducibleSpace X] {g : V ⟶ X'} {μ : X' ⟶ X}
    (hg : Mori.IsBirationalMorphism g) (hμ : Mori.IsBirationalMorphism μ) :
    Mori.IsBirationalMorphism (g ≫ μ) := by
  have : Nonempty V := (IrreducibleSpace.isIrreducible_univ V).nonempty.to_subtype.map Subtype.val
  have : Nonempty X' :=
    (IrreducibleSpace.isIrreducible_univ X').nonempty.to_subtype.map Subtype.val
  obtain ⟨Wg, hWgne, hWg⟩ := Mori.IsBirationalMorphism.exists_isOpenImmersion hg
  obtain ⟨Wμ, hWμne, hWμ⟩ := Mori.IsBirationalMorphism.exists_isOpenImmersion hμ
  obtain ⟨x₀, hx₀⟩ := hWgne
  obtain ⟨y, ⟨w, rfl⟩, hy⟩ := nonempty_preirreducible_inter
    (Wg.ι ≫ g).isOpenEmbedding.isOpen_range Wμ.isOpen ⟨_, (⟨x₀, hx₀⟩ : Wg.toScheme), rfl⟩ hWμne
  let U : V.Opens := Wg ⊓ g ⁻¹ᵁ Wμ
  have hwU : w.1 ∈ U := ⟨w.2, hy⟩
  have h1 : IsOpenImmersion (U.ι ≫ g) := by
    rw [← Scheme.homOfLE_ι V (inf_le_left : U ≤ Wg), Category.assoc]
    infer_instance
  have hrange : Set.range (U.ι ≫ g) ⊆ Set.range Wμ.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2.2
  have hfac := IsOpenImmersion.lift_fac Wμ.ι (U.ι ≫ g) hrange
  have : IsOpenImmersion (IsOpenImmersion.lift Wμ.ι (U.ι ≫ g) hrange ≫ Wμ.ι) := by
    rwa [hfac]
  have : IsOpenImmersion (IsOpenImmersion.lift Wμ.ι (U.ι ≫ g) hrange) :=
    IsOpenImmersion.of_comp _ Wμ.ι
  have hU : IsOpenImmersion (U.ι ≫ g ≫ μ) := by
    rw [← Category.assoc, ← hfac, Category.assoc]
    infer_instance
  let V' : X.Opens := (U.ι ≫ g ≫ μ).opensRange
  have hle : U ≤ (g ≫ μ) ⁻¹ᵁ V' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE (g ≫ μ) U V' ⟨_, hwU⟩
    ⟨_, ⟨⟨w.1, hwU⟩, rfl⟩⟩ hle ?_
  have e : (g ≫ μ).resLE V' U hle = (U.ι ≫ g ≫ μ).isoOpensRange.hom := by
    rw [← cancel_mono V'.ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.isoOpensRange_hom_ι]
  rw [e]
  infer_instance

/-- If `g ≫ β` is surjective, `g` is universally closed, and some nonempty open of the
irreducible `B'` maps into the biregular locus of `β`, then `g` is surjective. -/
private theorem tzn2_surjective_of_comp {Z' B' B : Scheme.{u}} (g : Z' ⟶ B') (β : B' ⟶ B)
    [UniversallyClosed g] [IrreducibleSpace B'] (hs : Surjective (g ≫ β)) {W : Set B'}
    (hWne : W.Nonempty) (hWβ : W ⊆ β ⁻¹' (biregularLocus β : Set B)) : Surjective g := by
  have hiso : IsIso (β ∣_ biregularLocus β) := isBiregular_biregularLocus β
  have hinj : Function.Injective (β ∣_ biregularLocus β) :=
    (β ∣_ biregularLocus β).isOpenEmbedding.injective
  have hsub : (β ⁻¹ᵁ biregularLocus β : Set B') ⊆ Set.range g := by
    intro y hy
    obtain ⟨z, hz⟩ := hs.surj (β y)
    have hz' : β (g z) = β y := hz
    have hgz : g z ∈ (β ⁻¹ᵁ biregularLocus β : Set B') := by
      change β (g z) ∈ biregularLocus β
      rw [hz']; exact hy
    let a : (β ⁻¹ᵁ biregularLocus β).toScheme := ⟨g z, hgz⟩
    let b : (β ⁻¹ᵁ biregularLocus β).toScheme := ⟨y, hy⟩
    have hab : (β ∣_ biregularLocus β) a = (β ∣_ biregularLocus β) b := Subtype.ext (by
      rw [morphismRestrict_base_coe, morphismRestrict_base_coe]; exact hz')
    exact ⟨z, congrArg Subtype.val (hinj hab)⟩
  have hne : (β ⁻¹ᵁ biregularLocus β : Set B').Nonempty := hWne.mono hWβ
  have hd : Dense (Set.range g) :=
    ((β ⁻¹ᵁ biregularLocus β).isOpen.dense hne).mono hsub
  have hcl : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  refine ⟨fun y => ?_⟩
  have : y ∈ closure (Set.range g) := by rw [hd.closure_eq]; trivial
  rw [hcl.closure_eq] at this
  exact this

/-- The generic point of an integral scheme lies outside the support of every divisor. -/
private theorem tzn2_genericPoint_notMem_supp {X : Scheme.{u}} [IsIntegral X] (D : Divisor X) :
    genericPoint X ∉ (D.supp : Set X) := by
  intro hmem
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr hE)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- **Equivariant toroidalization with smooth source and no horizontal boundary.** Let `f : X ⟶ B`
be a surjective morphism of projective varieties over `k`, with `X` a `k`-scheme through `f ≫ sB`;
let a finite group `G` act on `X` by `ρ` over `B`, and let `Z ⊊ B` be a closed subset. Then there
are an snc pair `(B', D_{B'})` with `B'` projective, a projective birational `m_B : B' ⟶ B` with
`m_B⁻¹(Z) ⊆ Supp D_{B'}` and `Ex(m_B) ⊆ Supp D_{B'}`, a smooth projective variety `X'` with a
`G`-action `ρ'`, a `G`-equivariant projective birational `m_X : X' ⟶ X` and a `G`-invariant
surjective `f' : X' ⟶ B'` with `m_X ≫ f = f' ≫ m_B`, such that every closed point of `X'` has a
toroidal chart of `f'` with respect to `(f'⁻¹(Supp D_{B'})_red, D_{B'})` whose cone `(σ, φ)` has
`φ v ≠ 0` for every ray `ρ` of `σ` and every `v` generating `ρ`. -/
@[mmp "thm_tzn2_toroidalization"]
public theorem exists_equivariant_toroidalization_smooth {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : X ⟶ B)
    (hB : Mori.IsProjectiveVariety k sB) (hX : Mori.IsProjectiveVariety k (f ≫ sB))
    (hf : Surjective f) {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hρ : ∀ γ : G, (ρ γ).asIso.hom ≫ f = f)
    (Z : TopologicalSpace.Closeds B) (hZ : Z ≠ ⊤) :
    ∃ (B' : Scheme.{u}) (DB' : Divisor B') (mB : B' ⟶ B),
      IsSNCPair (mB ≫ sB) DB' ∧ Mori.IsProjectiveVariety k (mB ≫ sB) ∧
      IsProjective mB ∧ Mori.IsBirationalMorphism mB ∧
      mB ⁻¹' (Z : Set B) ⊆ DB'.supp ∧
      (Mori.exceptionalSet mB : Set B') ⊆ DB'.supp ∧
      ∃ (X' : Scheme.{u}) (f' : X' ⟶ B') (ρ' : G →* Aut X') (mX : X' ⟶ X),
        IsSmoothVariety k (f' ≫ mB ≫ sB) ∧ Mori.IsProjectiveVariety k (f' ≫ mB ≫ sB) ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ mX = mX ≫ (ρ γ).asIso.hom) ∧
        IsProjective mX ∧ Mori.IsBirationalMorphism mX ∧
        (∀ γ : G, (ρ' γ).asIso.hom ≫ f' = f') ∧
        Surjective f' ∧
        mX ≫ f = f' ≫ mB ∧
        ∀ x ∈ closedPoints X',
          ∃ c : ToroidalChart (mB ≫ sB) DB' f' (preimageDivisor f' DB'.supp) x,
            letI := c.addCommGroup
            ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
              PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
                ρ c.σ →
              ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
              c.φ v ≠ 0 := by
  classical
  haveI hBv : AlgebraicGeometry.IsVariety k sB := hB.toIsVariety
  haveI hXv : AlgebraicGeometry.IsVariety k (f ≫ sB) := hX.toIsVariety
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsIntegral B := hBv.toIsIntegral
  have hfp : IsProjective f :=
    IsProjective.of_comp f sB ((isProjectiveVariety_iff_isProjective' k _).1 hX).2
  have hΔ : (⊥ : TopologicalSpace.Closeds X) ≠ ⊤ := by
    intro h
    have : genericPoint X ∈ ((⊤ : TopologicalSpace.Closeds X) : Set X) := trivial
    rw [← h] at this
    exact this
  obtain ⟨B', DB', β, hSNC, hB'proj, hβp, hβb, hZpre, hEx, Z', g', ρ', ζ, DZ', -, hZ'proj,
    hζeq, hζp, hζb, hg'inv, hcomm, -, -, hDZG, -, -, -, htor⟩ :=
    exists_equivariant_toroidalization sB f hB hX hf hfp ρ hρ ⊥ hΔ (fun γ => by simp) Z hZ
  haveI hB'v : AlgebraicGeometry.IsVariety k (β ≫ sB) := hB'proj.toIsVariety
  haveI hZ'v : AlgebraicGeometry.IsVariety k (g' ≫ β ≫ sB) := hZ'proj.toIsVariety
  haveI : IsIntegral B' := hB'v.toIsIntegral
  haveI : IsIntegral Z' := hZ'v.toIsIntegral
  have hZ'p : IsProjective (g' ≫ β ≫ sB) :=
    ((isProjectiveVariety_iff_isProjective' k _).1 hZ'proj).2
  have hg'p : IsProjective g' := IsProjective.of_comp g' (β ≫ sB) hZ'p
  haveI : IsProper g' := (MMP.isGrothendieckProjective_permanence.2.1 g' hg'p).1
  have hζs : Surjective ζ := tzn2_surjective_of_isProjective_of_isBirational ζ hζp hζb
  have hg's : Surjective g' := by
    have hs : Surjective (g' ≫ β) := by
      rw [← hcomm]; exact ⟨fun b => by
        obtain ⟨x, rfl⟩ := hf.surj b
        obtain ⟨z, rfl⟩ := hζs.surj x
        exact ⟨z, by simp⟩⟩
    refine tzn2_surjective_of_comp g' β hs (W := (DB'.supp : Set B')ᶜ)
      ⟨genericPoint B', tzn2_genericPoint_notMem_supp DB'⟩ ?_
    intro y hy
    by_contra h
    exact hy (hEx ((mem_exceptionalSet).2 h))
  obtain ⟨X', r, Φ, hsm, hX'p, hrp, hrb, -, hΦ, -, htor'⟩ :=
    IsToroidal.exists_equivariant_snc_resolution hSNC.toIsSNCPair hZ'v hZ'p htor ρ'
      (fun γ => by rw [← Category.assoc, hg'inv γ]) (fun γ => hDZG γ)
  haveI := hsm
  haveI : IsIntegral X' := hsm.toIsIntegral
  have hrs : Surjective r := tzn2_surjective_of_isProjective_of_isBirational r hrp hrb
  haveI : IsDominant (r ≫ g') := by
    haveI : Surjective (r ≫ g') := ⟨(hg's.surj.comp hrs.surj : Function.Surjective _)⟩
    infer_instance
  haveI hX'v : AlgebraicGeometry.IsVariety k ((r ≫ g') ≫ β ≫ sB) := by
    rw [Category.assoc]; infer_instance
  haveI : Smooth ((r ≫ g') ≫ β ≫ sB) := by
    rw [Category.assoc]; infer_instance
  refine ⟨B', DB', β, hSNC.toIsSNCPair, hB'proj, hβp, hβb, hZpre, hEx, X', r ≫ g', Φ, r ≫ ζ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc]; exact hsm
  · rw [Category.assoc]
    exact (isProjectiveVariety_iff_isProjective' k _).2 ⟨inferInstance, hX'p⟩
  · intro γ
    rw [← Category.assoc, (hΦ γ).1, Category.assoc, hζeq γ, Category.assoc]
  · refine IsProjective.of_comp (r ≫ ζ) (f ≫ sB) ?_
    rw [Category.assoc, ← Category.assoc ζ, hcomm]
    simpa only [Category.assoc] using hX'p
  · exact tzn2_isBirationalMorphism_comp hrb hζb
  · intro γ
    rw [← Category.assoc, (hΦ γ).1, Category.assoc, hg'inv γ]
  · exact ⟨(hg's.surj.comp hrs.surj : Function.Surjective _)⟩
  · rw [Category.assoc, hcomm, Category.assoc]
  · intro x hx
    obtain ⟨c, -, hc⟩ :=
      IsToroidal.exists_toroidalChart_preimageDivisor_isSmooth hSNC.toIsSNCPair hX'v htor' hx
    exact ⟨c, hc⟩

end MMP

end
