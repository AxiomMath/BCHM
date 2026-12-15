module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.ReducedFibres.ToricChartNormalization
public import MMP.AlgebraicGeometry.Normalization.SmoothBaseChange
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Pullbacks.FiberPoints
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.BaseChange

/-!
# The normalized base change over a toroidal chart and a Kummer chart

Let `f : X → B` be a morphism of varieties over an algebraically closed field `k` of
characteristic zero, and let a toroidal chart of `f` at `x` be given, with snc chart
`(q : V → B, b'', z, i)` with `n` coordinates, lattice data `(N, σ, φ)`, `p : W → X ×_B V`, `w`
and `c : W → X_σ ×_{𝔸^n} V`. Let `β : B' → B` be a morphism from a variety, `X'` the
normalization of `X ×_B B'` and `f' : X' → B'` the normalization map followed by the second
projection; let `x' ∈ X'` be a closed point over `x`. Let `q' : V' → B'` be étale, `z' : V' → 𝔸^n`
smooth and `r : V' → V` with `q ∘ r = β ∘ q'` and `z ∘ r = [m] ∘ z'`, where
`[m](t_l)_l = (t_l^{m_l})_l` for positive integers `m_l`, and let `b''' ∈ V'` be a closed point
with `q'(b''') = f'(x')` and `r(b''') = b''`. Let
`N^♭ = {n ∈ N : m_j ∣ ⟨e_j^*, φ(n)⟩ for all j}` and `φ^♭ : N^♭ → ℤ^n`,
`n ↦ (⟨e_j^*, φ(n)⟩ / m_j)_j`. Then there are a scheme `W^ν`, a finite nonempty set `C`, étale
morphisms `p^ν : W^ν → X' ×_{B'} V'` and `c^ν : W^ν → ∐_{γ ∈ C} X_{σ, N^♭} ×_{𝔸^n} V'` (the fibre
products formed with `X_{φ^♭}` and `z'`) with `pr_{V'} ∘ p^ν = pr_{V'} ∘ c^ν`, and a closed point
`w^ν ∈ W^ν` with `pr_{X'}(p^ν(w^ν)) = x'` and `pr_{V'}(p^ν(w^ν)) = b'''`.

## Main results

* `ToroidalChart.exists_etale_normalizationScheme_pullback_sigma`: the existence of `W^ν`, `C`,
  `p^ν`, `c^ν` and `w^ν` as above.

## Implementation notes

* The base field is an algebraically closed field `k` of characteristic zero in place of `ℂ`.
  `B'` is a variety over `k` through `β ≫ s_B`, and `V'` is a `k`-scheme through
  `q' ≫ β ≫ s_B`.
* The normalization of `X ×_B B'` is `AlgebraicGeometry.Scheme.normalizationScheme`, formed under
  the finiteness `hY` of the irreducible components of quasi-compact opens, with normalization
  morphism `AlgebraicGeometry.Scheme.normalization`.
* The map `z' : V' → 𝔸^n` is recorded by its coordinates `z'_j ∈ Γ(V', 𝒪)`, as in `IsSNCChart`, and
  `z ∘ r = [m] ∘ z'` says that `r^*` sends `z_j` to `z'_j ^ {m_j}`.
* The sublattice `N^♭` is any submodule `Nb` of `N` with `n ∈ Nb ↔ ∀ j, m_j ∣ φ(n)_j`, and `φ^♭`
  any homomorphism with `m_j * φ^♭(n)_j = φ(n)_j`; both are determined by these conditions. The
  cone `σ`, regarded in `N^♭_ℝ`, is its preimage under the real extension of the inclusion
  `N^♭ ⊆ N`. The toric morphism `X_{φ^♭}` is followed by the identification of the orthant's toric
  variety with `𝔸^n`, as in `ToroidalChart`.
* The projection of the disjoint union to `V'` is `Sigma.desc` of the second projections.
* It is not assumed that `(B, D_B)` is an snc pair, that `X` is normal, that `D_X` is reduced,
  that `x` is closed or that `V'` is a variety; `X` is only assumed to be a variety, and `x` is
  closed because `x'` is.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], §5
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

attribute [local instance] ToroidalChart.addCommGroup

section Aux

variable {X B B' V V' : Scheme.{u}}

/-- The comparison `(X ×_B B') ×_{B'} V' ⟶ X ×_B V` for `r ≫ q = q' ≫ β`. -/
private noncomputable def kRho (f : X ⟶ B) (β : B' ⟶ B) (q : V ⟶ B) (q' : V' ⟶ B') (r : V' ⟶ V)
    (hqr : r ≫ q = q' ≫ β) : pullback (pullback.snd f β) q' ⟶ pullback f q :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst f β) (pullback.snd _ _ ≫ r) (by
    simp [pullback.condition, pullback.condition_assoc, hqr])

private theorem kRho_fst (f : X ⟶ B) (β : B' ⟶ B) (q : V ⟶ B) (q' : V' ⟶ B') (r : V' ⟶ V)
    (hqr : r ≫ q = q' ≫ β) :
    kRho f β q q' r hqr ≫ pullback.fst f q = pullback.fst _ _ ≫ pullback.fst f β := by
  simp [kRho]

private theorem kRho_snd (f : X ⟶ B) (β : B' ⟶ B) (q : V ⟶ B) (q' : V' ⟶ B') (r : V' ⟶ V)
    (hqr : r ≫ q = q' ≫ β) :
    kRho f β q q' r hqr ≫ pullback.snd f q = pullback.snd _ _ ≫ r := by
  simp [kRho]

private theorem isPullback_kRho (f : X ⟶ B) (β : B' ⟶ B) (q : V ⟶ B) (q' : V' ⟶ B')
    (r : V' ⟶ V) (hqr : r ≫ q = q' ≫ β) :
    IsPullback (kRho f β q q' r hqr) (pullback.snd (pullback.snd f β) q') (pullback.snd f q) r := by
  have h1 : IsPullback (pullback.fst (pullback.snd f β) q') (pullback.snd (pullback.snd f β) q')
      (pullback.snd f β) q' := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.fst f β) (pullback.snd f β) f β := IsPullback.of_hasPullback _ _
  have h3 : IsPullback (pullback.fst f q) (pullback.snd f q) f q := IsPullback.of_hasPullback _ _
  have houter := IsPullback.paste_horiz h1 h2
  have houter' : IsPullback (kRho f β q q' r hqr ≫ pullback.fst f q)
      (pullback.snd (pullback.snd f β) q') f (r ≫ q) := by
    rw [kRho_fst, hqr]; exact houter
  exact IsPullback.of_right houter' (kRho_snd f β q q' r hqr) h3

private theorem isPullback_pullbackMap {S A V V' : Scheme.{u}} (g : S ⟶ A) (hZ : V ⟶ A)
    (hZ' : V' ⟶ A) (r : V' ⟶ V) (h : r ≫ hZ = hZ') :
    IsPullback (pullback.lift (pullback.fst g hZ') (pullback.snd g hZ' ≫ r)
      (by rw [pullback.condition, ← h, Category.assoc])) (pullback.snd g hZ')
      (pullback.snd g hZ) r := by
  subst h
  have h1 : IsPullback (pullback.fst g hZ) (pullback.snd g hZ) g hZ :=
    IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.fst g (r ≫ hZ)) (pullback.snd g (r ≫ hZ)) g (r ≫ hZ) :=
    IsPullback.of_hasPullback _ _
  refine IsPullback.of_right (by simpa using h2) (by simp) h1

/-- Pulling back a chart `p : W ⟶ X ×_B V`, `cc : W ⟶ Q` along `r : V' ⟶ V`. -/
private theorem exists_pulledBackChart {W : Scheme.{u}} (f : X ⟶ B) (β : B' ⟶ B) (q : V ⟶ B)
    (q' : V' ⟶ B') (r : V' ⟶ V) (hqr : r ≫ q = q' ≫ β)
    (p : W ⟶ pullback f q) [Etale p] {S A : Scheme.{u}} (gt : S ⟶ A) (hZ : V ⟶ A) (hZ' : V' ⟶ A)
    (hrz : r ≫ hZ = hZ') (cc : W ⟶ pullback gt hZ) [Etale cc]
    (hcs : cc ≫ pullback.snd gt hZ = p ≫ pullback.snd f q) :
    ∃ (W' : Scheme.{u}) (a : W' ⟶ W) (p' : W' ⟶ pullback (pullback.snd f β) q')
      (c' : W' ⟶ pullback gt hZ'),
      Etale p' ∧ Etale c' ∧ c' ≫ pullback.snd gt hZ' = p' ≫ pullback.snd _ q' ∧
      a ≫ p = p' ≫ kRho f β q q' r hqr ∧
      IsPullback a (p' ≫ pullback.snd _ q') (p ≫ pullback.snd f q) r := by
  have hρ := isPullback_kRho f β q q' r hqr
  have hpb : IsPullback (pullback.snd p (kRho f β q q' r hqr))
      (pullback.fst p (kRho f β q q' r hqr)) (kRho f β q q' r hqr) p :=
    (IsPullback.of_hasPullback p (kRho f β q q' r hqr)).flip
  have hWV : IsPullback (pullback.fst p (kRho f β q q' r hqr))
      (pullback.snd p (kRho f β q q' r hqr) ≫ pullback.snd _ q') (p ≫ pullback.snd f q) r :=
    (IsPullback.paste_horiz hpb hρ.flip).flip
  have hcond : (pullback.fst p (kRho f β q q' r hqr) ≫ cc ≫ pullback.fst gt hZ) ≫ gt =
      (pullback.snd p (kRho f β q q' r hqr) ≫ pullback.snd _ q') ≫ hZ' := by
    have h1 := congrArg (fun t => t ≫ hZ) hWV.w
    simp only [Category.assoc] at h1 ⊢
    rw [pullback.condition, ← Category.assoc cc, hcs, ← hrz]
    simpa using h1
  refine ⟨_, pullback.fst p (kRho f β q q' r hqr), pullback.snd p (kRho f β q q' r hqr),
    pullback.lift (pullback.fst p (kRho f β q q' r hqr) ≫ cc ≫ pullback.fst gt hZ)
      (pullback.snd p (kRho f β q q' r hqr) ≫ pullback.snd _ q') hcond, inferInstance, ?_, ?_,
    pullback.condition, hWV⟩
  · have hQ := isPullback_pullbackMap gt hZ hZ' r hrz
    have hleft := IsPullback.of_right (h₁₂ := pullback.snd gt hZ')
      (h₂₂ := pullback.snd gt hZ) (v₁₁ := pullback.fst p (kRho f β q q' r hqr))
      (h₁₁ := pullback.lift (pullback.fst p (kRho f β q q' r hqr) ≫ cc ≫ pullback.fst gt hZ)
      (pullback.snd p (kRho f β q q' r hqr) ≫ pullback.snd _ q') hcond)
      (by rw [pullback.lift_snd, hcs]; exact hWV.flip) ?_ hQ.flip
    · exact MorphismProperty.of_isPullback (P := @Etale) hleft.flip inferInstance
    · refine pullback.hom_ext ?_ ?_
      · simp
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst]
        rw [← Category.assoc _ (pullback.snd gt hZ') r, pullback.lift_snd, hcs]
        exact hWV.w.symm
  · simp

/-- The comparison `(Z ×_{B'} V') ⟶ (Y ×_{B'} V')` induced by `ν : Z ⟶ Y`. -/
private noncomputable def kM {Z Y B' V' : Scheme.{u}} (ν : Z ⟶ Y) (s : Y ⟶ B') (q' : V' ⟶ B') :
    pullback (ν ≫ s) q' ⟶ pullback s q' :=
  pullback.lift (pullback.fst (ν ≫ s) q' ≫ ν) (pullback.snd (ν ≫ s) q')
    (by simp [pullback.condition])

private theorem kM_fst {Z Y B' V' : Scheme.{u}} (ν : Z ⟶ Y) (s : Y ⟶ B') (q' : V' ⟶ B') :
    kM ν s q' ≫ pullback.fst s q' = pullback.fst (ν ≫ s) q' ≫ ν := by simp [kM]

private theorem kM_snd {Z Y B' V' : Scheme.{u}} (ν : Z ⟶ Y) (s : Y ⟶ B') (q' : V' ⟶ B') :
    kM ν s q' ≫ pullback.snd s q' = pullback.snd (ν ≫ s) q' := by simp [kM]

private theorem isPullback_kM {Z Y B' V' : Scheme.{u}} (ν : Z ⟶ Y) (s : Y ⟶ B')
    (q' : V' ⟶ B') :
    IsPullback (pullback.fst (ν ≫ s) q') (kM ν s q') ν (pullback.fst s q') := by
  have h1 : IsPullback (pullback.fst s q') (pullback.snd s q') s q' :=
    IsPullback.of_hasPullback _ _
  have h2 : IsPullback (pullback.fst (ν ≫ s) q') (pullback.snd (ν ≫ s) q') (ν ≫ s) q' :=
    IsPullback.of_hasPullback _ _
  refine (IsPullback.of_right (h₁₂ := pullback.snd s q') (h₂₂ := s) ?_ ?_ h1.flip).flip
  · simpa [kM_snd] using h2.flip
  · exact kM_fst ν s q'

/-- Normalization commutes with the étale base changes along `q'` and `p'`. -/
private theorem exists_normPullback {Y W' : Scheme.{u}} (s : Y ⟶ B') (q' : V' ⟶ B') [Etale q']
    (p' : W' ⟶ pullback s q') [Etale p']
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite) :
    ∃ (hW' : ∀ U : W'.Opens, IsCompact (U : Set W') → (irreducibleComponents U).Finite)
      (e : pullback (p' ≫ pullback.fst s q') (Y.normalization hY) ≅
        W'.normalizationScheme hW')
      (g : pullback (p' ≫ pullback.fst s q') (Y.normalization hY) ⟶
        pullback (Y.normalization hY ≫ s) q'),
      e.hom ≫ W'.normalization hW' = pullback.fst _ _ ∧ Etale g ∧
      g ≫ pullback.fst _ _ = pullback.snd _ _ ∧
      g ≫ pullback.snd _ _ = pullback.fst _ _ ≫ p' ≫ pullback.snd _ _ := by
  have hW' := finite_irreducibleComponents_of_smooth (p' ≫ pullback.fst s q') hY
  obtain ⟨e, he⟩ :=
    MMP.exists_iso_pullback_normalization_of_smooth (p' ≫ pullback.fst s q') hY hW'
  have hcond' : pullback.snd (p' ≫ pullback.fst s q') (Y.normalization hY) ≫
      (Y.normalization hY ≫ s) =
      (pullback.fst (p' ≫ pullback.fst s q') (Y.normalization hY) ≫ p' ≫ pullback.snd s q') ≫
        q' := by
    rw [← Category.assoc, ← pullback.condition]
    simp only [Category.assoc]
    rw [pullback.condition (f := s) (g := q')]
  set g := pullback.lift (pullback.snd (p' ≫ pullback.fst s q') (Y.normalization hY))
    (pullback.fst (p' ≫ pullback.fst s q') (Y.normalization hY) ≫ p' ≫ pullback.snd s q')
    hcond' with hg
  have hg1 : g ≫ pullback.fst _ _ = pullback.snd _ _ := by simp [hg]
  have hg2 : g ≫ pullback.snd _ _ = pullback.fst _ _ ≫ p' ≫ pullback.snd _ _ := by simp [hg]
  refine ⟨hW', e, g, he, ?_, hg1, hg2⟩
  have hkM := isPullback_kM (Y.normalization hY) s q'
  have houter : IsPullback (g ≫ pullback.fst (Y.normalization hY ≫ s) q')
      (pullback.fst (p' ≫ pullback.fst s q') (Y.normalization hY)) (Y.normalization hY)
      (p' ≫ pullback.fst s q') := by
    rw [hg1]
    exact (IsPullback.of_hasPullback (p' ≫ pullback.fst s q') (Y.normalization hY)).flip
  have hw : g ≫ kM (Y.normalization hY) s q' =
      pullback.fst (p' ≫ pullback.fst s q') (Y.normalization hY) ≫ p' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, kM_fst, ← Category.assoc g, hg1, pullback.condition]
    · rw [Category.assoc, Category.assoc, kM_snd, hg2]
  have hleft := IsPullback.of_right (h₁₂ := pullback.fst (Y.normalization hY ≫ s) q')
    (h₂₂ := pullback.fst s q') houter hw hkM
  exact MorphismProperty.of_isPullback (P := @Etale) hleft.flip inferInstance

/-- On a closed point of a scheme of finite type, residue fields are `k`; hence `κ(f x) ⟶ κ(x)`
is bijective. -/
private theorem residueFieldMap_bijective_of_isClosed' {k : Type u} [Field k] [IsAlgClosed k]
    {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : X ⟶ B)
    [LocallyOfFiniteType (f ≫ sB)] (x : X) (hx : IsClosed ({x} : Set X)) :
    Function.Bijective (f.residueFieldMap x) := by
  obtain ⟨c1, -, -⟩ := closedPoints_of_locallyOfFiniteType_field k
  have h1 := (c1 (f ≫ sB) x).1 hx
  rw [Scheme.residueFieldMap_comp] at h1
  have h1' : Function.Bijective (⇑(f.residueFieldMap x).hom ∘ ⇑(sB.residueFieldMap (f x)).hom) :=
    h1
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  exact Function.Surjective.of_comp h1'.2

/-- Two points of `X ×_B B'` with the same images in `X` and `B'` coincide, when the image in `X`
is a closed point of a scheme of finite type over `k`. -/
private theorem pullback_point_unique' {k : Type u} [Field k] [IsAlgClosed k]
    {X B B' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} (f : X ⟶ B) (g : B' ⟶ B)
    [LocallyOfFiniteType (f ≫ sB)]
    (y₁ y₂ : (pullback f g : Scheme.{u}))
    (h₁ : (pullback.fst f g).base y₁ = (pullback.fst f g).base y₂)
    (h₂ : (pullback.snd f g).base y₁ = (pullback.snd f g).base y₂)
    (hx : IsClosed ({(pullback.fst f g).base y₁} : Set X)) : y₁ = y₂ := by
  have hcond : f.base ((pullback.fst f g).base y₁) = g.base ((pullback.snd f g).base y₁) := by
    have := congrArg (fun F => F.base y₁) (pullback.condition (f := f) (g := g))
    exact this
  let T : Scheme.Pullback.Triplet f g := ⟨(pullback.fst f g).base y₁, (pullback.snd f g).base y₁,
    f.base ((pullback.fst f g).base y₁), rfl, hcond.symm⟩
  have hbij := residueFieldMap_bijective_of_isClosed' sB f _ hx
  haveI : IsIso (f.residueFieldMap T.x) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have hT : Subsingleton (PrimeSpectrum T.tensor) := by
    unfold Scheme.Pullback.Triplet.tensor
    exact subsingleton_primeSpectrum_pushout _ _ (Field.toIsField _)
  haveI : Subsingleton {t : (pullback f g : Scheme.{u}) //
      (pullback.fst f g).base t = T.x ∧ (pullback.snd f g).base t = T.y} :=
    (pullbackFiberEquivPrimeSpectrumTensor T).subsingleton
  have := Subsingleton.elim (⟨y₁, rfl, rfl⟩ : {t : (pullback f g : Scheme.{u}) //
      (pullback.fst f g).base t = T.x ∧ (pullback.snd f g).base t = T.y})
    ⟨y₂, h₁.symm, h₂.symm⟩
  exact congrArg Subtype.val this

/-- Points of a pullback square lying over a compatible pair of points. -/
private theorem exists_point_of_isPullback {P X Y S : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback a b f g) (x : X) (y : Y)
    (hxy : f.base x = g.base y) : ∃ z : P, a.base z = x ∧ b.base z = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y hxy
  refine ⟨h.isoPullback.inv.base z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]; exact hz1
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd]; exact hz2

private theorem coe_comap_eq {N : Type} [AddCommGroup N]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (Nb : Submodule ℤ N) :
    ((σ.comap (Nb.subtype.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) :
      Set (ℝ ⊗[ℤ] Nb)) =
      (Nb.subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)) := by
  first | rfl | exact Set.ext fun _ => Iff.rfl | simp

private theorem mapsTo_nb {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    {m : Fin n → ℕ} (hm : ∀ j, 0 < m j)
    (Nb : Submodule ℤ N) (φb : Nb →ₗ[ℤ] (Fin n → ℤ))
    (hφb : ∀ (x : Nb) (j : Fin n), (m j : ℤ) * φb x j = φ x j) :
    Set.MapsTo (φb.baseChange ℝ) ((Nb.subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} := by
  intro u hu j
  have key : ∀ v,
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (φ.baseChange ℝ (Nb.subtype.baseChange ℝ v)) (1 ⊗ₜ LinearMap.proj j) =
      (m j : ℝ) * pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (φb.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [← hφb]; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm j)).1
    (le_of_le_of_eq (hφσ hu j) (key u))

/-- The toric normalization lemma, for an arbitrary lattice `N^♭` with the divisibility property
and an arbitrary set `S` equal to the preimage of the cone. -/
private theorem exists_toric_normalization_of_nb
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (hφ : Function.Surjective (φ.baseChange ℚ))
    {m : Fin n → ℕ} (hm : ∀ j, 0 < m j)
    (Nb : Submodule ℤ N) (hNb : ∀ x : N, x ∈ Nb ↔ ∀ j, (m j : ℤ) ∣ φ x j)
    (φb : Nb →ₗ[ℤ] (Fin n → ℤ)) (hφb : ∀ (x : Nb) (j : Fin n), (m j : ℤ) * φb x j = φ x j)
    (S : Set (ℝ ⊗[ℤ] Nb)) (hS : S = (Nb.subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)))
    (hmaps : Set.MapsTo (φb.baseChange ℝ) S
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    {V' : Scheme.{u}} (sV' : V' ⟶ Spec (.of k)) (z' : Fin n → Γ(V', ⊤))
    (hz' : Smooth (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down))
    {W' : Scheme.{u}}
    (c' : W' ⟶ pullback
      (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
          (fun _ _ => rfl) hφσ ≫
        AffineSpace.homOfVector
          (Spec.map (CommRingCat.ofHom (algebraMap k _)))
          (fun j : ULift.{u} (Fin n) =>
            (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              rw [AddMonoidAlgebra.coeff_single]
              refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
              simp only [Finset.coe_singleton, Set.singleton_subset_iff]
              exact fun _ hu => hu j.down⟩))
      (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down ^ m j.down))
    (hc' : Etale c')
    (hW' : ∀ U : W'.Opens, IsCompact (U : Set W') → (irreducibleComponents U).Finite) :
    ∃ (C : Type u) (_ : Finite C) (_ : Nonempty C)
      (cν : W'.normalizationScheme hW' ⟶ ∐ fun _ : C => pullback
        (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φb φb.dualMap
            (fun _ _ => rfl) (σ := S)
            (σ' := {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ]
                Module.Dual ℤ (Fin n → ℤ)).flip u (1 ⊗ₜ LinearMap.proj j)}) hmaps ≫
          AffineSpace.homOfVector
            (Spec.map (CommRingCat.ofHom (algebraMap k _)))
            (fun j : ULift.{u} (Fin n) =>
              (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
                classical
                rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
                rw [AddMonoidAlgebra.coeff_single]
                refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
                simp only [Finset.coe_singleton, Set.singleton_subset_iff]
                exact fun _ hu => hu j.down⟩))
        (AffineSpace.homOfVector sV' fun j : ULift.{u} (Fin n) ↦ z' j.down)),
      Etale cν ∧
        cν ≫ Sigma.desc (fun _ => pullback.snd _ _) =
          W'.normalization hW' ≫ c' ≫ pullback.snd _ _ := by
  subst hS
  have hNb' : Nb = Submodule.comap φ
      (Submodule.pi Set.univ fun j => Ideal.span {(m j : ℤ)}) :=
    Submodule.ext fun x => by
      rw [hNb]
      simp [Submodule.mem_comap, Submodule.mem_pi, Ideal.mem_span_singleton]
  subst hNb'
  have key := PointedCone.IsRationalPolyhedral.exists_etale_normalizationScheme_sigma_pullback
    (k := k) (σ := σ) hσ hσs (φ := φ) hφσ hφ (m := m) hm (φ' := φb) hφb sV' z' hz' c' hc' hW'
  obtain ⟨C, hC, hne, cν, he, hc⟩ := key
  exact ⟨C, hC, hne, cν, he, hc⟩

private theorem iso_inv_hom_base_apply {X Y : Scheme.{u}} (e : X ≅ Y) (u : X) :
    e.inv.base (e.hom.base u) = u := by
  have := congrArg (fun F => F.base u) e.hom_inv_id
  simpa using this

private theorem eq_of_specializes_of_isClosed {T : Type*} [TopologicalSpace T] {a b : T}
    (h : a ⤳ b) (ha : IsClosed ({a} : Set T)) : b = a := by
  have := specializes_iff_mem_closure.mp h
  rwa [ha.closure_eq] at this

/-- The closed point of `W' ×_{X ×_B B'} X'` lying over `x'` and a closed point of `V'`. -/
private theorem exists_closed_point_over {k : Type u} [Field k] [IsAlgClosed k]
    {X B B' V V' W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} (f : X ⟶ B) (β : B' ⟶ B)
    (q : V ⟶ B) (q' : V' ⟶ B') (r : V' ⟶ V) (hqr : r ≫ q = q' ≫ β) [Etale q']
    [hXlft : LocallyOfFiniteType (f ≫ sB)] [hB'lft : LocallyOfFiniteType (β ≫ sB)]
    (p : W ⟶ pullback f q) (a : W' ⟶ W) (p' : W' ⟶ pullback (pullback.snd f β) q') [Etale p']
    (hap : a ≫ p = p' ≫ kRho f β q q' r hqr)
    (hWV : IsPullback a (p' ≫ pullback.snd _ q') (p ≫ pullback.snd f q) r)
    (hY : ∀ U : (pullback f β).Opens, IsCompact (U : Set ↥(pullback f β)) →
      (irreducibleComponents U).Finite)
    (x : X) (x' : (pullback f β).normalizationScheme hY) (hx' : IsClosed ({x'} : Set _))
    (hx'x : ((pullback f β).normalization hY ≫ pullback.fst f β).base x' = x)
    (b''' : V') (hb''' : IsClosed ({b'''} : Set V'))
    (hq'b : q'.base b''' =
      ((pullback f β).normalization hY ≫ pullback.snd f β).base x')
    (w : W) (hw1 : (p ≫ pullback.fst f q).base w = x)
    (hw2 : (p ≫ pullback.snd f q).base w = r.base b''') :
    ∃ u : ↥(pullback (p' ≫ pullback.fst (pullback.snd f β) q')
        ((pullback f β).normalization hY)),
      IsClosed ({u} : Set _) ∧
      (pullback.snd (p' ≫ pullback.fst (pullback.snd f β) q')
        ((pullback f β).normalization hY)).base u = x' ∧
      (pullback.fst (p' ≫ pullback.fst (pullback.snd f β) q')
        ((pullback f β).normalization hY) ≫ p' ≫ pullback.snd (pullback.snd f β) q').base u =
        b''' := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : LocallyOfFiniteType β := locallyOfFiniteType_of_comp β sB
  haveI hfstlft : LocallyOfFiniteType (pullback.fst f β ≫ f ≫ sB) := inferInstance
  haveI hfin : IsFinite ((pullback f β).normalization hY) :=
    Scheme.isFinite_normalization
      (isNagataScheme_of_locallyOfFiniteType_over_field k (pullback.fst f β ≫ f ≫ sB)) hY
  haveI hνlft : LocallyOfFiniteType ((pullback f β).normalization hY) := inferInstance
  haveI hνlft2 : LocallyOfFiniteType ((pullback f β).normalization hY ≫
      pullback.fst f β ≫ f ≫ sB) := inferInstance
  obtain ⟨c1, c2, c3⟩ := closedPoints_of_locallyOfFiniteType_field k
  have hxc : IsClosed ({x} : Set X) := by
    have h := c3 ((pullback f β).normalization hY ≫ pullback.fst f β ≫ f ≫ sB) (f ≫ sB)
      ((pullback f β).normalization hY ≫ pullback.fst f β) (Category.assoc _ _ _) x' hx'
    rw [← hx'x]; exact h
  obtain ⟨w0, hw0a, hw0b⟩ := exists_point_of_isPullback hWV w b''' hw2
  have hfst0 : (pullback.fst f β).base
      ((p' ≫ pullback.fst (pullback.snd f β) q').base w0) = x := by
    have heq1 : (p' ≫ pullback.fst (pullback.snd f β) q') ≫ pullback.fst f β =
        a ≫ p ≫ pullback.fst f q := by
      rw [← Category.assoc a, hap]; simp [kRho_fst]
    calc (pullback.fst f β).base ((p' ≫ pullback.fst (pullback.snd f β) q').base w0)
        = ((p' ≫ pullback.fst (pullback.snd f β) q') ≫ pullback.fst f β).base w0 := rfl
      _ = (a ≫ p ≫ pullback.fst f q).base w0 := by rw [heq1]
      _ = (p ≫ pullback.fst f q).base (a.base w0) := rfl
      _ = x := by rw [hw0a]; exact hw1
  have hsnd0 : (pullback.snd f β).base
      ((p' ≫ pullback.fst (pullback.snd f β) q').base w0) = q'.base b''' := by
    have heq2 : (p' ≫ pullback.fst (pullback.snd f β) q') ≫ pullback.snd f β =
        (p' ≫ pullback.snd (pullback.snd f β) q') ≫ q' := by
      simp [pullback.condition]
    calc (pullback.snd f β).base ((p' ≫ pullback.fst (pullback.snd f β) q').base w0)
        = ((p' ≫ pullback.snd (pullback.snd f β) q') ≫ q').base w0 := by rw [← heq2]; rfl
      _ = q'.base ((p' ≫ pullback.snd (pullback.snd f β) q').base w0) := rfl
      _ = q'.base b''' := by rw [hw0b]
  have hψ : (p' ≫ pullback.fst (pullback.snd f β) q').base w0 =
      ((pullback f β).normalization hY).base x' :=
    pullback_point_unique' (sB := sB) f β _ _ (hfst0.trans hx'x.symm) (hsnd0.trans hq'b)
      (by rw [hfst0]; exact hxc)
  obtain ⟨u0, hu0a, hu0b⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := p' ≫ pullback.fst (pullback.snd f β) q') (g := (pullback f β).normalization hY)
    w0 x' hψ
  haveI : LocallyOfFiniteType (pullback.fst (p' ≫ pullback.fst (pullback.snd f β) q')
      ((pullback f β).normalization hY) ≫
      p' ≫ pullback.fst (pullback.snd f β) q' ≫ pullback.fst f β ≫ f ≫ sB) := inferInstance
  obtain ⟨u, hu, huc⟩ := c2 (pullback.fst (p' ≫ pullback.fst (pullback.snd f β) q')
      ((pullback f β).normalization hY) ≫
      p' ≫ pullback.fst (pullback.snd f β) q' ≫ pullback.fst f β ≫ f ≫ sB)
    (closure {u0}) isClosed_closure ⟨u0, subset_closure rfl⟩
  have hspec : u0 ⤳ u := specializes_iff_mem_closure.mpr hu
  refine ⟨u, huc, ?_, ?_⟩
  · have h : x' ⤳ (pullback.snd (p' ≫ pullback.fst (pullback.snd f β) q')
        ((pullback f β).normalization hY)).base u := by
      rw [← hu0b]; exact hspec.map (Scheme.Hom.continuous _)
    exact eq_of_specializes_of_isClosed h hx'
  · have hb0 : (pullback.fst (p' ≫ pullback.fst (pullback.snd f β) q')
        ((pullback f β).normalization hY) ≫ p' ≫ pullback.snd (pullback.snd f β) q').base u0 =
        b''' := by
      show (p' ≫ pullback.snd (pullback.snd f β) q').base
        ((pullback.fst (p' ≫ pullback.fst (pullback.snd f β) q')
          ((pullback f β).normalization hY)).base u0) = b'''
      rw [hu0a]; exact hw0b
    have h : b''' ⤳ (pullback.fst (p' ≫ pullback.fst (pullback.snd f β) q')
        ((pullback f β).normalization hY) ≫ p' ≫ pullback.snd (pullback.snd f β) q').base u := by
      rw [← hb0]; exact hspec.map (Scheme.Hom.continuous _)
    exact eq_of_specializes_of_isClosed h hb'''

end Aux

set_option maxHeartbeats 1000000 in
/-- **The normalized base change over a toroidal chart and a Kummer chart.** Let `c` be a toroidal
chart of `f : X ⟶ B` at `x`, `β : B' ⟶ B` a morphism from a variety, `X'` the normalization of
`X ×_B B'` with `f' : X' ⟶ B'`, and `x' ∈ X'` a closed point over `x`. Let `q' : V' ⟶ B'` be
étale, `z' : V' ⟶ 𝔸^n` smooth and `r : V' ⟶ V` with `r ≫ q = q' ≫ β` and `r^* z_j = z'_j ^ m_j`
for positive `m_j`, and `b''' ∈ V'` closed with `q'(b''') = f'(x')` and `r(b''') = b''`. With
`N^♭ = {n : ∀ j, m_j ∣ φ(n)_j}` and `m_j * φ^♭(n)_j = φ(n)_j`, there are a scheme `W^ν`, a finite
nonempty `C` and étale `p^ν : W^ν ⟶ X' ×_{B'} V'`, `c^ν : W^ν ⟶ ∐_C X_{σ, N^♭} ×_{𝔸^n} V'` over
`V'`, and a closed point `w^ν` with `p^ν(w^ν)` over `x'` and `b'''`. -/
@[mmp "lem_tsr_ak_reduced_fibres_given_cover_local_normalization"]
public theorem ToroidalChart.exists_etale_normalizationScheme_pullback_sigma
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B B' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hX : AlgebraicGeometry.IsVariety k (f ≫ sB))
    {DX : Divisor X} {x : X} (c : ToroidalChart sB DB f DX x)
    (β : B' ⟶ B) (hB' : AlgebraicGeometry.IsVariety k (β ≫ sB))
    (hY : ∀ U : (pullback f β).Opens, IsCompact (U : Set ↥(pullback f β)) →
      (irreducibleComponents U).Finite)
    (x' : (pullback f β).normalizationScheme hY) (hx' : IsClosed ({x'} : Set _))
    (hx'x : ((pullback f β).normalization hY ≫ pullback.fst f β).base x' = x)
    {V' : Scheme.{u}} (q' : V' ⟶ B') [Etale q'] (z' : Fin c.n → Γ(V', ⊤))
    (hz' : Smooth (AffineSpace.homOfVector (q' ≫ β ≫ sB) fun j : ULift.{u} (Fin c.n) ↦
      z' j.down))
    (r : V' ⟶ c.V) (m : Fin c.n → ℕ) (hm : ∀ j, 0 < m j)
    (hqr : r ≫ c.q = q' ≫ β) (hzr : ∀ j, r.appTop (c.z j) = z' j ^ m j)
    (b''' : V') (hb''' : IsClosed ({b'''} : Set V'))
    (hq'b : q'.base b''' =
      ((pullback f β).normalization hY ≫ pullback.snd f β).base x')
    (hrb : r.base b''' = c.b')
    (Nb : Submodule ℤ c.N) (hNb : ∀ n : c.N, n ∈ Nb ↔ ∀ j, (m j : ℤ) ∣ c.φ n j)
    (φb : Nb →ₗ[ℤ] (Fin c.n → ℤ)) (hφb : ∀ (n : Nb) (j : Fin c.n), (m j : ℤ) * φb n j = c.φ n j) :
    ∃ (Wν : Scheme.{u}) (C : Type u) (_ : Finite C) (_ : Nonempty C)
      (pν : Wν ⟶ pullback ((pullback f β).normalization hY ≫ pullback.snd f β) q')
      (cν : Wν ⟶ ∐ fun _ : C => pullback
        (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φb φb.dualMap
            (fun _ _ => rfl)
            (σ := ((c.σ.comap (Nb.subtype.baseChange ℝ) :
              _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) : Set (ℝ ⊗[ℤ] Nb)))
            (σ' := {u | ∀ j : Fin c.n, 0 ≤ pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ]
                Module.Dual ℤ (Fin c.n → ℤ)).flip u (1 ⊗ₜ LinearMap.proj j)})
            (by
              intro u hu j
              have key : ∀ v,
                  pairingBaseChange ℝ
                    (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ]
                      Module.Dual ℤ (Fin c.n → ℤ)).flip
                    (c.φ.baseChange ℝ (Nb.subtype.baseChange ℝ v)) (1 ⊗ₜ LinearMap.proj j) =
                  (m j : ℝ) * pairingBaseChange ℝ
                    (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ]
                      Module.Dual ℤ (Fin c.n → ℤ)).flip
                    (φb.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) := by
                intro v
                induction v using TensorProduct.induction_on with
                | zero => simp
                | tmul a b => simp [← hφb]; ring
                | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
              exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm j)).1
                (le_of_le_of_eq (c.mapsTo hu j) (key u))) ≫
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
        (AffineSpace.homOfVector (q' ≫ β ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ z' j.down))
      (wν : Wν),
      Etale pν ∧ Etale cν ∧
      pν ≫ pullback.snd _ q' = cν ≫ Sigma.desc (fun _ => pullback.snd _ _) ∧
      IsClosed ({wν} : Set Wν) ∧
      (pν ≫ pullback.fst _ q').base wν = x' ∧
      (pν ≫ pullback.snd _ q').base wν = b''' := by
  classical
  haveI hXlft : LocallyOfFiniteType (f ≫ sB) := hX.toLocallyOfFiniteType
  haveI hB'lft : LocallyOfFiniteType (β ≫ sB) := hB'.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : LocallyOfFiniteType β := locallyOfFiniteType_of_comp β sB
  haveI := c.etale_p
  haveI := c.etale_c
  have hrz : r ≫ AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z j.down) =
      AffineSpace.homOfVector (q' ≫ β ≫ sB)
        (fun j : ULift.{u} (Fin c.n) => z' j.down ^ m j.down) := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, AffineSpace.homOfVector_over, AffineSpace.homOfVector_over,
        ← Category.assoc, hqr, Category.assoc]
    · intro i
      rw [Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply,
        AffineSpace.homOfVector_appTop_coord, hzr]
  have h1 : Etale c.c := inferInstance
  have key0 := exists_pulledBackChart (f := f) (β := β) (q := c.q) (q' := q') (r := r)
    (hqr := hqr) (p := c.p) (gt := _) (hZ := _) (hZ' := _) (cc := c.c) (hrz := hrz)
  have key1 := key0 c.c_snd
  obtain ⟨W', a, p', c', hp'e, hc'e, hc's, hap, hWV⟩ := key1
  haveI := hp'e
  have hqe : Etale q' := inferInstance
  have key2 := @exists_normPullback B' V' (pullback f β) W' (pullback.snd f β) q' hqe p' hp'e hY
  obtain ⟨hW', e, g, he, hge, hg1, hg2⟩ := key2
  haveI := hge
  haveI := hc'e
  haveI := c.free
  haveI := c.finite
  have hS := coe_comap_eq (σ := c.σ) Nb
  have hmaps : Set.MapsTo (φb.baseChange ℝ)
      ((c.σ.comap (Nb.subtype.baseChange ℝ) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Nb)) :
        Set (ℝ ⊗[ℤ] Nb))
      {u | ∀ j : Fin c.n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} := by
    rw [hS]; exact mapsTo_nb c.mapsTo hm Nb φb hφb
  have key3 := exists_toric_normalization_of_nb (k := k) (σ := c.σ) c.isRationalPolyhedral
    c.salient (φ := c.φ) c.mapsTo c.surjective (m := m) hm Nb hNb φb hφb _ hS hmaps
    (q' ≫ β ≫ sB) z' hz' c' hc'e hW'
  obtain ⟨C, hC, hne, cν, hcνe, hcν⟩ := key3
  have hpt := @exists_closed_point_over k _ _ X B B' c.V V' c.W W' sB f β c.q q' r hqr _ hXlft
    hB'lft c.p a p' hp'e hap hWV hY x x' hx' hx'x b''' hb''' hq'b c.w c.fst_apply
    (c.snd_apply.trans hrb.symm)
  obtain ⟨u, huc, hsndu, hbu⟩ := hpt
  refine ⟨W'.normalizationScheme hW', C, hC, hne, e.inv ≫ g, cν, e.hom.base u, inferInstance,
    hcνe, ?_, ?_, ?_, ?_⟩
  · rw [hcν, hc's, Category.assoc, hg2, ← he]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · have h : IsClosed (e.hom.base '' ({u} : Set _)) :=
      (Scheme.homeoOfIso e).isClosedMap {u} huc
    rw [Set.image_singleton] at h
    exact h
  · have h : (e.inv ≫ g) ≫ pullback.fst _ q' = e.inv ≫ pullback.snd _ _ := by
      rw [Category.assoc, hg1]
    rw [h]
    change (pullback.snd (p' ≫ pullback.fst (pullback.snd f β) q')
      ((pullback f β).normalization hY)).base (e.inv.base (e.hom.base u)) = x'
    rw [iso_inv_hom_base_apply]; exact hsndu
  · have h : (e.inv ≫ g) ≫ pullback.snd _ q' = e.inv ≫ pullback.fst _ _ ≫ p' ≫
        pullback.snd _ q' := by
      rw [Category.assoc, hg2]
    rw [h]
    change (pullback.fst (p' ≫ pullback.fst (pullback.snd f β) q')
      ((pullback f β).normalization hY) ≫ p' ≫ pullback.snd (pullback.snd f β) q').base
      (e.inv.base (e.hom.base u)) = b'''
    rw [iso_inv_hom_base_apply]; exact hbu

end MMP
