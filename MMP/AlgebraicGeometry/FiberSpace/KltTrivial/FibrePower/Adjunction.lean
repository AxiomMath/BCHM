module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Boundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RootFunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePowerSmoothInCodimOne
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.GenericFibreGeometricallyIntegral
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.SurfaceContractionNullFace
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Adjunction on fibre powers of a semistable root model

Let `f : (X, B) → Y` be a klt-trivial fibration with form `Ω` and data `(b, φ, D)`, and let
`(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model of `f`, with root cover `π : X̃ → X`,
discriminant `B_T` and moduli part `M_T` (computed with `K_T = div_T(ω_T)`). For the `s`-th fibre
power `h^{(s)} : V^{(s)} = V ×_T ⋯ ×_T V → T`, with relative canonical divisor
`K^{(s)} = ∑ᵢ (K_{V/T})^{[i]}`, boundary `B^{(s)} = ∑ᵢ (B_V)^{[i]}` and root function
`ψ^{(s)} = ∏ᵢ pᵢ^* ψ_V`, one has
`K^{(s)} + B^{(s)} + div(ψ^{(s)}) = s (h^{(s)})^*(B_T + M_T)`.

Both sides are `ℚ`-divisors on the normal scheme `V^{(s)}`, so it suffices to compare them on the
open subset `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)`, which contains every point of codimension one. There each
`pᵢ` maps to the smooth locus `V^sm` of `h`, and pulling the adjunction formula
`K_{V/T} + B_V + div(ψ_V) = h^*(B_T + M_T)` on `V` back along `pᵢ` and summing over `i` gives the
formula.

## Main results

The adjunction formula `K^{(s)} + B^{(s)} + div(ψ^{(s)}) = s (h^{(s)})^*(B_T + M_T)` on the `s`-th
fibre power of a semistable root model is, in the namespace `Flips.IsSemistableRootModel`,
`fibrePowerRelativeCanonicalDivisor_add_fibrePowerBoundary_add_principalDivisor_eq_nsmul_pullback`.

## Implementation notes

* The discriminant and the moduli part are functions on the prime divisors of `T` with real
  values. As for the adjunction formula on `V`, the statement takes a `ℚ`-Cartier `ℚ`-divisor `E`
  on `T` whose coefficients are those of `B_T + M_T`, and `(h^{(s)})^* E` is
  `Mori.QDivisor.pullback` along `h^{(s)} = WidePullback.base`, under the support condition that
  `h^{(s)}` maps no generic point of a component of `V^{(s)}` into `Supp E`.
* `K^{(s)}`, `B^{(s)}` and `ψ^{(s)}` are `Flips.fibrePowerRelativeCanonicalDivisor`,
  `Flips.fibrePowerBoundary` and `Flips.fibrePowerRootFunction`, taken with `p = ρ ≫ π` and with
  the `ℚ`-Cartier property of `K_X + B` given by `Flips.IsKltTrivialFibration`. The pull-back of
  rational functions along the projections `pᵢ` needs them to map generic points of components to
  generic points; this holds because `h` is flat, and is a hypothesis.
* The fibre power is a normal projective variety; the instances `IsLocallyNoetherian`, `IsNormal`
  and `CompactSpace` on it, which principal divisors and pull-backs of `ℚ`-divisors need, are
  assumed, as are the instances on `V`, `ρ`, `π ∘ ρ` and `h` making the objects of the model
  defined.
* [Ambro2004] works over `ℂ`. Here `k` is any algebraically closed field of characteristic zero:
  this is what the comparison on `V^{(s)}_∘` uses, through the smoothness of `h` in codimension one
  and the geometric integrality of its generic fibre. The case `s = 0`, excluded in [Ambro2004],
  reads `0 = 0`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The generic point of an irreducible component is maximal for the specialization order. -/
private theorem isMax_componentGenericPoint {X : Scheme.{u}} (Z : irreducibleComponents X) :
    IsMax (componentGenericPoint X Z) := by
  intro b hb
  have hb' : b ⤳ componentGenericPoint X Z := hb
  have hZ := isGenericPoint_componentGenericPoint X Z
  have h1 : Z.1 ⊆ closure {b} := by
    rw [← hZ.def]
    exact hb'.closure_subset
  have h2 : closure {b} ⊆ Z.1 := Z.2.2 isIrreducible_singleton.closure h1
  have h3 : b ∈ closure {componentGenericPoint X Z} := by
    rw [hZ.def]
    exact h2 (subset_closure rfl)
  exact specializes_iff_mem_closure.mpr h3

/-- A maximal point of the specialization order is the generic point of a component. -/
private theorem exists_componentGenericPoint_eq {X : Scheme.{u}} {x : X} (hx : IsMax x) :
    ∃ Z : irreducibleComponents X, componentGenericPoint X Z = x := by
  have hirr : IsIrreducible (closure {x} : Set X) := isIrreducible_singleton.closure
  have hmax : closure {x} ∈ irreducibleComponents X := by
    refine ⟨hirr, fun s hs hle => ?_⟩
    have hg := hs.isGenericPoint_genericPoint_closure
    have hxs : x ∈ s := hle (subset_closure rfl)
    have hxy : x ∈ closure {hs.genericPoint} := by rw [hg.def]; exact subset_closure hxs
    have h1 : x ≤ hs.genericPoint := specializes_iff_mem_closure.mpr hxy
    have h2 : hs.genericPoint ≤ x := hx h1
    calc s ⊆ closure s := subset_closure
      _ = closure {hs.genericPoint} := hg.def.symm
      _ ⊆ closure {x} := (show x ⤳ hs.genericPoint from h2).closure_subset
  exact ⟨⟨_, hmax⟩, (isGenericPoint_componentGenericPoint X ⟨_, hmax⟩).eq isGenericPoint_closure⟩

private theorem isMax_ι {X : Scheme.{u}} (U : X.Opens) {y : U.toScheme}
    (hy : ∀ b : U.toScheme, b ⤳ y → y ⤳ b) : IsMax (U.ι y) := by
  intro b hb
  have hb' : b ⤳ U.ι y := hb
  have hbU : b ∈ U := hb'.mem_open U.isOpen y.2
  have h1 : (⟨b, hbU⟩ : U.toScheme) ⤳ y :=
    U.ι.isOpenEmbedding.isInducing.specializes_iff.mp hb'
  exact (hy _ h1).map U.ι.continuous

private theorem isMax_of_isMax_ι {X : Scheme.{u}} (U : X.Opens) {y : U.toScheme}
    (hy : IsMax (U.ι y)) : ∀ b : U.toScheme, b ⤳ y → y ⤳ b := by
  intro b hb'
  have h1 : (U.ι b) ⤳ (U.ι y) := hb'.map U.ι.continuous
  exact U.ι.isOpenEmbedding.isInducing.specializes_iff.mp (hy h1)

/-- A maximal point lies on no prime divisor, hence outside the support of any divisor. -/
private theorem notMem_supp_of_isMax {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {R : Type*} [Zero R] (D : DivisorWithCoeffs R X) {x : X} (hx : IsMax x) : x ∉ D.supp := by
  intro h
  obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hmem
  have h1 : x ≤ E.genericPoint := specializes_iff_mem_closure.mpr hmem
  have h2 : E.genericPoint ≤ x := hx h1
  have h3 : x = E.genericPoint :=
    (Specializes.antisymm (show x ⤳ E.genericPoint from h2) (show E.genericPoint ⤳ x from h1)).eq
  have h4 := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr hx] at h4
  exact absurd h4 (by decide)

private theorem exists_componentGenericPoint_ι {X : Scheme.{u}} (U : X.Opens)
    (Z : irreducibleComponents U.toScheme) :
    ∃ Z' : irreducibleComponents X,
      componentGenericPoint X Z' = U.ι (componentGenericPoint U.toScheme Z) :=
  exists_componentGenericPoint_eq (isMax_ι U fun _ hb => isMax_componentGenericPoint Z hb)

/-- The restriction of a Cartier divisor to an open subscheme is its pull-back along the
inclusion. -/
private theorem isPullback_ι_restrictOpen' {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (U : X.Opens) [CompactSpace U] {D : Divisor X} (hD : D.IsCartier)
    (hB : ∀ Z : irreducibleComponents U.toScheme,
      U.ι (componentGenericPoint U.toScheme Z) ∉ D.supp) :
    D.IsPullback U.ι hB (D.restrictOpen U) := by
  obtain ⟨D', hD'⟩ := hD.exists_isPullback (f := U.ι) hB
  have hiso : ∀ P : MMP.Mori.PrimeDivisor U.toScheme, IsIso (U.ι.stalkMap P.genericPoint) :=
    fun P => inferInstanceAs <| IsIso (U.ι.toLRSHom.stalkMap P.genericPoint)
  have : D' = D.restrictOpen U := by
    ext P
    change D'.coeff P = (D.restrictOpen U).coeff P
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact MMP.Positivity.coeff_eq_of_isPullback P _
      (OpenWeilRestriction.genericPoint_primeDivisorMap U.ι P).symm hD hD'
  exact this ▸ hD'

/-- The pull-back of a Cartier divisor is Cartier (no integrality of the source needed). -/
private theorem isCartier_of_isPullback' {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B : Divisor Y} (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : Divisor X} (h : B.IsPullback f hB B') : B'.IsCartier := by
  classical
  intro x
  obtain ⟨U, hU, φ, hφ⟩ := hBc (f x)
  let ψ : (RationalFunctions X)ˣ := (RationalFunctions.unitsEquiv X).symm fun Z =>
    if hZ : f (componentGenericPoint X Z) ∈ U then pullbackComponent f hB hφ Z hZ else 1
  refine ⟨f ⁻¹ᵁ U, hU, ψ, fun E hE => ?_⟩
  have hE' : (E.support ∩ f ⁻¹ᵁ U).Nonempty := hE
  rw [h U φ hφ E hE', PrimeDivisor.ord_eq_ordUnit]
  congr 1
  have : Units.map (RationalFunctions.component X E.component).toMonoidHom ψ =
      pullbackComponent f hB hφ E.component (E.map_componentGenericPoint_mem f hE') := by
    ext
    change (if hZ : f (componentGenericPoint X E.component) ∈ U then
      pullbackComponent f hB hφ E.component hZ else 1).val = _
    rw [dite_eq_left (E.map_componentGenericPoint_mem f hE')]
  rw [this]

/-- Pull-backs of divisors restrict to open subschemes of the source. -/
private theorem isPullback_restrictSource {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B : Divisor Y}
    (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : Divisor X} (h : B.IsPullback f hB B') (U : X.Opens) [CompactSpace U]
    (hBU : ∀ Z : irreducibleComponents U.toScheme,
      (U.ι ≫ f) (componentGenericPoint U.toScheme Z) ∉ B.supp) :
    B.IsPullback (U.ι ≫ f) hBU (B'.restrictOpen U) := by
  have hB'c : B'.IsCartier := isCartier_of_isPullback' hBc h
  have hB' : ∀ Z : irreducibleComponents U.toScheme,
      U.ι (componentGenericPoint U.toScheme Z) ∉ B'.supp := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι U Z
    rw [← hZ']
    exact notMem_supp_of_isMax _ (isMax_componentGenericPoint Z')
  exact Divisor.IsPullback.comp hBc h (isPullback_ι_restrictOpen' U hB'c hB') hBU

/-- Pull-backs of `ℚ`-divisors restrict to open subschemes of the source. -/
private theorem qIsPullback_restrictSource {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B : QDivisor Y}
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : QDivisor X} (h : B.IsPullback f hB B') (U : X.Opens) [CompactSpace U]
    (hBU : ∀ Z : irreducibleComponents U.toScheme,
      (U.ι ≫ f) (componentGenericPoint U.toScheme Z) ∉ B.supp) :
    B.IsPullback (U.ι ≫ f) hBU (B'.restrictOpen U) := by
  intro m hm D hD hDc
  obtain ⟨D', hD', hp⟩ := h m hm D hD hDc
  refine ⟨D'.restrictOpen U, ?_, isPullback_restrictSource hDc hp U _⟩
  ext P
  have := congrArg (fun G : QDivisor X => G.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hD'
  simpa [DivisorWithCoeffs.coeff_restrictOpen] using this

/-- The pull-back predicate for divisors only depends on the morphism. -/
private theorem isPullback_congr_hom' {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f g : X ⟶ Y} (e : f = g) {B : Divisor Y}
    {hf : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ B.supp}
    {hg : ∀ W : irreducibleComponents X, g (componentGenericPoint X W) ∉ B.supp}
    {R : Divisor X} (H : B.IsPullback f hf R) : B.IsPullback g hg R := by
  subst e; exact H

/-- The pull-back predicate for `ℚ`-divisors only depends on the morphism. -/
private theorem qIsPullback_congr_hom' {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f g : X ⟶ Y} (e : f = g) {B : QDivisor Y}
    {hf : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ B.supp}
    {hg : ∀ W : irreducibleComponents X, g (componentGenericPoint X W) ∉ B.supp}
    {R : QDivisor X} (H : B.IsPullback f hf R) : B.IsPullback g hg R := by
  subst e; exact H

/-- `toQDivisor` commutes with restriction to an open subscheme. -/
private theorem restrictOpen_toQDivisor {X : Scheme.{u}} (U : X.Opens) (D : Divisor X) :
    (Divisor.toQDivisor D).restrictOpen U = Divisor.toQDivisor (D.restrictOpen U) := by
  ext P
  simp [DivisorWithCoeffs.coeff_restrictOpen]

private theorem restrictOpen_add' {R : Type*} [AddCommMonoid R] {X : Scheme.{u}} (U : X.Opens)
    (D D' : DivisorWithCoeffs R X) :
    (D + D').restrictOpen U = D.restrictOpen U + D'.restrictOpen U := by
  ext P
  simp [DivisorWithCoeffs.coeff_restrictOpen]

/-- A maximal point of the specialization order (a generic point of an irreducible
component). -/
private def IsGen {X : Scheme.{u}} (x : X) : Prop := ∀ b : X, b ⤳ x → x ⤳ b

private theorem IsGen.isMax {X : Scheme.{u}} {x : X} (hx : IsGen x) : IsMax x :=
  fun b hb => hx b hb

private theorem IsGen.notMem_supp {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {R : Type*} [Zero R] (D : DivisorWithCoeffs R X) {x : X} (hx : IsGen x) : x ∉ D.supp :=
  notMem_supp_of_isMax D hx.isMax

private theorem isGen_componentGenericPoint {X : Scheme.{u}} (Z : irreducibleComponents X) :
    IsGen (componentGenericPoint X Z) := fun b hb => isMax_componentGenericPoint Z hb

private theorem IsGen.ι {X : Scheme.{u}} (U : X.Opens) {y : U.toScheme} (hy : IsGen y) :
    IsGen (U.ι y) := fun b hb => isMax_ι U hy hb

private theorem IsGen.of_ι {X : Scheme.{u}} (U : X.Opens) {y : U.toScheme} (hy : IsGen (U.ι y)) :
    IsGen y := isMax_of_isMax_ι U hy.isMax

/-- Transfer of the pull-back of a Cartier divisor through an open `S ⊆ V` and `V₀ ⊆ W`. -/
private theorem isPullback_restrict_restrict {W V : Scheme.{u}} [IsLocallyNoetherian W]
    [IsNormal W] [IsLocallyNoetherian V] [IsNormal V] {p : W ⟶ V} {D : Divisor V}
    (hD : D.IsCartier)
    {hp : ∀ Z : irreducibleComponents W, p (componentGenericPoint W Z) ∉ D.supp}
    {D' : Divisor W} (hpb : D.IsPullback p hp D')
    (S : V.Opens) (V₀ : W.Opens) [CompactSpace S] [CompactSpace V₀]
    (q : V₀.toScheme ⟶ S.toScheme) (hq : q ≫ S.ι = V₀.ι ≫ p)
    (hSc : Divisor.IsCartier (D.restrictOpen S))
    (hgen : ∀ Z : irreducibleComponents V₀.toScheme, IsGen (q (componentGenericPoint _ Z)))
    (hBU : ∀ Z : irreducibleComponents V₀.toScheme,
      (V₀.ι ≫ p) (componentGenericPoint V₀.toScheme Z) ∉ D.supp) :
    Divisor.IsPullback q (D.restrictOpen S) (fun Z => (hgen Z).notMem_supp _)
      (D'.restrictOpen V₀) := by
  have hκ : ∀ Z : irreducibleComponents S.toScheme,
      S.ι (componentGenericPoint S.toScheme Z) ∉ D.supp := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι S Z
    rw [← hZ']
    exact (isGen_componentGenericPoint Z').notMem_supp _
  have hPB := Divisor.isPullback_pullback (f := q) hSc (fun Z => (hgen Z).notMem_supp _)
  have hcomp := Divisor.IsPullback.comp hD (isPullback_ι_restrictOpen' S hD hκ) hPB
    (fun Z => (IsGen.ι S (hgen Z)).notMem_supp _)
  have hcomp' := isPullback_congr_hom' hq (hg := hBU) hcomp
  have hW := isPullback_restrictSource hD hpb V₀ hBU
  have := hcomp'.eq hD hW
  rw [← this]
  exact hPB

private theorem qIsPullback_of_eq {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} {B₁ B₂ : QDivisor Y} (e : B₁ = B₂)
    {hB₁ : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ B₁.supp}
    {hB₂ : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ B₂.supp}
    {R : QDivisor X} (H : B₁.IsPullback f hB₁ R) : B₂.IsPullback f hB₂ R := by
  subst e; exact H

/-- On a scheme where every divisor is Cartier, every `ℚ`-divisor is `ℚ`-Cartier. -/
private theorem isQCartier_of_forall_isCartier {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (hc : ∀ D : Divisor X, D.IsCartier) (D : QDivisor X) : D.IsQCartier := by
  classical
  set m : ℕ := ∏ E ∈ D.support, (D E).den
  have hint : ∀ E, ∃ n : ℤ, ((m : ℤ) • D).coeff E = n := by
    intro E
    by_cases hE : E ∈ D.support
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun E => (D E).den) hE
      refine ⟨(c : ℤ) * (D E).num, ?_⟩
      rw [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, DivisorWithCoeffs.coeff_apply]
      have h1 : ((D E).den : ℚ) * D E = (D E).num := Rat.den_mul_eq_num _
      have h2 : (m : ℚ) = ((D E).den : ℚ) * c := by exact_mod_cast hc
      push_cast
      rw [h2, ← h1]
      ring
    · refine ⟨0, ?_⟩
      rw [Finsupp.notMem_support_iff] at hE
      simp [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_apply, hE]
  have hmpos : 0 < m := Finset.prod_pos fun E _ => (D E).den_pos
  obtain ⟨D', hD'⟩ := (QDivisor.mem_range_toQDivisor_iff _).2 hint
  exact ⟨m, by exact_mod_cast hmpos.ne', ⟨D', hD', hc D'⟩⟩

/-- **The adjunction formula pulled back along a projection, on `V^{(s)}_∘`.** For `p : W ⟶ V`,
`S ⊆ V` and `V₀ ⊆ p⁻¹(S)`, with `q = p|V₀ : V₀ ⟶ S`, if `G₁ + G₂ + div ψ = h^*E` on `V`, then
`q^*(G₁|S) + q^*(G₂|S) + (p^* div ψ)|V₀ = ((p ≫ h)^*E)|V₀`, provided every divisor on `S` is
Cartier. -/
private theorem key_restrict {W V T : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian T] [IsNormal T]
    (p : W ⟶ V) (h : V ⟶ T) (S : V.Opens) (V₀ : W.Opens) [CompactSpace S] [CompactSpace V₀]
    (q : V₀.toScheme ⟶ S.toScheme) (hq : q ≫ S.ι = V₀.ι ≫ p)
    (hSc : ∀ D : Divisor S.toScheme, D.IsCartier)
    (hgen : ∀ Z : irreducibleComponents V₀.toScheme, IsGen (q (componentGenericPoint _ Z)))
    (E : QDivisor T) (hEq : E.IsQCartier)
    (hEV : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp)
    (hEW : ∀ Z : irreducibleComponents W, (p ≫ h) (componentGenericPoint W Z) ∉ E.supp)
    (G₁ G₂ : QDivisor V) (ψD : Divisor V) (hψc : ψD.IsCartier)
    (hsum : G₁ + G₂ + Divisor.toQDivisor ψD = E.pullback (f := h) hEq hEV)
    {hp : ∀ Z : irreducibleComponents W, p (componentGenericPoint W Z) ∉ ψD.supp}
    {D' : Divisor W} (hpb : ψD.IsPullback p hp D') :
    QDivisor.pullback (f := q) (G₁.restrictOpen S) (isQCartier_of_forall_isCartier hSc _)
        (fun Z => (hgen Z).notMem_supp _) +
      QDivisor.pullback (f := q) (G₂.restrictOpen S) (isQCartier_of_forall_isCartier hSc _)
        (fun Z => (hgen Z).notMem_supp _) +
      Divisor.toQDivisor (D'.restrictOpen V₀) =
    (QDivisor.pullback (f := p ≫ h) E hEq hEW).restrictOpen V₀ := by
  have hSq := isQCartier_of_forall_isCartier hSc
  have hES : ∀ Z : irreducibleComponents S.toScheme,
      (S.ι ≫ h) (componentGenericPoint S.toScheme Z) ∉ E.supp := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι S Z
    change h (S.ι _) ∉ _
    rw [← hZ']
    exact hEV Z'
  have hBUE : ∀ Z : irreducibleComponents V₀.toScheme,
      (V₀.ι ≫ p ≫ h) (componentGenericPoint V₀.toScheme Z) ∉ E.supp := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι V₀ Z
    change (p ≫ h) (V₀.ι _) ∉ _
    rw [← hZ']
    exact hEW Z'
  have hBUψ : ∀ Z : irreducibleComponents V₀.toScheme,
      (V₀.ι ≫ p) (componentGenericPoint V₀.toScheme Z) ∉ ψD.supp := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι V₀ Z
    change p (V₀.ι _) ∉ _
    rw [← hZ']
    exact hp Z'
  have h1 : G₁.restrictOpen S + G₂.restrictOpen S + Divisor.toQDivisor (ψD.restrictOpen S) =
      QDivisor.pullback (f := S.ι ≫ h) E hEq hES := by
    have e1 := congrArg (fun G : QDivisor V => G.restrictOpen S) hsum
    simp only [restrictOpen_add', restrictOpen_toQDivisor] at e1
    rw [e1]
    exact ((qIsPullback_restrictSource (QDivisor.isPullback_pullback hEq hEV) S hES).pullback_eq
      hEq).symm
  have hψS : Divisor.IsCartier (ψD.restrictOpen S) := hSc _
  have hP1 := QDivisor.isPullback_pullback (f := q) (hSq (G₁.restrictOpen S))
    (fun Z => (hgen Z).notMem_supp _)
  have hP2 := QDivisor.isPullback_pullback (f := q) (hSq (G₂.restrictOpen S))
    (fun Z => (hgen Z).notMem_supp _)
  have hP3 : (Divisor.toQDivisor (ψD.restrictOpen S)).IsPullback q
      (fun Z => (hgen Z).notMem_supp _) (Divisor.toQDivisor (D'.restrictOpen V₀)) :=
    QDivisor.isPullback_toQDivisor hψS _
      (isPullback_restrict_restrict hψc hpb S V₀ q hq hψS hgen hBUψ)
  have hP12 := QDivisor.IsPullback.add (hSq _) (hSq _) hP1 hP2 (fun Z => (hgen Z).notMem_supp _)
  have hP123 := QDivisor.IsPullback.add (hSq _) (hSq _) hP12 hP3
    (fun Z => (hgen Z).notMem_supp _)
  have hP123' : (QDivisor.pullback (f := S.ι ≫ h) E hEq hES).IsPullback q
      (fun Z => (hgen Z).notMem_supp _)
      (QDivisor.pullback (f := q) (G₁.restrictOpen S) (hSq _) (fun Z => (hgen Z).notMem_supp _) +
      QDivisor.pullback (f := q) (G₂.restrictOpen S) (hSq _) (fun Z => (hgen Z).notMem_supp _) +
      Divisor.toQDivisor (D'.restrictOpen V₀)) :=
    qIsPullback_of_eq h1 hP123
  have hq' : q ≫ S.ι ≫ h = V₀.ι ≫ p ≫ h := by
    rw [← Category.assoc, hq, Category.assoc]
  have hcomp := QDivisor.IsPullback.comp (QDivisor.isPullback_pullback hEq hES) hP123'
    (fun Z => by rw [hq']; exact hBUE Z)
  have hcomp' := qIsPullback_congr_hom' hq' (hg := hBUE) hcomp
  have hW := qIsPullback_restrictSource (QDivisor.isPullback_pullback hEq hEW) V₀ hBUE
  exact (hEq.existsUnique_isPullback hBUE).unique hcomp' hW

/-- The open subset `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)` of the fibre power. -/
private noncomputable abbrev fpOpen {T V : Scheme.{u}} (h : V ⟶ T) [LocallyOfFinitePresentation h]
    (s : ℕ) : (widePullback T (fun _ : Fin s => V) (fun _ => h)).Opens :=
  ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus

/-- The restriction `pᵢ|V^{(s)}_∘ : V^{(s)}_∘ ⟶ V^sm`. -/
private noncomputable abbrev fpMap {T V : Scheme.{u}} (h : V ⟶ T) [LocallyOfFinitePresentation h]
    {s : ℕ} (i : Fin s) : (fpOpen h s).toScheme ⟶ h.smoothLocus.toScheme :=
  (WidePullback.π (fun _ : Fin s => h) i).resLE h.smoothLocus (fpOpen h s) (iInf_le _ i)

private theorem fpMap_comp_ι {T V : Scheme.{u}} (h : V ⟶ T) [LocallyOfFinitePresentation h]
    {s : ℕ} (i : Fin s) :
    fpMap h i ≫ h.smoothLocus.ι = (fpOpen h s).ι ≫ WidePullback.π (fun _ : Fin s => h) i :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The pull-back of a unit of `K(V)` used in the root function of the fibre power is the
pull-back `pullbackRationalFunction` along the projection. -/
private theorem rootFactor_eq_pullbackRationalFunction {V W : Scheme.{u}}
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] (p : W ⟶ V)
    (hp : MapsGenericPointsToGenericPoints p) (ψ : (RationalFunctions V)ˣ)
    (hψ : ∀ Z : irreducibleComponents W, p (componentGenericPoint W Z) ∉ (principalDivisor ψ).supp) :
    Units.map (((rationalFunctionsPresheafTopEquiv W).toRingHom.comp
      ((rationalFunctionsPullbackHom hp (V := ⊤) (U' := ⊤) (fun _ _ => trivial)).comp
        (rationalFunctionsPresheafTopEquiv V).symm.toRingHom)).toMonoidHom) ψ =
      pullbackRationalFunction p ψ hψ := by
  apply Units.ext
  funext Z
  have hW : p (componentGenericPoint W Z) ∈ (hp Z).choose.1 := by
    have := (isGenericPoint_componentGenericPoint V (hp Z).choose).mem
    rwa [← (hp Z).choose_spec] at this
  let a : (V.presheaf.stalk (p (componentGenericPoint W Z)))ˣ :=
    Units.map (V.presheaf.stalkSpecializes (specializes_of_eq (hp Z).choose_spec)).hom.toMonoidHom
      (RationalFunctions.unitsEquiv V ψ (hp Z).choose)
  have ha : (stalkToRationalFunctions V hW).hom a = (ψ : RationalFunctions V) (hp Z).choose := by
    change (V.presheaf.stalkSpecializes _ ≫ V.presheaf.stalkSpecializes _).hom
      ((ψ : RationalFunctions V) (hp Z).choose) = _
    rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have := pullbackComponent_eq hψ (Divisor.isLocalEquation_principalDivisor ψ ⊤) trivial hW a ha
  change _ = (pullbackComponent p hψ (Divisor.isLocalEquation_principalDivisor ψ ⊤) Z trivial).val
  rw [this]
  rfl

/-- Every divisor on the smooth locus of `h : V ⟶ T`, with `T` smooth over `k`, is Cartier. -/
private theorem isCartier_smoothLocus {k : Type u} [Field k] {V T : Scheme.{u}}
    [IsLocallyNoetherian V] [IsNormal V] {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT]
    (hT : IsSmoothScheme sT) (h : V ⟶ T) [LocallyOfFinitePresentation h]
    (D : Divisor h.smoothLocus.toScheme) : D.IsCartier := by
  have h1 : Smooth (h.smoothLocus.ι ≫ h) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self _
  have h2 : Smooth sT := (isSmoothScheme_iff sT).mp hT
  have h3 : IsSmoothScheme (h.smoothLocus.ι ≫ h ≫ sT) := by
    rw [isSmoothScheme_iff, ← Category.assoc]
    infer_instance
  induction D using Finsupp.induction_linear with
  | zero => exact Divisor.isCartier_zero
  | add f g hf hg => exact hf.add hg
  | single E n =>
    simpa [Finsupp.smul_single] using
      (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme h3 E).zsmul n

/-- The coefficient of `fibrePowerPullback h i G` along the closure of a prime divisor of
`V^{(s)}_∘` is that of the pull-back of `G|V^sm` along `pᵢ|V^{(s)}_∘`. -/
private theorem fibrePowerPullback_apply {T V : Scheme.{u}} (h : V ⟶ T)
    [LocallyOfFinitePresentation h] {s : ℕ} (i : Fin s) (G : QDivisor V)
    [IsLocallyNoetherian (fpOpen h s).toScheme] [IsNormal (fpOpen h s).toScheme]
    [CompactSpace (fpOpen h s).toScheme]
    [IsLocallyNoetherian h.smoothLocus.toScheme] [IsNormal h.smoothLocus.toScheme]
    (hF : QDivisor.IsQCartier (G.restrictOpen h.smoothLocus))
    (hgen : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      fpMap h i (componentGenericPoint _ Z) ∉ (G.restrictOpen h.smoothLocus).supp)
    (Q₀ : MMP.Mori.PrimeDivisor (fpOpen h s).toScheme) :
    fibrePowerPullback h i G (OpenWeilRestriction.primeDivisorMap (fpOpen h s).ι Q₀) =
      QDivisor.pullback (f := fpMap h i) (G.restrictOpen h.smoothLocus) hF hgen Q₀ := by
  unfold fibrePowerPullback
  dsimp only
  refine (Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
    (OpenWeilRestriction.primeDivisorMap_injective (fpOpen h s).ι).injOn
    (Set.mem_univ Q₀)).trans ?_
  rw [dif_pos ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩]
  rw [dif_pos ⟨hF, hgen⟩]

private theorem compactSpace_of_opens {W : Scheme.{u}} [IsLocallyNoetherian W] [CompactSpace W]
    (U : W.Opens) : CompactSpace U := by
  haveI : TopologicalSpace.NoetherianSpace W := by
    haveI : IsNoetherian W := {}
    infer_instance
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

private theorem isGen_genericPoint {X : Scheme.{u}} [IrreducibleSpace X] :
    IsGen (genericPoint X) := fun b _ => genericPoint_specializes b

private theorem cgp_eq_genericPoint' {X : Scheme.{u}} [IsIntegral X]
    (Z : irreducibleComponents X) : componentGenericPoint X Z = genericPoint X := by
  have hZ : (Z.1 : Set X) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using Z.2
  have hgen : IsGenericPoint (componentGenericPoint X Z) Set.univ := by
    have := isGenericPoint_componentGenericPoint X Z
    rwa [hZ] at this
  exact hgen.eq (genericPoint_spec X)

/-- **The adjunction formula on the `i`-th factor of the fibre power.** -/
private theorem fibrePower_factor_eq {T V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]
    [IsNormal V] [CompactSpace V] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    (h : V ⟶ T) [IsDominant h] [LocallyOfFinitePresentation h] {s : ℕ}
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    (i : Fin s) (hp : MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i))
    (hSc : ∀ D : Divisor h.smoothLocus.toScheme, D.IsCartier)
    (hcover : ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      Q.genericPoint ∈ fpOpen h s)
    (E : QDivisor T) (hEq : E.IsQCartier)
    (hEs : ∀ Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
      WidePullback.base (fun _ : Fin s => h)
        (componentGenericPoint (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) Z)
          ∉ E.supp)
    (G₁ G₂ : QDivisor V) (ψ : (RationalFunctions V)ˣ)
    (hEV : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp)
    (hsum : G₁ + G₂ + Divisor.toQDivisor (principalDivisor ψ) =
      QDivisor.pullback (f := h) E hEq hEV) :
    fibrePowerPullback h i G₁ + fibrePowerPullback h i G₂ +
      Divisor.toQDivisor (principalDivisor (Units.map
        (((rationalFunctionsPresheafTopEquiv _).toRingHom.comp
          ((rationalFunctionsPullbackHom hp (V := ⊤) (U' := ⊤) (fun _ _ => trivial)).comp
            (rationalFunctionsPresheafTopEquiv V).symm.toRingHom)).toMonoidHom) ψ)) =
    QDivisor.pullback (f := WidePullback.base (fun _ : Fin s => h)) E hEq hEs := by
  set W := widePullback T (fun _ : Fin s => V) (fun _ => h) with hWdef
  set π := WidePullback.π (fun _ : Fin s => h) i with hπ
  haveI : CompactSpace (fpOpen h s) := compactSpace_of_opens _
  haveI : CompactSpace (fpOpen h s).toScheme := compactSpace_of_opens (fpOpen h s)
  haveI : CompactSpace h.smoothLocus := compactSpace_of_opens _
  haveI : CompactSpace h.smoothLocus.toScheme := compactSpace_of_opens h.smoothLocus
  have hψ : ∀ Z : irreducibleComponents W, π (componentGenericPoint W Z) ∉
      (principalDivisor ψ).supp := fun Z => by
    obtain ⟨Z'', hZ''⟩ := hp Z
    change π (componentGenericPoint W Z) = _ at hZ''
    rw [hZ'']
    exact (isGen_componentGenericPoint Z'').notMem_supp _
  have hgen : ∀ Z : irreducibleComponents (fpOpen h s).toScheme,
      IsGen (fpMap h i (componentGenericPoint _ Z)) := fun Z => by
    obtain ⟨Z', hZ'⟩ := exists_componentGenericPoint_ι (fpOpen h s) Z
    obtain ⟨Z'', hZ''⟩ := hp Z'
    refine IsGen.of_ι h.smoothLocus ?_
    have e : h.smoothLocus.ι (fpMap h i (componentGenericPoint _ Z)) =
        π ((fpOpen h s).ι (componentGenericPoint _ Z)) :=
      congrArg (fun f => f (componentGenericPoint _ Z)) (fpMap_comp_ι h i)
    rw [e, ← hZ']
    change IsGen (π (componentGenericPoint W Z'))
    change π (componentGenericPoint W Z') = _ at hZ''
    rw [hZ'']
    exact isGen_componentGenericPoint Z''
  have hbase : π ≫ h = WidePullback.base (fun _ : Fin s => h) := WidePullback.π_arrow _ i
  have hEW : ∀ Z : irreducibleComponents W, (π ≫ h) (componentGenericPoint W Z) ∉ E.supp :=
    fun Z => by rw [hbase]; exact hEs Z
  have hpb := Divisor.isPullback_principalDivisor (f := π) ψ hψ
  have key := key_restrict π h h.smoothLocus (fpOpen h s) (fpMap h i) (fpMap_comp_ι h i) hSc hgen
    E hEq hEV hEW G₁ G₂ (principalDivisor ψ) (Divisor.isCartier_principalDivisor ψ) hsum hpb
  have hpull : QDivisor.pullback (f := π ≫ h) E hEq hEW =
      QDivisor.pullback (f := WidePullback.base (fun _ : Fin s => h)) E hEq hEs :=
    ((qIsPullback_congr_hom' hbase (hg := hEs) (QDivisor.isPullback_pullback hEq hEW)).pullback_eq
      hEq).symm
  rw [hpull] at key
  rw [← rootFactor_eq_pullbackRationalFunction π hp ψ hψ] at key
  ext Q
  obtain ⟨Q₀, rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (fpOpen h s).ι Q).2
    (by rw [Scheme.Opens.range_ι]; exact hcover Q)
  have hk := congrArg (fun D => D.coeff Q₀) key
  have hQ := fun G : QDivisor V => fibrePowerPullback_apply h i G
    (isQCartier_of_forall_isCartier hSc _) (fun Z => (hgen Z).notMem_supp _) Q₀
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor,
    DivisorWithCoeffs.coeff_restrictOpen] at hk ⊢
  simp only [DivisorWithCoeffs.coeff_apply] at hk ⊢
  rw [hQ G₁, hQ G₂]
  exact hk

private theorem principalDivisor_prod {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {ι : Type*} (t : Finset ι) (f : ι → (RationalFunctions X)ˣ) :
    principalDivisor (∏ i ∈ t, f i) = ∑ i ∈ t, principalDivisor (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [MMP.Mori.principalDivisor_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, MMP.Mori.principalDivisor_mul, ih]

/-- **Adjunction on fibre powers.** Let `f : (X, B) → Y` be a klt-trivial fibration over an
algebraically closed field `k` of characteristic zero, with form `Ω` and normalized data
`(b, φ, D)`, and `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` a semistable root model of `f`, with root
cover `π : X̃ ⟶ X`, induced fibration `f_T : (X_T, B_{X_T}) → T` with data `(φ_T, D_T)`,
discriminant `B_T` and moduli part `M_T` (with `K_T = div_T(ω_T)`). Let `E` be a `ℚ`-Cartier
`ℚ`-divisor on `T` with the coefficients of `B_T + M_T`. Then on the `s`-th fibre power
`V^{(s)} = V ×_T ⋯ ×_T V`, with structure morphism `h^{(s)}`,
`K^{(s)} + B^{(s)} + div(ψ^{(s)}) = s (h^{(s)})^* E`, where `K^{(s)}`, `B^{(s)}` and `ψ^{(s)}` are
the relative canonical divisor, the boundary and the root function of the fibre power. -/
@[mmp "lem_msp_power_adjunction"]
public theorem IsSemistableRootModel.fibrePowerRelativeCanonicalDivisor_add_fibrePowerBoundary_add_principalDivisor_eq_nsmul_pullback
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    [Fact (Irreducible (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ)))]
    [IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization]
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization} [IsDominant ρ]
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (hωT : (divisorOfForm ωT).IsCartier) (E : QDivisor T)
    (hE : ∀ P : Mori.PrimeDivisor T, ((E.coeff P : ℚ) : ℝ) =
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P +
        moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
          (divisorOfForm ωT) P)
    (hEq : E.IsQCartier) (s : ℕ)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    (hp : ∀ i : Fin s,
      MapsGenericPointsToGenericPoints (WidePullback.π (fun _ : Fin s => h) i))
    (hEs : ∀ Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
      WidePullback.base (fun _ : Fin s => h)
        (componentGenericPoint (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) Z)
        ∉ E.supp) :
    fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT
        (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) h s +
      fibrePowerBoundary sX Ω B hK.2.2.2.2.2.1
        (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization) h s +
      Divisor.toQDivisor (principalDivisor (fibrePowerRootFunction b φ ρ h s hp)) =
      s • E.pullback (f := WidePullback.base (fun _ : Fin s => h)) hEq hEs := by
  classical
  haveI : AlgebraicGeometry.IsVariety k sX := hK.2.1.1
  have hb : 0 < b := hK.2.2.2.2.2.2.1
  have hEV : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp := fun Z => by
    rw [cgp_eq_genericPoint' Z, map_genericPoint_of_isDominant h]
    exact isGen_genericPoint.notMem_supp _
  have hadj := hM.relativeCanonicalDivisor_add_crepantBoundary_add_principalDivisor_eq_pullback
    hK hωT E hE hEq hEV
  have hSc := isCartier_smoothLocus hM.isSmoothScheme_T h
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : k[X])).map (algebraMap k X.functionField)
    simpa using this
  have hη := hM.geometricallyIntegral_fiberToSpecResidueField hK.1.isIso_app hφ hb hsplit
  have hcover : ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      Q.genericPoint ∈ fpOpen h s := fun Q =>
    hM.isWeaklySemistableWithReducedFibres.mem_iInf_preimage_smoothLocus_of_coheight_le_one hη s
      (le_of_eq Q.coheight_genericPoint)
  have hfac := fun i : Fin s => fibrePower_factor_eq h i (hp i) hSc hcover E hEq hEs _ _ _ hEV hadj
  unfold fibrePowerRelativeCanonicalDivisor fibrePowerBoundary fibrePowerRootFunction
  rw [principalDivisor_prod, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun i _ => hfac i)]
  simp

end MMP.Flips

end
