module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.OrderFieldExtension
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Adding an effective exceptional divisor to a pulled-back `ℚ`-divisor

Let `g : X' ⟶ X` be a proper birational morphism of normal varieties over a field `k`. Let `L`
be a `ℚ`-Cartier `ℚ`-divisor on `X`, let `g^*L` denote its pull-back to `X'`, and let `E` be an
effective `ℚ`-divisor on `X'` whose push-forward `g_*E` to `X` is zero. For a nonzero rational
function `s` on `X`, viewed as a rational function on `X'` via `g`, the inequality
`div_{X'}(s) + g^*L + E ≥ 0` holds if and only if `div_X(s) + L ≥ 0`.

## Main results

* `ord_add_pullback_add_exceptional_nonneg_iff`: for `E ≥ 0` with `g_*E = 0`,
  `div_{X'}(s) + g^*L + E ≥ 0` if and only if `div_X(s) + L ≥ 0`.

## Implementation notes

The condition `div(ψ) + M ≥ 0` for a nonzero rational function `ψ` and a `ℚ`-divisor `M` is
written coefficientwise, `0 ≤ ord_Q(ψ) + coeff_Q(M)` for every prime divisor `Q`, with the order
of vanishing at the generic point of `Q`. The rational function `s` is moved to `X'` by the
isomorphism of function fields induced by `g`. The pull-back `g^*L` is any `ℚ`-divisor `L'` which
is a pull-back of `L` along `g`, and the push-forward `g_*` is the birational transform of
divisors along `g`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori Helpers_lem_voc_sections_non_positive

/-- A stalk isomorphism preserves irreducible elements. -/
private theorem irreducible_stalkMap_stalkSpecializes_aux {X' X : Scheme.{u}} (μ : X' ⟶ X)
    (a : X') [IsIso (μ.stalkMap a)] (y : X) (hy : μ a = y) (hsp : μ a ⤳ y)
    (t : X.presheaf.stalk y) (ht : Irreducible t) :
    Irreducible ((μ.stalkMap a).hom ((X.presheaf.stalkSpecializes hsp).hom t)) := by
  subst hy
  have h1 : (X.presheaf.stalkSpecializes hsp) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  rw [h1]
  let e := (asIso (μ.stalkMap a)).commRingCatIsoToRingEquiv
  have : (μ.stalkMap a).hom ((𝟙 _ : X.presheaf.stalk (μ a) ⟶ _).hom t) = e t := rfl
  rw [this]
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr ht

/-- If `div_X(s) + L ≥ 0` for a `ℚ`-Cartier `ℚ`-divisor `L` with pull-back `L'` under a dominant
morphism `g`, then `ord_Q(g^*s) + coeff_Q(L') ≥ 0` for every prime divisor `Q`. -/
private theorem ord_add_coeff_pullback_nonneg_aux {X X' : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    (g : X' ⟶ X) [IsDominant g] {L : QDivisor X} (hLq : L.IsQCartier)
    (hL : ∀ Z : irreducibleComponents X', g (componentGenericPoint X' Z) ∉ L.supp)
    {L' : QDivisor X'} (hL' : L.IsPullback g hL L')
    {s : X.functionField} (hs : s ≠ 0)
    (hP : ∀ P : Mori.PrimeDivisor X, 0 ≤ (X.ord s P.genericPoint : ℚ) + L.coeff P)
    (Q : Mori.PrimeDivisor X') :
    0 ≤ (X'.ord (functionFieldMap g s) Q.genericPoint : ℚ) + L'.coeff Q := by
  obtain ⟨m, hm, C, hCq, hCc⟩ := hLq.exists_pos
  obtain ⟨C', hC'q, hCp⟩ := hL' m hm C hCq hCc
  have hsm : s ^ m ≠ 0 := pow_ne_zero _ hs
  let ψ : (RationalFunctions X)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom (Units.mk0 (s ^ m) hsm)
  have hψ' : rationalFunctionsEquivFunctionField X ψ = s ^ m := by simp [ψ]
  have hψs : ∀ Z' : irreducibleComponents X',
      g (componentGenericPoint X' Z') ∉ (principalDivisor ψ).supp := fun Z' =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g _ Z'
  have hpA := Divisor.IsPullback.add hCc (Divisor.isCartier_principalDivisor ψ)
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g (C + principalDivisor ψ))
    hCp (Divisor.isPullback_principalDivisor ψ hψs)
  have hCcoeff : ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] [IsNormal Y] (D : Divisor Y)
      (B : QDivisor Y) (P : Mori.PrimeDivisor Y), Divisor.toQDivisor D = (m : ℤ) • B →
      (D.coeff P : ℚ) = m * B.coeff P := fun Y _ _ D B P h => by
    have := congrArg (fun G : QDivisor Y => G.coeff P) h
    simpa [DivisorWithCoeffs.coeff_smul] using this
  have hordψ : ∀ P : Mori.PrimeDivisor X, (P.ord ψ : ℚ) = m * X.ord s P.genericPoint := fun P => by
    rw [ord_eq_ord_rationalFunctionsEquivFunctionField', hψ']
    have := MMP.Mori.ord_zpow P.genericPoint hs (m : ℤ)
    rw [zpow_natCast] at this
    rw [this]
    push_cast
    ring
  have h1 := MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn (V := ⊤)
    (hCc.add (Divisor.isCartier_principalDivisor ψ)) (fun P _ => by
      rw [DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
      have h2 := hP P
      have h3 := hCcoeff X C L P hCq
      have h4 := hordψ P
      have : (0 : ℚ) ≤ (m : ℚ) * ((X.ord s P.genericPoint : ℚ) + L.coeff P) :=
        mul_nonneg (by positivity) h2
      have : (0 : ℚ) ≤ ((C.coeff P + P.ord ψ : ℤ) : ℚ) := by
        push_cast
        rw [h3, h4]
        linarith
      exact_mod_cast this)
    hpA Q ((Q.genericPoint_mem_iff _).mp trivial)
  have hc := coeff_eq_ord_of_isPullback' g (Divisor.isPullback_principalDivisor ψ hψs)
    (Divisor.isLocalEquation_principalDivisor ψ ⊤) Q trivial
  rw [DivisorWithCoeffs.coeff_add, hc, hψ', map_pow] at h1
  have hs' : functionFieldMap g s ≠ 0 := (map_ne_zero _).mpr hs
  have e := MMP.Mori.ord_zpow Q.genericPoint hs' (m : ℤ)
  rw [zpow_natCast] at e
  rw [e] at h1
  have h3 := hCcoeff X' C' L' Q hC'q
  have h4 : (0 : ℚ) ≤ (m : ℚ) * ((X'.ord (functionFieldMap g s) Q.genericPoint : ℚ) +
      L'.coeff Q) := by
    have h5 : (0 : ℚ) ≤ ((C'.coeff Q + (m : ℤ) * X'.ord (functionFieldMap g s) Q.genericPoint : ℤ) :
        ℚ) := by exact_mod_cast h1
    push_cast at h5
    rw [h3] at h5
    linarith
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm)).mp h4

/-- **Sections are unchanged by exceptional effective twists.** Let `g : X' ⟶ X` be a proper
birational morphism of normal varieties, `L` a `ℚ`-Cartier `ℚ`-divisor on `X` with pull-back
`L' = g^*L`, and `E ≥ 0` a `ℚ`-divisor on `X'` with `g_*E = 0`. Then for a nonzero rational
function `s` on `X`, `div_{X'}(s) + g^*L + E ≥ 0` if and only if `div_X(s) + L ≥ 0`. -/
@[mmp "lem_cbf_sections_exceptional"]
public theorem ord_add_pullback_add_exceptional_nonneg_iff {k : Type u} [Field k]
    {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety k sX) (g : X' ⟶ X) (hX' : IsNormalVariety k (g ≫ sX))
    [IsProper g] [IsDominant g] (hg : IsBirationalMorphism g)
    {L : QDivisor X} (hLq : L.IsQCartier)
    (hL : ∀ Z : irreducibleComponents X', g (componentGenericPoint X' Z) ∉ L.supp)
    {L' : QDivisor X'} (hL' : L.IsPullback g hL L')
    {E : QDivisor X'} (hE : 0 ≤ E)
    (hgE : RationalMap.transformDivisor (X := X') g.toRationalMap E = 0)
    {s : X.functionField} (hs : s ≠ 0) :
    (∀ Q : Mori.PrimeDivisor X',
        0 ≤ (X'.ord (functionFieldMap g s) Q.genericPoint : ℚ) + L'.coeff Q + E.coeff Q) ↔
      ∀ P : Mori.PrimeDivisor X, 0 ≤ (X.ord s P.genericPoint : ℚ) + L.coeff P := by
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : QuasiCompact (g ≫ sX) := hX'.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace (g ≫ sX)
  constructor
  · intro h P
    obtain ⟨Q, hQ, hiso, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hX' hg P
    have hLtr := MMP.Positivity.transformDivisor_of_isPullback hX hX' hg hLq hL hL'
    have e1 : L'.coeff Q = L.coeff P := by
      have := htr (R := ℚ) L'
      rw [hLtr] at this
      exact this.symm
    have e2 : E.coeff Q = 0 := by
      have := htr (R := ℚ) E
      rw [hgE] at this
      exact this.symm
    have hsp : g Q.genericPoint ⤳ P.genericPoint := hQ ▸ specializes_rfl
    have hord := g.ord_functionFieldMap_of_irreducible Q P
      hsp (fun t ht => irreducible_stalkMap_stalkSpecializes_aux g Q.genericPoint _ hQ hsp t ht) s
    have := h Q
    rw [e1, e2, hord] at this
    linarith
  · intro h Q
    have h1 := ord_add_coeff_pullback_nonneg_aux g hLq hL hL' hs h Q
    have h2 : 0 ≤ E.coeff Q := hE Q
    linarith

end MMP.Flips
