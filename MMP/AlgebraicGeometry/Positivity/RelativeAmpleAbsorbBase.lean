module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PulledBackSheafDivisor
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBaseTwist

/-!
# Absorbing line bundles from the base into a relatively ample divisor

Let `πZ : Z ⟶ V` be a morphism, `h : Y ⟶ Z` a dominant morphism of normal varieties, `H` an
`ℝ`-Cartier divisor on `Z` ample over `V`, and `D` an `ℝ`-divisor on `Y` with `D ∼_{ℝ,V} h^*H`
(linear equivalence over `V` along `h ≫ πZ`). Up to `ℝ`-linear equivalence, `D - h^*H` is a
combination of divisors on `Y` whose line bundles are pulled back from `V`. Adding to `H` a
combination of divisors on `Z` whose line bundles are pulled back from `V` along `πZ` gives an
`ℝ`-Cartier divisor that is still ample over `V`. Hence there is an `ℝ`-Cartier divisor `H'` on
`Z`, ample over `V`, with `D ∼_ℝ h^*H'`.

## Main results

* `Mori.RDivisor.RLinearlyEquivalentOver.exists_isRelativelyAmple_rLinearlyEquivalent`:
  `D ∼_{ℝ,V} h^*H` with `H` ample over `V` gives `H'` ample over `V` with `D ∼_ℝ h^*H'`.

## Implementation notes

A variety is read as a quasi-compact, locally Noetherian normal scheme, integral for `Y`, over no
fixed base field, and `V` is an arbitrary scheme. The pull-back `h^*H` is any `G` with
`Flips.IsRCartierPullback h H G`, and `h^*H'` is likewise a `G'` with
`Flips.IsRCartierPullback h H' G'`.

[BCHM] states this result for a projective morphism `πZ`;
`exists_isRelativelyAmple_rLinearlyEquivalent` holds for an arbitrary morphism `πZ`. Writing
`D - h^*H = ∑ rᵢ div(φᵢ) + ∑ sⱼ Lⱼ` with `𝒪_Y(Lⱼ) ≅ h^*πZ^*𝒩ⱼ`, one has `Lⱼ = h^*Mⱼ + div(ψⱼ)` with
`𝒪_Z(Mⱼ) ≅ πZ^*𝒩ⱼ` and puts `H' = H + ∑ sⱼ Mⱼ`, which is ample over `V` by
`Flips.IsRelativelyAmple.add_sum_smul_of_iso_pullback`: over an affine open `U ⊆ V` on which `𝒩ⱼ`
is trivial, so is `𝒪_Z(Mⱼ)` over the preimage of `U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Absorbing the base into the ample divisor.** Let `h : Y ⟶ Z` be a dominant morphism of
normal varieties, `πZ : Z ⟶ V` a morphism, `H` an `ℝ`-Cartier divisor on `Z` ample over `V`
with pull-back `G = h^*H`, and `D` an `ℝ`-divisor on `Y` with `D ∼_{ℝ,V} G` along `h ≫ πZ`.
Then there are an `ℝ`-Cartier divisor `H'` on `Z` ample over `V` and a pull-back `G' = h^*H'`
with `D ∼_ℝ G'`. -/
@[mmp "lem_bmn_absorb_base"]
public theorem RLinearlyEquivalentOver.exists_isRelativelyAmple_rLinearlyEquivalent
    {Y Z V : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    {πZ : Z ⟶ V} {h : Y ⟶ Z} [IsDominant h] {H : RDivisor Z} {G D : RDivisor Y}
    (hD : RLinearlyEquivalentOver (h ≫ πZ) D G) (hH : MMP.Flips.IsRelativelyAmple πZ H)
    (hG : MMP.Flips.IsRCartierPullback h H G) :
    ∃ (H' : RDivisor Z) (G' : RDivisor Y), MMP.Flips.IsRelativelyAmple πZ H' ∧
      MMP.Flips.IsRCartierPullback h H' G' ∧ D.RLinearlyEquivalent G' := by
  classical
  obtain ⟨m, r, L, L', hLc, hHeq, hLpb, hGeq⟩ := hG
  obtain ⟨k, l, rr, φ, s, Lj, hLj, hDG⟩ := hD
  choose hLjc N hN he using hLj
  have key : ∀ j, ∃ (Mj : Divisor Z) (hMc : Mj.IsCartier) (ψ : (RationalFunctions Y)ˣ),
      Nonempty (Mj.divisorialSheaf ≅ (Scheme.Modules.pullback πZ).obj (N j)) ∧
        Lj j = Mj.pullback hMc
          (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h Mj) +
          principalDivisor ψ := by
    intro j
    haveI := hN j
    obtain ⟨Mj, hMc, ⟨eM⟩, ψ, hψ⟩ :=
      Divisor.exists_eq_pullback_add_principalDivisor_of_divisorialSheaf_iso h (Lj j)
        ((Scheme.Modules.pullback πZ).obj (N j))
        ((he j).some ≪≫ ((Scheme.Modules.pullbackComp h πZ).app (N j)).symm)
    exact ⟨Mj, hMc, ψ, ⟨eM⟩, hψ⟩
  choose M hMc ψ hMe hMpb using key
  let P : Fin l → Divisor Y := fun j => (M j).pullback (hMc j)
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h (M j))
  refine ⟨H + ∑ j, s j • Divisor.toRDivisor (M j), G + ∑ j, s j • Divisor.toRDivisor (P j),
    ?_, ?_, ?_⟩
  · have := hN
    exact hH.add_sum_smul_of_iso_pullback _ s M hMc N fun j => (hMe j).some
  · refine ⟨m + l, Fin.append r s, Fin.append L M, Fin.append L' P, fun j => ?_, ?_, fun j => ?_,
      ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa using hLc j
      · simpa using hMc j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [← hHeq]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact hLpb j
      · simp only [Fin.append_right]
        exact ⟨MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h (M j),
          Divisor.isPullback_pullback (hMc j) _⟩
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [← hGeq]
  · refine ⟨k + l, Fin.append rr s, Fin.append φ ψ, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hL : ∀ j, Divisor.toRDivisor (Lj j) =
        Divisor.toRDivisor (P j) + Divisor.toRDivisor (principalDivisor (ψ j)) := fun j => by
      rw [hMpb j, map_add]
    have h1 : D - (G + ∑ j, s j • Divisor.toRDivisor (P j)) =
        (D - G) - ∑ j, s j • Divisor.toRDivisor (P j) := by abel
    rw [h1, hDG]
    simp only [hL, smul_add, Finset.sum_add_distrib]
    abel

end MMP.Mori.RDivisor
