module

public import MMP.AlgebraicGeometry.MMP.Fourfold.AffineBaseRegularGeneration
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# Operations on relatively ample divisors

Let `f : Y ⟶ X` be a morphism. An `ℝ`-divisor on `Y` is `f`-ample
(`MMP.Flips.IsRelativelyAmple`) when it is a positive real combination of `f`-ample Cartier
divisors, so the `f`-ample `ℝ`-divisors form a convex cone: sums, positive multiples and
nonempty finite sums of `f`-ample `ℝ`-divisors are `f`-ample, and so is every `f`-ample Cartier
divisor.

For a composite `f ≫ g` of quasi-compact morphisms `f : Z ⟶ Y`, `g : Y ⟶ S` with `S`
Noetherian, an `f`-ample Cartier divisor `H` on `Z` and a `g`-ample Cartier divisor `L` on `Y`,
`H + n f^*L` is `(f ≫ g)`-ample for all large `n`; here `f^*L` is any Cartier divisor `M` on `Z`
with `𝒪_Z(M) ≅ f^*𝒪_Y(L)`.

## Main results

* `MMP.Flips.IsRelativelyAmple.add`, `MMP.Flips.IsRelativelyAmple.smul`,
  `MMP.Flips.IsRelativelyAmple.sum`: the `f`-ample `ℝ`-divisors form a convex cone.
* `MMP.Flips.IsRelativelyAmpleCartier.isRelativelyAmple_toRDivisor`: an `f`-ample Cartier
  divisor is `f`-ample as an `ℝ`-divisor.
* `MMP.Flips.IsRelativelyAmpleCartier.eventually_add_nsmul_of_iso_pullback`: `H + n f^*L` is
  `(f ≫ g)`-ample for all large `n`.

## Implementation notes

The composition result is reduced to the corresponding statement for invertible sheaves,
`Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp`, by realising each divisorial
sheaf `𝒪(D)` of a Cartier divisor as the sheaf of a Cartier divisor in the sense of
`MMP.CartierDivisor.sheaf`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13.4
* [A. Grothendieck, *Éléments de géométrie algébrique II*][EGA2], 4.6.13
-/

universe u

open CategoryTheory AlgebraicGeometry Filter

namespace MMP.Flips

open MMP.Mori

section Sheaves

variable {X : Scheme.{u}}

/-- The divisorial sheaf of a Cartier divisor is the sheaf of a Cartier divisor. -/
private theorem exists_sheaf_iso_divisorialSheaf [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {D : Divisor X} (hD : D.IsCartier) :
    ∃ C : X.CartierDivisor, Nonempty (D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  exact MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf

variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- Isomorphisms `𝒪(Wᵢ) ≅ 𝒪(Cᵢ)` give `𝒪(W₁ + W₂) ≅ 𝒪(C₁ + C₂)`. -/
private theorem nonempty_divisorialSheaf_add_iso {W₁ W₂ : Divisor X} (h₁ : W₁.IsCartier)
    (h₂ : W₂.IsCartier) {C₁ C₂ : X.CartierDivisor}
    (e₁ : W₁.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₁)
    (e₂ : W₂.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₂) :
    Nonempty ((W₁ + W₂).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (C₁ + C₂)) :=
  ⟨(h₁.divisorialSheafTensorIso h₂).symm ≪≫ MonoidalCategory.tensorIso e₁ e₂ ≪≫
    MMP.CartierDivisorSheaf.sheafMulIso C₁ C₂⟩

/-- An isomorphism `𝒪(W) ≅ 𝒪(C)` gives `𝒪(nW) ≅ 𝒪(nC)` for `n ≥ 1`. -/
private theorem nonempty_divisorialSheaf_nsmul_iso {W : Divisor X} (hW : W.IsCartier)
    {C : X.CartierDivisor} (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C)
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((n • W).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (n • C)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using ⟨e⟩
  | succ n _ ih =>
    rw [succ_nsmul, succ_nsmul]
    exact nonempty_divisorialSheaf_add_iso (hW.nsmul n) hW ih.some e

/-- An `f`-ample Cartier divisor is ample over an affine neighbourhood of every point. -/
private theorem isRelativelyAmple_of_isRelativelyAmpleCartier {Z : Scheme.{u}} {f : X ⟶ Z}
    {W : Divisor X} (hW : IsRelativelyAmpleCartier f W) : W.IsRelativelyAmple f hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- If `𝒪(D) ≅ 𝒪(E)` and `𝒪(E)` is `f`-ample, the Cartier divisor `D` is `f`-ample. -/
private theorem isRelativelyAmpleCartier_of_iso {Z : Scheme.{u}} {f : X ⟶ Z} [QuasiCompact f]
    {D : Divisor X} (hD : D.IsCartier) {E : X.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E)
    (h : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E)) :
    IsRelativelyAmpleCartier f D := by
  have := hD.isInvertibleModule_divisorialSheaf
  refine ⟨hD, fun U hU =>
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple f _ inferInstance
      fun y => ?_).2 U hU⟩
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso
      e.symm)).mp hamp⟩

/-- If `D` is `f`-ample and `𝒪(D) ≅ 𝒪(E)`, then `𝒪(E)` is `f`-ample. -/
private theorem isRelativelyAmple_sheaf_of_iso {Z : Scheme.{u}} {f : X ⟶ Z} {D : Divisor X}
    (hD : IsRelativelyAmpleCartier f D) {E : X.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) :
    MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E) := by
  have := hD.1.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, hamp⟩ := isRelativelyAmple_of_isRelativelyAmpleCartier hD y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso e)).mp
      hamp⟩

end Sheaves

/-- The sheaf form of `IsRelativelyAmpleCartier.eventually_add_nsmul_of_iso_pullback`:
`𝒪_Z(H + cB)` is `(f ≫ g)`-ample for all large integers `c` when `𝒪_Z(B) ≅ f^*𝒪_Y(A)`. -/
private theorem isRelativelyAmple_add_zsmul_of_cartier {Z Y S : Scheme.{u}} [IsNoetherian S]
    {f : Z ⟶ Y} {g : Y ⟶ S} [QuasiCompact f] [QuasiCompact g]
    {H : Z.CartierDivisor} (hH : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H))
    {A : Y.CartierDivisor} (hA : MMP.Mori.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A))
    {B : Z.CartierDivisor}
    (hB : Nonempty (MMP.CartierDivisor.sheaf B ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A))) :
    ∀ᶠ c : ℤ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (H + c • B)) := by
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp f g _ _
    ((Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover f _
      inferInstance).mpr hH)
    ((Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover g _
      inferInstance).mpr hA)
  refine eventually_atTop.mpr ⟨n, fun c hc => ?_⟩
  lift c to ℕ using (Int.natCast_nonneg n).trans hc
  obtain ⟨eB⟩ := hB
  obtain ⟨eC⟩ := MMP.Fourfold.nonempty_lineBundle_int_smul_iso B (c : ℤ)
  have e : Stacks.AmplePullbackPart1.tensorPullbackPowModule f (MMP.CartierDivisor.sheaf H)
      (MMP.CartierDivisor.sheaf A) c ≅ MMP.CartierDivisor.sheaf (H + (c : ℤ) • B) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso Z (Iso.refl _)
        (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso f _ c ≪≫
          Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Z _ _ eB.symm c ≪≫ eC.symm) ≪≫
      MMP.CartierDivisorSheaf.sheafMulIso H ((c : ℤ) • B)
  exact MMP.Mori.IsRelativelyAmple.of_stacks _ _
    ((Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mp (hn c (by exact_mod_cast hc)))

/-- Let `f : Z ⟶ Y` and `g : Y ⟶ S` be quasi-compact with `S` Noetherian, `H` an `f`-ample
Cartier divisor on `Z`, `L` a `g`-ample Cartier divisor on `Y` and `M` a Cartier divisor on `Z`
with `𝒪_Z(M) ≅ f^*𝒪_Y(L)`. Then `H + nM` is `(f ≫ g)`-ample for all large natural numbers
`n`. -/
public theorem IsRelativelyAmpleCartier.eventually_add_nsmul_of_iso_pullback
    {Z Y S : Scheme.{u}} [IsNoetherian S]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Z ⟶ Y} {g : Y ⟶ S} [QuasiCompact f] [QuasiCompact g]
    {H : Divisor Z} (hH : IsRelativelyAmpleCartier f H)
    {L : Divisor Y} (hL : IsRelativelyAmpleCartier g L)
    {M : Divisor Z} (hM : M.IsCartier)
    (e : M.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L.divisorialSheaf) :
    ∀ᶠ n : ℕ in atTop, IsRelativelyAmpleCartier (f ≫ g) (H + n • M) := by
  obtain ⟨Hc, ⟨eH⟩⟩ := exists_sheaf_iso_divisorialSheaf hH.1
  obtain ⟨Lc, ⟨eL⟩⟩ := exists_sheaf_iso_divisorialSheaf hL.1
  obtain ⟨Bc, ⟨eM⟩⟩ := exists_sheaf_iso_divisorialSheaf hM
  have ev := isRelativelyAmple_add_zsmul_of_cartier (isRelativelyAmple_sheaf_of_iso hH eH)
    (isRelativelyAmple_sheaf_of_iso hL eL) ⟨eM.symm ≪≫ e ≪≫ (Scheme.Modules.pullback f).mapIso eL⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ev, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨ie⟩ := nonempty_divisorialSheaf_add_iso hH.1 (hM.nsmul n) eH
    (nonempty_divisorialSheaf_nsmul_iso hM eM n hn1).some
  rw [natCast_zsmul] at hn
  exact isRelativelyAmpleCartier_of_iso (hH.1.add (hM.nsmul n)) ie hn

section RealDivisors

variable {X Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}

/-- A sum of two `f`-ample `ℝ`-divisors is `f`-ample. -/
public theorem IsRelativelyAmple.add {A A' : RDivisor Y} (hA : IsRelativelyAmple f A)
    (hA' : IsRelativelyAmple f A') : IsRelativelyAmple f (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega,
    Fin.addCases (fun j => by simpa using hr j) (fun j => by simpa using hr' j),
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add]

/-- A positive multiple of an `f`-ample `ℝ`-divisor is `f`-ample. -/
public theorem IsRelativelyAmple.smul {A : RDivisor Y} (hA : IsRelativelyAmple f A) {c : ℝ}
    (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, by
    simp [Finset.smul_sum, smul_smul]⟩

/-- A nonempty finite sum of `f`-ample `ℝ`-divisors is `f`-ample. -/
public theorem IsRelativelyAmple.sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {A : ι → RDivisor Y} (h : ∀ i ∈ s, IsRelativelyAmple f (A i)) :
    IsRelativelyAmple f (∑ i ∈ s, A i) :=
  Finset.sum_induction_nonempty A (IsRelativelyAmple f) (fun _ _ => .add) hs h

/-- An `f`-ample Cartier divisor is `f`-ample as an `ℝ`-divisor. -/
public theorem IsRelativelyAmpleCartier.isRelativelyAmple_toRDivisor {H : Divisor Y}
    (hH : IsRelativelyAmpleCartier f H) : IsRelativelyAmple f (Divisor.toRDivisor H) :=
  ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩

end RealDivisors

end MMP.Flips
