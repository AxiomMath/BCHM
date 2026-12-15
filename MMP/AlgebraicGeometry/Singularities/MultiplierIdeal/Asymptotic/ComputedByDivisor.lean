module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Defs
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Directed
public import MMP.AlgebraicGeometry.Modules.IdealSheafFiniteSum
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Locality

/-!
# The asymptotic multiplier ideal is computed by one divisor

Let `X` be a smooth variety over an algebraically closed field `k` of characteristic zero, `L` an
`ℝ`-divisor on `X`, and `𝔈(L)` the set of effective `ℝ`-divisors on `X` that are `ℚ`-linearly
equivalent to `L`; suppose `𝔈(L) ≠ ∅`. The asymptotic multiplier ideal `𝒥(‖L‖)` is the sum of
the multiplier ideals `𝒥(X, D)`, `D ∈ 𝔈(L)`. Since `X` is Noetherian, `𝒥(‖L‖)` equals a finite sum
`𝒥(X, D₁) + ⋯ + 𝒥(X, D_r)` (`AlgebraicGeometry.Scheme.IdealSheafData.exists_finset_biSup_eq_iSup`),
and the multiplier ideals of finitely many members of `𝔈(L)` are all contained in the multiplier
ideal of a single member `D` of `𝔈(L)`
(`Mori.RDivisor.exists_mem_rationalLinearSystemOver_isMultiplierIdeal_subset`), so that
`𝒥(‖L‖) = 𝒥(X, D)`.

## Main results

* `Mori.RDivisor.exists_isMultiplierIdeal_asymptoticMultiplierIdeal`: there is `D ∈ 𝔈(L)` and an
  `ℝ`-Cartier divisor with Weil `ℝ`-divisor `D` whose multiplier ideal is `𝒥(‖L‖)`.

## Implementation notes

* `𝔈(L)` is `Mori.RDivisor.rationalLinearSystemOver sX L` for the structure morphism
  `sX : X ⟶ Spec k`, and `𝒥(‖L‖)` is `Mori.RDivisor.asymptoticMultiplierIdeal sX L`, both
  recorded by their sections over the opens of `X` as subsets of `K(X)`. The equality
  `𝒥(‖L‖) = 𝒥(X, D)` is expressed as `𝒥(‖L‖)` being a multiplier ideal, in the sense of
  `Intersection.IsMultiplierIdeal`, of an `ℝ`-Cartier divisor whose Weil `ℝ`-divisor is `D`.
* [lazarsfeld2004] states the result over `ℂ`; it is stated here over any algebraically closed
  field `k` of characteristic zero, over which log resolutions exist and Bertini's theorem for
  free linear systems holds.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

open MMP.Intersection (RCartierDivisor IsWeilRDivisorOf IsMultiplierIdeal)

/-- The sections of a multiplier ideal given by an ideal sheaf contain `0` and are closed under
addition. -/
public theorem zero_mem_and_add_mem_of_eq_germ_image {X : Scheme.{u}} [IsIntegral X]
    {J₀ : X.Opens → Set X.functionField} {I₀ : X.IdealSheafData}
    (hI₀ : ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      J₀ U = X.germToFunctionField (U : X.Opens) '' (I₀.ideal U : Set Γ(X, U))) :
    (∀ (V : X.affineOpens) [Nonempty (V : X.Opens)], (0 : X.functionField) ∈ J₀ V) ∧
      ∀ (V : X.affineOpens) [Nonempty (V : X.Opens)] (x y : X.functionField),
        x ∈ J₀ V → y ∈ J₀ V → x + y ∈ J₀ V := by
  refine ⟨fun V _ => ?_, fun V _ x y hx hy => ?_⟩
  · rw [hI₀ V]
    exact ⟨0, Ideal.zero_mem _, map_zero _⟩
  · rw [hI₀ V] at hx hy ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Ideal.add_mem _ ha hb, map_add _ _ _⟩

/-- If a multiplier ideal `J₀` of a member `D₀` of `𝔈(L)` contains the multiplier ideals of all
members of `𝔈(L)`, then it is the asymptotic multiplier ideal. -/
public theorem asymptoticMultiplierIdeal_eq_of_forall_subset {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {sX : X ⟶ Spec (.of k)} {L : RDivisor X} {D₀ : RDivisor X}
    {D₀c : RCartierDivisor X} {J₀ : X.Opens → Set X.functionField}
    (hμ₀' : IsMultiplierIdeal sX D₀c J₀) (hD₀ : D₀ ∈ rationalLinearSystemOver sX L)
    (hw₀ : IsWeilRDivisorOf D₀c D₀)
    (hJ₀0 : ∀ (V : X.affineOpens) [Nonempty (V : X.Opens)], (0 : X.functionField) ∈ J₀ V)
    (hJ₀add : ∀ (V : X.affineOpens) [Nonempty (V : X.Opens)] (x y : X.functionField),
      x ∈ J₀ V → y ∈ J₀ V → x + y ∈ J₀ V)
    (hA : ∀ D ∈ rationalLinearSystemOver sX L, ∀ Dc : RCartierDivisor X,
      IsWeilRDivisorOf Dc D → ∀ J, IsMultiplierIdeal sX Dc J →
        ∀ (V : X.affineOpens) [Nonempty (V : X.Opens)], J V ⊆ J₀ V) :
    L.asymptoticMultiplierIdeal sX = J₀ := by
  funext U
  ext g
  constructor
  · rintro ⟨h0, hloc⟩
    refine hμ₀'.mem_of_locally_mem h0 fun x hx => ?_
    obtain ⟨V, hxV, hVU, hg⟩ := hloc x hx
    obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV'V⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.2
    refine ⟨V', hxV', fun y hy => hVU (hV'V hy), ?_⟩
    haveI : Nonempty (V' : X.Opens) := ⟨⟨x, hxV'⟩⟩
    have hne : V' ≠ ⊥ := by
      rintro rfl
      exact hxV'
    have hVV' : V' ≤ V := hV'V
    refine AddSubmonoid.closure_induction (motive := fun x _ => x ∈ J₀ V') ?_ ?_ ?_ hg
    · rintro h ⟨D, hD, Dc, hw, J, hJ, hhJ⟩
      exact hA D hD Dc hw J hJ ⟨V', hV'⟩ (hJ.subset_of_le_of_ne_bot hVV' hne hhJ)
    · exact hJ₀0 ⟨V', hV'⟩
    · intro x y _ _ hx hy
      exact hJ₀add ⟨V', hV'⟩ x y hx hy
  · intro hg
    refine ⟨fun hU => ?_, fun x hx => ⟨U, hx, le_rfl, AddSubmonoid.subset_closure ?_⟩⟩
    · subst hU
      exact hμ₀'.eq_zero_of_mem_bot hg
    · exact ⟨D₀, hD₀, D₀c, hw₀, J₀, hμ₀', hg⟩

/-- **The asymptotic multiplier ideal is computed by one divisor.** Let `X` be a smooth variety
over an algebraically closed field `k` of characteristic zero and `L` an `ℝ`-divisor on `X` with
`𝔈(L) ≠ ∅`. There is `D ∈ 𝔈(L)` with `𝒥(‖L‖) = 𝒥(X, D)`: some `ℝ`-Cartier divisor with Weil
`ℝ`-divisor `D` has `𝒥(‖L‖)` as its multiplier ideal. -/
@[mmp "lem_ami_asymptotic_computed_by_divisor"]
public theorem exists_isMultiplierIdeal_asymptoticMultiplierIdeal {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : IsVariety k sX)
    (hXs : IsSmoothScheme sX) (L : RDivisor X) (hL : (rationalLinearSystemOver sX L).Nonempty) :
    ∃ D ∈ rationalLinearSystemOver sX L, ∃ Dc : RCartierDivisor X, IsWeilRDivisorOf Dc D ∧
      IsMultiplierIdeal sX Dc (L.asymptoticMultiplierIdeal sX) := by
  classical
  haveI : IsNoetherian X := ⟨⟩
  let T : Type u := {t : RDivisor X × RCartierDivisor X × (X.Opens → Set X.functionField) //
    t.1 ∈ rationalLinearSystemOver sX L ∧ IsWeilRDivisorOf t.2.1 t.1 ∧
      IsMultiplierIdeal sX t.2.1 t.2.2}
  have hIex : ∀ t : T, ∃ I : X.IdealSheafData, ∀ (U : X.affineOpens)
      [Nonempty (U : X.Opens)],
      t.1.2.2 U = X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)) := by
    intro t
    obtain ⟨X', μ, hμ⟩ := t.2.2.2
    exact (MMP.Intersection.IsMultiplierIdealOn.exists_idealSheafData hX hXs t.2.2.1
      t.2.1.1 hμ).2
  choose I hI using hIex
  obtain ⟨s, hs⟩ := Scheme.IdealSheafData.exists_finset_biSup_eq_iSup I
  obtain ⟨D₁, hD₁⟩ := hL
  let Dfun : Option s → RDivisor X := fun o => o.elim D₁ (fun t => t.1.1.1)
  have hDfun : ∀ i, Dfun i ∈ rationalLinearSystemOver sX L
    | none => hD₁
    | some t => t.1.2.1
  obtain ⟨D₀, hD₀, D₀c, hw₀, J₀, hJ₀, hdir⟩ :=
    exists_mem_rationalLinearSystemOver_isMultiplierIdeal_subset hX hXs L Dfun hDfun
  obtain ⟨X₀, μ₀, hμ₀⟩ := hJ₀
  obtain ⟨-, I₀, hI₀⟩ := MMP.Intersection.IsMultiplierIdealOn.exists_idealSheafData hX hXs hw₀
    hD₀.1 hμ₀
  have hμ₀' : IsMultiplierIdeal sX D₀c J₀ := ⟨X₀, μ₀, hμ₀⟩
  obtain ⟨hJ₀0, hJ₀add⟩ := zero_mem_and_add_mem_of_eq_germ_image hI₀
  have hA : ∀ (t : T) (V : X.affineOpens) [Nonempty (V : X.Opens)], t.1.2.2 V ⊆ J₀ V := by
    intro t V _ h ht
    rw [hI t V] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    have hle : I t ≤ ⨆ i : s, I i := by
      have e : (⨆ i ∈ s, I i) = ⨆ i : s, I i := iSup_subtype'
      rw [← e, hs]
      exact le_iSup I t
    have ha' : a ∈ (⨆ i : s, I i).ideal V := Scheme.IdealSheafData.ideal_mono hle V ha
    rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply] at ha'
    refine Submodule.iSup_induction (p := fun i : s => (I i).ideal V)
      (motive := fun a => X.germToFunctionField (V : X.Opens) a ∈ J₀ V) ha' ?_ ?_ ?_
    · intro i b hb
      refine hdir (some i) i.1.1.2.1 i.1.1.2.2 i.1.2.2.1 i.1.2.2.2 V ?_
      rw [hI i.1 V]
      exact ⟨b, hb, rfl⟩
    · rw [map_zero]; exact hJ₀0 V
    · intro x y hx hy
      rw [map_add]; exact hJ₀add V _ _ hx hy
  have heq := asymptoticMultiplierIdeal_eq_of_forall_subset hμ₀' hD₀ hw₀ hJ₀0 hJ₀add
    (by intro D hD Dc hw J hJ V _; exact hA ⟨(D, Dc, J), hD, hw, hJ⟩ V)
  exact ⟨D₀, hD₀, D₀c, hw₀, heq ▸ hμ₀'⟩

end RDivisor

end MMP.Mori
