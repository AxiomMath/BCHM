module
public import MMP.AlgebraicGeometry.CompleteIntersection.Dimension
public import MMP.AlgebraicGeometry.CompleteIntersection.IntersectionNumbers
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegreeIntegral
public import MMP.AlgebraicGeometry.Intersection.CurveIntersectionNumberDegree

/-!
# The degree on a complete-intersection curve is the hyperplane degree

Let `X` be a smooth proper variety of dimension `n ≥ 1` over a field `k`, `H` a divisor on `X`
and `s = (s₁, …, s_{n-1})` a smooth complete-intersection sequence of sections of `𝒪_X(H)`. Its
zero scheme `C = W_{n-1}(s)` is a closed curve of `X`, i.e. a closed subscheme of dimension one,
and for every divisor `B` on `X` the degree of `𝒪_X(B)` along `C` is the hyperplane degree of `B`:
`deg_C 𝒪_X(B) = deg_H(B) = (B · H^{n-1})`.

## Main results

* `Intersection.IsSmoothCISequence.exists_topologicalKrullDim_eq_one_degreeOn_eq`:
  `dim W_{n-1}(s) = 1` and `deg_{W_{n-1}(s)} 𝒪_X(B) = deg_H(B)`.

## Implementation notes

In [KollarMori] `X` is smooth projective over `ℂ` with a closed immersion `ι : X ⟶ ℙᴺ` and
`𝒪_X(H) ≅ ι^* 𝒪(1)`; neither the embedding nor the base field enters the identity, so here `X` is a
smooth proper variety over an arbitrary field and `H` an arbitrary divisor, as in
`Mori.RDivisor.hyperplaneDegree`. On a smooth variety every divisor is Cartier, so
`𝒪_X(H) = H.divisorialSheaf` is invertible; this is taken as an instance argument, the form in
which `Intersection.IsSmoothCISequence` needs it. The curve `C` is the closed subscheme
`(Intersection.sectionZeroScheme H.divisorialSheaf s (n - 1)).subscheme` with its closed immersion
`subschemeι`; the degree along it, `Mori.Divisor.degreeOn`, is only defined given the bound
`dim C ≤ 1`, so the dimension statement `dim C = 1` is the witness of an existential. The degree
`deg_H` is evaluated on `B` regarded as an `ℝ`-divisor.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.34
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Intersection

private theorem eq_one_of_add_natCast_eq (a : WithBot ℕ∞) (m : ℕ)
    (h : a + (m : WithBot ℕ∞) = 1 + (m : WithBot ℕ∞)) : a = 1 := by
  have e : (1 : WithBot ℕ∞) + (m : WithBot ℕ∞) = ((1 + m : ℕ) : WithBot ℕ∞) := by
    push_cast; rfl
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add, e] at h
    exact absurd h.symm (WithBot.coe_ne_bot)
  | coe a =>
    rw [← WithBot.coe_natCast, ← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add,
      WithBot.coe_inj] at h
    rw [← WithBot.coe_one, WithBot.coe_inj]
    induction a using ENat.recTopCoe with
    | top =>
      have : (1 + (m : ℕ∞)) = ((1 + m : ℕ) : ℕ∞) := by push_cast; rfl
      rw [top_add, this] at h
      exact absurd h.symm (ENat.coe_ne_top _)
    | coe a =>
      have h' : a + m = 1 + m := by exact_mod_cast h
      have : a = 1 := by omega
      simp [this]

/-- Reindexing a family of sheaves along an equality of lengths does not change the intersection
number. -/
private theorem sheafIntersectionNumber_congr_length (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i] {N M : ℕ} (h : N = M)
    (hN : topologicalKrullDim Z ≤ N) (hM : topologicalKrullDim Z ≤ M) (L : Fin N → X.Modules)
    (L' : Fin M → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' j)]
    (hL : ∀ j, L j = L' (Fin.cast h j)) :
    sheafIntersectionNumber k f i N hN L = sheafIntersectionNumber k f i M hM L' := by
  subst h
  exact sheafIntersectionNumber_congr_sheaves k f i N hN (funext hL)

/-- **The degree on a complete-intersection curve is the hyperplane degree.** Let `X` be a
smooth proper variety of dimension `n ≥ 1` over `k`, `H` a divisor on `X` and
`s = (s₁, …, s_{n-1})` a smooth complete-intersection sequence of sections of `𝒪_X(H)`. Then
`C = W_{n-1}(s)` is a closed subscheme of `X` of dimension one, and for every divisor `B` on `X`,
`deg_C 𝒪_X(B) = deg_H(B)`. -/
@[mmp "lem_nud_growth_movable_curve_degree"]
public theorem IsSmoothCISequence.exists_topologicalKrullDim_eq_one_degreeOn_eq
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX]
    [IsProper sX] [IsLocallyNoetherian X] [IsNormal X] {n : ℕ} (hdim : topologicalKrullDim X = n)
    (hn : 0 < n) {H : Divisor X}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property H.divisorialSheaf]
    {s : Fin (n - 1) → Γ(H.divisorialSheaf, ⊤)} (hs : IsSmoothCISequence sX H.divisorialSheaf s)
    (B : Divisor X) :
    ∃ hC : topologicalKrullDim
        (sectionZeroScheme H.divisorialSheaf s (n - 1)).subscheme = 1,
      (B.degreeOn k sX (sectionZeroScheme H.divisorialSheaf s (n - 1)).subschemeι hC.le
          ((Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 B) : ℝ) =
        RDivisor.hyperplaneDegree sX n hdim.le H (Divisor.toRDivisor B) := by
  classical
  have hn1 : 1 + (n - 1) = n := by omega
  have hcast : ((n : ℕ) : WithBot ℕ∞) = 1 + ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hn1]
  have hdimW := hs.topologicalKrullDim_add hdim (j := n - 1) le_rfl
  have hC : topologicalKrullDim
      (sectionZeroScheme H.divisorialSheaf s (n - 1)).subscheme = 1 :=
    eq_one_of_add_natCast_eq _ (n - 1) (hdimW.trans hcast)
  refine ⟨hC, ?_⟩
  have hc : ∀ D : Divisor X, D.IsCartier :=
    fun D => (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 D
  haveI := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := (hc B).isInvertibleModule_divisorialSheaf
  haveI := fun j : Fin n => (hc (if (j : ℕ) = 0 then B else H)).isInvertibleModule_divisorialSheaf
  rw [RDivisor.hyperplaneDegree_toRDivisor sX n hdim.le hn H B]
  congr 1
  have hX : topologicalKrullDim X ≤ ((1 + (n - 1) : ℕ) : WithBot ℕ∞) := by
    rw [hn1, hdim]
  unfold Divisor.degreeOn Divisor.intersectionNumberOn
  rw [← sheafIntersectionNumber_one_eq_degreeOn k sX _ hC.le B.divisorialSheaf,
    IsSmoothCISequence.sheafIntersectionNumber_sectionZeroScheme_eq k sX H.divisorialSheaf hs 1 hX
      hC.le (fun _ => B.divisorialSheaf)]
  haveI hApp : ∀ t, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Fin.append (fun _ : Fin 1 => B.divisorialSheaf) (fun _ : Fin (n - 1) => H.divisorialSheaf)
        t) :=
    isInvertible_finAppend (fun _ : Fin 1 => B.divisorialSheaf)
      (fun _ : Fin (n - 1) => H.divisorialSheaf) (hA := fun _ => ‹_›) (hB := fun _ => ‹_›)
  refine @sheafIntersectionNumber_congr_length k _ X X sX _ (𝟙 X) _ _ _ hn1 hX hdim.le
    (Fin.append (fun _ : Fin 1 => B.divisorialSheaf) (fun _ : Fin (n - 1) => H.divisorialSheaf))
    (fun j : Fin n => (if (j : ℕ) = 0 then B else H).divisorialSheaf) hApp inferInstance ?_
  intro j
  induction j using Fin.addCases with
  | left a =>
    have ha : (a : ℕ) = 0 := by omega
    simp [Fin.append_left, ha]
  | right b =>
    have hb : ¬ (1 + (b : ℕ)) = 0 := by omega
    simp [Fin.append_right, hb]

end MMP.Intersection

end
