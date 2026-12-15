module
public import MMP.AlgebraicGeometry.CompleteIntersection.Defs
public import MMP.AlgebraicGeometry.CompleteIntersection.ZeroSchemeCodimOne

/-!
# Dimension of a complete intersection

For a scheme `X` of dimension `n` over a field `k`, an invertible `𝒪_X`-module `L` and a smooth
complete-intersection sequence `s = (s₀, …, s_{r-1})` of sections of `L`, the zero scheme
`W_j(s) = Intersection.sectionZeroScheme L s j` of the first `j` sections has dimension `n - j` for
`0 ≤ j ≤ r`.

## Main results

* `Intersection.IsSmoothCISequence.topologicalKrullDim_add`: for `j ≤ r`,
  `dim W_j(s) + j = dim X`.

## Implementation notes

Dimensions are `topologicalKrullDim`, valued in `WithBot ℕ∞`, and the conclusion is stated as
`dim W_j(s) + j = n`, which avoids truncated subtraction; taking `j = r` gives `r ≤ n`. [BCHM]
takes `X` a normal projective variety over `ℂ` and `L = 𝒪_X(H)` for a Cartier divisor `H`; the
statement in Lean allows any scheme `X` over any field `k` and any invertible module `L`. The
dimension formula holds whenever each `W_j(s)` is integral and locally of finite type over `k`,
and each `W_j(s)` is locally of finite type over `k` since `Intersection.IsSmoothCISequence` makes
it smooth over `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Intersection

private theorem locallyOfFiniteType_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    LocallyOfFiniteType f := by
  haveI : LocallyOfFinitePresentation f := inferInstance
  infer_instance

private theorem dim_subscheme_eq {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set Y) := by
  have h :=
    I.subschemeι.isClosedEmbedding.toIsEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
  rwa [Scheme.IdealSheafData.range_subschemeι] at h

private theorem sectionZeroScheme_succ {X : Scheme.{u}} {L : X.Modules}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {r : ℕ}
    (s : Fin r → Γ(L, ⊤)) {j : ℕ} (hj : j < r) :
    sectionZeroScheme L s (j + 1) = sectionZeroScheme L s j ⊔ zeroScheme X L (s ⟨j, hj⟩) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact le_sup_of_le_left
        (le_iSup₂ (f := fun (i : Fin r) (_ : (i : ℕ) < j) => zeroScheme X L (s i)) i h)
    · have : i = ⟨j, hj⟩ := Fin.ext h
      subst this
      exact le_sup_right
  · refine sup_le (iSup₂_le fun i hi => ?_) ?_
    · exact le_iSup₂ (f := fun (i : Fin r) (_ : (i : ℕ) < j + 1) => zeroScheme X L (s i)) i
        (Nat.lt_succ_of_lt hi)
    · exact le_iSup₂ (f := fun (i : Fin r) (_ : (i : ℕ) < j + 1) => zeroScheme X L (s i))
        (⟨j, hj⟩ : Fin r) (Nat.lt_succ_self j)

private theorem support_comap_eq_range_inclusion {X : Scheme.{u}} (W Z : X.IdealSheafData)
    (h : W ≤ W ⊔ Z) :
    ((Z.comap W.subschemeι).support : Set W.subscheme) =
      Set.range (Scheme.IdealSheafData.inclusion h) := by
  set W' := W ⊔ Z
  set ι := W.subschemeι
  let inc := Scheme.IdealSheafData.inclusion h
  have hinc : inc ≫ ι = W'.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι h
  have hinj : Function.Injective ι := ι.isClosedEmbedding.injective
  have hW' : (W'.support : Set X) = (W.support : Set X) ∩ (Z.support : Set X) := by
    rw [Scheme.IdealSheafData.support_sup]
    rfl
  ext t
  rw [Scheme.IdealSheafData.support_comap]
  constructor
  · intro ht
    have h1 : ι t ∈ (Z.support : Set X) := ht
    have h2 : ι t ∈ (W.support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨t, rfl⟩
    have h3 : ι t ∈ (W'.support : Set X) := by rw [hW']; exact ⟨h2, h1⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at h3
    obtain ⟨x, hx⟩ := h3
    refine ⟨x, hinj ?_⟩
    rw [← hx, ← hinc]
    rfl
  · rintro ⟨x, rfl⟩
    have h3 : W'.subschemeι x ∈ (W'.support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨x, rfl⟩
    rw [hW'] at h3
    have : ι (inc x) = W'.subschemeι x := by rw [← hinc]; rfl
    change ι (inc x) ∈ (Z.support : Set X)
    rw [this]; exact h3.2

/-- The range of the inclusion `(W ⊔ Z).subscheme → W.subscheme` has the dimension of the support
of `W ⊔ Z`. -/
theorem topologicalKrullDim_range_inclusion {X : Scheme.{u}} (W Z : X.IdealSheafData)
    (h : W ≤ W ⊔ Z) :
    topologicalKrullDim (Set.range (Scheme.IdealSheafData.inclusion h)) =
      topologicalKrullDim ((W ⊔ Z).support : Set X) := by
  have hinc : Scheme.IdealSheafData.inclusion h ≫ W.subschemeι = (W ⊔ Z).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι h
  have hg : Topology.IsEmbedding
      (fun x : Set.range (Scheme.IdealSheafData.inclusion h) => W.subschemeι x.1) :=
    W.subschemeι.isClosedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have h1 := hg.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
  have hrange : Set.range
      (fun x : Set.range (Scheme.IdealSheafData.inclusion h) => W.subschemeι x.1) =
      ((W ⊔ Z).support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (W ⊔ Z), ← hinc]
    ext y
    constructor
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, x, rfl⟩, rfl⟩
  rw [h1, hrange]

private theorem dim_sup_zeroScheme_add_one {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {L : X.Modules}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (σ₀ : Γ(L, ⊤)) (W : X.IdealSheafData) [IsIntegral W.subscheme]
    [IsIntegral (W ⊔ zeroScheme X L σ₀).subscheme] [Smooth (W.subschemeι ≫ sX)]
    (hne : ¬ zeroScheme X L σ₀ ≤ W) :
    topologicalKrullDim (W ⊔ zeroScheme X L σ₀).subscheme + 1 =
      topologicalKrullDim W.subscheme := by
  set Z := zeroScheme X L σ₀ with hZ
  set W' := W ⊔ Z with hW'
  set ι := W.subschemeι with hι
  have hle : W ≤ W' := le_sup_left
  haveI : LocallyOfFiniteType (ι ≫ sX) := locallyOfFiniteType_of_smooth _
  haveI hL : Stacks.Ample.IsInvertibleModule X L :=
    (inferInstance : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
  haveI hM : Stacks.Ample.IsInvertibleModule W.subscheme ((Scheme.Modules.pullback ι).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι L
  haveI hM' : SheafOfModules.IsInvertible W.subscheme.sheaf.obj W.subscheme.ringCatSheaf.property
      ((Scheme.Modules.pullback ι).obj L) := hM
  set σ := (pullbackGlobalSections ι L).hom σ₀ with hσ
  have hD : zeroScheme W.subscheme ((Scheme.Modules.pullback ι).obj L) σ = Z.comap ι :=
    Stacks.Divisors.zeroScheme_pullback ι L σ₀
  have hne' : zeroScheme W.subscheme ((Scheme.Modules.pullback ι).obj L) σ ≠ ⊥ := by
    rw [hD]
    intro h
    apply hne
    have h1 : Z.comap ι ≤ ⊥ := h.le
    have h2 := Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
    rwa [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] at h2
  have key := support_comap_eq_range_inclusion W Z hle
  have hsupp : ((zeroScheme W.subscheme ((Scheme.Modules.pullback ι).obj L) σ).support :
      Set W.subscheme) = Set.range (Scheme.IdealSheafData.inclusion hle) := by
    rw [hD]; exact key
  have hirr : IsIrreducible (Set.range (Scheme.IdealSheafData.inclusion hle)) := by
    have := (IrreducibleSpace.isIrreducible_univ W'.subscheme).image
      (Scheme.IdealSheafData.inclusion hle)
      (Scheme.IdealSheafData.inclusion hle).continuous.continuousOn
    simpa using this
  have hmax : Maximal (fun S : Set W.subscheme => IsIrreducible S ∧
      S ⊆ (zeroScheme W.subscheme ((Scheme.Modules.pullback ι).obj L) σ).support)
      (Set.range (Scheme.IdealSheafData.inclusion hle)) := by
    refine ⟨⟨hirr, hsupp.ge⟩, fun S hS _ => ?_⟩
    rw [← hsupp]; exact hS.2
  have main := MMP.Mori.topologicalKrullDim_add_one_of_maximal_zeroScheme (ι ≫ sX)
    ((Scheme.Modules.pullback ι).obj L) σ hne' hmax
  rw [← main, dim_subscheme_eq]
  congr 1
  exact (topologicalKrullDim_range_inclusion W Z hle).symm

/-- **Dimension of a complete intersection.** Let `X` be a scheme over a field `k` with
`dim X = n`, `L` an invertible `𝒪_X`-module and `s = (s₀, …, s_{r-1})` a smooth
complete-intersection sequence of sections of `L` over `k`. Then for `j ≤ r` the zero scheme
`W_j(s)` of the first `j` sections satisfies `dim W_j(s) + j = n`, i.e. `dim W_j(s) = n - j`. -/
@[mmp "lem_nud_ci_dimension"]
public theorem IsSmoothCISequence.topologicalKrullDim_add {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {L : X.Modules}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {r : ℕ}
    {s : Fin r → Γ(L, ⊤)} (hs : IsSmoothCISequence sX L s) {n : ℕ}
    (hX : topologicalKrullDim X = n) {j : ℕ} (hj : j ≤ r) :
    topologicalKrullDim (sectionZeroScheme L s j).subscheme + j = n := by
  induction j with
  | zero =>
    have h0 : sectionZeroScheme L s 0 = ⊥ := by simp
    rw [h0, dim_subscheme_eq, Scheme.IdealSheafData.support_bot, ← hX]
    have h := (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
    simpa using h
  | succ j ih =>
    have hj' : j < r := hj
    have step : topologicalKrullDim (sectionZeroScheme L s (j + 1)).subscheme + 1 =
        topologicalKrullDim (sectionZeroScheme L s j).subscheme := by
      haveI : IsIntegral (sectionZeroScheme L s j).subscheme := hs.isIntegral j hj'.le
      haveI : IsIntegral (sectionZeroScheme L s j ⊔ zeroScheme X L (s ⟨j, hj'⟩)).subscheme := by
        rw [← sectionZeroScheme_succ s hj']
        exact hs.isIntegral (j + 1) hj
      haveI := hs.smooth j hj'.le
      rw [sectionZeroScheme_succ s hj']
      exact dim_sup_zeroScheme_add_one (sX := sX) (s ⟨j, hj'⟩) _ (hs.not_zeroScheme_le ⟨j, hj'⟩)
    rw [← ih hj'.le, ← step, Nat.cast_succ, add_comm (j : WithBot ℕ∞) 1, ← add_assoc]

end MMP.Intersection
