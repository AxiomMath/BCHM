module
public import MMP.AlgebraicGeometry.CompleteIntersection.Defs
public import MMP.AlgebraicGeometry.Divisor.NonzeroSectionEffectiveCartier
public import MMP.AlgebraicGeometry.Intersection.SheafIntersectionNumber.CartierCut

/-!
# Intersection numbers against a smooth complete intersection

Let `X` be a proper scheme over a field `k`, `L` an invertible `𝒪_X`-module (for instance `𝒪_X(H)`
for a Cartier divisor `H`) and `s = (s₁, …, s_r)` a smooth complete-intersection sequence for `L`,
with zero scheme `W_r(s)`. If `dim X ≤ d + r` and `B₁, …, B_d` are invertible sheaves on `X`, then
intersecting with `W_r(s)` is intersecting with `r` copies of `L`:
`(B₁ ⋯ B_d · W_r(s)) = (B₁ ⋯ B_d · L^r)`. For each `j < r`, the zero scheme `W_{j+1}(s)` is the
effective Cartier divisor of the integral scheme `W_j(s)` cut out by `s_{j+1}`, with
`𝒪_{W_j(s)}(W_{j+1}(s)) ≅ L|_{W_j(s)}`, so passing from `W_j(s)` to `W_{j+1}(s)` removes one copy
of `L`.

## Main results

* `IsSmoothCISequence.sheafIntersectionNumber_sectionZeroScheme_eq`:
  `(B₁ ⋯ B_d · W_r(s)) = (B₁ ⋯ B_d · L^r)`.

## Implementation notes

In [BCHM], `X` is a normal projective variety of dimension `n` over `ℂ`, `r ≤ n`, and
`H, B₁, …, B_{n-r}` are Cartier divisors. Over a field `k`, any proper scheme `X` with
`dim X ≤ d + r` is allowed, so `d` plays the role of `n - r` and no condition `r ≤ n` is needed;
the divisors enter only through their invertible sheaves, as in `Mori.sheafIntersectionNumber`.

The number `(B₁ ⋯ B_d · L^r)` is the intersection number of the concatenated family
`Fin.append B (fun _ => L)` on `X`, along the closed immersion `𝟙 X`. The intersection number on
`W_r(s)` is defined only when `dim W_r(s) ≤ d`, so
`IsSmoothCISequence.sheafIntersectionNumber_sectionZeroScheme_eq` has the hypothesis
`hW : dim W_r(s) ≤ d`, a bound satisfied by every smooth complete-intersection sequence.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.34
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Intersection

private theorem map_comap_sup {X : Scheme.{u}} (W Z : X.IdealSheafData) :
    (Z.comap W.subschemeι).map W.subschemeι = W ⊔ Z := by
  have hle : W ≤ W ⊔ Z := le_sup_left
  apply le_antisymm
  · set ι := W.subschemeι
    let q := Scheme.IdealSheafData.inclusion hle
    have hq : q ≫ ι = (W ⊔ Z).subschemeι := Scheme.IdealSheafData.inclusion_subschemeι hle
    let q' : (W ⊔ Z).subscheme ⟶ Limits.pullback ι Z.subschemeι :=
      Limits.pullback.lift q (Scheme.IdealSheafData.inclusion (le_sup_right : Z ≤ W ⊔ Z)) (by
        rw [hq]; exact (Scheme.IdealSheafData.inclusion_subschemeι _).symm)
    have h1 : Z.comap ι ≤ q.ker := by
      have : q = q' ≫ Limits.pullback.fst ι Z.subschemeι := by simp [q']
      rw [this]
      exact Scheme.Hom.le_ker_comp q' _
    calc _ ≤ q.ker.map ι := Scheme.IdealSheafData.map_mono ι h1
      _ = (q ≫ ι).ker := Scheme.IdealSheafData.map_ker _ _
      _ = W ⊔ Z := by rw [hq, Scheme.IdealSheafData.ker_subschemeι]
  · refine sup_le ?_ ?_
    · calc W = W.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι W).symm
        _ ≤ _ := Scheme.Hom.le_ker_comp _ _
    · exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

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

/-- Closed immersions with the same kernel have the same dimension. -/
private theorem topologicalKrullDim_eq_of_ker_eq {X Z Z' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X) [IsClosedImmersion i'] (h : i.ker = i'.ker) :
    topologicalKrullDim Z = topologicalKrullDim Z' := by
  haveI := IsClosedImmersion.isIso_lift i' i h.symm
  exact (Scheme.homeoOfIso (asIso (IsClosedImmersion.lift i' i h.symm.le))).isHomeomorph.topologicalKrullDim_eq

/-- Intersection numbers along closed immersions with the same kernel agree, and the dimension
bound transfers. -/
private theorem exists_sheafIntersectionNumber_eq_of_ker_eq (k : Type u) [Field k]
    {X Z Z' : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (i' : Z' ⟶ X) [IsClosedImmersion i'] (h : i.ker = i'.ker) (n : ℕ)
    (hd : topologicalKrullDim Z ≤ n) (L : Fin n → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    ∃ hd' : topologicalKrullDim Z' ≤ n,
      MMP.Mori.sheafIntersectionNumber k f i n hd L = MMP.Mori.sheafIntersectionNumber k f i' n hd' L := by
  have hd' : topologicalKrullDim Z' ≤ n := (topologicalKrullDim_eq_of_ker_eq i i' h) ▸ hd
  exact ⟨hd', MMP.Mori.sheafIntersectionNumber_eq_of_ker_eq k f i i' h n hd hd' L⟩

/-- The family `B₁, …, B_d, L, …, L` with `m` copies of `L`. -/
private noncomputable abbrev ciFamily {X : Scheme.{u}} (L : X.Modules) (d : ℕ)
    (B : Fin d → X.Modules) (m : ℕ) : Fin (d + m) → X.Modules :=
  Fin.append B fun _ : Fin m => L

private theorem ciFamily_last {X : Scheme.{u}} (L : X.Modules) (d : ℕ) (B : Fin d → X.Modules)
    (m : ℕ) : ciFamily L d B (m + 1) (Fin.last (d + m)) = L := by
  have h1 : (Fin.last (d + m) : Fin (d + (m + 1))) = Fin.natAdd d (Fin.last m) := Fin.ext rfl
  rw [h1]
  exact Fin.append_right B _ _

private theorem ciFamily_castSucc {X : Scheme.{u}} (L : X.Modules) (d : ℕ)
    (B : Fin d → X.Modules) (m : ℕ) (t : Fin (d + m)) :
    ciFamily L d B (m + 1) (Fin.castSucc t) = ciFamily L d B m t := by
  induction t using Fin.addCases with
  | left a =>
    have h1 : (Fin.castSucc (Fin.castAdd m a) : Fin (d + (m + 1))) = Fin.castAdd (m + 1) a :=
      Fin.ext rfl
    rw [h1]
    exact (Fin.append_left B _ a).trans (Fin.append_left B _ a).symm
  | right b =>
    have h1 : (Fin.castSucc (Fin.natAdd d b) : Fin (d + (m + 1))) =
        Fin.natAdd d (Fin.castSucc b) := Fin.ext rfl
    rw [h1]
    exact (Fin.append_right B (fun _ : Fin (m + 1) => L) (Fin.castSucc b)).trans
      (Fin.append_right B (fun _ : Fin m => L) b).symm

private instance ciFamily_isInvertible {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (d : ℕ)
    (B : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (B j)]
    (m : ℕ) : ∀ t, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (ciFamily L d B m t) :=
  MMP.Mori.isInvertible_finAppend B (fun _ => L) (hB := fun _ => ‹_›)

private theorem ciFamily_zero {X : Scheme.{u}} (L : X.Modules) (d : ℕ) (B : Fin d → X.Modules) :
    ciFamily L d B 0 = B := by
  funext t
  exact Fin.append_left B (fun _ : Fin 0 => L) t

private theorem exists_sheafIntersectionNumber_sectionZeroScheme_succ_eq (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {r : ℕ}
    {s : Fin r → Γ(L, ⊤)} (hs : IsSmoothCISequence f L s) (d : ℕ) (B : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (B j)] {j : ℕ} (m : ℕ)
    (hjr : j < r)
    (hdim : topologicalKrullDim (sectionZeroScheme L s j).subscheme ≤ ((d + m + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ hdim' : topologicalKrullDim (sectionZeroScheme L s (j + 1)).subscheme ≤ ((d + m : ℕ) : WithBot ℕ∞),
      MMP.Mori.sheafIntersectionNumber k f (sectionZeroScheme L s j).subschemeι (d + m + 1) hdim
          (ciFamily L d B (m + 1)) =
        MMP.Mori.sheafIntersectionNumber k f (sectionZeroScheme L s (j + 1)).subschemeι (d + m)
          hdim' (ciFamily L d B m) := by
  set W := sectionZeroScheme L s j with hW
  set ι := W.subschemeι with hι
  haveI : IsIntegral W.subscheme := hs.isIntegral j hjr.le
  set Z := zeroScheme X L (s ⟨j, hjr⟩) with hZ
  haveI hL : Stacks.Ample.IsInvertibleModule X L :=
    (inferInstance : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
  haveI hM : Stacks.Ample.IsInvertibleModule W.subscheme ((Scheme.Modules.pullback ι).obj L) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι L
  haveI hM' : SheafOfModules.IsInvertible W.subscheme.sheaf.obj W.subscheme.ringCatSheaf.property
      ((Scheme.Modules.pullback ι).obj L) := hM
  set σ := (pullbackGlobalSections ι L).hom (s ⟨j, hjr⟩) with hσ
  have hD : zeroScheme W.subscheme ((Scheme.Modules.pullback ι).obj L) σ = Z.comap ι :=
    Stacks.Divisors.zeroScheme_pullback ι L (s ⟨j, hjr⟩)
  have hne : ¬ Z ≤ W := hs.not_zeroScheme_le ⟨j, hjr⟩
  have hne' : zeroScheme W.subscheme ((Scheme.Modules.pullback ι).obj L) σ ≠ ⊥ := by
    rw [hD]
    intro h
    apply hne
    have h1 : Z.comap ι ≤ ⊥ := h.le
    have h2 := Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
    rwa [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] at h2
  obtain ⟨D, hD', hDsub, ⟨e⟩⟩ :=
    MMP.CartierDivisor.exists_isEffective_subscheme_eq_zeroScheme
      ((Scheme.Modules.pullback ι).obj L) σ hne'
  have e' : (Scheme.Modules.pullback ι).obj (ciFamily L d B (m + 1) (Fin.last (d + m))) ≅
      MMP.CartierDivisor.sheaf D :=
    eqToIso (congrArg (fun F => (Scheme.Modules.pullback ι).obj F) (ciFamily_last L d B m)) ≪≫
      e.symm
  have hcut := MMP.Mori.sheafIntersectionNumber_eq_of_isEffective_last k f ι (d + m) hdim
    (ciFamily L d B (m + 1)) D hD' e'
  have hker : ((MMP.CartierDivisor.subscheme D hD').subschemeι ≫ ι).ker =
      (sectionZeroScheme L s (j + 1)).subschemeι.ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι, hDsub, hD, map_comap_sup,
      sectionZeroScheme_succ s hjr]
  obtain ⟨hd', heq⟩ := exists_sheafIntersectionNumber_eq_of_ker_eq k f
    ((MMP.CartierDivisor.subscheme D hD').subschemeι ≫ ι)
    (sectionZeroScheme L s (j + 1)).subschemeι hker (d + m)
    (MMP.Mori.topologicalKrullDim_subscheme_le_of_isEffective k f ι (d + m) hdim D hD')
    (ciFamily L d B m)
  refine ⟨hd', ?_⟩
  rw [hcut, ← heq]
  exact MMP.Mori.sheafIntersectionNumber_congr_sheaves k f _ (d + m) _
    (funext fun t => ciFamily_castSucc L d B m t)

private theorem exists_sheafIntersectionNumber_sectionZeroScheme_eq_ciFamily (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {r : ℕ}
    {s : Fin r → Γ(L, ⊤)} (hs : IsSmoothCISequence f L s) (d : ℕ)
    (hX : topologicalKrullDim X ≤ (d + r : ℕ)) (B : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (B j)] :
    ∀ (j m : ℕ), j + m = r →
      ∃ hdim : topologicalKrullDim (sectionZeroScheme L s j).subscheme ≤ ((d + m : ℕ) : WithBot ℕ∞),
        MMP.Mori.sheafIntersectionNumber k f (sectionZeroScheme L s j).subschemeι (d + m) hdim
            (ciFamily L d B m) =
          MMP.Mori.sheafIntersectionNumber k f (𝟙 X) (d + r) hX (ciFamily L d B r) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    have hm' : m = r := by omega
    subst hm'
    have h0 : sectionZeroScheme L s 0 = ⊥ := by simp
    haveI : IsIso (𝟙 X) := inferInstance
    have hker : Scheme.Hom.ker (𝟙 X : X ⟶ X) = (sectionZeroScheme L s 0).subschemeι.ker := by
      rw [h0, Scheme.IdealSheafData.ker_subschemeι]
      exact (IsClosedImmersion.isIso_iff_ker_eq_bot).1 inferInstance
    obtain ⟨hd', heq⟩ := exists_sheafIntersectionNumber_eq_of_ker_eq k f (𝟙 X)
      (sectionZeroScheme L s 0).subschemeι hker (d + m) hX (ciFamily L d B m)
    exact ⟨hd', heq.symm⟩
  | succ j ih =>
    intro m hm
    have hjr : j < r := by omega
    obtain ⟨hdim, heq⟩ := ih (m + 1) (by omega)
    obtain ⟨hdim', hstep⟩ := exists_sheafIntersectionNumber_sectionZeroScheme_succ_eq k f L hs d B m hjr hdim
    exact ⟨hdim', hstep.symm.trans heq⟩

/-- **Intersecting with a smooth complete intersection.** Let `X` be proper over a field `k` with
`dim X ≤ d + r`, `L` an invertible sheaf, `s = (s₁, …, s_r)` a smooth complete-intersection
sequence for `L` whose zero scheme `W_r(s)` has dimension at most `d`, and `B₁, …, B_d` invertible
sheaves on `X`. Then `(B₁ ⋯ B_d · W_r(s)) = (B₁ ⋯ B_d · L^r)`, where `(B₁ ⋯ B_d · L^r)` is the
intersection number of `B₁, …, B_d, L, …, L` on `X`. -/
@[mmp "lem_nud_ci_intersection"]
public theorem IsSmoothCISequence.sheafIntersectionNumber_sectionZeroScheme_eq (k : Type u)
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {r : ℕ}
    {s : Fin r → Γ(L, ⊤)} (hs : IsSmoothCISequence f L s) (d : ℕ)
    (hX : topologicalKrullDim X ≤ (d + r : ℕ))
    (hW : topologicalKrullDim (sectionZeroScheme L s r).subscheme ≤ d)
    (B : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (B j)] :
    MMP.Mori.sheafIntersectionNumber k f (sectionZeroScheme L s r).subschemeι d hW B =
      @MMP.Mori.sheafIntersectionNumber k _ X X f _ (𝟙 X) _ (d + r) hX
        (Fin.append B fun _ => L) (MMP.Mori.isInvertible_finAppend B (fun _ => L) (hB := fun _ => ‹_›)) := by
  obtain ⟨hdim, h⟩ := exists_sheafIntersectionNumber_sectionZeroScheme_eq_ciFamily k f L hs d hX B r 0 (by omega)
  have h2 : MMP.Mori.sheafIntersectionNumber k f (sectionZeroScheme L s r).subschemeι d hW B =
      MMP.Mori.sheafIntersectionNumber k f (sectionZeroScheme L s r).subschemeι (d + 0) hdim
        (ciFamily L d B 0) :=
    MMP.Mori.sheafIntersectionNumber_congr_sheaves k f _ d hW (ciFamily_zero L d B).symm
  exact h2.trans h

end MMP.Intersection
