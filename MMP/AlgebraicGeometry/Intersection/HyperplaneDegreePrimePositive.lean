module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegree
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Intersection.SheafIntersectionNumber.CartierCut
public import MMP.AlgebraicGeometry.Intersection.SelfIntersectionHilbertDegree
public import MMP.AlgebraicGeometry.Intersection.AmpleDegreePositive
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.ValuativeSections
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorCodimension

/-!
# Prime divisors have positive degree against an ample divisor

Let `X` be a smooth proper variety of dimension `n` over a field `k` and `H` an ample Cartier
divisor on `X` (for instance a hyperplane class `𝒪_X(H) ≅ ι^* 𝒪(1)` of a closed immersion
`ι : X ⟶ ℙᴺ_k`). For every prime divisor `Γ` of `X` the degree
`deg_H(Γ) = (Γ · H^{n-1})` is positive: by symmetry of intersection numbers and cutting by the
effective Cartier divisor `Γ`, it is the self-intersection number `(H^{n-1} · Γ)` on the
`(n-1)`-dimensional subscheme `Γ`, which is the degree of the nonempty subscheme `Γ` with respect
to the ample line bundle `𝒪_X(H)`, hence positive.

## Main results

* `hyperplaneDegree_single_pos`: `0 < deg_H(Γ)` for a prime divisor `Γ`.

## Implementation notes

Classically `H` is a hyperplane class of a closed immersion `ι : X ⟶ ℙᴺ`. Such an `H` is ample
(`Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne`), and positivity
holds for every ample Cartier divisor `H`, so the statement assumes only that `H` is ample over
`Spec k` (`Flips.IsRelativelyAmpleCartier`). The dimension of `X` is exactly `n`;
`hyperplaneDegree` only needs the bound `topologicalKrullDim X ≤ n`, which is supplied by `hn.le`.
Quasi-compactness of `X`, which follows from properness, is assumed as an instance because
`Flips.IsRelativelyAmpleCartier` is stated under it. The prime divisor `Γ` is the `ℝ`-divisor
`Finsupp.single Γ 1`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.38
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

open TopologicalSpace MMP.Resolution

/-- A Cartier divisor ample over `Spec k` is ample. -/
private theorem isAmple_of_isRelativelyAmpleCartier' {k : Type u} [Field k] {Z : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] (sZ : Z ⟶ Spec (.of k))
    [QuasiCompact sZ] {A : Divisor Z} (hA : MMP.Flips.IsRelativelyAmpleCartier sZ A) :
    haveI := hA.1.isInvertibleModule_divisorialSheaf
    Scheme.Modules.IsAmple Z A.divisorialSheaf := by
  haveI := hA.1.isInvertibleModule_divisorialSheaf
  refine (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mp
    ((Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple sZ _).mp
      (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple sZ _
        inferInstance ?_))
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hA.2 V hV⟩

/-- The intersection number of a family of copies of an ample invertible sheaf against a closed
subscheme of dimension exactly `d` is positive. -/
private theorem sheafIntersectionNumber_pos_of_isAmple (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ)
    (hd : topologicalKrullDim Z = d) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (M : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)] (hM : ∀ j, M j = L) :
    0 < sheafIntersectionNumber k f i d hd.le M := by
  have h : M = fun _ => L := funext hM
  subst h
  have h1 := hilbertDegree_pos k f i d hd L hL
  rw [← sheafSelfIntersectionNumber_eq_hilbertDegree] at h1
  exact h1

/-- **Prime divisors have positive degree.** Let `X` be a smooth proper variety of dimension `n`
over a field `k` and `H` an ample Cartier divisor on `X`. For every prime divisor `Γ` of `X`,
`deg_H(Γ) = (Γ · H^{n-1}) > 0`. -/
@[mmp "lem_nak_degree_prime_positive"]
public theorem hyperplaneDegree_single_pos {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsProper sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (n : ℕ) (hn : topologicalKrullDim X = n) {H : Divisor X}
    (hH : MMP.Flips.IsRelativelyAmpleCartier sX H) (Γ : PrimeDivisor X) :
    0 < hyperplaneDegree sX n hn.le H (Finsupp.single Γ 1) := by
  classical
  have hsm : MMP.Mori.IsSmoothScheme sX := isSmoothScheme_of_smooth inferInstance
  letI : IsNoetherian X := ⟨⟩
  obtain ⟨m, rfl⟩ := AlgebraicGeometry.PrimeDivisor.exists_eq_add_one_of_topologicalKrullDim_eq
    sX hn Γ
  have hdimΓ := AlgebraicGeometry.PrimeDivisor.topologicalKrullDim_idealSheaf_subscheme_eq sX hn Γ
  haveI hinv := hH.1.isInvertibleModule_divisorialSheaf
  have hamp := isAmple_of_isRelativelyAmpleCartier' sX hH
  obtain ⟨hcart, -, hbij, hsheaf, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX
  obtain ⟨τ, hτ⟩ := hbij.2 (Finsupp.single Γ 1)
  have hτ' : weilDivisorEquivFinsupp (cartierWeilDivisor τ) = Finsupp.single Γ 1 := hτ
  have hW : MMP.Intersection.IsWeilDivisorOfCartier τ (Finsupp.single Γ 1) :=
    hτ' ▸ MMP.Intersection.isWeilDivisorOfCartier_cartierWeilDivisor τ
  obtain ⟨hτe, hsub⟩ := hW.isEffective_and_subscheme_eq_of_isSmoothScheme sX hsm
  obtain ⟨e⟩ := hsheaf τ
  rw [hyperplaneDegree, Finsupp.linearCombination_single, one_smul]
  refine Int.cast_pos.mpr ?_
  unfold Divisor.intersectionNumberOn
  haveI hI : ∀ D : Divisor X,
      SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D.divisorialSheaf :=
    fun D => (hcart D).isInvertibleModule_divisorialSheaf
  have e' : (Scheme.Modules.pullback (𝟙 X)).obj
      (Divisor.divisorialSheaf (if ((0 : Fin (m + 1)) : ℕ) = 0 then Finsupp.single Γ 1 else H)) ≅
        CartierDivisor.sheaf τ :=
    (Scheme.Modules.pullbackId X).app _ ≪≫
      eqToIso (congrArg Divisor.divisorialSheaf ((if_pos rfl).trans hτ'.symm)) ≪≫ e
  refine lt_of_lt_of_eq ?_
    (sheafIntersectionNumber_eq_of_isEffective k sX (𝟙 X) m hn.le _ τ hτe e').symm
  have hker : ((CartierDivisor.subscheme τ hτe).subschemeι ≫ 𝟙 X).ker =
      (Γ.idealSheaf.subschemeι ≫ 𝟙 X).ker := by
    rw [Category.comp_id, Category.comp_id, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι, hsub]
  refine lt_of_lt_of_eq ?_
    (sheafIntersectionNumber_eq_of_ker_eq k sX _ (Γ.idealSheaf.subschemeι ≫ 𝟙 X) hker m _
      hdimΓ.le _).symm
  exact sheafIntersectionNumber_pos_of_isAmple k sX _ m hdimΓ H.divisorialSheaf hamp _
    (fun j => by simp [Fin.succ_ne_zero])

end MMP.Mori.RDivisor
