module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceComposite
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceTransform
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.MMPWithScaling
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFinitenessAnyAmple
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearIntermediate
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearUnion
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.ScalingInitialSegments
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinear
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakModelLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.Dlt.BoundaryLowering
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LcBoundaryLowering
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution

/-!
# Special termination for a minimal model program with scaling

Suppose special finiteness (`BCHM.SpecialFiniteness`) holds in dimension `n`, and let `X` be a
variety of dimension `n`, projective over a normal projective variety `U`. Let `(X, Δ + C)` be a
dlt pair with `Δ = A + B`, `A ≥ 0` big over `U`, `B ≥ 0`, `C ≥ 0`, such that no component of `A` is
a component of `S = ⌊Δ⌋`, no non-klt centre of `(X, Δ + C)` lies in the augmented base locus
`𝐁₊(A/U)`, and `K_X + Δ + C` is nef over `U`. Let `X₀ = X ⤏ X₁ ⤏ ⋯` be an infinite
`(K_X + Δ)`-minimal model program over `U` with scaling of `C`, with steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁`, every
contracted prime divisor of which is a component of `S`. Then the steps `φᵢ` are eventually
isomorphisms near the support of the transform `Sᵢ` of `S` on `Xᵢ`.

The composites `ψᵢ : X ⤏ Xᵢ₊₁` are weak log canonical models of `K_X + Δ + λᵢ C`, for the scaling
thresholds `λᵢ` of the program. The proof shows that they are also weak log canonical models of
`K_X + S + A_* + B'` for one general ample `ℚ`-divisor `A_*` and boundaries `B'` in a fixed
rational affine subspace, applies special finiteness to obtain finitely many birational
contractions through which every `ψᵢ` is an isomorphism near `S`, and concludes component by
component with the pigeonhole principle.

## Main results

* `BCHM.SpecialFiniteness.exists_isIsoNear_transform_of_mmpWithScaling`: the steps of such a
  minimal model program with scaling are eventually isomorphisms near the transforms of `⌊Δ⌋`.

## Implementation notes

The setting is that of `BCHM.SpecialFiniteness`: varieties over `ℂ` in `Scheme.{0}`, with `U` a
normal projective variety. The minimal model program is `P : BCHM.MMPWithScaling`, indexed from `0`
(`X₀ = X`), with canonical divisor `K` of dimension `n`; it records that `(X, Δ + C)` is log
canonical, `X` is `ℚ`-factorial, `π` is projective, `C ≥ 0` and `K_X + Δ + C` is nef over `U`. It
is infinite when `P.n = ⊤`. The variety `X_i` of [BCHM] is `X_{i-1}` here, so "for every `i ≥ k`"
keeps its form.

The transforms along the program are the family of additive maps `τ i : Div(X) → Div(Xᵢ)` with
`τ 0 = id` and `τ (i + 1) = φᵢ_* ∘ τ i` (`Mori.RationalMap.transformDivisor`); this recursion
determines `τ`, and `τ i S` is the transform `Sᵢ` of `S` in the sense of
`BCHM.MMPSequence.transform`. A prime divisor `P` of `X` is exceptional for the composite
`ψ₀ᵢ : X ⤏ Xᵢ` exactly when `τ i P = 0`, since the push-forward along a composite of birational
contractions is the composite of the push-forwards. A component of `S = ⌊Δ⌋` is a prime divisor
with nonzero coefficient in `Mori.DivisorWithCoeffs.roundDown Δ`. The hypothesis `n ≥ 1` of
[BCHM] is not assumed: for `n = 0` the variety `X` has no prime divisors, so `S = 0` and the
conclusion is trivial.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 4.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.SpecialFiniteness

open MMP.Mori MMP.Fourfold

section Gap

universe u

variable {X Y Z : Scheme.{u}}

/-- A representative of a composite: if `f` maps a dense open `O ⊆ dom f` into `dom g` through
`β`, then `g ∘ f` is represented on `O` by `β` followed by `g`. -/
private theorem comp_toRationalMap_eq_aux [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {O : X.Opens}
    (hO : Dense (O : Set X)) (hOf : O ≤ f.domain) (β : O.toScheme ⟶ g.domain.toScheme)
    (hβ : β ≫ g.domain.ι = X.homOfLE hOf ≫ f.hom) :
    f.toRationalMap.comp g.toRationalMap =
      (⟨O, hO, β ≫ g.hom⟩ : X.PartialMap Z).toRationalMap := by
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hOc : O ≤ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain := by
    intro x hx
    let y : O.toScheme := ⟨x, hx⟩
    have h1 : f.hom (X.homOfLE hOf y) = g.domain.ι (β y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hβ]
    refine ⟨X.homOfLE hOf y, ?_, ?_⟩
    · show f.hom (X.homOfLE hOf y) ∈ g.domain
      rw [h1]; exact (β y).2
    · show f.domain.ι (X.homOfLE hOf y) = x
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl
  have key2 : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      (f.hom ⁻¹ᵁ g.domain).ι = X.homOfLE hOf := by
    rw [← cancel_mono f.domain.ι]
    simp only [Category.assoc]
    rw [← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have key : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      f.hom ∣_ g.domain = β := by
    rw [← cancel_mono g.domain.ι, hβ, ← key2]
    simp only [Category.assoc, morphismRestrict_ι]
  refine ⟨O, hO, hOc, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.comp_hom, Scheme.homOfLE_rfl,
    Category.id_comp]
  rw [← key]
  rfl

/-- The value of a composite of partial maps at a point. -/
private theorem comp_hom_apply_aux [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) (x : X) (hx : x ∈ f.domain)
    (hfx : f.hom ⟨x, hx⟩ ∈ g.domain) :
    ∃ h : x ∈ (f.comp g).domain, (f.comp g).hom ⟨x, h⟩ = g.hom ⟨f.hom ⟨x, hx⟩, hfx⟩ := by
  let V : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ g.domain
  let q : V.toScheme := ⟨⟨x, hx⟩, hfx⟩
  have hmem : x ∈ f.domain.ι ''ᵁ V := ⟨⟨x, hx⟩, hfx, rfl⟩
  refine ⟨hmem, ?_⟩
  let p : (f.domain.ι ''ᵁ V).toScheme := ⟨x, hmem⟩
  have h1 : (f.domain.ι.isoImage V).hom q = p := by
    apply Subtype.ext
    have := (Scheme.Hom.comp_apply (f.domain.ι.isoImage V).hom (f.domain.ι ''ᵁ V).ι q).symm
    rw [Scheme.Hom.isoImage_hom_ι, Scheme.Hom.comp_apply] at this
    simp only [Scheme.Opens.ι_apply] at this
    exact this
  have h2 : (f.domain.ι.isoImage V).inv p = q := by
    rw [← h1, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  have key : ((f.domain.ι.isoImage V).inv ≫ f.hom ∣_ g.domain ≫ g.hom) p =
      g.hom ⟨f.hom ⟨x, hx⟩, hfx⟩ := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h2]
    congr 1
    apply Subtype.ext
    have := (Scheme.Hom.comp_apply (f.hom ∣_ g.domain) g.domain.ι q).symm
    rw [morphismRestrict_ι, Scheme.Hom.comp_apply] at this
    simp only [Scheme.Opens.ι_apply] at this
    exact this
  exact key

/-- An isomorphism of schemes preserves the coheight of points. -/
private theorem coheight_of_isIso_aux {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (x : A) :
    Order.coheight (f x) = Order.coheight x := by
  haveI : IsOpenImmersion f := inferInstance
  haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  have h1 : ringKrullDim (A.presheaf.stalk x) = ringKrullDim (B.presheaf.stalk (f x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1.symm

/-- If `Ψ = ι ∘ Φ` on dense opens, with `ι` an isomorphism of an open neighbourhood of the support
of `Φ_* S` onto an open of the target of `Ψ`, and `Ψ_* T` is a prime divisor, then so is `Φ_* T`,
and `Ψ = Φ ∘ χ` for a rational map `χ` which is an isomorphism near `Φ_* T`. -/
private theorem exists_prime_transform_aux [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    [IsSeparated (Y ↘ ⊤_ Scheme)] [IsSeparated (Z ↘ ⊤_ Scheme)]
    {Φ : X.RationalMap Y} {Ψ : X.RationalMap Z} [Φ.IsDominant] [Ψ.IsDominant]
    {T : Mori.PrimeDivisor X} {TM : Mori.PrimeDivisor Z}
    (hΨT : Mori.RationalMap.transformPrimeDivisor Ψ T = some TM)
    {Oi : Y.Opens} {O : Z.Opens} (ι : Oi.toScheme ≅ O.toScheme) (g : X.PartialMap Y)
    (a : g.domain.toScheme ⟶ Oi.toScheme)
    (hgΦ : g.toRationalMap = Φ) (ha : a ≫ Oi.ι = g.hom)
    (hΨ : (Scheme.PartialMap.mk g.domain g.dense_domain (a ≫ ι.hom ≫ O.ι)).toRationalMap = Ψ)
    (hξ : TM.genericPoint ∈ O)
    (hsupp : ∀ Q : Mori.PrimeDivisor Y,
      Mori.RationalMap.transformPrimeDivisor Φ T = some Q → (Q.support : Set Y) ⊆ Oi) :
    ∃ Q : Mori.PrimeDivisor Y, Mori.RationalMap.transformPrimeDivisor Φ T = some Q ∧
      ∃ χ : Y.RationalMap Z, Φ.comp χ = Ψ ∧
        Mori.RationalMap.IsIsoNear χ (Q.support : Set Y) := by
  have hOd : Dense (O : Set Z) := O.2.dense ⟨_, hξ⟩
  let g₂ : Z.PartialMap Y := ⟨O, hOd, ι.inv ≫ Oi.ι⟩
  let gΨ : X.PartialMap Z := ⟨g.domain, g.dense_domain, a ≫ ι.hom ≫ O.ι⟩
  change gΨ.toRationalMap = Ψ at hΨ
  subst hΨ hgΦ
  haveI hgΨ : IsDominant gΨ.hom := (inferInstance : gΨ.toRationalMap.IsDominant).out
  have hΦ : g.toRationalMap = gΨ.toRationalMap.comp g₂.toRationalMap := by
    have := comp_toRationalMap_eq_aux gΨ g₂ (O := g.domain) g.dense_domain le_rfl (a ≫ ι.hom)
      (by simp only [gΨ, Scheme.homOfLE_rfl, Category.id_comp, Category.assoc]; rfl)
    rw [this]
    have e : (a ≫ ι.hom) ≫ g₂.hom = g.hom := by rw [← ha]; simp [g₂]
    rw [e]
  obtain ⟨f, hηf, hf⟩ := Mori.RationalMap.definedAt_iff.mp
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hΨT).1
  haveI hfd : f.toRationalMap.IsDominant := by rw [hf]; infer_instance
  haveI : IsDominant f.hom := hfd.out
  have hξf : TM.genericPoint = f.hom ⟨T.genericPoint, hηf⟩ :=
    MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hΨT f hf hηf
  have hfx : f.hom ⟨T.genericPoint, hηf⟩ ∈ g₂.domain := by rw [← hξf]; exact hξ
  obtain ⟨hηh, hval⟩ := comp_hom_apply_aux f g₂ T.genericPoint hηf hfx
  have hcomp : (f.comp g₂).toRationalMap = g.toRationalMap := by
    have key : ∀ (F : X.RationalMap Z) [F.IsDominant], F = gΨ.toRationalMap →
        F.comp g₂.toRationalMap = gΨ.toRationalMap.comp g₂.toRationalMap := by
      intro F _ h; subst h; rfl
    rw [← Scheme.RationalMap.toRationalMap_comp, key _ hf, hΦ]
  let p : O.toScheme := ⟨TM.genericPoint, hξ⟩
  let y₀ : Y := Oi.ι (ι.inv p)
  have hco : Order.coheight y₀ = 1 := by
    have h1 : Order.coheight (Oi.ι (ι.inv p)) = Order.coheight (ι.inv p) :=
      Topology.IsOpenEmbedding.coheight_eq (x := ι.inv p) Oi.ι.base Oi.ι.isOpenEmbedding
    have h2 : Order.coheight (ι.inv p) = Order.coheight p := coheight_of_isIso_aux ι.inv p
    have h3 : Order.coheight (O.ι p) = Order.coheight p :=
      Topology.IsOpenEmbedding.coheight_eq (x := p) O.ι.base O.ι.isOpenEmbedding
    have h4 : O.ι p = TM.genericPoint := rfl
    show Order.coheight (Oi.ι (ι.inv p)) = 1
    rw [h1, h2, ← h3, h4]
    exact AlgebraicGeometry.PrimeDivisor.coheight_genericPoint TM
  let Q : Mori.PrimeDivisor Y := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y₀ hco
  have hQg : Q.genericPoint = y₀ := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y₀ hco
  have hQ : Mori.RationalMap.transformPrimeDivisor g.toRationalMap T = some Q := by
    refine MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (f.comp g₂) hcomp hηh ?_
    rw [hval, hQg]
    have : (⟨f.hom ⟨T.genericPoint, hηf⟩, hfx⟩ : g₂.domain.toScheme) = p :=
      Subtype.ext hξf.symm
    rw [this]
    rfl
  have hOid : Dense (Oi : Set Y) := Oi.2.dense ⟨y₀, (ι.inv p).2⟩
  refine ⟨Q, hQ, (⟨Oi, hOid, ι.hom ≫ O.ι⟩ : Y.PartialMap Z).toRationalMap, ?_, ?_⟩
  · haveI : IsDominant g.hom := (inferInstance : g.toRationalMap.IsDominant).out
    exact comp_toRationalMap_eq_aux g ⟨Oi, hOid, ι.hom ≫ O.ι⟩ (O := g.domain) g.dense_domain le_rfl
      a (by simp [ha, Scheme.homOfLE_rfl])
  · refine ⟨Oi, O, hsupp Q hQ, ι, ⟨Oi, hOid, ι.hom ≫ O.ι⟩, rfl, le_rfl, ?_⟩
    simp [Scheme.homOfLE_rfl]

end Gap

section Seq

variable {U X : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} {sX : X ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ C : RDivisor X}

private theorem isDominant_of_isBirational_aux {A B : Scheme.{0}} {φ : A.RationalMap B}
    (hb : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, he⟩ := hb
  rw [← he]
  haveI : IsDominant e.toPartialMap.hom := by
    change IsDominant (e.iso.hom ≫ e.target.ι)
    haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
    infer_instance
  exact inferInstanceAs (e.toPartialMap.toRationalMap.IsDominant)

/-- The step `φᵢ`, typed as a rational map between consecutive models. -/
private abbrev phi' (P : MMPWithScaling sX sU π d K Δ C) (i : ℕ) :
    (modelSeq X P.Y i).RationalMap (modelSeq X P.Y (i + 1)) := P.φ i

private theorem phi'_isDominant (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤) (i : ℕ) :
    (phi' P i).IsDominant := by
  have hi : (i : ℕ∞) < P.n := by rw [hP]; exact ENat.coe_lt_top i
  have hb : Mori.RationalMap.IsBirational (P.φ i) := by
    rcases P.divisorial_or_flip i hi with ⟨-, -, h⟩ | h
    · exact h.1
    · exact h.isFlip.isModificationOf.1
  exact isDominant_of_isBirational_aux hb

/-- The composite `ψᵢⱼ = φ_{j-1} ∘ ⋯ ∘ φᵢ` of the steps of `P` when `P.n = ⊤`. -/
private noncomputable def pcomp (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤) (i j : ℕ)
    (hij : i ≤ j) : (modelSeq X P.Y i).RationalMap (modelSeq X P.Y j) :=
  Nat.decreasingInduction
    (motive := fun m _ => (modelSeq X P.Y m).RationalMap (modelSeq X P.Y j))
    (fun m _ ψ =>
      haveI := phi'_isDominant P hP m
      (phi' P m).comp ψ)
    (Scheme.RationalMap.id _) hij

private theorem pcomp_self (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤) (j : ℕ) :
    pcomp P hP j j le_rfl = Scheme.RationalMap.id _ := by
  unfold pcomp
  rw [Nat.decreasingInduction_self]

private theorem pcomp_succ (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤) {i j : ℕ}
    (hij : i < j) :
    haveI := phi'_isDominant P hP i
    pcomp P hP i j hij.le = (phi' P i).comp (pcomp P hP (i + 1) j hij) := by
  unfold pcomp
  rw [Nat.decreasingInduction_succ_left]

private theorem pcomp_one (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤) (i : ℕ)
    [IsIntegral (modelSeq X P.Y i)] :
    pcomp P hP i (i + 1) (Nat.le_succ i) = phi' P i := by
  haveI := phi'_isDominant P hP i
  rw [pcomp_succ P hP (Nat.lt_succ_self i), pcomp_self]
  exact Scheme.RationalMap.comp_id (phi' P i)

private theorem comp_congr_left {A B C : Scheme.{0}} [PreirreducibleSpace A] [Nonempty B]
    {F F' : A.RationalMap B} [F.IsDominant] [F'.IsDominant] (h : F = F') (G : B.RationalMap C) :
    F.comp G = F'.comp G := by
  subst h; rfl

section Transport

variable (hU : IsNormalVariety ℂ sU) (hU' : Mori.IsProjectiveVariety ℂ sU)
  (hΔ : IsDivisoriallyLogTerminal sX Δ) (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤)

include hU hU' hΔ hP in
/-- Each step `P.φ i` of `P` is a birational contraction over `U` when `P.n = ⊤`. -/
private theorem step_isBirationalContractionOver (i : ℕ) :
    BCHM.RationalMap.IsBirationalContractionOver (modelMap π P.πY i) (P.πY i) (P.φ i) := by
  have hN : ((i + 1 : ℕ) : ℕ∞) ≤ P.n := by rw [hP]; exact le_top
  obtain ⟨-, -, -, -, -, S, hN', hY, hsY, hπY, -, -, -, hZ, -, -, -, -, hφ, -⟩ :=
    MMPWithScaling.exists_mmpSequence_isWeakLogCanonicalModel hU hU' hΔ P (N := i + 1)
      (by omega) hN
  clear hN
  rcases S with ⟨N', Y', sY', πY', KY', ΔY', R', Z', sZ', πZ', f', fY',
    φ', hUn, hUp, hlc, hnv, hpv, hqf, hceq, hstep, hfYeq, hΔeq⟩
  simp only at hN' hY hsY hπY hφ hZ
  subst hY
  obtain rfl := eq_of_heq hπY
  obtain rfl := eq_of_heq hφ
  subst hN'
  have h1 := (hstep i (by omega)).isBirationalContractionOver
  rw [hfYeq i (by omega)] at h1
  exact h1

include hU hU' hΔ hP in
/-- Every model `modelStr sX P.sY i` of `P` is a normal variety when `P.n = ⊤`. -/
private theorem isNormalVariety_model (i : ℕ) : IsNormalVariety ℂ (modelStr sX P.sY i) := by
  have hN : ((i + 1 : ℕ) : ℕ∞) ≤ P.n := by rw [hP]; exact le_top
  obtain ⟨-, -, -, -, -, S, hN', hY, hsY, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    MMPWithScaling.exists_mmpSequence_isWeakLogCanonicalModel hU hU' hΔ P (N := i + 1)
      (by omega) hN
  clear hN
  rcases S with ⟨N', Y', sY', πY', KY', ΔY', R', Z', sZ', πZ', f', fY',
    φ', hUn, hUp, hlc, hnv, hpv, hqf, hceq, hstep, hfYeq, hΔeq⟩
  simp only at hN' hY hsY
  subst hY
  obtain rfl := eq_of_heq hsY
  subst hN'
  exact hnv i (by omega)

include hU hU' hΔ hP in
private theorem isIntegral_model (i : ℕ) : IsIntegral (modelSeq X P.Y i) :=
  (isNormalVariety_model hU hU' hΔ P hP i).1.toIsIntegral

include hU hU' hΔ hP in
/-- The composite of `k + 1` steps is a birational contraction over `U`. -/
private theorem pcomp_isBirationalContractionOver (k : ℕ) :
    ∀ (i j : ℕ) (hij : i + k + 1 = j),
      BCHM.RationalMap.IsBirationalContractionOver (modelMap π P.πY i) (modelMap π P.πY j)
        (pcomp P hP i j (by omega)) := by
  induction k with
  | zero =>
    intro i j hij
    subst hij
    show BCHM.RationalMap.IsBirationalContractionOver _ _ (pcomp P hP i (i + 1) (by omega))
    haveI := isIntegral_model hU hU' hΔ P hP i
    rw [pcomp_one P hP i]
    exact step_isBirationalContractionOver hU hU' hΔ P hP i
  | succ k ih =>
    intro i j hij
    subst hij
    haveI := phi'_isDominant P hP i
    haveI : IsSeparated sU := hU'.toIsSeparated
    haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
    haveI := isIntegral_model hU hU' hΔ P hP i
    haveI : Nonempty (modelSeq X P.Y (i + 1)) :=
      haveI := isIntegral_model hU hU' hΔ P hP (i + 1)
      inferInstance
    rw [pcomp_succ P hP (by omega : i < i + (k + 1) + 1)]
    exact BCHM.RationalMap.IsBirationalContractionOver.comp
      (step_isBirationalContractionOver hU hU' hΔ P hP i)
      (ih (i + 1) (i + (k + 1) + 1) (by omega)) (isNormalVariety_model hU hU' hΔ P hP i)

include hU hU' hΔ hP in
/-- The composite of `i < j` steps is a dominant rational map. -/
private theorem isDominant_pcomp {i j : ℕ} (hij : i < j) : (pcomp P hP i j hij.le).IsDominant :=
  isDominant_of_isBirational_aux
    (pcomp_isBirationalContractionOver hU hU' hΔ P hP (j - i - 1) i j (by omega)).isBirational

include hU hU' hΔ hP in
/-- Composites compose: `ψᵢₖ = ψⱼₖ ∘ ψᵢⱼ`. -/
private theorem pcomp_comp (m : ℕ) : ∀ (i j k : ℕ) (hij : i < j) (hm : i + m + 1 = j)
    (hjk : j ≤ k),
    haveI := isDominant_pcomp hU hU' hΔ P hP hij
    pcomp P hP i k (hij.le.trans hjk) =
      (pcomp P hP i j hij.le).comp (pcomp P hP j k hjk) := by
  induction m with
  | zero =>
    intro i j k hij hm hjk
    obtain rfl : j = i + 1 := by omega
    haveI := phi'_isDominant P hP i
    haveI := isIntegral_model hU hU' hΔ P hP i
    haveI := isDominant_pcomp hU hU' hΔ P hP hij
    have h1 := pcomp_succ P hP (hij.trans_le hjk)
    have h2 := comp_congr_left (pcomp_one P hP i) (pcomp P hP (i + 1) k hjk)
    exact h1.trans h2.symm
  | succ m ih =>
    intro i j k hij hm hjk
    haveI := phi'_isDominant P hP i
    haveI := isIntegral_model hU hU' hΔ P hP i
    have hij1 : i + 1 < j := by omega
    haveI h3 := isDominant_pcomp hU hU' hΔ P hP hij1
    haveI h4 := isDominant_pcomp hU hU' hΔ P hP hij
    have e1 := pcomp_succ P hP (hij.trans_le hjk)
    have e2 := pcomp_succ P hP hij
    have e3 := ih (i + 1) j k hij1 (by omega) hjk
    have e4 := comp_congr_left e2 (pcomp P hP j k hjk)
    haveI h5 : ((phi' P i).comp (pcomp P hP (i + 1) j hij1.le)).IsDominant := by
      rw [← e2]; exact h4
    have e5 : (phi' P i).comp ((pcomp P hP (i + 1) j hij1.le).comp (pcomp P hP j k hjk)) =
        ((phi' P i).comp (pcomp P hP (i + 1) j hij1.le)).comp (pcomp P hP j k hjk) :=
      (Scheme.RationalMap.comp_assoc _ _ _).symm
    have e6 : (phi' P i).comp (pcomp P hP (i + 1) k (hij1.le.trans hjk)) =
        (phi' P i).comp ((pcomp P hP (i + 1) j hij1.le).comp (pcomp P hP j k hjk)) := by
      rw [e3]
    exact e1.trans (e6.trans (e5.trans e4.symm))

include hU hU' hΔ hP in
/-- The divisors `τ j D` are the pushforwards of `τ i D` along the composites `pcomp P hP i j`. -/
private theorem transformDivisor_pcomp
    (τ : ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i))
    (hτ : ∀ i, τ (i + 1) = (Mori.RationalMap.transformDivisor (P.φ i)).comp (τ i))
    (D : Divisor X) :
    ∀ (k i j : ℕ) (hij : i + k + 1 = j),
      Mori.RationalMap.transformDivisor (pcomp P hP i j (by omega)) (τ i D) = τ j D := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    subst hij
    haveI := isIntegral_model hU hU' hΔ P hP i
    show Mori.RationalMap.transformDivisor (pcomp P hP i (i + 1) (by omega)) (τ i D) = τ (i + 1) D
    rw [pcomp_one P hP i, hτ i]
    rfl
  | succ k ih =>
    intro i j hij
    subst hij
    haveI := phi'_isDominant P hP i
    haveI : IsSeparated sU := hU'.toIsSeparated
    haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
    haveI := isIntegral_model hU hU' hΔ P hP i
    haveI := isIntegral_model hU hU' hΔ P hP (i + 1)
    rw [pcomp_succ P hP (by omega : i < i + (k + 1) + 1)]
    have h1 := BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_comp
      (isNormalVariety_model hU hU' hΔ P hP i) (isNormalVariety_model hU hU' hΔ P hP (i + 1))
      (isNormalVariety_model hU hU' hΔ P hP (i + (k + 1) + 1))
      (step_isBirationalContractionOver hU hU' hΔ P hP i)
      (pcomp_isBirationalContractionOver hU hU' hΔ P hP k (i + 1) (i + (k + 1) + 1) (by omega))
      (τ i D)
    rw [h1]
    have h2 := ih (i + 1) (i + (k + 1) + 1) (by omega)
    rw [hτ i] at h2
    exact h2

include hU hU' hΔ hP in
/-- The composite of the first `N ≥ 1` steps is a weak log canonical model of
`K + Δ + λ_{N-1} C`, and `0 ≤ λ_{N-1} ≤ 1`. -/
private theorem isWeakLogCanonicalModel_pcomp (N : ℕ) (hN : 1 ≤ N) :
    BCHM.RationalMap.IsWeakLogCanonicalModel sX (modelStr sX P.sY N) π (modelMap π P.πY N) d K
      (Δ + P.threshold (N - 1) • C) (pcomp P hP 0 N (Nat.zero_le _)) ∧
    0 ≤ P.threshold (N - 1) ∧ P.threshold (N - 1) ≤ 1 := by
  have hN' : (N : ℕ∞) ≤ P.n := by rw [hP]; exact le_top
  obtain ⟨-, -, h0, hmono, hnn, S, hSN, hY, hsY, hπY, -, -, -, hZ, -, -, -, -, hφ, hwlc⟩ :=
    MMPWithScaling.exists_mmpSequence_isWeakLogCanonicalModel hU hU' hΔ P hN hN'
  refine ⟨?_, hnn, (hmono 0 (N - 1) (Nat.zero_le _) (by omega)).trans h0⟩
  clear hN'
  rcases S with ⟨N', Y', sY', πY', KY', ΔY', R', Z', sZ', πZ', f', fY',
    φ', hUn, hUp, hlc, hnv, hpv, hqf, hceq, hstep, hfYeq, hΔeq⟩
  simp only at hSN hY hsY hπY hφ hZ hwlc
  subst hY
  obtain rfl := eq_of_heq hsY
  obtain rfl := eq_of_heq hπY
  obtain rfl := eq_of_heq hφ
  subst hSN
  exact hwlc

include hU hU' hΔ hP in
/-- If the composite `ψₐ_b` is an isomorphism near `Tₐ`, so is every step `φₘ`, `a ≤ m < b`, near
`Tₘ`. -/
private theorem isIsoNear_phi_of_isIsoNear_pcomp {a b : ℕ} (hab : a ≤ b)
    (T : ∀ i, Mori.PrimeDivisor (modelSeq X P.Y i))
    (hT : ∀ i, a ≤ i → i < b →
      Mori.RationalMap.transformPrimeDivisor (P.φ i) (T i) = some (T (i + 1)))
    (hψ : Mori.RationalMap.IsIsoNear (pcomp P hP a b hab) (T a).support)
    {m : ℕ} (ham : a ≤ m) (hmb : m < b) :
    Mori.RationalMap.IsIsoNear (P.φ m) (T m).support := by
  have hN : (b : ℕ∞) ≤ P.n := by rw [hP]; exact le_top
  obtain ⟨-, -, -, -, -, S, hSN, hY, hsY, hπY, -, -, -, hZ, -, -, -, -, hφ, -⟩ :=
    MMPWithScaling.exists_mmpSequence_isWeakLogCanonicalModel hU hU' hΔ P
      (N := b) (by omega) hN
  clear hN
  cases S with
  | mk N' Y' sY' πY' KY' ΔY' R' Z' sZ' πZ' f' fY' φ' hUn hUp hlc hnv hpv hqf hceq
    hstep hfYeq hΔeq =>
  simp only at hSN hY hsY hπY hφ hZ
  subst hY
  obtain rfl := eq_of_heq hsY
  obtain rfl := eq_of_heq hπY
  obtain rfl := eq_of_heq hφ
  subst hSN
  exact MMPSequence.isIsoNear_of_isIsoNear_composite
    ({ N := N', Y := P.Y, sY := P.sY, πY := P.πY,
       KY := KY', ΔY := ΔY', R := R', Z := Z', sZ := sZ', πZ := πZ', f := f', fY := fY',
       φ := P.φ, isNormalVariety_base := hUn, isProjectiveVariety_base := hUp,
       isLogCanonical := hlc, isNormalVariety := hnv, isProjectiveVariety := hpv,
       isQFactorial := hqf, comp_eq := hceq, isMMPStep := hstep, fY_comp_eq := hfYeq,
       ΔY_eq := hΔeq } : MMPSequence sX sU π d K Δ)
    hab le_rfl T hT hψ ham hmb

end Transport

end Seq

section Alive

variable {U X : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} {sX : X ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ C : RDivisor X}

private theorem isSeparated_terminal_of_isNormalVariety {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} (hY : IsNormalVariety ℂ sY) : IsSeparated (Y ↘ ⊤_ Scheme) := by
  haveI : IsSeparated sY := hY.1.toIsSeparated
  rw [show (Y ↘ ⊤_ Scheme) = sY ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
  infer_instance

/-- A prime divisor with a prime transform has a nonzero coefficient in the transform of any sum
of prime divisors containing it. -/
private theorem transformDivisor_sum_apply_ne_zero {A B : Scheme.{0}} (Φ : A.RationalMap B)
    (F : Finset (Mori.PrimeDivisor A)) {T : Mori.PrimeDivisor A} (hT : T ∈ F)
    {Q : Mori.PrimeDivisor B} (h : Mori.RationalMap.transformPrimeDivisor Φ T = some Q) :
    (Mori.RationalMap.transformDivisor Φ (∑ E ∈ F, Finsupp.single E (1 : ℝ))) Q ≠ 0 := by
  rw [map_sum, Finsupp.finset_sum_apply]
  have hnn : ∀ E ∈ F, 0 ≤ (Mori.RationalMap.transformDivisor Φ (Finsupp.single E (1 : ℝ))) Q := by
    intro E _
    have := Mori.RationalMap.transformDivisor_nonneg Φ
      (D := (Finsupp.single E (1 : ℝ) : Mori.RDivisor A)) (Finsupp.single_nonneg.2 zero_le_one)
    simpa using this Q
  have h1 : (Mori.RationalMap.transformDivisor Φ (Finsupp.single T (1 : ℝ))) Q = 1 := by
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some h]; simp
  have := Finset.single_le_sum hnn hT
  rw [h1] at this
  exact ne_of_gt (lt_of_lt_of_le one_pos this)

private theorem support_subset_supp_of_coeff_ne_zero {B : Scheme.{0}} {D : Mori.RDivisor B}
    {Q : Mori.PrimeDivisor B} (h : D Q ≠ 0) : (Q.support : Set B) ⊆ (D.supp : Set B) :=
  fun _ hx => Mori.DivisorWithCoeffs.mem_supp_iff.2 ⟨Q, h, hx⟩

private theorem transformPrimeDivisor_eq_some_of_single {A B : Scheme.{0}} (Φ : A.RationalMap B)
    {D : Mori.PrimeDivisor A} {E : Mori.PrimeDivisor B}
    (h : Mori.RationalMap.transformDivisor Φ (Finsupp.single D (1 : ℤ)) = Finsupp.single E 1) :
    Mori.RationalMap.transformPrimeDivisor Φ D = some E := by
  rw [Mori.RationalMap.transformDivisor_single] at h
  rcases hq : Mori.RationalMap.transformPrimeDivisor Φ D with _ | Q
  · rw [hq] at h
    simp only [Option.elim] at h
    exact absurd h.symm (Finsupp.single_ne_zero.2 one_ne_zero)
  · rw [hq] at h
    simp only [Option.elim] at h
    exact congrArg some (Finsupp.single_left_injective one_ne_zero h)

/-- The composite `ψ₀_M : X ⤏ X_M`, typed as a rational map out of `X`. -/
private noncomputable abbrev pcomp0 (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤) (M : ℕ) :
    X.RationalMap (modelSeq X P.Y M) := pcomp P hP 0 M (Nat.zero_le _)

/-- The data, for the composite `ψ₀_M` and the `l`-th birational contraction `φˡ`, of an
isomorphism `ι : Oi ≅ O` between open neighbourhoods of the supports of `φˡ_* S` and `ψ₀_M_* S`,
through which a representative of `φˡ` factors `ψ₀_M`. -/
private def DataAt (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤)
    (F : Finset (Mori.PrimeDivisor X)) {N : ℕ} (Yl : Fin N → Scheme.{0})
    (φl : ∀ l, X.RationalMap (Yl l)) (M : ℕ) (l : Fin N) : Prop :=
  ∃ (Oi : (Yl l).Opens) (O : (modelSeq X P.Y M).Opens) (ι : Oi.toScheme ≅ O.toScheme),
    ((Mori.RationalMap.transformDivisor (φl l)
        (∑ E ∈ F, Finsupp.single E (1 : ℝ))).supp : Set (Yl l)) ⊆ Oi ∧
    ((Mori.RationalMap.transformDivisor (pcomp0 P hP M)
        (∑ E ∈ F, Finsupp.single E (1 : ℝ))).supp : Set (modelSeq X P.Y M)) ⊆ O ∧
    ∃ (g : X.PartialMap (Yl l)) (a : g.domain.toScheme ⟶ Oi.toScheme),
      g.toRationalMap = φl l ∧ a ≫ Oi.ι = g.hom ∧
      (Scheme.PartialMap.mk g.domain g.dense_domain (a ≫ ι.hom ≫ O.ι)).toRationalMap =
        pcomp0 P hP M

section KeyGap

variable (hU : IsNormalVariety ℂ sU) (hU' : Mori.IsProjectiveVariety ℂ sU)
  (hΔ : IsDivisoriallyLogTerminal sX Δ) (P : MMPWithScaling sX sU π d K Δ C) (hP : P.n = ⊤)

include hU hU' hΔ hP in
private theorem key_gap (F : Finset (Mori.PrimeDivisor X)) {N : ℕ} {Yl : Fin N → Scheme.{0}}
    {πl : ∀ l, Yl l ⟶ U} {φl : ∀ l, X.RationalMap (Yl l)}
    (hφl : ∀ l, BCHM.RationalMap.IsBirationalContractionOver π (πl l) (φl l) ∧
      IsNormalVariety ℂ (πl l ≫ sU))
    {T : Mori.PrimeDivisor X} (hTF : T ∈ F) {M : ℕ} (hM : 1 ≤ M)
    {TM : Mori.PrimeDivisor (modelSeq X P.Y M)}
    (hprime : Mori.RationalMap.transformPrimeDivisor (pcomp0 P hP M) T = some TM)
    (l : Fin N) [Nonempty (Yl l)] [(φl l).IsDominant] (hdata : DataAt P hP F Yl φl M l) :
    ∃ Q : Mori.PrimeDivisor (Yl l), Mori.RationalMap.transformPrimeDivisor (φl l) T = some Q ∧
      ∃ χ : (Yl l).RationalMap (modelSeq X P.Y M),
        (φl l).comp χ = pcomp0 P hP M ∧
          Mori.RationalMap.IsIsoNear χ (Q.support : Set (Yl l)) := by
  obtain ⟨Oi, O, ι, hsΦ, hsΨ, g, a, hg, ha, hΨ⟩ := hdata
  haveI : IsIntegral (Yl l) := (hφl l).2.1.toIsIntegral
  haveI := isIntegral_model hU hU' hΔ P hP M
  haveI := isSeparated_terminal_of_isNormalVariety (hφl l).2
  haveI := isSeparated_terminal_of_isNormalVariety (isNormalVariety_model hU hU' hΔ P hP M)
  haveI : (pcomp0 P hP M).IsDominant := isDominant_pcomp hU hU' hΔ P hP (by omega : 0 < M)
  have hξ : TM.genericPoint ∈ O := by
    apply hsΨ
    apply support_subset_supp_of_coeff_ne_zero
      (transformDivisor_sum_apply_ne_zero _ F hTF hprime)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  exact exists_prime_transform_aux hprime ι g a hg ha hΨ hξ (fun Q hQ =>
    (support_subset_supp_of_coeff_ne_zero (transformDivisor_sum_apply_ne_zero _ F hTF hQ)).trans
      hsΦ)

include hU hU' hΔ hP in
/-- A component of `S` that is never contracted has isomorphic steps from some stage on. -/
private theorem exists_k_of_alive
    (τ : ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i)) (hτ₀ : τ 0 = AddMonoidHom.id _)
    (hτ : ∀ i, τ (i + 1) = (Mori.RationalMap.transformDivisor (P.φ i)).comp (τ i))
    (F : Finset (Mori.PrimeDivisor X)) {N : ℕ} {Yl : Fin N → Scheme.{0}}
    {πl : ∀ l, Yl l ⟶ U} {φl : ∀ l, X.RationalMap (Yl l)}
    (hφl : ∀ l, BCHM.RationalMap.IsBirationalContractionOver π (πl l) (φl l) ∧
      IsNormalVariety ℂ (πl l ≫ sU))
    (hH : ∀ M, 1 ≤ M → (∃ E ∈ F, Mori.RationalMap.transformDivisor
        (pcomp0 P hP M) (Finsupp.single E (1 : ℝ)) ≠ 0) →
      ∃ l : Fin N, DataAt P hP F Yl φl M l)
    {T : Mori.PrimeDivisor X} (hTF : T ∈ F) (Tf : ∀ i, Mori.PrimeDivisor (modelSeq X P.Y i))
    (hTτ : ∀ i, τ i (Finsupp.single T 1) = Finsupp.single (Tf i) 1) :
    ∃ k : ℕ, ∀ r, k ≤ r → Mori.RationalMap.IsIsoNear (P.φ r) (Tf r).support := by
  classical
  have hstep : ∀ i, Mori.RationalMap.transformPrimeDivisor (phi' P i) (Tf i) =
      some (Tf (i + 1)) := by
    intro i
    apply transformPrimeDivisor_eq_some_of_single
    rw [← hTτ i, ← hTτ (i + 1), hτ i]
    rfl
  have hpr : ∀ M, 1 ≤ M → Mori.RationalMap.transformPrimeDivisor
      (pcomp0 P hP M) T = some (Tf M) := by
    intro M hM
    apply transformPrimeDivisor_eq_some_of_single
    have := transformDivisor_pcomp hU hU' hΔ P hP τ hτ (Finsupp.single T 1) (M - 1) 0 M
      (by omega)
    have h1 : τ 0 (Finsupp.single T (1 : ℤ)) = Finsupp.single T 1 :=
      (DFunLike.congr_fun hτ₀ (Finsupp.single T 1)).trans rfl
    rw [h1, hTτ M] at this
    exact this
  have hex : ∀ m : ℕ, ∃ l : Fin N, DataAt P hP F Yl φl (m + 1) l := by
    intro m
    refine hH (m + 1) (by omega) ⟨T, hTF, ?_⟩
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some (hpr (m + 1) (by omega))]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  choose lf hlf using hex
  haveI : Nonempty (Fin N) := ⟨lf 0⟩
  obtain ⟨l₀, hl₀⟩ := Finite.exists_infinite_fiber lf
  have hIinf : (lf ⁻¹' {l₀}).Infinite := Set.infinite_coe_iff.1 hl₀
  have hdata : ∀ m ∈ lf ⁻¹' {l₀}, DataAt P hP F Yl φl (m + 1) l₀ := by
    intro m hm
    have h : lf m = l₀ := hm
    exact h ▸ hlf m
  haveI : IsIntegral (Yl l₀) := (hφl l₀).2.1.toIsIntegral
  haveI : Nonempty (Yl l₀) := inferInstance
  haveI : (φl l₀).IsDominant := isDominant_of_isBirational_aux (hφl l₀).1.isBirational
  have hkey : ∀ m ∈ lf ⁻¹' {l₀}, ∃ Q : Mori.PrimeDivisor (Yl l₀),
      Mori.RationalMap.transformPrimeDivisor (φl l₀) T = some Q ∧
      ∃ χ : (Yl l₀).RationalMap (modelSeq X P.Y (m + 1)),
        (φl l₀).comp χ = pcomp0 P hP (m + 1) ∧
          Mori.RationalMap.IsIsoNear χ (Q.support : Set (Yl l₀)) := fun m hm =>
    key_gap hU hU' hΔ P hP F hφl hTF (by omega) (hpr (m + 1) (by omega)) l₀ (hdata m hm)
  haveI : IsSeparated sU := hU'.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hcompose : ∀ m ∈ lf ⁻¹' {l₀}, ∀ m' ∈ lf ⁻¹' {l₀}, ∀ hlt : m < m',
      Mori.RationalMap.IsIsoNear (pcomp P hP (m + 1) (m' + 1) (by omega)) (Tf (m + 1)).support := by
    intro m hm m' hm' hlt
    obtain ⟨Q, hQ, χ, hχ, hiso⟩ := hkey m hm
    obtain ⟨Q', hQ', χ', hχ', hiso'⟩ := hkey m' hm'
    have hQQ : Q' = Q := Option.some.inj (hQ'.symm.trans hQ)
    subst hQQ
    haveI := isIntegral_model hU hU' hΔ P hP (m + 1)
    haveI : (pcomp0 P hP (m + 1)).IsDominant := isDominant_pcomp hU hU' hΔ P hP (by omega)
    haveI : (pcomp0 P hP (m' + 1)).IsDominant := isDominant_pcomp hU hU' hΔ P hP (by omega)
    have hcc := pcomp_comp hU hU' hΔ P hP m 0 (m + 1) (m' + 1) (by omega) (by omega) (by omega)
    exact BCHM.RationalMap.isIsoNear_support_of_comp_eq
      (φ₀ := φl l₀) (φ₁ := pcomp0 P hP (m + 1))
      (φ₂ := pcomp0 P hP (m' + 1)) (hφl l₀).1
      (pcomp_isBirationalContractionOver hU hU' hΔ P hP m 0 (m + 1) (by omega))
      hQ (hpr (m + 1) (by omega)) (χ₁ := χ) (χ₂ := χ')
      (χ := pcomp P hP (m + 1) (m' + 1) (by omega)) hχ hχ' hcc.symm hiso hiso'
  obtain ⟨m₀, hm₀⟩ := hIinf.nonempty
  refine ⟨m₀ + 1, fun r hr => ?_⟩
  obtain ⟨m', hm', hrm'⟩ := hIinf.exists_gt r
  exact isIsoNear_phi_of_isIsoNear_pcomp hU hU' hΔ P hP (a := m₀ + 1) (b := m' + 1)
    (by omega) Tf (fun i _ _ => hstep i) (hcompose m₀ hm₀ m' hm' (by omega)) hr (by omega)

/-- A component of `S` which is never contracted is followed by a chain of prime divisors. -/
private theorem exists_prime_chain
    (τ : ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i)) (hτ₀ : τ 0 = AddMonoidHom.id _)
    (hτ : ∀ i, τ (i + 1) = (Mori.RationalMap.transformDivisor (P.φ i)).comp (τ i))
    (E : Mori.PrimeDivisor X) (halive : ∀ i, τ i (Finsupp.single E 1) ≠ 0) :
    ∃ Tf : ∀ i, Mori.PrimeDivisor (modelSeq X P.Y i),
      ∀ i, τ i (Finsupp.single E 1) = Finsupp.single (Tf i) 1 := by
  have h : ∀ i, ∃ Q : Mori.PrimeDivisor (modelSeq X P.Y i),
      τ i (Finsupp.single E 1) = Finsupp.single Q 1 := by
    intro i
    induction i with
    | zero =>
      exact ⟨E, (DFunLike.congr_fun hτ₀ (Finsupp.single E 1)).trans rfl⟩
    | succ i ih =>
      obtain ⟨Q, hQ⟩ := ih
      have h1 : τ (i + 1) (Finsupp.single E 1) =
          Mori.RationalMap.transformDivisor (P.φ i) (Finsupp.single Q 1) := by
        rw [hτ i]
        show Mori.RationalMap.transformDivisor (P.φ i) (τ i (Finsupp.single E 1)) = _
        rw [hQ]
      have h2 := halive (i + 1)
      rw [h1, Mori.RationalMap.transformDivisor_single] at h2
      rcases hq : Mori.RationalMap.transformPrimeDivisor (P.φ i) Q with _ | Q'
      · rw [hq] at h2
        exact absurd rfl h2
      · rw [hq] at h2
        refine ⟨Q', ?_⟩
        rw [h1, Mori.RationalMap.transformDivisor_single, hq]
        rfl
  choose Tf hTf using h
  exact ⟨Tf, hTf⟩

/-- Once a component is contracted, it stays contracted. -/
private theorem tau_eq_zero_of_le
    (τ : ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i))
    (hτ : ∀ i, τ (i + 1) = (Mori.RationalMap.transformDivisor (P.φ i)).comp (τ i))
    {E : Mori.PrimeDivisor X} {i j : ℕ} (hij : i ≤ j) (h : τ i (Finsupp.single E 1) = 0) :
    τ j (Finsupp.single E 1) = 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [hτ j]
    show Mori.RationalMap.transformDivisor (P.φ j) (τ j (Finsupp.single E 1)) = 0
    rw [ih, map_zero]

private theorem isIsoNear_mono {A B : Scheme.{0}} {φ : A.RationalMap B} {S S' : Set A}
    (h : Mori.RationalMap.IsIsoNear φ S) (hS : S' ⊆ S) : Mori.RationalMap.IsIsoNear φ S' := by
  obtain ⟨O, O', hSO, ι, g, hg, hO, hι⟩ := h
  exact ⟨O, O', hS.trans hSO, ι, g, hg, hO, hι⟩

private theorem isSeparated_of_isNormalVariety {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    (h : IsNormalVariety ℂ sY) : Y.IsSeparated := by
  haveI : IsSeparated sY := h.1.toIsSeparated
  exact ⟨by rw [← Limits.terminal.comp_from sY]; infer_instance⟩

include hU hU' hΔ hP in
/-- If for every `M ≥ 1` at which some `E ∈ F` survives on `Xₘ` the composite `ψ₀_M` factors
through one of the finitely many birational contractions `φl l` as in `DataAt`, then the steps
`P.φ i` are eventually isomorphisms near the support of `τ i D`, where `D = ∑ E ∈ F, E`. -/
private theorem exists_k_assembly
    (τ : ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i)) (hτ₀ : τ 0 = AddMonoidHom.id _)
    (hτ : ∀ i, τ (i + 1) = (Mori.RationalMap.transformDivisor (P.φ i)).comp (τ i))
    (F : Finset (Mori.PrimeDivisor X)) {N : ℕ} {Yl : Fin N → Scheme.{0}}
    {πl : ∀ l, Yl l ⟶ U} {φl : ∀ l, X.RationalMap (Yl l)}
    (hφl : ∀ l, BCHM.RationalMap.IsBirationalContractionOver π (πl l) (φl l) ∧
      IsNormalVariety ℂ (πl l ≫ sU))
    (hH : ∀ M, 1 ≤ M → (∃ E ∈ F, Mori.RationalMap.transformDivisor
        (pcomp0 P hP M) (Finsupp.single E (1 : ℝ)) ≠ 0) →
      ∃ l : Fin N, DataAt P hP F Yl φl M l)
    (D : Divisor X) (hD : D = ∑ E ∈ F, Finsupp.single E 1) :
    ∃ k : ℕ, ∀ i, k ≤ i →
      Mori.RationalMap.IsIsoNear (P.φ i) ((τ i D).supp : Set (modelSeq X P.Y i)) := by
  classical
  let i₀ : Mori.PrimeDivisor X → ℕ := fun E =>
    if h : ∃ i, τ i (Finsupp.single E 1) = 0 then h.choose else 0
  let M₀ : ℕ := F.sup i₀
  have hdead : ∀ E ∈ F, (∃ i, τ i (Finsupp.single E 1) = 0) → ∀ i, M₀ ≤ i →
      τ i (Finsupp.single E 1) = 0 := by
    intro E hE h i hi
    have h1 : i₀ E ≤ M₀ := Finset.le_sup hE
    have hc : τ (i₀ E) (Finsupp.single E 1) = 0 := by
      have e : i₀ E = h.choose := dif_pos h
      rw [e]; exact h.choose_spec
    exact tau_eq_zero_of_le P τ hτ (h1.trans hi) hc
  have hall : ∀ E ∈ F, (∀ i, τ i (Finsupp.single E 1) ≠ 0) →
      ∃ (Tf : ∀ i, Mori.PrimeDivisor (modelSeq X P.Y i)) (k : ℕ),
        (∀ i, τ i (Finsupp.single E 1) = Finsupp.single (Tf i) 1) ∧
        ∀ r, k ≤ r → Mori.RationalMap.IsIsoNear (P.φ r) (Tf r).support := by
    intro E hE halive
    obtain ⟨Tf, hTf⟩ := exists_prime_chain P τ hτ₀ hτ E halive
    obtain ⟨k, hk⟩ := exists_k_of_alive hU hU' hΔ P hP τ hτ₀ hτ F hφl hH hE Tf hTf
    exact ⟨Tf, k, hTf, hk⟩
  choose Tf kf hTf hkf using hall
  let K₁ : ℕ := F.attach.sup fun e =>
    if h : ∀ i, τ i (Finsupp.single e.1 1) ≠ 0 then kf e.1 e.2 h else 0
  refine ⟨max M₀ K₁, fun i hi => ?_⟩
  haveI := isIntegral_model hU hU' hΔ P hP i
  haveI : (modelSeq X P.Y i).IsSeparated :=
    isSeparated_of_isNormalVariety (isNormalVariety_model hU hU' hΔ P hP i)
  haveI : (P.Y i).IsSeparated :=
    isSeparated_of_isNormalVariety (isNormalVariety_model hU hU' hΔ P hP (i + 1))
  have hiso : Mori.RationalMap.IsIsoNear (P.φ i) (⋃ e : {E : Mori.PrimeDivisor X //
      E ∈ F ∧ ∀ j, τ j (Finsupp.single E 1) ≠ 0}, (Tf e.1 e.2.1 e.2.2 i).support) := by
    refine Mori.RationalMap.IsIsoNear.iUnion fun e => hkf e.1 e.2.1 e.2.2 i ?_
    have h1 : (if h : ∀ j, τ j (Finsupp.single e.1 1) ≠ 0 then kf e.1 e.2.1 h else 0) ≤ K₁ :=
      Finset.le_sup (f := fun e : {E // E ∈ F} =>
        if h : ∀ j, τ j (Finsupp.single e.1 1) ≠ 0 then kf e.1 e.2 h else 0)
        (Finset.mem_attach F ⟨e.1, e.2.1⟩)
    rw [dif_pos e.2.2] at h1
    exact h1.trans ((le_max_right _ _).trans hi)
  refine isIsoNear_mono hiso fun x hx => ?_
  obtain ⟨E, hE, hxE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.1 hx
  rw [Mori.DivisorWithCoeffs.coeff_apply, hD, map_sum, Finsupp.finset_sum_apply] at hE
  obtain ⟨E', hE'F, hE'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hE
  by_cases halive : ∀ j, τ j (Finsupp.single E' 1) ≠ 0
  · rw [hTf E' hE'F halive i] at hE'
    have : E = Tf E' hE'F halive i := by
      by_contra hne
      exact hE' (Finsupp.single_eq_of_ne' (Ne.symm hne))
    subst this
    exact Set.mem_iUnion.2 ⟨⟨E', hE'F, halive⟩, hxE⟩
  · obtain ⟨j, hj⟩ := not_forall.1 halive
    rw [hdead E' hE'F ⟨j, not_not.1 hj⟩ i ((le_max_left _ _).trans hi)] at hE'
    exact absurd rfl hE'

include hU hU' hΔ hP in
/-- The data of `SpecialFiniteness d` for the composites `pcomp P hP 0 i`, obtained by transferring
the weak log canonical models of `K + Δ + t • C` to `K + S + A_* + B'_t`. -/
private theorem exists_theoremB_data (hB : SpecialFiniteness d) (hXn : topologicalKrullDim X = d)
    (F : Finset (Mori.PrimeDivisor X))
    (hSΔ : ∑ E ∈ F, Finsupp.single E (1 : ℝ) ≤ Δ)
    {Astar : QDivisor X} {V : Set (RDivisor X)} {B' : ℝ → RDivisor X} (hA0 : 0 ≤ Astar)
    (hAq : Astar.IsQCartier) (hAπ : MMP.Flips.IsRelativelyAmple π (QDivisor.toRDivisor Astar))
    (hV : RDivisor.IsRationalAffineSubspace V)
    (hBt : ∀ t ∈ Set.Icc (0 : ℝ) 1, B' t ∈ V ∧ 0 ≤ B' t ∧
      ∀ {Y' : Scheme.{0}} (sY : Y' ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y'] [IsNormal Y']
        (πY' : Y' ⟶ U) (ψ : X.RationalMap Y'),
        BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' d K (Δ + t • C) ψ →
        BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' d K
          (∑ E ∈ F, Finsupp.single E (1 : ℝ) + QDivisor.toRDivisor Astar + B' t) ψ)
    (hexcF : ∀ (E : Mori.PrimeDivisor X) (i : ℕ), 1 ≤ i →
      Mori.RationalMap.transformDivisor (pcomp0 P hP i) (Finsupp.single E (1 : ℝ)) = 0 → E ∈ F) :
    ∃ (N : ℕ) (Yl : Fin N → Scheme.{0}) (πl : ∀ l, Yl l ⟶ U) (φl : ∀ l, X.RationalMap (Yl l)),
      (∀ l, BCHM.RationalMap.IsBirationalContractionOver π (πl l) (φl l) ∧
        IsNormalVariety ℂ (πl l ≫ sU)) ∧
      ∀ M, 1 ≤ M → (∃ E ∈ F, Mori.RationalMap.transformDivisor
          (pcomp0 P hP M) (Finsupp.single E (1 : ℝ)) ≠ 0) →
        ∃ l : Fin N, DataAt P hP F Yl φl M l := by
  have h0 : ((0 : ℕ) : ℕ∞) ≤ P.n := by rw [hP]; exact le_top
  obtain ⟨N, Yl, πl, φl, hφ1, hφ2⟩ :=
    BCHM.SpecialFiniteness.exists_isBirationalContractionOver_of_isRelativelyAmple hB hU' hU (P.isQFactorial 0 h0) hXn (P.isGrothendieckProjective 0 h0) (P.comp_eq 0 h0) hV
    hΔ hSΔ F hA0 hAq hAπ
  refine ⟨N, Yl, πl, φl, hφ1, fun M hM hex => ?_⟩
  obtain ⟨hwlc, ht0, ht1⟩ := isWeakLogCanonicalModel_pcomp hU hU' hΔ P hP M hM
  obtain ⟨hBV, hB0, htrans⟩ := hBt (P.threshold (M - 1)) ⟨ht0, ht1⟩
  have hM' : (M : ℕ∞) ≤ P.n := by rw [hP]; exact le_top
  obtain ⟨l, Oi, O, ι, h1, h2, g, a, hg, ha, hΨ⟩ := hφ2 (modelSeq X P.Y M) (modelStr sX P.sY M)
    (modelMap π P.πY M) (pcomp0 P hP M) K (B' (P.threshold (M - 1))) (P.comp_eq M hM')
    (P.isQFactorial M hM') hBV hB0 (htrans _ _ _ hwlc) (fun E' hE' => hexcF E' M hM hE') hex
  exact ⟨l, Oi, O, ι, h1, h2, g, a, hg, ha, hΨ⟩

include hU hU' hΔ hP in
private theorem transformDivisor_pcomp0_eq
    (τ : ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i)) (hτ₀ : τ 0 = AddMonoidHom.id _)
    (hτ : ∀ i, τ (i + 1) = (Mori.RationalMap.transformDivisor (P.φ i)).comp (τ i))
    (D : Divisor X) {i : ℕ} (hi : 1 ≤ i) :
    Mori.RationalMap.transformDivisor (pcomp0 P hP i) D = τ i D := by
  have := transformDivisor_pcomp hU hU' hΔ P hP τ hτ D (i - 1) 0 i (by omega)
  have h1 : τ 0 D = D := (DFunLike.congr_fun hτ₀ D).trans rfl
  rw [h1] at this
  exact this

end KeyGap

/-- The round down of a boundary is the sum of the prime divisors it contains. -/
private theorem roundDown_eq_sum_single {Δ : Mori.RDivisor X}
    (hb : ∀ E : Mori.PrimeDivisor X, 0 ≤ Δ E ∧ Δ E ≤ 1) :
    Mori.DivisorWithCoeffs.roundDown Δ =
      ∑ E ∈ (Mori.DivisorWithCoeffs.roundDown Δ).support, Finsupp.single E (1 : ℤ) := by
  classical
  refine Finsupp.ext fun E' => ?_
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases h : E' ∈ (Mori.DivisorWithCoeffs.roundDown Δ).support
  · rw [if_pos h]
    have hne : Mori.DivisorWithCoeffs.roundDown Δ E' ≠ 0 := Finsupp.mem_support_iff.1 h
    have h1 : Mori.DivisorWithCoeffs.roundDown Δ E' = ⌊Δ E'⌋ := by
      have := Mori.DivisorWithCoeffs.coeff_roundDown Δ E'
      rwa [Mori.DivisorWithCoeffs.coeff_apply, Mori.DivisorWithCoeffs.coeff_apply] at this
    have h2 : 0 ≤ ⌊Δ E'⌋ := Int.floor_nonneg.2 (hb E').1
    have h3 : ⌊Δ E'⌋ ≤ 1 := by
      have := Int.floor_le_floor (hb E').2
      simpa using this
    rw [h1] at hne ⊢
    omega
  · rw [if_neg h]
    exact Finsupp.notMem_support_iff.1 h

/-- The sum of the components of `⌊Δ⌋` is at most the boundary `Δ`. -/
private theorem sum_single_le {Δ : Mori.RDivisor X}
    (hb : ∀ E : Mori.PrimeDivisor X, 0 ≤ Δ E ∧ Δ E ≤ 1) :
    ∑ E ∈ (Mori.DivisorWithCoeffs.roundDown Δ).support, Finsupp.single E (1 : ℝ) ≤ Δ := by
  classical
  intro E'
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases h : E' ∈ (Mori.DivisorWithCoeffs.roundDown Δ).support
  · rw [if_pos h]
    have hne : Mori.DivisorWithCoeffs.roundDown Δ E' ≠ 0 := Finsupp.mem_support_iff.1 h
    have h1 : Mori.DivisorWithCoeffs.roundDown Δ E' = ⌊Δ E'⌋ := by
      have := Mori.DivisorWithCoeffs.coeff_roundDown Δ E'
      rwa [Mori.DivisorWithCoeffs.coeff_apply, Mori.DivisorWithCoeffs.coeff_apply] at this
    have h2 : 0 ≤ ⌊Δ E'⌋ := Int.floor_nonneg.2 (hb E').1
    rw [h1] at hne
    have h3 : (1 : ℤ) ≤ ⌊Δ E'⌋ := by omega
    exact_mod_cast Int.le_floor.1 h3
  · rw [if_neg h]
    exact (hb E').1

/-- The `ℝ`-divisors supported on a finite set of prime divisors form a rational affine
subspace. -/
private theorem isRationalAffineSubspace_supported (G : Finset (Mori.PrimeDivisor X)) :
    RDivisor.IsRationalAffineSubspace {D : RDivisor X | ∀ E, E ∉ G → D E = 0} := by
  classical
  let e := G.equivFin
  refine ⟨G.card, 0, fun i => Finsupp.single (e.symm i).1 (1 : ℚ), ?_⟩
  have key : ∀ (t : Fin G.card → ℝ) (E : Mori.PrimeDivisor X),
      (QDivisor.toRDivisor (0 : QDivisor X) +
        ∑ i, t i • QDivisor.toRDivisor (Finsupp.single (e.symm i).1 (1 : ℚ))) E =
      ∑ i, if (e.symm i).1 = E then t i else 0 := by
    intro t E
    have h0 : (QDivisor.toRDivisor (0 : QDivisor X)) E = 0 := by
      have := QDivisor.coeff_toRDivisor (0 : QDivisor X) E
      rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at this
      simpa using this
    rw [Finsupp.add_apply, h0, zero_add, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := QDivisor.coeff_toRDivisor (Finsupp.single (e.symm i).1 (1 : ℚ)) E
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at this
    rw [Finsupp.smul_apply, smul_eq_mul, this, Finsupp.single_apply]
    by_cases h : (e.symm i).1 = E <;> simp [h]
  ext D
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · intro hD
    refine ⟨fun i => D (e.symm i).1, Finsupp.ext fun E => ?_⟩
    rw [key]
    by_cases hE : E ∈ G
    · rw [Finset.sum_eq_single (e ⟨E, hE⟩)]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro h
        apply hi
        have : e.symm i = ⟨E, hE⟩ := Subtype.ext h
        rw [← this]; simp
      · simp
    · rw [hD E hE]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro h
      exact hE (h ▸ (e.symm i).2)
  · rintro ⟨t, rfl⟩ E hE
    rw [key]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro h
    exact hE (h ▸ (e.symm i).2)

/-- A general ample `ℚ`-divisor is `ℚ`-Cartier and relatively ample. -/
private theorem generalAmple_props {U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {π : X ⟶ U} {J : Type*}
    (𝔗 : J → BCHM.LogResolutionTriple sX) {A' : QDivisor X}
    (h : BCHM.IsGeneralAmpleDivisor sX π 𝔗 A') :
    A'.IsQCartier ∧ MMP.Flips.IsRelativelyAmple π (QDivisor.toRDivisor A') := by
  obtain ⟨n, H, hn, -, hamp, hAH, -⟩ := h
  have hA : A' = ((n () : ℚ)⁻¹) • Divisor.toQDivisor (H ()) := hAH ()
  have hnpos : (0 : ℚ) < (n () : ℚ) := by
    have := hn ()
    exact_mod_cast (by omega : 0 < n ())
  have hcoeff : ∀ P, A'.coeff P = ((n () : ℚ)⁻¹) * ((H ()).coeff P : ℚ) := by
    intro P
    rw [hA]
    simp
  refine ⟨?_, ?_⟩
  · refine ⟨(n () : ℤ), by have := hn (); omega, H (), ?_, (hamp ()).1⟩
    rw [hA]
    refine Finsupp.ext fun P => ?_
    simp [zsmul_eq_mul, hnpos.ne']
  · have hnR : (0 : ℝ) < (n () : ℝ) := by exact_mod_cast hnpos
    refine ⟨1, fun _ => ((n () : ℝ)⁻¹), fun _ => H (), le_rfl, fun _ => inv_pos.2 hnR,
      fun _ => hamp (), ?_⟩
    refine Finsupp.ext fun P => ?_
    have e1 := QDivisor.coeff_toRDivisor A' P
    have e2 := Divisor.coeff_toRDivisor (H ()) P
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at e1 e2
    have e3 : ((A' P : ℚ) : ℝ) = (n () : ℝ)⁻¹ * (((H ()) P : ℤ) : ℝ) := by
      have := hcoeff P
      rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at this
      rw [this]
      push_cast
      ring
    rw [e1, Finset.sum_apply', Fin.sum_univ_one, Finsupp.smul_apply, smul_eq_mul, e2, e3]

/-- Non-klt centres of a smaller boundary are non-klt centres of a larger one, on a
`ℚ`-factorial variety. -/
private theorem isNonKltCentre_of_le {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hQ : Fourfold.IsQFactorial sX) {Θ Θ' : RDivisor X} (hΘ' : IsLogPair sX Θ') (hle : Θ ≤ Θ')
    {Z : Set X} (hZ : IsNonKltCentre sX Θ Z) : IsNonKltCentre sX Θ' Z := by
  obtain ⟨hΘ, F, n', K', b, hF, hb, hb0⟩ := hZ
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨b', a', ha', rfl⟩ :=
    Helpers_lem_bcv_lc_combination_non_klt_centres.exists_isLogDiscrepancy_of_canonical
      hΘ'.isNormalVariety ha.1 (hQ.isCartierCombination _) F
  have := MMP.Flips.IsDiscrepancy.le_of_le ha' ha hle
  exact ⟨hΘ', F, n', K', 1 + a', hF, ⟨a', ha', rfl⟩, by linarith⟩

/-- Under the hypotheses of `exists_isIsoNear_transform_of_mmpWithScaling`, there are an ample
`ℚ`-Cartier `ℚ`-divisor `A_* ≥ 0` over `U`, a rational affine subspace `V` and boundaries
`B' t ∈ V`, `B' t ≥ 0`, such that for `t ∈ [0, 1]` every weak log canonical model of
`K_X + Δ + t C` over `U` is a weak log canonical model of `K_X + S + A_* + B' t`, where `S` is
the reduced divisor with support `⌊Δ⌋`. -/
private theorem step1 {n : ℕ} {U X : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsNormal U] (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hUp : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} (hπ : π ≫ sU = sX) {K : Divisor X}
    {Δ A B C : RDivisor X} (hΔ : Δ = A + B)
    (hlc : MMP.Flips.IsLogCanonical sX n K (Δ + C)) (hA₀ : 0 ≤ A)
    (hAbig : RDivisor.IsBigOver π A) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hAS : ∀ E : Mori.PrimeDivisor X, A E ≠ 0 → DivisorWithCoeffs.roundDown Δ E = 0)
    (hBplus : ∀ Z : Set X, IsNonKltCentre sX (Δ + C) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hQ : Fourfold.IsQFactorial sX) :
    ∃ (Astar : QDivisor X) (V : Set (RDivisor X)) (B' : ℝ → RDivisor X), 0 ≤ Astar ∧
      Astar.IsQCartier ∧ MMP.Flips.IsRelativelyAmple π (QDivisor.toRDivisor Astar) ∧
      RDivisor.IsRationalAffineSubspace V ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, B' t ∈ V ∧ 0 ≤ B' t ∧
        ∀ {Y' : Scheme.{0}} (sY : Y' ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y'] [IsNormal Y']
          (πY' : Y' ⟶ U) (ψ : X.RationalMap Y'),
          BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' n K (Δ + t • C) ψ →
          BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' n K
            (∑ E ∈ (DivisorWithCoeffs.roundDown Δ).support, Finsupp.single E (1 : ℝ) +
              QDivisor.toRDivisor Astar + B' t) ψ := by
  classical
  set F : Finset (Mori.PrimeDivisor X) := (DivisorWithCoeffs.roundDown Δ).support with hF
  set S : RDivisor X := ∑ E ∈ F, Finsupp.single E (1 : ℝ) with hS
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; exact add_nonneg hA₀ hB₀
  have hbd : ∀ E : Mori.PrimeDivisor X, 0 ≤ Δ E ∧ Δ E ≤ 1 := fun E =>
    ⟨hΔ0 E, ((le_add_of_nonneg_right hC₀) E).trans (hlc.1.2 E).2⟩
  have hSΔ : S ≤ Δ := sum_single_le hbd
  have hSE : ∀ E, S E = if E ∈ F then 1 else 0 := by
    intro E
    simp only [hS, Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hΔF : ∀ E ∈ F, Δ E = 1 := fun E hE =>
    le_antisymm (hbd E).2 (by simpa [hSE, hE] using hSΔ E)
  have hAF : ∀ E ∈ F, A E = 0 := fun E hE => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hE) (hAS E h)
  have hCF : ∀ E ∈ F, C E = 0 := fun E hE => by
    have h1 : (Δ + C) E ≤ 1 := (hlc.1.2 E).2
    have h2 : (Δ + C) E = Δ E + C E := rfl
    have h3 : (0 : ℝ) ≤ C E := hC₀ E
    rw [h2, hΔF E hE] at h1
    exact le_antisymm (by linarith) h3
  have hpair : ∀ Θ : RDivisor X, MMP.Flips.IsLogCanonical sX n K Θ → IsLogPair sX Θ :=
    fun Θ hΘ => ⟨hΘ.1.isNormalVariety, fun E => (hΘ.1.isBoundary E).1, n, K, hΘ.2.1, hΘ.2.2.1⟩
  have hlcof : ∀ Θ : RDivisor X, 0 ≤ Θ → Θ ≤ Δ + C → MMP.Flips.IsLogCanonical sX n K Θ :=
    fun Θ h0 hle => hlc.of_le h0 hle (hQ.isCartierCombination _)
  have hXv : Mori.IsVariety ℂ sX := hXp.toIsVariety
  have hXn : Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  let Df : Fin 2 → RDivisor X := ![Δ, Δ + C]
  let bf : Fin 2 → RDivisor X := ![B, B + C]
  have hDf : ∀ i, Df i = A + bf i := by
    intro i
    fin_cases i
    · exact hΔ
    · show Δ + C = A + (B + C)
      rw [hΔ]; abel
  have hbf0 : ∀ i, 0 ≤ bf i := by
    intro i
    fin_cases i
    · exact hB₀
    · exact add_nonneg hB₀ hC₀
  have hDf0 : ∀ i, 0 ≤ Df i ∧ Df i ≤ Δ + C := by
    intro i
    fin_cases i
    · exact ⟨hΔ0, le_add_of_nonneg_right hC₀⟩
    · exact ⟨add_nonneg hΔ0 hC₀, le_rfl⟩
  let V₀ : AffineSubspace ℝ (RDivisor X) := affineSpan ℝ (Set.range bf)
  haveI : FiniteDimensional ℝ V₀.direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.finite_range bf)
  have hΔfam : ∀ i, Df i ∈ BCHM.logCanonicalBoundaries sX n K A (V₀ : Set (RDivisor X)) := by
    intro i
    have hl := hlcof (Df i) (hDf0 i).1 (hDf0 i).2
    refine ⟨Set.mem_vadd_set.2 ⟨bf i, ⟨subset_affineSpan ℝ _ (Set.mem_range_self i),
      DivisorWithCoeffs.isEffective_iff_nonneg.2 (hbf0 i)⟩, by rw [vadd_eq_add, ← hDf i]⟩,
      hpair _ hl, hl⟩
  have hconv : Convex ℝ {Θ : RDivisor X | 0 ≤ Θ ∧ Θ ≤ Δ + C} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun E => ?_, fun E => ?_⟩
    · change (0 : ℝ) ≤ a * x E + b * y E
      exact add_nonneg (mul_nonneg ha (hx.1 E)) (mul_nonneg hb (hy.1 E))
    · change a * x E + b * y E ≤ (Δ + C) E
      have h1 := mul_le_mul_of_nonneg_left (hx.2 E) ha
      have h2 := mul_le_mul_of_nonneg_left (hy.2 E) hb
      have h3 : a * (Δ + C) E + b * (Δ + C) E = (Δ + C) E := by
        rw [← add_mul, hab, one_mul]
      linarith
  have hhull : convexHull ℝ (Set.range Df) ⊆ {Θ : RDivisor X | 0 ≤ Θ ∧ Θ ≤ Δ + C} :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hDf0 i) hconv
  have hZ : ∀ Θ ∈ convexHull ℝ (Set.range Df), ∀ Z : Set X, IsNonKltCentre sX Θ Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X) := fun Θ hΘ Z hZ =>
    hBplus Z (isNonKltCentre_of_le hQ (hpair _ hlc) (hhull hΘ).2 hZ)
  obtain ⟨τ₀, hτ₀⟩ := BCHM.exists_logResolutionTriple hXn F
  obtain ⟨A', V', T, hgen, -, hTR, -, hTA, hmain⟩ :=
    BCHM.exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries_and_neg_le hXp hUp hπ V₀
      hA₀ hAbig Df hΔfam hZ (J := Unit) (fun _ => τ₀)
  obtain ⟨hA'q, hA'amp⟩ := generalAmple_props (fun _ : Unit => τ₀) hgen
  have hA'R : ∀ E ∈ F, (QDivisor.toRDivisor A') E = 0 := by
    intro E hE
    have h1 := QDivisor.coeff_toRDivisor A' E
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1
    have h2 : A'.coeff E = 0 :=
      BCHM.IsGeneralAmpleFamily.coeff_eq_zero hgen () () ((hτ₀ E).2 hE)
    rw [DivisorWithCoeffs.coeff_apply] at h2
    rw [h1, h2]
    simp
  have hT0 : ∀ E ∈ F, 0 ≤ T E := fun E hE => by simpa [hAF E hE] using hTA E
  have hΘt : ∀ t ∈ Set.Icc (0 : ℝ) 1, Δ + t • C ∈ convexHull ℝ (Set.range Df) := by
    intro t ht
    have h1 : Df 0 ∈ convexHull ℝ (Set.range Df) := subset_convexHull ℝ _ (Set.mem_range_self 0)
    have h2 : Df 1 ∈ convexHull ℝ (Set.range Df) := subset_convexHull ℝ _ (Set.mem_range_self 1)
    have := (convex_convexHull ℝ (Set.range Df)) h1 h2 (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    show Δ + t • C = (1 - t) • Δ + t • (Δ + C)
    module
  have hdata : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ b : RDivisor X, 0 ≤ b ∧
      QDivisor.toRDivisor A' + b = Δ + t • C + T ∧
      MMP.Flips.IsLogCanonical sX n K (Δ + t • C + T) := by
    intro t ht
    have hmem := (hmain _ (hΘt t ht)).1
    obtain ⟨b, ⟨-, hbE⟩, hb⟩ := Set.mem_vadd_set.1 hmem.1
    rw [vadd_eq_add] at hb
    exact ⟨b, DivisorWithCoeffs.isEffective_iff_nonneg.1 hbE, hb, hmem.2.2⟩
  set G₁ : Finset (Mori.PrimeDivisor X) :=
    Δ.support ∪ C.support ∪ T.support ∪ (QDivisor.toRDivisor A').support ∪ F with hG₁
  refine ⟨A', {D | ∀ E, E ∉ G₁ → D E = 0},
    fun t => Δ + t • C + T - QDivisor.toRDivisor A' - S,
    BCHM.IsGeneralAmpleFamily.nonneg hgen (), hA'q, hA'amp,
    isRationalAffineSubspace_supported G₁, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · intro E hE
    have h1 : Δ E = 0 := Finsupp.notMem_support_iff.1 fun h => hE (by simp [hG₁, h])
    have h2 : C E = 0 := Finsupp.notMem_support_iff.1 fun h => hE (by simp [hG₁, h])
    have h3 : T E = 0 := Finsupp.notMem_support_iff.1 fun h => hE (by simp [hG₁, h])
    have h4 : (QDivisor.toRDivisor A') E = 0 :=
      Finsupp.notMem_support_iff.1 fun h => hE (by simp [hG₁, h])
    have h5 : S E = 0 := by
      rw [hSE, if_neg]
      intro h; exact hE (by simp [hG₁, h])
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h1, h2, h3,
      h4, h5]
    ring
  · obtain ⟨b, hb0, hb, -⟩ := hdata t ht
    have hB'eq : Δ + t • C + T - QDivisor.toRDivisor A' - S = b - S := by
      rw [← hb]; abel
    show 0 ≤ Δ + t • C + T - QDivisor.toRDivisor A' - S
    rw [hB'eq]
    intro E
    rw [Finsupp.sub_apply, hSE]
    by_cases hE : E ∈ F
    · rw [if_pos hE]
      have h1 := congrArg (fun D : RDivisor X => D E) hb
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      rw [hΔF E hE, hCF E hE, hA'R E hE] at h1
      have := hT0 E hE
      show (0 : ℝ) ≤ b E - 1
      linarith
    · rw [if_neg hE]
      show (0 : ℝ) ≤ b E - 0
      rw [sub_zero]
      exact hb0 E
  · intro Y' sY _ _ πY' ψ hwlc
    obtain ⟨b, hb0, hb, hlcT⟩ := hdata t ht
    have hlct : MMP.Flips.IsLogCanonical sX n K (Δ + t • C) :=
      hlcof _ (add_nonneg hΔ0 (smul_nonneg ht.1 hC₀))
        (add_le_add_right (smul_le_of_le_one_left hC₀ ht.2) _)
    haveI := hXp
    have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
      AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
    have hRLE : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (Δ + t • C + T))
        ((1 : ℝ) • (Divisor.toRDivisor K + (Δ + t • C))) := by
      obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := hTR
      refine ⟨k₀, l, r, φ', s, L, hL, ?_⟩
      have : Divisor.toRDivisor K + (Δ + t • C + T) -
          (1 : ℝ) • (Divisor.toRDivisor K + (Δ + t • C)) = T - 0 := by module
      rw [this]; exact e
    have hiff := BCHM.RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver
      (sY := sY) (πY := πY') hXq hlct hlcT one_pos hRLE ψ
    have hexp : S + QDivisor.toRDivisor A' +
        (Δ + t • C + T - QDivisor.toRDivisor A' - S) = Δ + t • C + T := by abel
    show BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' n K
      (S + QDivisor.toRDivisor A' + (Δ + t • C + T - QDivisor.toRDivisor A' - S)) ψ
    rw [hexp]
    exact hiff.1 hwlc

end Alive

/-- **Special termination** for a minimal model program with scaling contracting only components of
`⌊Δ⌋`. Suppose `SpecialFiniteness n` holds. Let `U` be a normal projective variety over `ℂ`, `X` a
variety of dimension `n` over `U`, and `(X, Δ + C)` a dlt pair with `Δ = A + B`, `A ≥ 0` big over
`U`, `B ≥ 0`, no component of `A` a component of `S = ⌊Δ⌋`, and no non-klt centre of `(X, Δ + C)`
contained in `𝐁₊(A/U)`. Let `P` be an infinite `(K + Δ)`-minimal model program over `U` with
scaling of `C`, with models `Xᵢ` and steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁`, let `τ i : Div(X) → Div(Xᵢ)` be the
transforms along it (`τ 0 = id`, `τ (i+1) = φᵢ_* ∘ τ i`), and suppose every prime divisor `E` of
`X` with `τ i E = 0` for some `i` is a component of `S`. Then there is `k` such that `φᵢ` is an
isomorphism near `Supp (τ i S)` for every `i ≥ k`. -/
@[mmp "lem_bsl_termination"]
public theorem exists_isIsoNear_transform_of_mmpWithScaling {n : ℕ} (hB : SpecialFiniteness n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hUn : Mori.IsNormalVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hXn : topologicalKrullDim X = n)
    {π : X ⟶ U} {K : Divisor X} {Δ A B C : RDivisor X} (hΔ : Δ = A + B)
    (hdlt : IsDivisoriallyLogTerminal sX (Δ + C)) (hA₀ : 0 ≤ A) (hAbig : RDivisor.IsBigOver π A)
    (hB₀ : 0 ≤ B)
    (hAS : ∀ E : Mori.PrimeDivisor X, A E ≠ 0 → DivisorWithCoeffs.roundDown Δ E = 0)
    (hBplus : ∀ Z : Set X, IsNonKltCentre sX (Δ + C) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (P : MMPWithScaling sX sU π n K Δ C) (hP : P.n = ⊤)
    (τ : ∀ i, Divisor X →+ Divisor (modelSeq X P.Y i)) (hτ₀ : τ 0 = AddMonoidHom.id _)
    (hτ : ∀ i, τ (i + 1) = (Mori.RationalMap.transformDivisor (P.φ i)).comp (τ i))
    (hexc : ∀ (E : Mori.PrimeDivisor X) (i : ℕ), τ i (Finsupp.single E 1) = 0 →
      DivisorWithCoeffs.roundDown Δ E ≠ 0) :
    ∃ k : ℕ, ∀ i, k ≤ i →
      Mori.RationalMap.IsIsoNear (P.φ i)
        ((τ i (DivisorWithCoeffs.roundDown Δ)).supp : Set (modelSeq X P.Y i)) := by
  classical
  have h0 : ((0 : ℕ) : ℕ∞) ≤ P.n := by rw [hP]; exact le_top
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hUp (P.isGrothendieckProjective 0 h0) (P.comp_eq 0 h0)
  haveI : IsNormal U := hUn.2
  have hΔ0 : 0 ≤ Δ := DivisorWithCoeffs.isEffective_iff_nonneg.1 P.isEffective_boundary
  have hC0 : 0 ≤ C := DivisorWithCoeffs.isEffective_iff_nonneg.1 P.isEffective_scaling
  have hQ : Fourfold.IsQFactorial sX := P.isQFactorial 0 h0
  have hΔdlt : IsDivisoriallyLogTerminal sX Δ :=
    BCHM.IsDivisoriallyLogTerminal.of_le hdlt hΔ0 (le_add_of_nonneg_right hC0)
      P.isLogCanonical.2.1 (hQ.isCartierCombination _)
  have hb : ∀ E : Mori.PrimeDivisor X, 0 ≤ Δ E ∧ Δ E ≤ 1 := fun E =>
    ⟨hΔ0 E, ((le_add_of_nonneg_right hC0) E).trans (P.isLogCanonical.1.2 E).2⟩
  have hSΔ := sum_single_le hb
  obtain ⟨Astar, V, B', hA0, hAq, hAπ, hV, hBt⟩ := step1 hXp hUp (P.comp_eq 0 h0) hΔ
    P.isLogCanonical hA₀ hAbig hB₀ hC0 hAS hBplus hQ
  have hexcF : ∀ (E : Mori.PrimeDivisor X) (i : ℕ), 1 ≤ i →
      Mori.RationalMap.transformDivisor (pcomp0 P hP i) (Finsupp.single E (1 : ℝ)) = 0 →
      E ∈ (DivisorWithCoeffs.roundDown Δ).support := by
    intro E i hi hz
    have hnone : Mori.RationalMap.transformPrimeDivisor (pcomp0 P hP i) E = none := by
      rcases hq : Mori.RationalMap.transformPrimeDivisor (pcomp0 P hP i) E with _ | Q
      · rfl
      · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hq] at hz
        exact absurd hz (Finsupp.single_ne_zero.2 one_ne_zero)
    have h1 : τ i (Finsupp.single E 1) = 0 := by
      rw [← transformDivisor_pcomp0_eq hUn hUp hΔdlt P hP τ hτ₀ hτ _ hi]
      exact Mori.RationalMap.transformDivisor_single_of_eq_none hnone _
    exact Finsupp.mem_support_iff.2 (hexc E i h1)
  obtain ⟨N, Yl, πl, φl, hφl, hH⟩ := exists_theoremB_data hUn hUp hΔdlt P hP hB hXn _ hSΔ hA0 hAq
    hAπ hV hBt hexcF
  exact exists_k_assembly hUn hUp hΔdlt P hP τ hτ₀ hτ _ hφl hH _ (roundDown_eq_sum_single hb)

end MMP.BCHM.SpecialFiniteness
