module
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMember
public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
public import MMP.AlgebraicGeometry.Divisor.VeryAmpleSections

/-!
# Very general members avoiding given prime divisors

Let $X$ be a normal variety over an algebraically closed field $k$, let $A_0$ be a ℚ-divisor on
$X$, and let $P$ be a countable (for instance finite) set of prime divisors of $X$. The set of
ℚ-divisors $\frac{1}{m} A'$, with $m ≥ 2$ and $A'$ an effective divisor none of whose components
lies in $P$, contains a very general member of the class of $A_0$ in the sense of
`ContainsVeryGeneralMember`.

For $m ≥ 2$ such that $H = m A_0$ is a very ample Cartier divisor, the sheaf $\mathcal{O}_X(H)$ is
globally generated, so for each $Q ∈ P$ some global section of $\mathcal{O}_X(H)$ does not vanish
at the generic point of $Q$. Hence the sections whose divisor of zeros contains $Q$ form a proper
linear subspace $V_Q$ of $H^0(X, \mathcal{O}_X(H))$, and $\mathbb{P}(V_Q)$ is a proper closed
subset of the linear system $|H| = \mathbb{P}(H^0(X, \mathcal{O}_X(H)))$. The divisor of zeros
$A'$ of a section representing a closed point of $|H|$ outside every $\mathbb{P}(V_Q)$ with $Q ∈ P$
has no component in $P$.

## Main results

* `containsVeryGeneralMember_forall_coeff_eq_zero`: the set of ℚ-divisors $\frac{1}{m} A'$ with
  $m ≥ 2$ and $A'$ an effective divisor having no component in $P$ contains a very general member
  of the class of $A_0$.

## Implementation notes

`containsVeryGeneralMember_forall_coeff_eq_zero` assumes neither that $X$ is projective, nor that
$A_0$ is ample or ℚ-Cartier, nor that $P$ is finite. `ContainsVeryGeneralMember` only concerns the
integers $m ≥ 2$ for which $m A_0$ is a very ample Cartier divisor, and takes the
finite-dimensionality of $H^0(X, \mathcal{O}_X(m A_0))$ as a hypothesis; ampleness of $A_0$ would
serve only to guarantee that such an $m$ exists. Since a very general set is the complement of
countably many proper closed subsets, $P$ may be any countable set. That no member of $P$ is a
component of $A'$ is expressed by the vanishing of the coefficient `A'.coeff Q` for every $Q ∈ P$.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- For a proper subspace `B` of a vector space `W`, there is a linear functional on `W` which
vanishes on `B` but not on all of `W`. -/
theorem exists_dual_apply_ne_zero_of_ne_top {k : Type*} [Field k] {W : Type*} [AddCommGroup W]
    [Module k W] (B : Submodule k W) (hB : B ≠ ⊤) :
    ∃ (φ : Module.Dual k W) (w : W), φ w ≠ 0 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ B := by
    by_contra h
    push Not at h
    exact hB (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨φ, hφw, hφB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := B) (x := w) hw
    inferInstance
  refine ⟨φ, w, hφw, fun v hv => ?_⟩
  have : φ v ∈ B.map φ := ⟨v, hv, rfl⟩
  rwa [hφB, Submodule.mem_bot] at this

/-- For countably many proper subspaces `B i` of $W$, a very general closed point of
$\mathbb{P}(W)$ is represented by a vector lying in no `B i`. -/
private theorem isVeryGeneral_forall_notMem_submodule {k : Type u} [Field k] [IsAlgClosed k]
    {W : Type u} [AddCommGroup W] [Module k W] [Module.Finite k W] {ι : Type*} [Countable ι]
    [Nonempty ι] (B : ι → Submodule k W) (hB : ∀ i, B i ≠ ⊤) :
    MMP.IsVeryGeneral {p : projectiveSpaceOfModule k (Module.Dual k W) |
      ∀ _ : IsClosed {p}, ∀ (σ : W) (hσ : σ ≠ 0),
        Projectivization.mapEquiv (Module.evalEquiv k W).symm
            ((ProjectiveSpaceOfModule.closedPointsEquivDual k _).symm ⟨p, ‹_›⟩) =
          Projectivization.mk k σ hσ → ∀ i, σ ∉ B i} := by
  classical
  choose φ w hφw hφB using fun i => exists_dual_apply_ne_zero_of_ne_top (B i) (hB i)
  have hevne : ∀ w : W, w ≠ 0 → Module.Dual.eval k W w ≠ 0 := fun w hw h0 =>
    hw ((Module.evalEquiv k W).injective (by simpa using h0))
  have hmem : ∀ (i : ι) (v : W) (hv : v ≠ 0),
      ProjectiveSpaceOfModule.linearFunctionalPoint k (Module.Dual k W)
          (Module.Dual.eval k W v) (hevne v hv) ∈
        ProjectiveSpaceOfModule.linearSubspace k (Module.Dual k W) (k ∙ φ i) ↔ φ i v = 0 := by
    intro i v hv
    rw [ProjectiveSpaceOfModule.mem_linearSubspace_linearFunctionalPoint_iff,
      Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    rfl
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine ⟨fun n => ProjectiveSpaceOfModule.linearSubspace k (Module.Dual k W) (k ∙ φ (e n)),
    fun n => ⟨ProjectiveSpaceOfModule.isClosed_linearSubspace k _ _, fun h => ?_⟩, ?_⟩
  · have hw0 : w (e n) ≠ 0 := fun h0 => hφw (e n) (by rw [h0]; simp)
    have := (hmem (e n) _ hw0).1 (Set.eq_univ_iff_forall.1 h _)
    exact hφw _ this
  · rintro p ⟨hp, hpU⟩ hpc σ hσ hσp i hσB
    apply hpU
    obtain ⟨n, hn⟩ := he i
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    set q := (ProjectiveSpaceOfModule.closedPointsEquivDual k (Module.Dual k W)).symm ⟨p, hp⟩
      with hq
    have hσe : Module.evalEquiv k W σ ≠ 0 := fun h =>
      hσ ((Module.evalEquiv k W).map_eq_zero_iff.mp h)
    have hq' : q = Projectivization.mk k (Module.evalEquiv k W σ) hσe := by
      apply (Projectivization.mapEquiv (Module.evalEquiv k W).symm).injective
      rw [hσp, Projectivization.mapEquiv_mk]
      exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by
        simp only [one_smul]
        exact ((Module.evalEquiv k W).symm_apply_apply σ)⟩
    have hpq : p = ProjectiveSpaceOfModule.linearFunctionalPoint k (Module.Dual k W)
        (Module.Dual.eval k W σ) (hevne σ hσ) := by
      have h1 : (ProjectiveSpaceOfModule.closedPointsEquivDual k (Module.Dual k W) q :
          projectiveSpaceOfModule k (Module.Dual k W)) = p := by
        rw [hq]; simp
      rw [← h1, hq']
      exact ProjectiveSpaceOfModule.closedPointOfDual_mk k _ _ hσe
    change p ∈ ProjectiveSpaceOfModule.linearSubspace k (Module.Dual k W) (k ∙ φ (e n))
    rw [hpq, hn]
    exact (hmem i σ hσ).2 (hφB i σ hσB)

/-- **Very general members avoiding given prime divisors.** On a normal variety $X$ over an
algebraically closed field, let $A_0$ be a ℚ-divisor and $P$ a countable set of prime divisors (for
instance finitely many). Then the set of ℚ-divisors $\frac{1}{m} A'$ with $m ≥ 2$ and $A'$ an
effective divisor having no component in $P$ contains a very general member of the class
of $A_0$. -/
@[mmp "lem_bnv_member_avoids"]
public theorem containsVeryGeneralMember_forall_coeff_eq_zero {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [IsIntegral X] (A₀ : QDivisor X)
    {P : Set (Mori.PrimeDivisor X)} (hP : P.Countable) :
    ContainsVeryGeneralMember sX A₀
      {A : QDivisor X | ∃ m : ℕ, 2 ≤ m ∧ ∃ A' : Divisor X,
        A = (m : ℚ)⁻¹ • Divisor.toQDivisor A' ∧ 0 ≤ A' ∧ ∀ Q ∈ P, A'.coeff Q = 0} := by
  intro m hm H hH hC hV hfin
  haveI := hC.isInvertibleModule_divisorialSheaf
  letI : X.Over (Spec (.of k)) := ⟨sX⟩
  letI : Module k (H.divisorialSubmodule ⊤) := Module.compHom _ (scalarsToGlobalSections k sX)
  obtain ⟨N, s, hs⟩ := hV.exists_sections_cover
  have hgen : ∀ x : X, ∃ σ : H.divisorialSubmodule ⊤,
      x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X H.divisorialSheaf σ := fun x =>
    (hs x).elim fun j hj => ⟨s j, (Stacks.NonvanishingOpen.mem_nonvanishingOpen X _ _ _).2 hj⟩
  have hvan : ∀ x : X, ∃ B : Submodule k (H.divisorialSubmodule ⊤), ∀ σ : H.divisorialSubmodule ⊤,
      σ ∈ B ↔ x ∉ Stacks.Ample.nonvanishingLocus H.divisorialSheaf σ := fun x =>
    ⟨{ carrier := {σ | x ∉ Stacks.Ample.nonvanishingLocus H.divisorialSheaf σ}
       add_mem' := fun {a b} ha hb h =>
         (Stacks.Ample.nonvanishingLocus_add_subset H.divisorialSheaf a b h).elim ha hb
       zero_mem' := fun h => by
         have h' : x ∈ Stacks.Ample.nonvanishingLocus H.divisorialSheaf
             (0 : Γ(H.divisorialSheaf, ⊤)) := h
         rw [Stacks.Ample.nonvanishingLocus_zero] at h'
         exact h'
       smul_mem' := fun c σ hσ h =>
         hσ (Stacks.Ample.nonvanishingLocus_smul_subset H.divisorialSheaf
           (scalarsToGlobalSections k sX c) σ h) }, fun σ => Iff.rfl⟩
  choose Bx hBx using hvan
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨σ₀, hσ₀⟩ := hgen x₀
  have hσ₀0 : σ₀ ≠ 0 := fun h0 => by
    have h' : x₀ ∈ Stacks.Ample.nonvanishingLocus H.divisorialSheaf
        (0 : Γ(H.divisorialSheaf, ⊤)) :=
      h0 ▸ (Stacks.NonvanishingOpen.mem_nonvanishingOpen X _ _ _).1 hσ₀
    rw [Stacks.Ample.nonvanishingLocus_zero] at h'
    exact h'
  have hBne : ∀ x : X, Bx x ≠ ⊤ := fun x hx => by
    obtain ⟨σ, hσ⟩ := hgen x
    exact (hBx x σ).1 (hx ▸ Submodule.mem_top)
      ((Stacks.NonvanishingOpen.mem_nonvanishingOpen X _ _ _).1 hσ)
  haveI : Countable P := hP.to_subtype
  let B : Option P → Submodule k (H.divisorialSubmodule ⊤) := fun o =>
    o.elim ⊥ fun Q => Bx Q.1.genericPoint
  have hB : ∀ i, B i ≠ ⊤ := by
    rintro (_ | Q) h
    · have h' : σ₀ ∈ B none := by rw [h]; exact Submodule.mem_top
      exact hσ₀0 ((Submodule.mem_bot k).1 h')
    · exact hBne _ h
  obtain ⟨Z, hZ, hsub⟩ := isVeryGeneral_forall_notMem_submodule (k := k) B hB
  refine ⟨Z, hZ, fun p hp hpc σ hσ hσp => ?_⟩
  have hσB := hsub hp hpc σ hσ hσp
  refine ⟨m, hm, H.zeroDivisor σ hσ, rfl, Divisor.zeroDivisor_nonneg H σ hσ, fun Q hQ => ?_⟩
  exact coeff_zeroDivisor_eq_zero_of_notMem H hC σ hσ Q
    (notMem_supportSet_zeroScheme_of_mem_nonvanishingOpen H.divisorialSheaf σ
      ((Stacks.NonvanishingOpen.mem_nonvanishingOpen X _ _ _).2
        (not_not.1 fun h => hσB (some ⟨Q, hQ⟩) ((hBx _ σ).2 h))))

end MMP.BCHM
