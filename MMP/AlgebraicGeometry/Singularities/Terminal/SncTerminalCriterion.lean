module
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# A criterion for terminal snc pairs

Let $X$ be a smooth variety and $\Psi = \sum_j b_j P_j \geq 0$ an $\mathbb{R}$-divisor supported
on an snc divisor $\sum_j P_j$, with every $b_j < 1$ and $b_i + b_j < 1$ whenever $i \neq j$ and
$P_i \cap P_j \neq \emptyset$. Then $(X, \Psi)$ is a terminal log pair.

Since $X$ is smooth, $K_X + \Psi$ is $\mathbb{R}$-Cartier. For an exceptional divisor $E$ over $X$
with centre $Z$, `Flips.exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor` writes the log
discrepancy $a(E, X, \Psi)$ as $l + \sum_j n_j (1 - b_j)$ for natural numbers $l$ and $n_j$ with
$n_j \geq 1$ exactly when $Z \subseteq P_j$, and
$\operatorname{codim} Z \leq l + \#\{j : Z \subseteq P_j\}$; a case distinction on the number of
components through $Z$ shows that $a(E, X, \Psi) > 1$.

## Main results

* `BCHM.isTerminalPair_of_isSNCDivisor`: a smooth variety with an effective `ℝ`-divisor supported
  on an snc divisor, all of whose coefficients are `< 1` and in which the coefficients of any two
  distinct intersecting components sum to `< 1`, is a terminal log pair.

## Implementation notes

The snc divisor $\sum_j P_j$ is a `Divisor` `S` with `Flips.IsSNCDivisor`, whose components are the
members of `S.support`, and $\Psi$ is an effective `RDivisor` `Ψ` supported on `S`, so that $b_j$
is `Ψ.coeff P` for $P = P_j$; components of `S` with coefficient zero are allowed. The base field
`k` is any perfect field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- If `d + c = n` and `d + 2 ≤ n` in `WithBot ℕ∞`, then `2 ≤ c`. -/
private theorem two_le_of_add_eq {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n)
    (h2 : d + 2 ≤ n) : 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + c = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_add, top_add]
      rw [this] at h
      exact ENat.top_ne_natCast n (WithBot.coe_injective h)
    | coe d =>
      induction c using ENat.recTopCoe with
      | top => exact le_top
      | coe c =>
        have h' : d + c = n := by exact_mod_cast h
        have h2' : d + 2 ≤ n := by
          rw [show ((d : ℕ∞) : WithBot ℕ∞) + 2 = (((d + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) from rfl,
            show (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe,
            Nat.cast_le] at h2
          exact h2
        exact_mod_cast (show 2 ≤ c by omega)

/-- The centre of an exceptional divisor over a variety has codimension at least two. -/
private theorem two_le_codimension_center {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) {E : MMP.Flips.ProperDivisorOver k sX}
    (hE : E.IsExceptional) : 2 ≤ codimension E.center := by
  unfold MMP.Flips.ProperDivisorOver.IsExceptional at hE
  rw [E.center_eq_toDivisorOver_center, E.toDivisorOver.center_eq_closure_genericPoint, hn]
    at hE
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX
    (E.f E.E.genericPoint)
  rw [hn] at h
  rw [E.center_eq_toDivisorOver_center, MMP.Positivity.DivisorOver.codimension_center]
  exact two_le_of_add_eq h hE

/-- The sum of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_add {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : MMP.Flips.IsCartierCombination D)
    (h' : MMP.Flips.IsCartierCombination D') : MMP.Flips.IsCartierCombination (D + D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add]

/-- On a smooth scheme every `ℝ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_forall_isCartier {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (hcart : ∀ D : Divisor X, D.IsCartier)
    (D : RDivisor X) : MMP.Flips.IsCartierCombination D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | add D D' h h' => exact isCartierCombination_add h h'
  | single P r =>
    refine ⟨1, fun _ => r, fun _ => Finsupp.single P 1,
      fun _ => hcart _, ?_⟩
    ext Q
    simp only [← MMP.Flips.toRDivisor_eq_mapCoeffs, Fin.sum_univ_one,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    by_cases hQ : P = Q
    · subst hQ
      simp [DivisorWithCoeffs.coeff]
    · simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hQ]

/-- **A criterion for terminal snc pairs.** Let `X` be a smooth variety over a perfect field `k`,
`S` an snc divisor on `X` and `Ψ ≥ 0` an `ℝ`-divisor supported on `S`. If every component `P` of
`S` has `Ψ.coeff P < 1` and any two distinct intersecting components `P, Q` of `S` have
`Ψ.coeff P + Ψ.coeff Q < 1`, then `(X, Ψ)` is a terminal log pair. -/
@[mmp "lem_bsl_snc_terminal"]
public theorem isTerminalPair_of_isSNCDivisor {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hY : Mori.IsVariety k sX)
    (hsm : IsSmoothScheme sX) {S : Divisor X} (hS : MMP.Flips.IsSNCDivisor sX S)
    {Ψ : RDivisor X} (hΨ : Ψ.IsEffective) (hΨS : ∀ P, Ψ.coeff P ≠ 0 → P ∈ S.support)
    (hΨ1 : ∀ P ∈ S.support, Ψ.coeff P < 1)
    (hΨ2 : ∀ P ∈ S.support, ∀ Q ∈ S.support, P ≠ Q →
      ((P.support : Set X) ∩ Q.support).Nonempty → Ψ.coeff P + Ψ.coeff Q < 1) :
    IsTerminalPair sX Ψ := by
  classical
  have hX : IsNormalVariety k sX := ⟨hY, ‹IsNormal X›⟩
  have : AlgebraicGeometry.IsVariety k sX := hY
  have : Smooth sX := MMP.Mori.IsSmoothScheme.smooth hsm
  have : IsSmoothVariety k sX := ⟨⟩
  obtain ⟨hcart, -, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, topologicalKrullDim X = n := by
    have h1 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
    induction hd : topologicalKrullDim X using WithBot.recBotCoe with
    | bot =>
      exact ((Order.krullDim_eq_bot_iff.mp hd).false
        (TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint X))).elim
    | coe d =>
      lift d to ℕ using fun h => h1 (by rw [hd, h]; rfl)
      exact ⟨d, rfl⟩
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme sX hsm hn₀
  refine ⟨⟨hX, hΨ, n₀, K₀, hK₀, isCartierCombination_of_forall_isCartier hcart _⟩, ?_⟩
  intro n K E hE b hb
  have hcodim := two_le_codimension_center hn₀ hE
  obtain ⟨l, m, rfl, -, hm, hc, -⟩ :=
    MMP.Flips.exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sX hY hsm hS hΨS E hb
  set T := S.support.filter fun P => (E.center : Set X) ⊆ P.support
  have hTS : T ⊆ S.support := Finset.filter_subset _ _
  have hpos : ∀ P ∈ S.support, 0 < 1 - Ψ.coeff P := fun P hP => sub_pos.2 (hΨ1 P hP)
  have key : ∀ U ⊆ T, (l : ℝ) + ∑ P ∈ U, (1 - Ψ.coeff P) ≤
      l + ∑ P ∈ S.support, (m P : ℝ) * (1 - Ψ.coeff P) := fun U hU => by
    refine add_le_add_right ?_ _
    have hm1 : ∀ P ∈ U, (1 : ℝ) ≤ m P := fun P hP => by
      have h0 : m P ≠ 0 := (hm P (hTS (hU hP))).not.mpr
        (not_not.mpr (Finset.mem_filter.1 (hU hP)).2)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    refine le_trans (Finset.sum_le_sum fun P hP =>
      le_mul_of_one_le_left (hpos P (hTS (hU hP))).le (hm1 P hP)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (hU.trans hTS) fun P hP _ =>
      mul_nonneg (Nat.cast_nonneg _) (hpos P hP).le
  have h2 : 2 ≤ l + T.card := by exact_mod_cast hcodim.trans hc
  obtain h | h | h : T.card = 0 ∨ T.card = 1 ∨ 2 ≤ T.card := by omega
  · have := key ∅ (Finset.empty_subset _)
    simp only [Finset.sum_empty, add_zero] at this
    have : (2 : ℝ) ≤ l := by exact_mod_cast (h ▸ h2 : 2 ≤ l + 0)
    linarith
  · obtain ⟨P, hTP⟩ := Finset.card_eq_one.1 h
    have hPT : P ∈ T := hTP ▸ Finset.mem_singleton_self P
    have hbP := key {P} (hTP ▸ subset_rfl)
    rw [Finset.sum_singleton] at hbP
    have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by rw [h] at h2; omega)
    linarith [hpos P (hTS hPT)]
  · obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.1 h
    obtain ⟨hPS, hWP⟩ := Finset.mem_filter.1 hP
    obtain ⟨hQS, hWQ⟩ := Finset.mem_filter.1 hQ
    obtain ⟨x, hx⟩ := E.center.isIrreducible.nonempty
    have := key {P, Q} (Finset.insert_subset hP (Finset.singleton_subset_iff.2 hQ))
    rw [Finset.sum_pair hPQ] at this
    linarith [hΨ2 P hPS Q hQS hPQ ⟨x, hWP hx, hWQ hx⟩, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

end MMP.BCHM
