module
public import Mathlib
public import MMP.Attr

/-!
# Expansion of group homomorphisms in a basis of $\operatorname{Hom}_{\mathbb{Z}}(G, K)$

For an abelian group $G$, a field $K$ and a $K$-vector space $N$, let $(\ell_k)_k$ be a finite
basis of the $K$-vector space $\operatorname{Hom}_{\mathbb{Z}}(G, K)$. Every group homomorphism
$c : G \to N$ is of the form $c(g) = \sum_k \ell_k(g) n_k$ for some vectors $n_k \in N$.

## Main results

* `AddMonoidHom.exists_eq_sum_basis_smul`: for a finite basis `ℓ` of `G →+ K`, every group
  homomorphism `c : G →+ N` satisfies `c g = ∑ k, ℓ k g • n k` for some `n : ι → N`.

## Implementation notes

The statement in [ATW20] assumes $K = \mathbb{C}$ and $G$ finitely generated, whereas
`AddMonoidHom.exists_eq_sum_basis_smul` holds for any field $K$ and any abelian group $G$.
Finite dimensionality of $\operatorname{Hom}_{\mathbb{Z}}(G, K)$ is expressed by a basis
`Module.Basis ι K (G →+ K)` indexed by a finite type `ι`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*][ATW20], arXiv:2003.03659
-/

namespace MMP

/-- For a finite basis `ℓ` of `G →+ K`, the linear combination map sending a finitely supported
function `x` on `G` to the vector `(∑ g, x g * ℓ k g)_k` is surjective. -/
public theorem surjective_linearCombination_basis_eval {K G ι : Type*} [Field K]
    [AddCommGroup G] [Fintype ι] (ℓ : Module.Basis ι K (G →+ K)) :
    Function.Surjective
      (Finsupp.linearCombination K (fun (g : G) (k : ι) => ℓ k g) : (G →₀ K) →ₗ[K] (ι → K)) := by
  classical
  let L : G → (ι → K) := fun g k => ℓ k g
  let Λ : (G →₀ K) →ₗ[K] (ι → K) := Finsupp.linearCombination K L
  change Function.Surjective Λ
  rw [← LinearMap.dualMap_injective_iff]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have h1 : ∀ g, f (L g) = 0 := by
    intro g
    have := congrArg (fun F => F (Finsupp.single g 1)) hf
    simpa [Λ] using this
  have h2 : ∑ k, f (Pi.single k 1) • ℓ k = 0 := by
    ext g
    have := h1 g
    have e : L g = ∑ k, ℓ k g • (Pi.single k 1 : ι → K) := by
      ext j
      simp [L, Pi.single_apply]
    rw [e, map_sum] at this
    simpa [mul_comm] using this
  have h3 := Fintype.linearIndependent_iff.1 ℓ.linearIndependent _ h2
  apply LinearMap.pi_ext'
  intro k
  ext
  simpa using h3 k

/-- If `ℓ` is a finite basis of the `K`-vector space of group homomorphisms `G →+ K`, then every
group homomorphism `c : G →+ N` into a `K`-vector space satisfies `c g = ∑ k, ℓ k g • n k` for
suitable vectors `n : ι → N`. -/
@[mmp "lem_tzn1_log_derivations_chart_hom_expansion"]
public theorem AddMonoidHom.exists_eq_sum_basis_smul {K G N ι : Type*} [Field K]
    [AddCommGroup G] [AddCommGroup N] [Module K N] [Fintype ι] (ℓ : Module.Basis ι K (G →+ K))
    (c : G →+ N) : ∃ n : ι → N, ∀ g : G, c g = ∑ k, ℓ k g • n k := by
  classical
  let L : G → (ι → K) := fun g k => ℓ k g
  let Λ : (G →₀ K) →ₗ[K] (ι → K) := Finsupp.linearCombination K L
  let C : (G →₀ K) →ₗ[K] N := Finsupp.linearCombination K (fun g => c g)
  have hker : ∀ x, Λ x = 0 → C x = 0 := by
    intro x hx
    rw [← Module.forall_dual_apply_eq_zero_iff K (C x)]
    intro φ
    have key : ∀ g, φ (c g) = ∑ k, ℓ.repr (φ.toAddMonoidHom.comp c) k * ℓ k g := by
      intro g
      have := congrArg (fun f => f g) (ℓ.sum_repr (φ.toAddMonoidHom.comp c))
      simp only [AddMonoidHom.finset_sum_apply, AddMonoidHom.smul_apply] at this
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, smul_eq_mul] at this
      exact this.symm
    have hx' : ∀ k, ∑ g ∈ x.support, x g * ℓ k g = 0 := by
      intro k
      have := congrFun hx k
      simpa [Λ, L, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using this
    simp only [C, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul,
      key]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hx' k
    calc _ = ℓ.repr (φ.toAddMonoidHom.comp c) k * ∑ g ∈ x.support, x g * ℓ k g := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => by ring
      _ = 0 := by rw [this, mul_zero]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Λ
    (LinearMap.range_eq_top.2 (surjective_linearCombination_basis_eval ℓ))
  have hfac : ∀ x, C (s (Λ x)) = C x := by
    intro x
    have : Λ (s (Λ x) - x) = 0 := by
      rw [map_sub]; have := congrArg (fun F => F (Λ x)) hs; simp at this; simp [this]
    have := hker _ this
    rw [map_sub, sub_eq_zero] at this
    exact this
  refine ⟨fun k => C (s (Pi.single k 1)), fun g => ?_⟩
  have e : L g = ∑ k, ℓ k g • (Pi.single k 1 : ι → K) := by
    ext j
    simp [L, Pi.single_apply]
  have : c g = C (s (Λ (Finsupp.single g 1))) := by
    rw [hfac]; simp [C]
  rw [this]
  have hΛ : Λ (Finsupp.single g 1) = L g := by simp [Λ]
  rw [hΛ, e]
  simp [map_sum, map_smul]

end MMP
