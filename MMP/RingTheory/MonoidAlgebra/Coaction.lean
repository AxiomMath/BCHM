module
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit

/-!
# The coaction of a monoid algebra

Let $N$ be a lattice with dual lattice $M$, and let $S \subseteq M$ be a submonoid. The
comultiplication $\mathbb{C}[M] \to \mathbb{C}[M] \otimes_{\mathbb{C}} \mathbb{C}[M]$,
$\chi^m \mapsto \chi^m \otimes \chi^m$, maps the subalgebra $\mathbb{C}[S]$ into
$\mathbb{C}[M] \otimes_{\mathbb{C}} \mathbb{C}[S]$, giving a $\mathbb{C}$-algebra homomorphism
$\mu_S^\# : \mathbb{C}[S] \to \mathbb{C}[M] \otimes_{\mathbb{C}} \mathbb{C}[S]$,
$\chi^s \mapsto \chi^s \otimes \chi^s$. The *coaction* of $S$ is the induced morphism of schemes
$\mu_S : T_N \times_{\mathbb{C}} \mathrm{Spec}\,\mathbb{C}[S] \to \mathrm{Spec}\,\mathbb{C}[S]$,
where $T_N = \mathrm{Spec}\,\mathbb{C}[M]$ is the torus.

## Main definitions

* `coaction`: for a commutative ring $k$, an additive commutative monoid $M$ and an
  additive submonoid $S \subseteq M$, the morphism
  $\mathrm{Spec}\,k[M] \times_{\mathrm{Spec}\,k} \mathrm{Spec}\,k[S] \to \mathrm{Spec}\,k[S]$
  induced by $\chi^s \mapsto \chi^s \otimes \chi^s$.

## Implementation notes

The definition is stated for an arbitrary commutative coefficient ring $k$ and an arbitrary
additive commutative monoid $M$; the coaction of a submonoid of the dual lattice of $N$ is the
case $k = \mathbb{C}$, $M = \operatorname{Hom}_{\mathbb{Z}}(N, \mathbb{Z})$. The product over $k$
is the pullback of the structure morphisms $\operatorname{Spec} k[M] \to \operatorname{Spec} k$
and $\operatorname{Spec} k[S] \to \operatorname{Spec} k$, identified with
$\operatorname{Spec}(k[M] \otimes_k k[S])$ by `AlgebraicGeometry.pullbackSpecIso`.

The homomorphism $\mu_S^\#$ is the comultiplication `Bialgebra.comulAlgHom` of the monoid
algebra $k[M]$, restricted to $k[S]$ and corestricted along the inclusion
$k[M] \otimes_k k[S] \to k[M] \otimes_k k[M]$, which is injective because $k[M]$ is a free, hence
flat, $k$-module; the corestriction is possible because the comultiplication sends the spanning
characters $\chi^s$, $s \in S$, to $\chi^s \otimes \chi^s$.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

open TensorProduct AlgebraicGeometry CategoryTheory Limits

@[expose] public section

namespace MMP

universe u

/-- The coaction `μ_S : Spec k[M] ×_{Spec k} Spec k[S] → Spec k[S]` of an additive submonoid
`S ⊆ M`: the morphism of schemes induced by the `k`-algebra homomorphism
`μ_S^# : k[S] → k[M] ⊗[k] k[S]`, `χ^s ↦ χ^s ⊗ χ^s`. For `k = ℂ` and `M` the dual lattice of a
lattice `N`, it is the coaction of the torus `T_N = Spec ℂ[M]` on `Spec ℂ[S]`. -/
@[mmp "def_tsr_res2_coaction"]
public noncomputable def coaction (k : Type u) [CommRing k] {M : Type u} [AddCommMonoid M]
    (S : AddSubmonoid M) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) ⟶
      Spec (.of (supportedSubalgebra k S)) :=
  let j : AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S →ₐ[k]
      AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k M :=
    Algebra.TensorProduct.map (AlgHom.id k _) (supportedSubalgebra k S).val
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (supportedSubalgebra k S).val.toLinearMap Subtype.val_injective
  have hrange : ∀ x : supportedSubalgebra k S,
      Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) x ∈ j.range := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ AddMonoidAlgebra.supported k k (S : Set M) := hx
    rw [AddMonoidAlgebra.supported_eq_span_single] at hx'
    change Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) x ∈ j.range
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      have hmS : AddMonoidAlgebra.single m (1 : k) ∈ supportedSubalgebra k S := by
        show _ ∈ AddMonoidAlgebra.supported k k (S : Set M)
        rw [AddMonoidAlgebra.supported_eq_span_single]
        exact Submodule.subset_span ⟨m, hm, rfl⟩
      refine ⟨AddMonoidAlgebra.single m 1 ⊗ₜ ⟨_, hmS⟩, ?_⟩
      simp [j, Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single]
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul r y _ hy => simpa using Subalgebra.smul_mem _ hy r
  let μ : supportedSubalgebra k S →ₐ[k] AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
      (((Bialgebra.comulAlgHom k (AddMonoidAlgebra k M)).comp
        (supportedSubalgebra k S).val).codRestrict j.range hrange)
  (pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S)).hom ≫
    Spec.map (CommRingCat.ofHom μ.toRingHom)

end MMP

end
