module
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.ExposedFace
public import MMP.Analysis.Convex.Fan.OrderFunction

/-!
# The linearity subdivision of a cone

Let $N$ be a lattice with dual lattice $M$, let $N_{\mathbb{R}} = \mathbb{R} \otimes N$ and
$M_{\mathbb{R}} = \mathbb{R} \otimes M$, and write $\langle \cdot, \cdot \rangle$ for the pairing
between them. Let $\sigma \subseteq N_{\mathbb{R}}$ be a cone and let $A \subseteq M$ be a finite
nonempty set, with order function $\psi_A(u) = \min_{a \in A} \langle a, u \rangle$. For $a \in A$
the *linearity cone* $\sigma_a = \{u \in \sigma : \langle a, u \rangle = \psi_A(u)\}$ is the part
of $\sigma$ on which $\psi_A$ agrees with the linear function $\langle a, \cdot \rangle$; it is
again a cone, since $\psi_A$ is concave and positively homogeneous. The *linearity subdivision* of
$\sigma$ for $A$ is the set of faces $\sigma_a \cap w^\perp$ of the cones $\sigma_a$, where
$a \in A$, $w \in M_{\mathbb{R}}$ satisfies $\langle w, u \rangle \ge 0$ for all $u \in \sigma_a$,
and $w^\perp = \{u \in N_{\mathbb{R}} : \langle w, u \rangle = 0\}$.

## Main definitions

* `linearitySubdivision 𝕜 p σ A hA`: for a commutative semiring `R`, `R`-modules `M` and `N`, a
  linearly ordered commutative semiring `𝕜` which is an `R`-algebra, a pairing
  `p : M →ₗ[R] N →ₗ[R] R`, a pointed cone `σ : PointedCone 𝕜 (𝕜 ⊗[R] N)` and a finite set
  `A : Finset M` with `hA : A.Nonempty`, the set of pointed cones which are faces
  (`PointedCone.IsExposedFaceOf p`) of a linearity cone $\sigma_a$, $a \in A$.

## Implementation notes

For `a ∈ A` the linearity cone $\sigma_a$ is described by its underlying set
`{u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u}`: a member of
`linearitySubdivision 𝕜 p σ A hA` is a pointed cone `τ` which, for some `a ∈ A`, is a face of a
pointed cone whose underlying set is that set. Since $\sigma_a$ is a pointed cone for every
$a \in A$ ($\psi_A$ is superadditive and commutes with multiplication by nonnegative scalars, and
$\psi_A \le \langle a, \cdot \rangle$), and a pointed cone is determined by its underlying set,
this is exactly the set of faces of the $\sigma_a$. Faces are those of
`PointedCone.IsExposedFaceOf p`, that is $\sigma_a \cap w^\perp$ for $w$ in the dual cone of
$\sigma_a$.

No hypothesis that $A$ lies in the monoid $\sigma^\vee \cap M$ of lattice points of the dual cone
$\sigma^\vee$ (`toricMonoid`) is imposed, since the definition does not need it. The linearity
subdivision of [KKMS73] is `linearitySubdivision ℝ LinearMap.id σ A hA` for a lattice `N`,
`M = Module.Dual ℤ N` and `A ⊆ toricMonoid ℝ LinearMap.id σ`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

@[expose] public section

namespace MMP

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Let `R` be a commutative semiring, let `M` and `N` be `R`-modules, let `𝕜` be a linearly
ordered commutative semiring which is an `R`-algebra, let `p : M →ₗ[R] N →ₗ[R] R` be a pairing,
write `⟨·, ·⟩` for its `𝕜`-bilinear extension `pairingBaseChange 𝕜 p`, and let `σ` be a pointed
cone in `𝕜 ⊗[R] N`. For a finite set `A : Finset M` with `hA : A.Nonempty`, write `ψ_A` for
`orderFunction 𝕜 p A hA`, so that `ψ_A u = min_{a ∈ A} ⟨1 ⊗ₜ a, u⟩`. The *linearity subdivision* of
`σ` for `A` consists of the pointed cones `τ` such that, for some `a ∈ A`, `τ` is an exposed face
(`PointedCone.IsExposedFaceOf p`) of a pointed cone `σ_a` whose underlying set is
`{u | u ∈ σ ∧ ⟨1 ⊗ₜ a, u⟩ = ψ_A u}`, that is, `τ = σ_a ∩ {u | ⟨w, u⟩ = 0}` for some `w` in
`𝕜 ⊗[R] M` with `0 ≤ ⟨w, u⟩` for all `u ∈ σ_a`. -/
@[mmp "def_tsr_linearity_subdivision"]
public def linearitySubdivision (𝕜 : Type*) [CommSemiring 𝕜] [LinearOrder 𝕜]
    [IsOrderedRing 𝕜] [Algebra R 𝕜] (p : M →ₗ[R] N →ₗ[R] R)
    (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (A : Finset M) (hA : A.Nonempty) :
    Set (_root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) :=
  {τ | ∃ a ∈ A, ∃ σa : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N),
    (σa : Set (𝕜 ⊗[R] N)) =
        {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] a) u = orderFunction 𝕜 p A hA u} ∧
      PointedCone.IsExposedFaceOf p τ σa}

end MMP

end
