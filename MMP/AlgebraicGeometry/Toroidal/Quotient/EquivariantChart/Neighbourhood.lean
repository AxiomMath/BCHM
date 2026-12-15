module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.Defs
public import MMP.AlgebraicGeometry.Toric.FaceOfPoint
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction

/-!
# Equivariant chart neighbourhoods

Let `k` be a field, let `(B, D_B)` be an SNC base over `k`, let `f : S → B` be a log smooth
morphism with boundary `D_S`, let a group `H` act on the log scheme `(S, D_S, f)` over `B`
(`IsLogAction`), and let `w ∈ S` be a closed point fixed by `H`. An *equivariant chart
neighbourhood* of `w` consists of an integral affine scheme `S̃` with an action of `H`, an
`H`-equivariant étale morphism `ξ : S̃ → S`, a closed point `w̃ ∈ S̃` fixed by `H` with
`ξ(w̃) = w`, such that `S̃` and `ξ` are the source and étale map of a toroidal chart of
`(S, D_S, f)` at `w` (`ToroidalChartOverBase`), which also consists of a base chart
`(V, u_1, …, u_r)` at `f(w)` with `V` affine, a toric monoid `Q` with a homomorphism `θ : ℕ^r → Q`,
an integer `m ≥ 0`, and an étale morphism `ψ₀ : S̃ → M` to the model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`.

The *data associated* with an equivariant chart neighbourhood are: the pullbacks
`ρ_h : 𝒪(S̃) → 𝒪(S̃)` along `x ↦ h · x`; the functions `χ^q = ψ₀^* χ^q` (`q ∈ Q`) and
`z_j = ψ₀^* z_j` on `S̃`; the point `m₀ = ψ₀(w̃)`, its image `a ∈ 𝔸_Q` and the face `F = F_a`
(`faceOfPoint`); the henselization `R = 𝒪^h_{S̃,w̃}` with maximal ideal `𝔪_R`, the ideal
`𝔡 = 𝓘_{ξ⁻¹(D_S)} R` and the sum `𝔞 ⊆ 𝔪_R` of its minimal primes (`IdealSheafData.branches`;
`𝔞 = 0` if there are none); the cotangent space `E = 𝔪_R / 𝔪_R²`; the image `K̄ ⊆ E` of `𝔞`; and
the subspace `K' ⊆ E` spanned by the classes of the `χ^q`, `q ∈ Q \ F`.

## Main definitions

* `EquivariantChartNeighborhood G sB DB f DS w`: the type of equivariant chart neighbourhoods of
  the `k`-point `w` of `S`, for the action of the monoid `k`-scheme `G` on `S`.

## Implementation notes

* The acting group is an arbitrary monoid object `G` of `k`-schemes, as in `IsLogAction`; a
  finite diagonalizable group `H = Spec k[N]`, with `N = X(H)` a finite abelian group, is the case
  `G = (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))`. Actions are
  `CategoryTheory.ModObj` structures over `Spec k`, and equivariance of `ξ` is
  `CategoryTheory.IsModHom` for `ξ` viewed as a morphism over `Spec k`.
* Closed points are `k`-points `𝟙_ ⟶ S`. A `k`-point `w̃` is fixed by `G` when the orbit map
  `G → S̃, g ↦ g · w̃` is the constant map at `w̃`. The point `w` of the toroidal chart is the
  image of the closed point of `Spec k` under `w`.
* The structure extends `ToroidalChartOverBase`: the scheme `S̃` is the source `U` of the chart
  and `ξ` is its étale map `φ`, so `ψ₀` is the chart's field `ψ`. The condition `w ∈ ξ(S̃)` of
  the chart is implied by the point `w̃` over `w`.
* That `(S, D_S, f)` is log smooth, that the action is an action on the log `B`-scheme
  (`IsLogAction`), that `w` is fixed and that `(B, D_B)` is an SNC base are not fields of
  `EquivariantChartNeighborhood`.
* The associated data are determined by the structure and are written directly in terms of it.
  For a `k`-point `h : 𝟙_ ⟶ G`, `ρ_h` is `appTop` of `(lift (toUnit _ ≫ h) (𝟙 _) ≫ smul).left`.
  The functions `χ^q` and `z_j` are `ψ.appTop` of the pullback of
  `(Scheme.ΓSpecIso _).inv (AddMonoidAlgebra.of' k Q q)` along the projection `M → 𝔸_Q` and of
  `AlgebraicGeometry.AffineSpace.coord`. The point `a` is the image of the closed point under
  `w̃ ≫ ψ` followed by the projection to `𝔸_Q`, and `F = faceOfPoint k Q a`. The henselization
  is an algebra `R` over the stalk at `w̃` with `IsLocalRing.IsHenselization`, since it is
  characterized by a universal property;
  `𝔞 = sSup (IdealSheafData.branches (DS.comap φ) w̃ R)` (which is `⊥` when there are no
  branches), `E = IsLocalRing.CotangentSpace R`, `K̄` is the image of `𝔞` under
  `IsLocalRing.toCotangent`, and `K'` the span of the classes of the `χ^q`, `q ∉ F`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

/-- An *equivariant chart neighbourhood* of a `k`-point `w` of `S`, for an action of the monoid
`k`-scheme `G` on the `B`-scheme `(S, D_S, f)`: a toroidal chart `(V, u, Q, θ, m, ξ, ψ₀)` of
`(S, D_S, f)` at `w` with `V` affine, whose source `S̃` is an integral affine scheme carrying a
`G`-action for which `ξ : S̃ ⟶ S` is `G`-equivariant, together with a `G`-fixed `k`-point `w̃` of
`S̃` with `ξ(w̃) = w`. -/
@[mmp "def_tzn1_qt_chart_neighbourhood"]
public structure EquivariantChartNeighborhood {k : Type u} [Field k] {B S : Scheme.{u}}
    (G : Over (Spec (.of k))) [MonObj G] (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B)
    (f : S ⟶ B) [ModObj G (Over.mk (f ≫ sB))] (DS : S.IdealSheafData)
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)) extends
    ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k)) where
  /-- The open `V` of the base chart is affine. -/
  isAffineOpen_V : IsAffineOpen V
  /-- The scheme `S̃` is affine. -/
  [isAffine_U : IsAffine U]
  /-- The scheme `S̃` is integral. -/
  [isIntegral_U : IsIntegral U]
  /-- The action of `G` on `S̃`. -/
  [modObj : ModObj G (Over.mk (φ ≫ f ≫ sB))]
  /-- `ξ : S̃ ⟶ S` is `G`-equivariant. -/
  isModHom : IsModHom G (Over.homMk (U := Over.mk (φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) φ)
  /-- The `k`-point `w̃` of `S̃`. -/
  w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (φ ≫ f ≫ sB)
  /-- `w̃` is fixed by `G`: the orbit map `g ↦ g · w̃` is constant. -/
  isFixed : lift (𝟙 G) (toUnit G ≫ w') ≫ ModObj.smul (M := G) (X := Over.mk (φ ≫ f ≫ sB)) =
    toUnit G ≫ w'
  /-- `ξ(w̃) = w`. -/
  w'_comp : w' ≫ Over.homMk (U := Over.mk (φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) φ = w

attribute [instance] EquivariantChartNeighborhood.isAffine_U
  EquivariantChartNeighborhood.isIntegral_U EquivariantChartNeighborhood.modObj

end MMP
