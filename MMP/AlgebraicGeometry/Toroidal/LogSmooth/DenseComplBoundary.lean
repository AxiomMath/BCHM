module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.BoundaryCodimOne

/-!
# Log smooth schemes have a dense open part

Let $k$ be a field, let $B$ be a $k$-scheme with a divisor $D_B$, let $f : W → B$ be a morphism of
schemes and let $D_W ⊆ W$ be a closed subscheme. If $(W, D_W, f)$ is a log smooth $B$-scheme over
$(B, D_B)$ in the sense of `IsLogSmoothOver`, then the complement of the support of $D_W$ is dense
in $W$.

## Main results

* `IsLogSmoothOver.dense_compl_support`: for a log smooth $B$-scheme $(W, D_W, f)$, the complement
  of the support of $D_W$ is dense in $W$.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- Let $B$ be a scheme over a field $k$ with a divisor $D_B$, let $f : W → B$ be a morphism and
let $D_W$ be a closed subscheme of $W$. If $(W, D_W, f)$ is a log smooth $B$-scheme over
$(B, D_B)$, then the complement of the support of $D_W$ is dense in $W$. -/
@[mmp "lem_tzn1_log_smooth_dense"]
public theorem IsLogSmoothOver.dense_compl_support {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (h : IsLogSmoothOver sB DB f DW) : Dense ((DW.support : Set W)ᶜ) := by
  classical
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne
  set S : Set W := (DW.support : Set W)
  have hSc : IsClosed S := DW.support.isClosed
  let C : TopologicalSpace.IrreducibleCloseds W :=
    ⟨irreducibleComponent w, isIrreducible_irreducibleComponent, isClosed_irreducibleComponent⟩
  have hCS : (C : Set W) ⊆ S := by
    intro x hx
    by_contra hxS
    obtain ⟨y, hyC, hyU⟩ := isIrreducible_irreducibleComponent.isPreirreducible _ _
      isOpen_interior hSc.isOpen_compl ⟨w, mem_irreducibleComponent, hw⟩ ⟨x, hx, hxS⟩
    exact hyU.2 (interior_subset hyU.1)
  have hmaxC : IsMax C := by
    intro Y hle
    have : (Y : Set W) = irreducibleComponent w :=
      eq_irreducibleComponent Y.isIrreducible.isPreirreducible hle
    exact (this.le : (Y : Set W) ⊆ irreducibleComponent w)
  have hmax : Maximal (fun Y : TopologicalSpace.IrreducibleCloseds W ↦ (Y : Set W) ⊆ S) C :=
    ⟨hCS, fun Y _ hle => hmaxC hle⟩
  have h1 := h.coheight_eq_one_of_maximal_subset_support C hmax
  exact zero_ne_one ((Order.coheight_eq_zero.mpr hmaxC).symm.trans h1)

end MMP
