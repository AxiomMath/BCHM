module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificBlowup
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificFamily
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceThroughClosedPoint
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceDataIdeal
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceDataBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceDataEquivariance
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceDataPoints

/-!
# Slice data for the torific blow-up at a closed point

Let the split torus `T = Spec k[M]` act simply (`IsSimpleActionAt` at every closed point) on a log
smooth `B`-scheme `(Z, D_Z, f)` (`IsLogAction`) with `Z` integral and locally of finite type over
`k` and every closed stabilizer finite, let `π : Z → Y` be a good quotient (`IsGoodQuotient`), let
`l = (l_1, …, l_k)` be a torific family (`IsTorificFamily`) and let `b : Z^tor → Z` be the torific
blow-up (`normalizedBlowUp` of `torificIdeal`, with boundary `D^tor = torificBoundary`), with an
action of `T` for which `b` is equivariant. Let `z` be a closed point of `Z` with stabilizer
`H = T_z` (`pointStabilizer`).

Then the torific blow-up over a neighbourhood of `z` is, étale locally, `T` times the normalized
blow-up of a slice. Precisely, there are an affine open `V ⊆ Y` containing `π(z)`, an `H`-stable
affine closed `B`-submanifold `S_0 ⊆ π⁻¹ V` containing `z` (`IsSubmanifoldOverBase`), with boundary
`D_{S_0} = (D_Z ∩ S_0)_red`, on which the `H`-action is simple at `z`, and characters
`l̄_1, …, l̄_k ∈ X(H)` among which every nonzero character of `H` occurs, such that the following
holds. Let `J = ∏_j 𝒪(S_0)_{l̄_j} 𝒪(S_0)` (`homogeneousSections`), let `b_0 : S_0^tor → S_0` be the
normalized blow-up of `J` with any action of `H` for which `b_0` is equivariant, and
`D_0^tor = (b_0⁻¹(D_{S_0}) ∪ b_0⁻¹(V(J)))_red`. Then there is an étale morphism
`a^tor : T × S_0^tor → b⁻¹(π⁻¹ V)` with `b(a^tor(t, s)) = t · b_0(s)`,
`(a^tor)⁻¹(D^tor) = T × D_0^tor`, `a^tor(t, h · s) = h · a^tor(t, s)` for `h ∈ H`,
`s ↦ a^tor(1, s)` injective on points, and every closed point of `b⁻¹(z)` of the form
`a^tor(1, s')` with `s'` a closed point of `b_0⁻¹(z)`.

## Main results

* `IsGoodQuotient.exists_slice_torificBlowUp`: the slice data of the torific blow-up at a closed
  point.

## Implementation notes

* As in `pointStabilizer`, the torus is `Spec k[M]` over `Spec k` with `M` free abelian of finite
  rank, actions are `CategoryTheory.ModObj` structures, equivariance is `CategoryTheory.IsModHom`,
  `T × S` is the product `T ⊗ S` in `Over (Spec k)`, and closed points are `k`-points; over an
  algebraically closed field the closed points of a scheme locally of finite type are its
  `k`-points.
* Abramovich and Temkin take `Z` of finite type; quasi-compactness of `Z` is not needed, since
  everything happens over the affine open `π⁻¹ V`.
* The finite stabilizer `H = T_z` is the diagonalizable group `Spec k[M ⧸ Λ]` for a subgroup
  `Λ ⊆ M` of finite index, so that its character group `X(H)` is `M ⧸ Λ`, mapping to `T` by the
  morphism `ρ` dual to the quotient map `k[M] → k[M ⧸ Λ]`. That `H` is the stabilizer is the
  statement that the `k`-points of `T` fixing `z` are exactly those factoring through `ρ`. The
  `H`-action on `T × S_0^tor` is through the second factor and the `H`-action on `Z^tor` is the
  `T`-action restricted along `ρ`; the identity `a^tor(t, h · s) = h · a^tor(t, s)` is stated for
  all generalized points `h, t, s` with a common source.
* The open `π⁻¹ V` is the open subscheme `(π ⁻¹ᵁ V).toScheme` with boundary `D_Z ∩ π⁻¹ V` and
  structure morphism `f|_{π⁻¹ V}`; the slice `S_0` is an ideal sheaf on it, with underlying scheme
  `S_0.subscheme` and boundary `D_{S_0} = (D_Z ∩ S_0)_red`. That `S_0` is `H`-stable is the
  existence of an action of `H` on `S_0` for which the inclusion `S_0 → Z` is equivariant along
  `ρ`; the inclusion being a monomorphism, this action is unique. The point `z` of `S_0` is the
  `k`-point `z_0` of `S_0` over `z`.
* The closed subscheme `V(J)` is the ideal sheaf `Scheme.IdealSheafData.ofIdealTop J` of the affine
  `S_0`, and unions and reduced structures are infima and radicals of ideal sheaves, as in
  `torificBoundary`. The normalization of the blow-up of `J` needs its quasi-compact opens to have
  finitely many irreducible components; this is the argument `hI₀`, which holds because `S_0` is of
  finite type over `k`.
* The morphism `a^tor` is a morphism `T × S_0^tor → Z^tor` over `Spec k` with image in
  `b⁻¹(π⁻¹ V)`; étaleness into `Z^tor` and into the open `b⁻¹(π⁻¹ V)` are the same. The boundary
  identity is the equality of the scheme-theoretic preimages, both sides being reduced.
* Abramovich and Temkin work over `ℂ`; here `k` is any algebraically closed field of characteristic
  zero.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629, §4.3–4.4
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

private theorem lift_toUnit_unit_one_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T Y : C} [MonObj T] (s : 𝟙_ C ⟶ Y) :
    lift (toUnit (𝟙_ C) ≫ (MonObj.one : 𝟙_ C ⟶ T)) s = lift (MonObj.one : 𝟙_ C ⟶ T) s := by
  rw [toUnit_unit, Category.id_comp]

/-- **Slice data for the torific blow-up.** Let `T = Spec k[M]` act simply on the log smooth
`B`-scheme `(Z, D_Z, f)`, `Z` integral and locally of finite type with finite closed stabilizers,
with a good quotient `π : Z → Y`, let `l` be a torific family, `b : Z^tor → Z` the torific
blow-up with a `T`-action making `b` equivariant, and `z` a `k`-point of `Z`. Then there are an
affine open `V ∋ π(z)`, a subgroup `Λ ⊆ M` of finite index with `T_z = H := Spec k[M ⧸ Λ]`, an
`H`-stable affine `B`-submanifold `S_0 ∋ z` of `π⁻¹ V` on which `H` acts simply at `z`, and
characters `l̄_j ∈ M ⧸ Λ` containing every nonzero character, such that for
`J = ∏_j 𝒪(S_0)_{l̄_j} 𝒪(S_0)`, `b_0 : S_0^tor → S_0` the normalized blow-up of `J` with any
`H`-action making `b_0` equivariant, and `D_0^tor = (b_0⁻¹(D_{S_0}) ∪ b_0⁻¹(V(J)))_red`, there is
an étale `a^tor : T × S_0^tor → b⁻¹(π⁻¹ V)` with `b(a^tor(t, s)) = t · b_0(s)`,
`(a^tor)⁻¹(D^tor) = T × D_0^tor`, `a^tor(t, h · s) = h · a^tor(t, s)`, `s ↦ a^tor(1, s)`
injective, and every `k`-point of `b⁻¹(z)` equal to `a^tor(1, s')` for a `k`-point `s'` of
`b_0⁻¹(z)`. -/
@[mmp "lem_tzn1_qt_torific_slice_data"]
public theorem IsGoodQuotient.exists_slice_torificBlowUp {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {B Z : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCBase sB DB)
    {f : Z ⟶ B} {DZ : Z.IdealSheafData} (hZ : IsLogSmoothOver sB DB f DZ) [IsIntegral Z]
    [LocallyOfFiniteType (f ≫ sB)]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) sB f DZ)
    (hsimple : ∀ x, IsSimpleActionAt ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (f ≫ sB) DZ x)
    (hfin : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB),
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (f ≫ sB)) x : Set (𝟙_ (Over (Spec (.of k))) ⟶
          (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))).Finite)
    {Y : Scheme.{u}} {π : Z ⟶ Y} (hπ : IsGoodQuotient M (X := Over.mk (f ≫ sB)) π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : IsTorificFamily (Over.mk (f ≫ sB)) l)
    (hI : ∀ U : (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal (Over.mk (f ≫ sB)) π l))) →
        (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI) rfl :
        Over.mk (normalizedBlowUp (torificIdeal (Over.mk (f ≫ sB)) π l) hI ≫ f ≫ sB) ⟶
          Over.mk (f ≫ sB))]
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)) :
    let T := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    let X : Over (Spec (.of k)) := Over.mk (f ≫ sB)
    -- the torific blow-up `b : Z^tor ⟶ Z` and its boundary `D^tor`
    let b := normalizedBlowUp (torificIdeal X π l) hI
    let Ztor : Over (Spec (.of k)) := Over.mk (b ≫ f ≫ sB)
    let Dtor := torificBoundary X π l hI DZ
    ∃ V : Y.Opens, IsAffineOpen V ∧ z.left (IsLocalRing.closedPoint k) ∈ π ⁻¹ᵁ V ∧
    ∃ Λ : AddSubgroup M, Λ.FiniteIndex ∧
      -- the stabilizer `H = Spec k[M ⧸ Λ]` and its inclusion `ρ : H ⟶ T`
      let H := (Spec (.of (AddMonoidAlgebra k (M ⧸ Λ)))).asOver (Spec (.of k))
      let ρ : H ⟶ T := (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' Λ)).toRingHom)).asOver
          (Spec (.of k))
      -- `H = T_z`
      (∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ T,
        t ∈ pointStabilizer T X z ↔ ∃ h : 𝟙_ (Over (Spec (.of k))) ⟶ H, h ≫ ρ = t) ∧
      -- the slice `S_0`, a `B`-submanifold of `π⁻¹ V`
      ∃ (S₀ : (π ⁻¹ᵁ V).toScheme.IdealSheafData) (n : ℕ),
        IsSubmanifoldOverBase sB DB ((π ⁻¹ᵁ V).ι ≫ f) (DZ.comap (π ⁻¹ᵁ V).ι) S₀ n ∧
        let j : S₀.subscheme ⟶ Z := S₀.subschemeι ≫ (π ⁻¹ᵁ V).ι
        let X₀ : Over (Spec (.of k)) := Over.mk ((j ≫ f) ≫ sB)
        let ι₀ : X₀ ⟶ X := Over.homMk j (Category.assoc j f sB).symm
        -- the boundary `D_{S_0} = (D_Z ∩ S_0)_red`
        let D₀ := ((DZ.comap (π ⁻¹ᵁ V).ι).comap S₀.subschemeι).radical
        ∃ (_ : IsAffine S₀.subscheme) (_ : ModObj H X₀) (z₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X₀),
          -- `S_0` is `H`-stable: the inclusion is equivariant along `ρ`
          ModObj.smul (M := H) (X := X₀) ≫ ι₀ = (ρ ⊗ₘ ι₀) ≫ ModObj.smul (M := T) (X := X) ∧
          z₀ ≫ ι₀ = z ∧ IsSimpleActionAt H ((j ≫ f) ≫ sB) D₀ z₀ ∧
          ∃ lbar : ι → M ⧸ Λ, (∀ ν : M ⧸ Λ, ν ≠ 0 → ∃ i, lbar i = ν) ∧
            -- `J = ∏_j 𝒪(S_0)_{l̄_j} 𝒪(S_0)`, as an ideal sheaf on `S_0`
            let J : S₀.subscheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
              (∏ i, Ideal.span (homogeneousSections (lbar i) X₀ ⊤ : Set Γ(X₀.left, ⊤)) :
                Ideal Γ(S₀.subscheme, ⊤))
            ∀ (hI₀ : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
                (irreducibleComponents U).Finite)
              [ModObj H (Over.mk (normalizedBlowUp J hI₀ ≫ (j ≫ f) ≫ sB))]
              [IsModHom H (Over.homMk (normalizedBlowUp J hI₀) rfl :
                Over.mk (normalizedBlowUp J hI₀ ≫ (j ≫ f) ≫ sB) ⟶ X₀)],
            let b₀ := normalizedBlowUp J hI₀
            let S₀tor : Over (Spec (.of k)) := Over.mk (b₀ ≫ (j ≫ f) ≫ sB)
            let b₀' : S₀tor ⟶ X₀ := Over.homMk b₀ rfl
            -- `D_0^tor = (b_0⁻¹(D_{S_0}) ∪ b_0⁻¹(V(J)))_red`
            let D₀tor := (D₀.comap b₀ ⊓ J.comap b₀).radical
            ∃ a : T ⊗ S₀tor ⟶ Ztor,
              Etale a.left ∧
              (∀ p, a.left p ∈ b ⁻¹ᵁ π ⁻¹ᵁ V) ∧
              -- `b(a(t, s)) = t · b_0(s)`
              a ≫ (Over.homMk b rfl : Ztor ⟶ X) =
                T ◁ (b₀' ≫ ι₀) ≫ ModObj.smul (M := T) (X := X) ∧
              -- `a⁻¹(D^tor) = T × D_0^tor`
              Dtor.comap a.left = D₀tor.comap (snd T S₀tor).left ∧
              -- `a(t, h · s) = h · a(t, s)`
              (∀ (Q : Over (Spec (.of k))) (h : Q ⟶ H) (t : Q ⟶ T) (s : Q ⟶ S₀tor),
                lift t (lift h s ≫ ModObj.smul (M := H) (X := S₀tor)) ≫ a =
                  lift (h ≫ ρ) (lift t s ≫ a) ≫ ModObj.smul (M := T) (X := Ztor)) ∧
              -- `s ↦ a(1, s)` is injective on points
              Function.Injective
                (lift (toUnit S₀tor ≫ (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T)) (𝟙 S₀tor) ≫
                  a).left ∧
              -- every closed point of `b⁻¹(z)` is `a(1, s')` with `s'` a closed point of
              -- `b_0⁻¹(z)`
              ∀ z' : 𝟙_ (Over (Spec (.of k))) ⟶ Ztor, z' ≫ (Over.homMk b rfl : Ztor ⟶ X) = z →
                ∃ s' : 𝟙_ (Over (Spec (.of k))) ⟶ S₀tor, s' ≫ b₀' = z₀ ∧
                  lift (MonObj.one : 𝟙_ (Over (Spec (.of k))) ⟶ T) s' ≫ a = z' := by
  intro T X b Ztor Dtor
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  obtain ⟨V, hV, hVU, hzV, n, χ, u, hli, hu, hFI, hstab, hsub, hAff, hLS, inst, z₀, hequiv,
    hlog, hz₀, hfix, ⟨a₀, ha₀, -, ha₀et, -⟩, -, hsimp⟩ :=
    IsGoodQuotient.exists_slice hZ hact hfin hπ z
  refine ⟨V, hV, hzV, AddSubgroup.closure (Set.range χ), hFI, ?_⟩
  intro H ρ
  let S₀ : (π ⁻¹ᵁ V).toScheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
    (Ideal.span (Set.range fun i ↦ (π ⁻¹ᵁ V).topIso.inv (u i) - 1))
  refine ⟨hstab, S₀, n, hsub, ?_⟩
  intro j X₀ ι₀ D₀
  have hcomp := IsGoodQuotient.torificIdeal_comap_slice_eq hπ z (hfin z) hl hV
    (fun i => ⟨(hu i).1, (hu i).2.1⟩) hstab hequiv
  refine ⟨hAff, inst, z₀, hequiv, hz₀, hsimp hsimple, fun i => QuotientAddGroup.mk (l i),
    hcomp.2.2.1, ?_⟩
  intro J hI₀ instS instHom b₀ S₀tor b₀' D₀tor
  have hetale : Etale (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)).left := by
    rw [← ha₀]; infer_instance
  obtain ⟨a, haet, harange, hpb, hDa⟩ :=
    IsGoodQuotient.exists_isPullback_torificBlowUp_slice hact.comap_eq hπ z (hfin z) hl hI hV
      (fun i => ⟨(hu i).1, (hu i).2.1⟩) hstab hetale hequiv hI₀
  have hlft : LocallyOfFiniteType ((j ≫ f) ≫ sB) := by
    rw [Category.assoc]; infer_instance
  haveI : IsLocallyNoetherian S₀.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((j ≫ f) ≫ sB)
  haveI : IsNormal S₀.subscheme := hLS.isNormal
  haveI : UniversallyInjective ι₀.left :=
    inferInstanceAs (UniversallyInjective (S₀.subschemeι ≫ (π ⁻¹ᵁ V).ι))
  obtain ⟨hinj, hlift⟩ := injective_and_exists_lift_of_isPullback_smul ι₀ b₀'
    (Over.homMk b rfl : Ztor ⟶ X) a hpb
  refine ⟨a, haet, harange, ?_, hDa, ?_, hinj, ?_⟩
  · refine Over.OverMorphism.ext ?_
    rw [whiskerLeft_comp, Category.assoc]
    exact hpb.w
  · intro Q h t s
    exact equivariant_of_isPullback_normalizedBlowUp_slice (torificIdeal X π l) hI
      (AddSubgroup.closure (Set.range χ)) j (fun i => QuotientAddGroup.mk (l i)) hequiv hI₀ a hpb
      Q h t s
  · intro z' hz'
    obtain ⟨s', h1, h2⟩ := hlift (𝟙_ _) z₀ z' (by rw [hz', hz₀])
    exact ⟨s', h1, by rw [← h2, lift_toUnit_unit_one_aux]⟩

end MMP
