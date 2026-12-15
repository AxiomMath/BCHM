module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificIdeal

/-!
# Torific ideals are stable under automorphisms commuting with the torus

Let the diagonalizable group `T = Spec k[M]` act on a `k`-scheme `X`, let `π : X → Y` be a morphism
and let `𝓘_S = torificIdeal X π l` be the torific ideal of a finite family `l` of degrees. If `γ`
is an automorphism of `X` over `k` commuting with the action of `T`, and `γ̄` is an automorphism of
`Y` with `π ∘ γ = γ̄ ∘ π`, then `γ⁻¹(𝓘_S) · 𝒪_X = 𝓘_S`.

Indeed, for an affine open `V ⊆ Y`, `γ⁻¹(π⁻¹ V) = π⁻¹(γ̄⁻¹ V)` with `γ̄⁻¹ V` affine. Write
`R = Γ(X, π⁻¹ V)` and `R' = Γ(X, π⁻¹(γ̄⁻¹ V))`, and `R_χ`, `R'_χ` for their homogeneous sections of
degree `χ`. Because `γ` commutes with the action, the pullback `γ^* : R → R'` maps `R_χ` onto
`R'_χ`; hence it maps `∏_j (R_{l_j} · R)` onto `∏_j (R'_{l_j} · R')`.

## Main results

* `torificIdeal_comap_eq_self`: `(torificIdeal X π l).comap γ.hom.left = torificIdeal X π l` for
  an equivariant automorphism `γ` of `X` lying over an automorphism `γ̄` of `Y`.

## Implementation notes

* The inverse image ideal sheaf `γ⁻¹(𝓘) · 𝒪_X` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
* `γ` is an isomorphism in `Over (Spec k)` and "commuting with the action of `T`" is
  `CategoryTheory.IsModHom` for `γ.hom`. The relation `π ∘ γ = γ̄ ∘ π` reads
  `γ.hom.left ≫ π = π ≫ γ̄.hom` in diagrammatic order.
* The statement holds for any morphism `π`, any commutative monoid `M` and any finite family `l`:
  `π` need not be a good quotient and `l` need not be a torific family.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*,
  §4.2][abramovich_temkin_torification]
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace MMP

open CartesianMonoidalCategory

private theorem appLE_congr_hom {A B : Scheme} {φ ψ : A ⟶ B} (hφψ : φ = ψ) (U : B.Opens)
    (V : A.Opens) (e : V ≤ φ ⁻¹ᵁ U) (e' : V ≤ ψ ⁻¹ᵁ U) :
    φ.appLE U V e = ψ.appLE U V e' := by
  subst hφψ; rfl

private theorem appLE_homogeneous_aux {A X B : Scheme} (a pr : A ⟶ X) (fs : A ⟶ B) (f : X ⟶ X)
    (g : A ⟶ A) (e1 : a ≫ f = g ≫ a) (e2 : pr ≫ f = g ≫ pr) (e3 : g ≫ fs = fs) (c : Γ(B, ⊤))
    (V U : X.Opens) (h : U ≤ f ⁻¹ᵁ V) (s : Γ(X, V))
    (hs : a.appLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_left s =
      fs.appLE ⊤ (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) le_top c *
        pr.appLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_right s) :
    a.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_left (f.appLE V U h s) =
      fs.appLE ⊤ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) le_top c *
        pr.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_right (f.appLE V U h s) := by
  have ha : a ⁻¹ᵁ U ≤ g ⁻¹ᵁ (a ⁻¹ᵁ V) := by
    have := Scheme.Hom.preimage_mono a h
    rwa [← Scheme.Hom.comp_preimage, e1, Scheme.Hom.comp_preimage] at this
  have hp : pr ⁻¹ᵁ U ≤ g ⁻¹ᵁ (pr ⁻¹ᵁ V) := by
    have := Scheme.Hom.preimage_mono pr h
    rwa [← Scheme.Hom.comp_preimage, e2, Scheme.Hom.comp_preimage] at this
  have hO : a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U ≤ g ⁻¹ᵁ (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) :=
    le_inf (inf_le_left.trans ha) (inf_le_right.trans hp)
  have k1 : f.appLE V U h ≫ a.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_left =
      a.appLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_left ≫ g.appLE _ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) hO := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom e1 _ _ _ _
  have k2 : f.appLE V U h ≫ pr.appLE U (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) inf_le_right =
      pr.appLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_right ≫ g.appLE _ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) hO := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom e2 _ _ _ _
  have k3 : fs.appLE ⊤ (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) le_top ≫ g.appLE _ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) hO =
      fs.appLE ⊤ (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) le_top :=
    (Scheme.Hom.appLE_comp_appLE g fs ⊤ (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) (a ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ U) le_top
      hO).trans (appLE_congr_hom e3 _ _ _ _)
  have k1' := congrArg (fun φ => φ.hom s) k1
  have k2' := congrArg (fun φ => φ.hom s) k2
  have k3' := congrArg (fun φ => φ.hom c) k3
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at k1' k2' k3'
  rw [k1', k2', ← k3', hs, map_mul]

/-- The pullback along an equivariant endomorphism maps homogeneous sections to homogeneous
sections. -/
private theorem appLE_mem_homogeneousSections {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (f : X ⟶ X) [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) f]
    (χ : M) (V U : X.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) (s : Γ(X.left, V))
    (hs : s ∈ homogeneousSections χ X V) :
    f.left.appLE V U h s ∈ homogeneousSections χ X U := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  have h1 : ModObj.smul (M := G) (X := X) ≫ f = (G ◁ f) ≫ ModObj.smul (M := G) (X := X) :=
    IsModHom.smul_hom
  have h2 : (G ◁ f) ≫ snd G X = snd G X ≫ f := whiskerLeft_snd _ _
  have h3 : (G ◁ f) ≫ fst G X = fst G X := whiskerLeft_fst _ _
  have e1 := congrArg (·.left) h1
  have e2 := congrArg (·.left) h2
  have e3 := congrArg (·.left) h3
  simp only [Over.comp_left] at e1 e2 e3
  unfold homogeneousSections at hs ⊢
  change _ = _ at hs ⊢
  exact appLE_homogeneous_aux (ModObj.smul (M := G) (X := X)).left (snd G X).left
    (fst G X).left f.left (G ◁ f).left e1 e2.symm e3
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) V U h s hs

private theorem image_preimage_aux {X Y : Scheme} (π : X ⟶ Y) (f : X ≅ X) (γbar : Y ≅ Y)
    (hγ : f.hom ≫ π = π ≫ γbar.hom) (V : Y.Opens) :
    f.hom ''ᵁ (π ⁻¹ᵁ V) = π ⁻¹ᵁ (γbar.hom ''ᵁ V) := by
  have h : f.inv ≫ π = π ≫ γbar.inv := by
    have := congrArg (fun φ => f.inv ≫ φ ≫ γbar.inv) hγ
    simpa using this.symm
  rw [← Scheme.Hom.inv_preimage, ← Scheme.Hom.inv_preimage, ← Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage, h]

private theorem map_prod_le {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Finset ι) (J : ι → Ideal R) (J' : ι → Ideal S) (h : ∀ j, (J j).map φ ≤ J' j) :
    (∏ j ∈ s, J j).map φ ≤ ∏ j ∈ s, J' j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul]
    exact Ideal.mul_mono (h a) ih

private theorem torificIdeal_comap_le {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y) {ι : Type*} [Fintype ι] (l : ι → M)
    (γ : X ≅ X) [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) γ.hom]
    (γbar : Y ≅ Y) (hγ : γ.hom.left ≫ π = π ≫ γbar.hom) :
    (torificIdeal X π l).comap γ.hom.left ≤ torificIdeal X π l := by
  let f : X.left ≅ X.left := (Over.forget _).mapIso γ
  have hfγ : f.hom = γ.hom.left := rfl
  haveI : IsOpenImmersion γ.hom.left := inferInstanceAs (IsOpenImmersion f.hom)
  unfold torificIdeal
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  beta_reduce
  by_cases hU : ∃ V : Y.affineOpens, π ⁻¹ᵁ V.1 = U.1
  swap
  · rw [iInf_neg hU]; exact le_top
  obtain ⟨V, hV⟩ := hU
  have hW : IsAffineOpen (γbar.hom ''ᵁ V.1) := V.2.image_of_isOpenImmersion γbar.hom
  have himg : γ.hom.left ''ᵁ U.1 = π ⁻¹ᵁ (γbar.hom ''ᵁ V.1) := by
    rw [← hV]; exact image_preimage_aux π f γbar hγ V.1
  have hex : ∃ V' : Y.affineOpens, π ⁻¹ᵁ V'.1 = γ.hom.left ''ᵁ U.1 := ⟨⟨_, hW⟩, himg.symm⟩
  intro s hs
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hs
  have h1 := Scheme.IdealSheafData.ideal_ofIdeals_le _ _ (Ideal.mem_comap.mp hs)
  beta_reduce at h1
  rw [iInf_pos hex] at h1
  rw [iInf_pos ⟨V, hV⟩]
  have h2 := Ideal.mem_map_of_mem (Scheme.Hom.appIso γ.hom.left U.1).hom.hom h1
  have h3 : (Scheme.Hom.appIso γ.hom.left U.1).hom.hom
      ((Scheme.Hom.appIso γ.hom.left U.1).inv.hom s) = s := 
    by simp
  rw [h3] at h2
  refine map_prod_le _ _ _ _ (fun j => ?_) h2
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  apply Ideal.subset_span
  rw [Scheme.Hom.appIso_hom']
  exact appLE_mem_homogeneousSections γ.hom (l j) _ U.1 _ x hx

/-- Let `Spec k[M]` act on the `k`-scheme `X`, let `π : X → Y` be a morphism and `l` a finite
family of degrees. If `γ` is an automorphism of `X` over `k` commuting with the action and `γ̄`
an automorphism of `Y` with `π ∘ γ = γ̄ ∘ π`, then the torific ideal `𝓘_S = torificIdeal X π l` is
`γ`-stable: `γ⁻¹(𝓘_S) · 𝒪_X = 𝓘_S`. -/
@[mmp "lem_tzn1_qt_torific_ideal_automorphism"]
public theorem torificIdeal_comap_eq_self {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y) {ι : Type*} [Fintype ι] (l : ι → M)
    (γ : X ≅ X) [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) γ.hom]
    (γbar : Y ≅ Y) (hγ : γ.hom.left ≫ π = π ≫ γbar.hom) :
    (torificIdeal X π l).comap γ.hom.left = torificIdeal X π l := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  refine le_antisymm (torificIdeal_comap_le π l γ γbar hγ) ?_
  have hmod : IsModHom G γ.symm.hom := by
    refine ⟨?_⟩
    have h1 : ModObj.smul (M := G) (X := X) ≫ γ.hom = (G ◁ γ.hom) ≫ ModObj.smul (M := G) (X := X) :=
      IsModHom.smul_hom
    show ModObj.smul (M := G) (X := X) ≫ γ.inv = (G ◁ γ.inv) ≫ ModObj.smul (M := G) (X := X)
    rw [← cancel_mono γ.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have hγ' : γ.symm.hom.left ≫ π = π ≫ γbar.symm.hom := by
    have := congrArg (fun φ => γ.inv.left ≫ φ ≫ γbar.inv) hγ
    have e : γ.inv.left ≫ γ.hom.left = 𝟙 _ := by
      rw [← Over.comp_left]; simp
    simpa [e] using this.symm
  have h := torificIdeal_comap_le π l γ.symm γbar.symm hγ'
  have h2 := Scheme.IdealSheafData.comap_mono γ.hom.left h
  have e : γ.hom.left ≫ γ.symm.hom.left = 𝟙 _ := by
    rw [← Over.comp_left]; simp
  simpa [← Scheme.IdealSheafData.comap_comp, e, Scheme.IdealSheafData.comap_id] using h2

end MMP

end
