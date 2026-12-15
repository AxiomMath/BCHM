module
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage

/-!
# Good quotients are categorical quotients

Let the diagonalizable group `T = Spec k[M]` act on a `k`-scheme `X`, and let `π : X → Y` be a
good quotient (`IsGoodQuotient`). Then `π` is a categorical quotient: every `T`-invariant morphism
of schemes `φ : X → Y''`, i.e. one with `φ ∘ act = φ ∘ pr₂`, factors uniquely as `φ = φ̄ ∘ π`.

Over an affine open `V ⊆ Y` with `π⁻¹ V = Spec R`, invariant functions are exactly the elements
of `R_0 = 𝒪_Y(V)`, so `φ` descends wherever `π⁻¹ V` maps into an affine open of `Y''`; uniqueness
follows since `π` is surjective and `𝒪_Y(V) → R` is injective. To find such `V`, one covers `Y''`
by affine opens `W`; the closed sets `X \ φ⁻¹ W` are `T`-stable, their ideals are `T`-stable and
hence preserved by the degree-`0` projection, and taking degree-`0` components shows that the open
sets `Y \ π(X \ φ⁻¹ W)` cover `Y`.

## Main results

* `IsGoodQuotient.existsUnique_comp_eq`: a `T`-invariant morphism `φ : X → Y''` factors uniquely
  through a good quotient `π : X → Y`.

## Implementation notes

* Mumford–Fogarty–Kirwan work over `ℂ` with a torus and `X` of finite type. Here `k` is any field
  of characteristic zero, the acting group is `Spec k[M]` for any abelian group `M`, and `X` is
  any `k`-scheme: quasi-compactness is only used for `π⁻¹ V` with `V` affine, which holds since `π`
  is affine.
* The `T`-stable ideal sheaf attached to `W` is the pullback `φ^* 𝓘` of the vanishing ideal `𝓘`
  of the closed set `Y'' \ W`; it is stable by functoriality of pullbacks and the invariance of
  `φ`, so no reducedness of `k[M] ⊗_k A` is needed.
* As in `IsGoodQuotient`, the action is a `CategoryTheory.ModObj` structure of `Spec k[M]` on
  `X` in `Over (Spec k)`, `act = ModObj.smul` and `pr₂ = CartesianMonoidalCategory.snd`.

## References

* [D. Mumford, J. Fogarty, F. Kirwan, *Geometric invariant theory*], Theorem 1.1, Remark 0.5
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section scheme

open Opposite CategoryTheory.Limits

private theorem app_eqToHom {A B : Scheme.{u}} (f : A ⟶ B) {U U' : B.Opens} (e : U = U')
    (t : Γ(B, U')) :
    f.app U (B.presheaf.map (eqToHom e).op t) =
      A.presheaf.map (eqToHom (congrArg (f ⁻¹ᵁ ·) e)).op (f.app U' t) := by
  subst e
  simp

/-- A morphism of schemes which is surjective and injective on sections over every open is an
epimorphism. -/
private theorem epi_aux {A B Z : Scheme.{u}} (f : A ⟶ B) (hs : Function.Surjective f)
    (hi : ∀ O : B.Opens, Function.Injective (f.app O)) (a b : B ⟶ Z)
    (h : f ≫ a = f ≫ b) : a = b := by
  have hb : a.base = b.base := by
    ext y
    obtain ⟨x, rfl⟩ := hs y
    have := congr($(h) x)
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this
  refine Scheme.Hom.ext hb ?_
  intro O
  ext s
  apply hi (b ⁻¹ᵁ O)
  have h1 := Scheme.Hom.congr_app h O
  rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at h1
  have h2 := congr($(h1) s)
  have hab : a ⁻¹ᵁ O = b ⁻¹ᵁ O := by
    ext x; simp [hb]
  have h2' : f.app (a ⁻¹ᵁ O) (a.app O s) =
      A.presheaf.map (eqToHom (congrArg (f ⁻¹ᵁ ·) hab)).op (f.app (b ⁻¹ᵁ O) (b.app O s)) := h2
  simp only [CommRingCat.comp_apply]
  rw [app_eqToHom f hab.symm, h2', ← CommRingCat.comp_apply, ← Functor.map_comp]
  simp

private theorem app_injective_of_affine {A B : Scheme.{u}} (f : A ⟶ B)
    (h : ∀ V : B.Opens, IsAffineOpen V → Function.Injective (f.app V)) (O : B.Opens) :
    Function.Injective (f.app O) := by
  intro s t hst
  refine TopCat.Sheaf.eq_of_locally_eq' B.sheaf
    (fun V : {V : B.Opens // IsAffineOpen V ∧ V ≤ O} => V.1) O (fun V => homOfLE V.2.2) ?_ s t ?_
  · intro x hx
    obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := O) hx
    exact (TopologicalSpace.Opens.mem_iSup).2 ⟨⟨V, hV, hVO⟩, hxV⟩
  · intro V
    apply h V.1 V.2.1
    have := Scheme.Hom.naturality f (homOfLE V.2.2).op
    have h1 := congr($(this) s)
    have h2 := congr($(this) t)
    simp only [CommRingCat.comp_apply] at h1 h2
    exact h1.trans ((congrArg _ hst).trans h2.symm)

private theorem presheaf_map_eqToHom_injective {A : Scheme.{u}} {U U' : A.Opens} (e : U = U') :
    Function.Injective (A.presheaf.map (eqToHom e).op) := by
  subst e
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  exact fun _ _ h => h

private theorem epi_restrict {A B Z : Scheme.{u}} (f : A ⟶ B) (hs : Function.Surjective f)
    (hi : ∀ O : B.Opens, Function.Injective (f.app O)) (V : B.Opens) (a b : (V : Scheme) ⟶ Z)
    (h : (f ∣_ V) ≫ a = (f ∣_ V) ≫ b) : a = b := by
  refine epi_aux (f ∣_ V) ?_ ?_ a b h
  · intro y
    obtain ⟨x, hx⟩ := hs y.1
    have hxV : x ∈ f ⁻¹ᵁ V := by
      show f x ∈ V
      rw [hx]; exact y.2
    refine ⟨⟨x, hxV⟩, ?_⟩
    apply Subtype.ext
    have := congr($(morphismRestrict_ι f V) ⟨x, hxV⟩)
    simp only [Scheme.Hom.comp_apply] at this
    exact this.trans hx
  · intro O
    rw [morphismRestrict_app]
    intro s t hst
    exact ((presheaf_map_eqToHom_injective _).comp (hi (V.ι ''ᵁ O))) hst

/-- A morphism `X → Z` which is invariant descends over an affine open `V` of `Y` whose preimage
maps into an affine open `W` of `Z`, provided the pullback of `𝒪_Z(W)` lands in the image of
`𝒪_Y(V)`. -/
private theorem exists_local_hom {X Y Z : Scheme.{u}} (π : X ⟶ Y) (φ : X ⟶ Z) {V : Y.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen (π ⁻¹ᵁ V))
    {W : Z.Opens} (hW : IsAffineOpen W) (h : π ⁻¹ᵁ V ≤ φ ⁻¹ᵁ W)
    (hinj : Function.Injective (π.app V))
    (hrange : ∀ s : Γ(Z, W), (φ.appLE W (π ⁻¹ᵁ V) h).hom s ∈ Set.range (π.app V)) :
    ∃ g : (V : Scheme) ⟶ Z, (π ∣_ V) ≫ g = (π ⁻¹ᵁ V).ι ≫ φ := by
  set f : Γ(Y, V) →+* Γ(X, π ⁻¹ᵁ V) := (π.app V).hom with hf
  have hinj' : Function.Injective f := hinj
  let r0 : Γ(Z, W) →+* f.range :=
    (φ.appLE W (π ⁻¹ᵁ V) h).hom.codRestrict f.range (fun s => by
      obtain ⟨c, hc⟩ := hrange s
      exact ⟨c, hc⟩)
  let e : Γ(Y, V) ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b hab => hinj' (congrArg Subtype.val hab), f.rangeRestrict_surjective⟩
  let r : Γ(Z, W) →+* Γ(Y, V) := e.symm.toRingHom.comp r0
  have hr : ∀ s, f (r s) = (φ.appLE W (π ⁻¹ᵁ V) h).hom s := by
    intro s
    have := e.apply_symm_apply (r0 s)
    exact congrArg Subtype.val this
  haveI := hV.isOpenImmersion_fromSpec
  refine ⟨hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom r) ≫ hW.fromSpec, ?_⟩
  rw [← cancel_epi hU.isoSpec.inv]
  have hτ : hU.isoSpec.inv ≫ (π ∣_ V) ≫ hV.isoSpec.hom = Spec.map (π.app V) := by
    rw [← cancel_mono hV.fromSpec]
    simp only [Category.assoc]
    rw [← hV.isoSpec_inv_ι, Iso.hom_inv_id_assoc, morphismRestrict_ι, ← Category.assoc,
      hU.isoSpec_inv_ι, Scheme.Hom.app_eq_appLE]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec π hV hU le_rfl).symm
  have hφ : hU.isoSpec.inv ≫ (π⁻¹ᵁ V).ι ≫ φ = Spec.map (φ.appLE W (π ⁻¹ᵁ V) h) ≫ hW.fromSpec := by
    rw [← Category.assoc, hU.isoSpec_inv_ι]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec φ hW hU h).symm
  rw [hφ]
  have hcomp : CommRingCat.ofHom r ≫ π.app V = φ.appLE W (π ⁻¹ᵁ V) h := by
    ext s
    exact hr s
  calc _ = (hU.isoSpec.inv ≫ (π ∣_ V) ≫ hV.isoSpec.hom) ≫
          Spec.map (CommRingCat.ofHom r) ≫ hW.fromSpec := by simp only [Category.assoc]
    _ = Spec.map (π.app V) ≫ Spec.map (CommRingCat.ofHom r) ≫ hW.fromSpec := by rw [hτ]
    _ = Spec.map (CommRingCat.ofHom r ≫ π.app V) ≫ hW.fromSpec := by
          rw [Spec.map_comp, Category.assoc]
    _ = _ := by rw [hcomp]

private theorem restrict_homOfLE {X Y : Scheme.{u}} (π : X ⟶ Y) {V V' : Y.Opens} (h : V' ≤ V) :
    (π ∣_ V') ≫ Y.homOfLE h =
      X.homOfLE (show π ⁻¹ᵁ V' ≤ π ⁻¹ᵁ V from fun x hx => h hx) ≫ (π ∣_ V) := by
  rw [← cancel_mono V.ι]
  simp only [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
  rw [← Category.assoc, Scheme.homOfLE_ι]

/-- Gluing of local factorizations. -/
private theorem exists_glue {X Y Z : Scheme.{u}} (π : X ⟶ Y) (φ : X ⟶ Z)
    (hs : Function.Surjective π)
    (hi : ∀ O : Y.Opens, Function.Injective (π.app O))
    (P : Y.Opens → Prop) (hcov : ∀ y : Y, ∃ V, P V ∧ y ∈ V)
    (hloc : ∀ V, P V → ∃ g : (V : Scheme) ⟶ Z, (π ∣_ V) ≫ g = (π ⁻¹ᵁ V).ι ≫ φ) :
    ∃ g : Y ⟶ Z, π ≫ g = φ := by
  choose g hg using fun V : {V : Y.Opens // P V} => hloc V.1 V.2
  have hcover : TopologicalSpace.IsOpenCover (fun V : {V : Y.Opens // P V} => V.1) := by
    refine TopologicalSpace.IsOpenCover.mk ?_
    refine top_unique fun y _ => ?_
    obtain ⟨V, hV, hyV⟩ := hcov y
    exact (TopologicalSpace.Opens.mem_iSup).2 ⟨⟨V, hV⟩, hyV⟩
  let 𝒰 := Y.openCoverOfIsOpenCover (fun V : {V : Y.Opens // P V} => V.1) hcover
  have hcompat : ∀ V1 V2 : {V : Y.Opens // P V},
      pullback.fst (𝒰.f V1) (𝒰.f V2) ≫ g V1 = pullback.snd (𝒰.f V1) (𝒰.f V2) ≫ g V2 := by
    intro V1 V2
    have hpb := isPullback_opens_inf V1.1 V2.1
    show pullback.fst V1.1.ι V2.1.ι ≫ g V1 = pullback.snd V1.1.ι V2.1.ι ≫ g V2
    rw [← cancel_epi hpb.isoPullback.hom, ← Category.assoc, ← Category.assoc]
    rw [hpb.isoPullback_hom_fst, hpb.isoPullback_hom_snd]
    refine epi_restrict π hs hi (V1.1 ⊓ V2.1) _ _ ?_
    rw [← Category.assoc, ← Category.assoc, restrict_homOfLE π (inf_le_left : V1.1 ⊓ V2.1 ≤ V1.1),
      restrict_homOfLE π (inf_le_right : V1.1 ⊓ V2.1 ≤ V2.1), Category.assoc, Category.assoc,
      hg V1, hg V2]
    simp only [← Category.assoc, Scheme.homOfLE_ι]
  refine ⟨𝒰.glueMorphisms g hcompat, ?_⟩
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨V, hV, hxV⟩ := hcov (π x)
  refine ⟨π ⁻¹ᵁ V, hxV, ?_⟩
  have h1 := 𝒰.ι_glueMorphisms g hcompat ⟨V, hV⟩
  show (π ⁻¹ᵁ V).ι ≫ π ≫ 𝒰.glueMorphisms g hcompat = (π ⁻¹ᵁ V).ι ≫ φ
  rw [← Category.assoc, ← morphismRestrict_ι π V, Category.assoc]
  have h2 : V.ι ≫ 𝒰.glueMorphisms g hcompat = g ⟨V, hV⟩ := h1
  rw [h2]
  exact hg ⟨V, hV⟩

end scheme

section surj

private theorem surj_aux {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π) : Function.Surjective π := by
  have h := IsGoodQuotient.image_support_eq_support_map hπ ⊥
    (by rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot])
  intro y
  have hy : y ∈ ((⊥ : X.left.IdealSheafData).map π).support := by
    haveI : IsAffineHom π := hπ.1
    have hb : (⊥ : X.left.IdealSheafData).map π = ⊥ := by
      apply Scheme.IdealSheafData.ext
      funext V
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      obtain ⟨hinj, -⟩ := hπ.2.2 V.1 V.2
      simp only [Scheme.IdealSheafData.ideal_bot]
      exact Ideal.comap_bot_of_injective _ hinj
    rw [hb, Scheme.IdealSheafData.support_bot]
    trivial
  have : y ∈ π '' ((⊥ : X.left.IdealSheafData).support : Set X.left) := by
    rw [h]; exact hy
  obtain ⟨x, -, hx⟩ := this
  exact ⟨x, hx⟩

end surj

section reynolds_data

open Opposite CategoryTheory.Limits

open MonObj

section alg

open TensorProduct

variable {k : Type*} [CommRing k] {M : Type*} [AddCommMonoid M] [DecidableEq M]

/-- The coefficients of a tensor in `k[M] ⊗ N`. -/
private noncomputable def coeffs (k : Type*) [CommRing k] (M : Type*) [AddCommMonoid M]
    [DecidableEq M] (N : Type*) [AddCommGroup N] [Module k N] :
    AddMonoidAlgebra k M ⊗[k] N ≃ₗ[k] (M →₀ N) :=
  (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv (R := k) (M := M))
    (LinearEquiv.refl k N)).trans (TensorProduct.finsuppScalarLeft k N M)

private theorem coeffs_tmul_single {N : Type*} [AddCommGroup N] [Module k N] (χ : M) (r : k)
    (a : N) :
    coeffs k M N (AddMonoidAlgebra.single χ r ⊗ₜ[k] a) = Finsupp.single χ (r • a) := by
  simp [coeffs, TensorProduct.finsuppScalarLeft_apply_tmul]

private theorem coeffs_mem_of_mem_map {A : Type*} [CommRing A] [Algebra k A] (I : Ideal A)
    {x : AddMonoidAlgebra k M ⊗[k] A}
    (hx : x ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A))
    (ψ : M) : coeffs k M A x ψ ∈ I := by
  have h : x ∈ (I.map (Algebra.TensorProduct.includeRight :
      A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)).restrictScalars k := hx
  rw [Ideal.map_includeRight_eq] at h
  clear hx
  obtain ⟨y, rfl⟩ := h
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b i =>
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [add_tmul, map_add, Finsupp.add_apply]
      exact add_mem hx hy
    | single χ r =>
      rw [coeffs_tmul_single, Finsupp.single_apply]
      split_ifs
      · exact Submodule.smul_of_tower_mem _ r i.2
      · exact zero_mem _
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply]
    exact add_mem hx hy

private theorem map_comp_le_iff {A T S : Type*} [CommRing A] [CommRing T] [CommRing S]
    (Λ : T ≃+* S) (δ δ' : A →+* T) (aR pR : A →+* S)
    (ha : aR = (Λ : T →+* S).comp δ) (hp : pR = (Λ : T →+* S).comp δ') (I : Ideal A) :
    I.map aR ≤ I.map pR ↔ I.map δ ≤ I.map δ' := by
  have hcm : ∀ J : Ideal T, Ideal.comap (Λ : T →+* S) (Ideal.map (Λ : T →+* S) J) = J :=
    fun J => Ideal.comap_map_of_bijective (f := (Λ : T →+* S)) Λ.bijective
  rw [ha, hp, ← Ideal.map_map, ← Ideal.map_map]
  constructor
  · intro h
    have := Ideal.comap_mono (f := (Λ : T →+* S)) h
    rwa [hcm, hcm] at this
  · intro h
    exact Ideal.map_mono h

end alg

section W

open TensorProduct

private theorem restr_top_injective {P : Scheme.{u}} (U : P.Opens) (hU : U = ⊤) :
    Function.Injective (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst hU
  have : (homOfLE (le_top : (⊤ : P.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, P.presheaf.map_id]
  exact fun _ _ h => h

private theorem mem_aux {P Y : Scheme.{u}} (a pr : P ⟶ Y) (c0 : Γ(P, ⊤)) (x : Γ(Y, ⊤)) :
    ((a.app ⊤ ≫ P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      (P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0) *
        (pr.app ⊤ ≫ P.presheaf.map
          (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x) ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ = ⊤ := by simp
  have e1 : (a.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (a.appTop x) := rfl
  have e2 : (pr.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (pr.appTop x) := rfl
  rw [e1, e2, ← map_mul, (restr_top_injective _ hO).eq_iff]

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] (A : Type u) [CommRing A]
  [Algebra k A]

/-- The action of `Spec k[M]` on `Spec A`, read through `Γ(Spec k[M] × Spec A, ⊤) ≅ k[M] ⊗ A`, is
a ring map `δ : A → k[M] ⊗ A`; stability and homogeneity are expressed through `δ`. -/
private theorem exists_delta
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))] :
    ∃ δ : A →+* AddMonoidAlgebra k M ⊗[k] A,
      (∀ I : Ideal A,
        I.map ((Scheme.ΓSpecIso (.of A)).inv ≫
          (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom ≤
        I.map ((Scheme.ΓSpecIso (.of A)).inv ≫
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom →
        I.map δ ≤ I.map
          (Algebra.TensorProduct.includeRight : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)) ∧
      ∀ (χ : M) (x : Γ(((Spec (.of A)).asOver (Spec (.of k))).left, ⊤)),
        x ∈ homogeneousSections χ ((Spec (.of A)).asOver (Spec (.of k))) ⊤ ↔
          δ ((Scheme.ΓSpecIso (.of A)).hom x) =
            AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (Scheme.ΓSpecIso (.of A)).hom x := by
  let B := AddMonoidAlgebra k M
  let T := B ⊗[k] A
  let e' := pullbackSpecIso k B A
  have hfst : (fst ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left =
      e'.hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] A)) := by
    rw [Over.fst_left]
    show Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) = _
    rw [← pullbackSpecIso_inv_fst, Iso.hom_inv_id_assoc]
  have hsnd : (snd ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left =
      e'.hom ≫
        Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A) : A →+* B ⊗[k] A)) := by
    rw [Over.snd_left]
    show Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) = _
    rw [← pullbackSpecIso_inv_snd, Iso.hom_inv_id_assoc]
  let Θ : Γ(Spec (.of T), ⊤) ⟶ Γ((((Spec (.of B)).asOver (Spec (.of k))) ⊗
      ((Spec (.of A)).asOver (Spec (.of k)))).left, ⊤) := e'.hom.appTop
  have hΘ : Function.Bijective (ConcreteCategory.hom Θ) := by
    have : IsIso Θ := Scheme.Γ.map_isIso e'.hom.op
    exact ConcreteCategory.bijective_of_isIso Θ
  let Λ : T ≃+* Γ((((Spec (.of B)).asOver (Spec (.of k))) ⊗
      ((Spec (.of A)).asOver (Spec (.of k)))).left, ⊤) :=
    ((Scheme.ΓSpecIso (.of T)).symm.commRingCatIsoToRingEquiv).trans
      (RingEquiv.ofBijective (ConcreteCategory.hom Θ) hΘ)
  have hΛ : ∀ t, Λ t = Θ ((Scheme.ΓSpecIso (.of T)).inv t) := fun _ => rfl
  have h1 : ∀ {Q : Scheme.{u}} (f : Spec (.of T) ⟶ Q) (y : Γ(Q, ⊤)),
      (e'.hom ≫ f).appTop y = Θ (f.appTop y) := by
    intro Q f y
    rw [Scheme.Hom.comp_appTop]
    rfl
  have key : ∀ {A'' : CommRingCat.{u}} (φ : A'' ⟶ .of T) (y : A''),
      Λ (φ y) = (e'.hom ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso A'').inv y) := by
    intro A'' φ y
    rw [h1, hΛ]
    congr 1
    exact congr($(Scheme.ΓSpecIso_inv_naturality φ) y)
  have F1 : ∀ y : A, Λ (Algebra.TensorProduct.includeRight y) =
      (snd ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of A)).inv y) := by
    intro y
    rw [hsnd]
    exact key (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A) : A →+* B ⊗[k] A)) y
  have F2 : ∀ χ : M, Λ (AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (1 : A)) =
      (fst ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of B)).inv (AddMonoidAlgebra.of' k M χ)) := by
    intro χ
    rw [hfst]
    exact key (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] A)) (AddMonoidAlgebra.of' k M χ)
  let aR := ((Scheme.ΓSpecIso (.of A)).inv ≫
          (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom
  obtain ⟨δ, hδ⟩ : ∃ δ : A →+* T, aR = (Λ : T →+* _).comp δ :=
    ⟨(Λ.symm : _ →+* T).comp aR, by ext y; simp⟩
  refine ⟨δ, fun I => ?_, fun χ x => ?_⟩
  · have hpR : ((Scheme.ΓSpecIso (.of A)).inv ≫
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom =
        (Λ : _ →+* _).comp (Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A).toRingHom := by
      ext y
      exact (F1 y).symm
    exact (map_comp_le_iff Λ δ _ aR _ hδ hpR I).1
  · refine (mem_aux _ _ _ x).trans ?_
    obtain ⟨a0, rfl⟩ : ∃ a0, x = (Scheme.ΓSpecIso (.of A)).inv a0 :=
      ⟨(Scheme.ΓSpecIso (.of A)).hom x,
        (ConcreteCategory.congr_hom (Iso.hom_inv_id (Scheme.ΓSpecIso (.of A))) x).symm⟩
    have hh : (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv a0) = a0 := by simp
    rw [hh, ← F2, ← F1, ← map_mul]
    have hl : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of A)).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of A)).inv a0) = Λ (δ a0) := by
      have := DFunLike.congr_fun hδ a0
      exact this
    rw [hl, Λ.injective.eq_iff]
    have : AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (1 : A) *
        Algebra.TensorProduct.includeRight a0 =
        AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] a0 := by
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]
      simp
    rw [this]

end W

section reynolds

open TensorProduct

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] (A : Type u) [CommRing A]
  [Algebra k A]

/-- The Reynolds operator of the grading of `A` by the action of `Spec k[M]`: it is the projection
to the invariants `A_0`, and it preserves every stable ideal. -/
private theorem exists_reynolds
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))] :
    ∃ ρ : A →+ A,
      (∀ a, (Scheme.ΓSpecIso (.of A)).inv (ρ a) ∈
        homogeneousSections (0 : M) ((Spec (.of A)).asOver (Spec (.of k))) ⊤) ∧
      (∀ a, (Scheme.ΓSpecIso (.of A)).inv a ∈
        homogeneousSections (0 : M) ((Spec (.of A)).asOver (Spec (.of k))) ⊤ → ρ a = a) ∧
      (∀ J : Ideal A,
        J.map ((Scheme.ΓSpecIso (.of A)).inv ≫
          (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            (X := (Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom ≤
        J.map ((Scheme.ΓSpecIso (.of A)).inv ≫
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop).hom →
        ∀ a ∈ J, ρ a ∈ J) := by
  classical
  obtain ⟨δ, hδJ, hδ⟩ := exists_delta (k := k) (M := M) A
  obtain ⟨-, hrange⟩ := homogeneousSections_injective_and_range_eq (k := k) (M := M) A
  have hmem := (Set.ext_iff.1 hrange _).1
    ⟨‹ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))›, rfl⟩
  obtain ⟨𝒜, h𝒜, hi, hg⟩ := hmem
  letI : DirectSum.Decomposition 𝒜 := hi.chooseDecomposition
  letI : GradedRing 𝒜 := { hg with }
  have hpiece : ∀ (χ : M) (a : A), a ∈ 𝒜 χ ↔ ∃ x ∈ homogeneousSections χ
      ((Spec (.of A)).asOver (Spec (.of k))) ⊤, (Scheme.ΓSpecIso (.of A)).hom x = a := by
    intro χ a
    have h : (𝒜 χ).toAddSubgroup = AddSubgroup.map
        (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom
        (homogeneousSections χ ((Spec (.of A)).asOver (Spec (.of k))) ⊤) := h𝒜 χ
    constructor
    · intro ha
      have h2 : a ∈ (𝒜 χ).toAddSubgroup := ha
      rw [h] at h2
      exact AddSubgroup.mem_map.1 h2
    · intro hx
      have h2 : a ∈ AddSubgroup.map (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom
          (homogeneousSections χ ((Spec (.of A)).asOver (Spec (.of k))) ⊤) :=
        AddSubgroup.mem_map.2 hx
      rw [← h] at h2
      exact h2
  have hzero : ∀ a : A, a ∈ 𝒜 0 ↔ (Scheme.ΓSpecIso (.of A)).inv a ∈
      homogeneousSections (0 : M) ((Spec (.of A)).asOver (Spec (.of k))) ⊤ := by
    intro a
    rw [hpiece]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : (Scheme.ΓSpecIso (.of A)).inv ((Scheme.ΓSpecIso (.of A)).hom x) = x :=
        ConcreteCategory.congr_hom (Iso.hom_inv_id (Scheme.ΓSpecIso (.of A))) x
      rw [this]
      exact hx
    · intro h
      exact ⟨_, h, ConcreteCategory.congr_hom (Iso.inv_hom_id (Scheme.ΓSpecIso (.of A))) a⟩
  let ρ : A →+ A :=
    { toFun := fun a => (DirectSum.decompose 𝒜 a 0 : A)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨ρ, fun a => (hzero _).1 (DirectSum.decompose 𝒜 a 0).2, fun a ha => ?_,
    fun J hJ f hf => ?_⟩
  · exact DirectSum.decompose_of_mem_same 𝒜 ((hzero a).2 ha)
  · show (DirectSum.decompose 𝒜 f 0 : A) ∈ J
    have hδf : δ f ∈ J.map (Algebra.TensorProduct.includeRight :
        A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A) :=
      hδJ J hJ (Ideal.mem_map_of_mem _ hf)
    have hsum := DirectSum.sum_support_decompose 𝒜 f
    have hδsum : δ f = ∑ χ ∈ (DirectSum.decompose 𝒜 f).support,
        AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (DirectSum.decompose 𝒜 f χ : A) := by
      conv_lhs => rw [← hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      obtain ⟨x, hx, hxe⟩ := (hpiece χ _).1 (DirectSum.decompose 𝒜 f χ).2
      rw [← hxe]
      exact (hδ χ x).1 hx
    have hc := coeffs_mem_of_mem_map J hδf 0
    rw [hδsum, map_sum, Finsupp.finset_sum_apply] at hc
    simp only [coeffs_tmul_single, one_smul, Finsupp.single_apply] at hc
    rw [Finset.sum_ite_eq' (DirectSum.decompose 𝒜 f).support 0
      (fun χ => (DirectSum.decompose 𝒜 f χ : A))] at hc
    split_ifs at hc with h0
    · exact hc
    · have : DirectSum.decompose 𝒜 f 0 = 0 := by
        simpa using h0
      rw [this]
      exact zero_mem _

end reynolds

section affineStable

private theorem ideal_preimage_top {S P : Scheme.{u}} [IsAffine S] [IsAffine P] (k : P ⟶ S)
    (J : P.IdealSheafData) :
    J.ideal ⟨k ⁻¹ᵁ ⊤, (isAffineOpen_top S).preimage k⟩ = J.ideal ⟨⊤, isAffineOpen_top P⟩ := by
  congr 1

private theorem ofIdealTop_ideal_top {P : Scheme.{u}} [IsAffine P] (J : Ideal Γ(P, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top P⟩ = J := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

/-- If two morphisms between affine schemes pull back an ideal sheaf to the same ideal sheaf,
then the ideal generated by its global sections is the same for both. -/
private theorem stable_aux {S P : Scheme.{u}} [IsAffine S] [IsAffine P] (I' : S.IdealSheafData)
    (f g : P ⟶ S) (h : I'.comap f = I'.comap g) :
    (I'.ideal ⟨⊤, isAffineOpen_top S⟩).map f.appTop.hom ≤
      (I'.ideal ⟨⊤, isAffineOpen_top S⟩).map g.appTop.hom := by
  have h1 : I' ≤ (I'.comap f).map f := Scheme.IdealSheafData.le_map_comap I' f
  have h1' : I'.ideal ⟨⊤, isAffineOpen_top S⟩ ≤
      ((I'.comap f).map f).ideal ⟨⊤, isAffineOpen_top S⟩ :=
    h1 ⟨⊤, isAffineOpen_top S⟩
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ideal_preimage_top] at h1'
  have h2 : (I'.comap g) ≤ Scheme.IdealSheafData.ofIdealTop
      ((I'.ideal ⟨⊤, isAffineOpen_top S⟩).map g.appTop.hom) := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    apply Scheme.IdealSheafData.le_of_isAffine
    show I'.ideal ⟨⊤, isAffineOpen_top S⟩ ≤
      ((Scheme.IdealSheafData.ofIdealTop _).map g).ideal ⟨⊤, isAffineOpen_top S⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ideal_preimage_top, ofIdealTop_ideal_top]
    exact Ideal.le_comap_map
  rw [h] at h1'
  have h3 := h2 ⟨⊤, isAffineOpen_top P⟩
  rw [ofIdealTop_ideal_top] at h3
  exact (Ideal.map_le_iff_le_comap.2 h1').trans h3

end affineStable

section restrict

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]

/-- The diagonalizable group scheme. -/
private noncomputable abbrev Gm (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

private noncomputable def algHom {X : Over (Spec (.of k))} {U : X.left.Opens}
    (hU : IsAffineOpen U) : k →+* Γ(X.left, U) :=
  (Spec.preimage (hU.fromSpec ≫ X.hom)).hom

private theorem fromSpec_comp_hom {X : Over (Spec (.of k))} {U : X.left.Opens}
    (hU : IsAffineOpen U) :
    hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algHom hU)) := by
  show _ = Spec.map (Spec.preimage (hU.fromSpec ≫ X.hom))
  rw [Spec.map_preimage]

variable {X : Over (Spec (.of k))} [ModObj (Gm k M) X] {U : X.left.Opens} (hU : IsAffineOpen U)
  [Algebra k Γ(X.left, U)]
  (hcomp : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))))

/-- The affine open as an object over `Spec k`. -/
private noncomputable abbrev Xa (X : Over (Spec (.of k))) (U : X.left.Opens)
    [Algebra k Γ(X.left, U)] : Over (Spec (.of k)) :=
  (Spec (.of Γ(X.left, U))).asOver (Spec (.of k))

include hcomp in
private noncomputable def ιa : Xa X U ⟶ X :=
  Over.homMk hU.fromSpec hcomp

private noncomputable abbrev actL (X : Over (Spec (.of k))) [ModObj (Gm k M) X] :
    (Gm k M ⊗ X).left ⟶ X.left := (ModObj.smul (M := Gm k M) (X := X)).left

private noncomputable abbrev prL (X : Over (Spec (.of k))) :
    (Gm k M ⊗ X).left ⟶ X.left := (snd (Gm k M) X).left

include hcomp in
private theorem κ_snd :
    (Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X =
      (snd (Gm k M) (Xa X U)).left ≫ hU.fromSpec := by
  have := whiskerLeft_snd (Gm k M) (ιa hU hcomp)
  exact congrArg Over.Hom.left this

include hcomp in
private theorem κ_fst :
    (Gm k M ◁ ιa hU hcomp).left ≫ (fst (Gm k M) X).left =
      (fst (Gm k M) (Xa X U)).left := by
  have := whiskerLeft_fst (Gm k M) (ιa hU hcomp)
  exact congrArg Over.Hom.left this

variable (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U)

include hcomp hst in
private theorem range_sub :
    Set.range ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X) ⊆ Set.range hU.fromSpec := by
  rintro _ ⟨p, rfl⟩
  rw [hU.range_fromSpec]
  have h1 : ((Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X) p ∈ (U : Set X.left) := by
    rw [κ_snd hU hcomp, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h2 : (Gm k M ◁ ιa hU hcomp).left p ∈ (prL (M := M) X) ⁻¹ᵁ U := h1
  rw [← hst] at h2
  exact h2

include hcomp hst in
private noncomputable def smulLeft : (Gm k M ⊗ Xa X U).left ⟶ Spec Γ(X.left, U) :=
  IsOpenImmersion.lift hU.fromSpec ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X)
    (range_sub hU hcomp hst)

include hcomp hst in
private theorem smulLeft_fac :
    smulLeft hU hcomp hst ≫ hU.fromSpec =
      (Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X :=
  IsOpenImmersion.lift_fac _ _ _

include hcomp hst in
private noncomputable def smulA : Gm k M ⊗ Xa X U ⟶ Xa X U :=
  Over.homMk (smulLeft hU hcomp hst) (by
    show smulLeft hU hcomp hst ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) = _
    rw [← hcomp, ← Category.assoc, smulLeft_fac, Category.assoc]
    have h1 : actL (M := M) X ≫ X.hom = (Gm k M ⊗ X).hom := Over.w _
    have h2 : (Gm k M ◁ ιa hU hcomp).left ≫ (Gm k M ⊗ X).hom = (Gm k M ⊗ Xa X U).hom :=
      Over.w _
    rw [h1]
    exact h2)

include hcomp hst in
private theorem smulA_ι :
    smulA hU hcomp hst ≫ ιa hU hcomp =
      (Gm k M ◁ ιa hU hcomp) ≫ ModObj.smul (M := Gm k M) (X := X) :=
  Over.OverMorphism.ext (smulLeft_fac hU hcomp hst)

include hcomp in
private theorem mono_ιa : Mono (ιa hU hcomp) := by
  haveI : Mono (ιa hU hcomp).left := by
    show Mono hU.fromSpec
    haveI := hU.isOpenImmersion_fromSpec
    infer_instance
  exact Over.mono_of_mono_left _

include hcomp hst in
@[instance_reducible]
private noncomputable def modObjA : ModObj (Gm k M) (Xa X U) where
  smul := smulA hU hcomp hst
  one_smul := by
    haveI := mono_ιa hU hcomp
    show η[Gm k M] ▷ Xa X U ≫ smulA hU hcomp hst = (λ_ (Xa X U)).hom
    rw [← cancel_mono (ιa hU hcomp), Category.assoc, smulA_ι hU hcomp hst, ← Category.assoc,
      ← whisker_exchange, Category.assoc, ModObj.one_smul_self, leftUnitor_naturality]
  mul_smul := by
    haveI := mono_ιa hU hcomp
    show μ[Gm k M] ▷ Xa X U ≫ smulA hU hcomp hst =
      (α_ (Gm k M) (Gm k M) (Xa X U)).hom ≫ Gm k M ◁ smulA hU hcomp hst ≫ smulA hU hcomp hst
    rw [← cancel_mono (ιa hU hcomp), Category.assoc, smulA_ι hU hcomp hst, ← Category.assoc,
      ← whisker_exchange, Category.assoc, ModObj.mul_smul_self, ← Category.assoc,
      associator_naturality_right]
    simp only [Category.assoc]
    rw [smulA_ι hU hcomp hst, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, smulA_ι hU hcomp hst]

private theorem pb_congr {C : Type*} [Category C] {P A B Z : C} {f : P ⟶ A} {g : P ⟶ B}
    {h : A ⟶ Z} {i i' : B ⟶ Z} (e : i = i') (H : IsPullback f g h i) : IsPullback f g h i' :=
  e ▸ H

include hcomp in
private theorem isPullback_κ :
    IsPullback (Gm k M ◁ ιa hU hcomp).left (snd (Gm k M) (Xa X U)).left (prL (M := M) X)
      hU.fromSpec := by
  have hR : IsPullback (fst (Gm k M) X).left (snd (Gm k M) X).left (Gm k M).hom X.hom := by
    rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  have hO0 : IsPullback (fst (Gm k M) (Xa X U)).left (snd (Gm k M) (Xa X U)).left
      (Gm k M).hom (Xa X U).hom := by
    rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  have hO : IsPullback (fst (Gm k M) (Xa X U)).left (snd (Gm k M) (Xa X U)).left
      (Gm k M).hom (hU.fromSpec ≫ X.hom) := pb_congr hcomp.symm hO0
  refine IsPullback.of_right ?_ (κ_snd hU hcomp) hR
  rw [κ_fst hU hcomp]
  exact hO

include hcomp in
private theorem isOpenImmersion_κ : IsOpenImmersion (Gm k M ◁ ιa hU hcomp).left := by
  haveI := hU.isOpenImmersion_fromSpec
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_κ hU hcomp).flip
    (inferInstance : IsOpenImmersion hU.fromSpec)

include hcomp in
private theorem opensRange_κ :
    haveI := isOpenImmersion_κ (M := M) hU hcomp
    Scheme.Hom.opensRange (Gm k M ◁ ιa hU hcomp).left = (prL (M := M) X) ⁻¹ᵁ U := by
  haveI := hU.isOpenImmersion_fromSpec
  haveI := isOpenImmersion_κ (M := M) hU hcomp
  have h := (isPullback_κ (M := M) hU hcomp).isoPullback_hom_fst
  have hr := Scheme.Pullback.range_fst (prL (M := M) X) hU.fromSpec
  rw [hU.range_fromSpec] at hr
  ext z
  show z ∈ Set.range (Gm k M ◁ ιa hU hcomp).left ↔ prL (M := M) X z ∈ (U : Set X.left)
  rw [← Set.mem_preimage, ← hr]
  set e := (isPullback_κ (M := M) hU hcomp).isoPullback
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨e.hom w, ?_⟩
    rw [← h]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨e.inv w, ?_⟩
    rw [← h]
    show (e.hom ≫ pullback.fst _ _) (e.inv w) = _
    rw [Scheme.Hom.comp_apply]
    congr 1
    exact congr($(e.inv_hom_id) w)

private theorem mem_zero_iff {Y : Over (Spec (.of k))} [ModObj (Gm k M) Y] (V : Y.left.Opens)
    (s : Γ(Y.left, V)) :
    s ∈ homogeneousSections (0 : M) Y V ↔
      Scheme.Hom.appLE (actL (M := M) Y) V (actL (M := M) Y ⁻¹ᵁ V ⊓ prL (M := M) Y ⁻¹ᵁ V)
        inf_le_left s =
      Scheme.Hom.appLE (prL (M := M) Y) V (actL (M := M) Y ⁻¹ᵁ V ⊓ prL (M := M) Y ⁻¹ᵁ V)
        inf_le_right s := by
  have hc : (Gm k M ⊗ Y).left.presheaf.map (homOfLE (le_top :
      actL (M := M) Y ⁻¹ᵁ V ⊓ prL (M := M) Y ⁻¹ᵁ V ≤ ⊤)).op
      ((fst (Gm k M) Y).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M 0))) = 1 := by
    rw [AddMonoidAlgebra.of'_apply, ← AddMonoidAlgebra.one_def]
    erw [map_one, map_one, map_one]
  constructor
  · intro h
    unfold homogeneousSections at h
    change _ = _ at h
    simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp] at h
    rw [hc, _root_.one_mul] at h
    exact h
  · intro h
    unfold homogeneousSections
    change _ = _
    simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp]
    rw [hc, _root_.one_mul]
    exact h

private theorem appLE_congr_hom {P Q : Scheme.{u}} {f g : P ⟶ Q} (h : f = g) (U : Q.Opens)
    (V : P.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst h
  rfl

private theorem nat_aux {P Q Y Z : Scheme.{u}} (κ : Q ⟶ P) (g : P ⟶ Y) (j : Z ⟶ Y) (g' : Q ⟶ Z)
    (hg : κ ≫ g = g' ≫ j) (U : Y.Opens) (O : P.Opens) (OA : Q.Opens) (W : Z.Opens)
    (e1 : O ≤ g ⁻¹ᵁ U) (hle : OA ≤ κ ⁻¹ᵁ O) (e1' : W ≤ j ⁻¹ᵁ U) (e2' : OA ≤ g' ⁻¹ᵁ W) :
    Scheme.Hom.appLE g U O e1 ≫ Scheme.Hom.appLE κ O OA hle =
      Scheme.Hom.appLE j U W e1' ≫ Scheme.Hom.appLE g' W OA e2' := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_hom hg _ _ _ _

private theorem appLE_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) :
    Scheme.Hom.appLE hU.fromSpec U ⊤ h = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  exact (congrArg (fun f => (Spec Γ(X, U)).presheaf.map f) (Subsingleton.elim _ (𝟙 _))).trans
    (CategoryTheory.Functor.map_id _ _)

private theorem appLE_injective_of_image_top {P Q : Scheme.{u}} (f : P ⟶ Q) [IsOpenImmersion f]
    (O : Q.Opens) (hO : f ''ᵁ ⊤ = O) (V : P.Opens) (hV : V = ⊤) (h : V ≤ f ⁻¹ᵁ O) :
    Function.Injective (Scheme.Hom.appLE f O V h) := by
  subst hO hV
  have h2 := (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).hom).1
  rwa [Scheme.Hom.appIso_hom'] at h2

include hcomp hst in
private theorem cmp (s : Γ(X.left, U)) :
    s ∈ homogeneousSections (0 : M) X U ↔
      (letI := modObjA hU hcomp hst
       (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv s ∈
         homogeneousSections (0 : M) (Xa X U) ⊤) := by
  letI := modObjA hU hcomp hst
  haveI := hU.isOpenImmersion_fromSpec
  haveI := isOpenImmersion_κ (M := M) hU hcomp
  refine (mem_zero_iff (M := M) (Y := X) U s).trans
    (Iff.trans ?_ (mem_zero_iff (M := M) (Y := Xa X U) ⊤ _).symm)
  set κ := (Gm k M ◁ ιa hU hcomp).left with hκ
  have hO : (actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U) = κ ''ᵁ ⊤ := by
    rw [hst, inf_idem, Scheme.Hom.image_top_eq_opensRange, opensRange_κ hU hcomp]
  have hOA : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) = ⊤ := by simp
  have hle : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) ≤
      κ ⁻¹ᵁ (actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U) := by
    rw [hO, hOA, Scheme.Hom.preimage_image_eq]
  have hinj := appLE_injective_of_image_top κ _ hO.symm _ hOA hle
  have e1' : (⊤ : (Spec Γ(X.left, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  have e2a : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) ≤
      actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ := inf_le_left
  have e2p : (actL (M := M) (Xa X U) ⁻¹ᵁ ⊤ ⊓ prL (M := M) (Xa X U) ⁻¹ᵁ ⊤) ≤
      prL (M := M) (Xa X U) ⁻¹ᵁ ⊤ := inf_le_right
  have hga : κ ≫ actL (M := M) X = actL (M := M) (Xa X U) ≫ hU.fromSpec :=
    (smulLeft_fac hU hcomp hst).symm
  have hgp : κ ≫ prL (M := M) X = prL (M := M) (Xa X U) ≫ hU.fromSpec := κ_snd hU hcomp
  have Na : ∀ s : Γ(X.left, U),
      Scheme.Hom.appLE κ _ _ hle (Scheme.Hom.appLE (actL (M := M) X) U _ inf_le_left s) =
        Scheme.Hom.appLE (actL (M := M) (Xa X U)) ⊤ _ e2a
          ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv s) := by
    intro s
    have := congr($(nat_aux κ (actL (M := M) X) hU.fromSpec (actL (M := M) (Xa X U)) hga U _ _ ⊤
      inf_le_left hle e1' e2a) s)
    rwa [appLE_fromSpec hU e1'] at this
  have Np : ∀ s : Γ(X.left, U),
      Scheme.Hom.appLE κ _ _ hle (Scheme.Hom.appLE (prL (M := M) X) U _ inf_le_right s) =
        Scheme.Hom.appLE (prL (M := M) (Xa X U)) ⊤ _ e2p
          ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv s) := by
    intro s
    have := congr($(nat_aux κ (prL (M := M) X) hU.fromSpec (prL (M := M) (Xa X U)) hgp U _ _ ⊤
      inf_le_right hle e1' e2p) s)
    rwa [appLE_fromSpec hU e1'] at this
  exact ⟨fun h => by rw [← Na s, ← Np s, h], fun h => hinj ((Na s).trans (h.trans (Np s).symm))⟩

private theorem mem_ideal_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (a : Γ(X, U)) :
    a ∈ I.ideal ⟨U, hU⟩ ↔ (Scheme.ΓSpecIso Γ(X, U)).inv a ∈
      (I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  haveI := hU.isOpenImmersion_fromSpec
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
  have himg : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    ext x
    exact Set.ext_iff.1 hU.range_fromSpec x
  have hle : U ≤ hU.fromSpec ''ᵁ ⊤ := himg.symm.le
  set r : Γ(X, hU.fromSpec ''ᵁ ⊤) ⟶ Γ(X, U) := X.presheaf.map (homOfLE hle).op with hrdef
  have hr : r ≫ (Scheme.ΓSpecIso Γ(X, U)).inv = (Scheme.Hom.appIso hU.fromSpec ⊤).hom := by
    have e1' : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
      rw [hU.fromSpec_preimage_self]
    rw [Scheme.Hom.appIso_hom', hrdef, ← appLE_fromSpec hU e1']
    exact Scheme.Hom.map_appLE hU.fromSpec e1' (homOfLE hle).op
  have hrinj : Function.Injective r := by
    intro x y hxy
    have h2 : (Scheme.Hom.appIso hU.fromSpec ⊤).hom x =
        (Scheme.Hom.appIso hU.fromSpec ⊤).hom y := by
      rw [← hr]
      exact congrArg (Scheme.ΓSpecIso Γ(X, U)).inv hxy
    exact (ConcreteCategory.bijective_of_isIso (Scheme.Hom.appIso hU.fromSpec ⊤).hom).1 h2
  have hβ : ∀ y : Γ(X, U), r ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
      ((Scheme.ΓSpecIso Γ(X, U)).inv y)) = y := by
    intro y
    have h1 : (Scheme.ΓSpecIso Γ(X, U)).inv (r ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
        ((Scheme.ΓSpecIso Γ(X, U)).inv y))) = (Scheme.ΓSpecIso Γ(X, U)).inv y := by
      have := congr($(hr) ((Scheme.Hom.appIso hU.fromSpec ⊤).inv
        ((Scheme.ΓSpecIso Γ(X, U)).inv y)))
      rw [CommRingCat.comp_apply] at this
      rw [this]
      exact congr($((Scheme.Hom.appIso hU.fromSpec ⊤).inv_hom_id)
        ((Scheme.ΓSpecIso Γ(X, U)).inv y))
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).1 h1
  have hsurj : Function.Surjective r.hom := fun y =>
    ⟨(Scheme.Hom.appIso hU.fromSpec ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv y), hβ y⟩
  have hmap := Scheme.IdealSheafData.map_ideal (I := I) (U := ⟨U, hU⟩)
    (V := ⟨_, (isAffineOpen_top (Spec Γ(X, U))).image_of_isOpenImmersion hU.fromSpec⟩) hle
  constructor
  · intro ha
    rw [← hmap] at ha
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 ha
    obtain rfl : b = (Scheme.Hom.appIso hU.fromSpec ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv a) :=
      hrinj (hba.trans (hβ a).symm)
    exact hb
  · intro hb
    rw [← hmap, ← hβ a]
    exact Ideal.mem_map_of_mem _ hb

include hcomp hst in
private theorem comap_stable (I : X.left.IdealSheafData)
    (hI : I.comap (actL (M := M) X) = I.comap (prL (M := M) X)) :
    (I.comap hU.fromSpec).comap (smulLeft hU hcomp hst) =
      (I.comap hU.fromSpec).comap (snd (Gm k M) (Xa X U)).left := by
  have e1 := (Scheme.IdealSheafData.comap_comp I (smulLeft hU hcomp hst) hU.fromSpec).symm
  have e2 := (Scheme.IdealSheafData.comap_comp I (snd (Gm k M) (Xa X U)).left hU.fromSpec).symm
  have e3 : I.comap (smulLeft hU hcomp hst ≫ hU.fromSpec) =
      I.comap ((Gm k M ◁ ιa hU hcomp).left ≫ actL (M := M) X) := by
    rw [smulLeft_fac hU hcomp hst]
  have e5 : I.comap ((snd (Gm k M) (Xa X U)).left ≫ hU.fromSpec) =
      I.comap ((Gm k M ◁ ιa hU hcomp).left ≫ prL (M := M) X) := by
    rw [κ_snd hU hcomp]
  have e4 := Scheme.IdealSheafData.comap_comp I (Gm k M ◁ ιa hU hcomp).left (actL (M := M) X)
  have e4' := Scheme.IdealSheafData.comap_comp I (Gm k M ◁ ιa hU hcomp).left (prL (M := M) X)
  exact e1.trans (e3.trans (e4.trans ((congrArg
    (fun J => J.comap (Gm k M ◁ ιa hU hcomp).left) hI).trans
    (e4'.symm.trans (e5.symm.trans e2.symm)))))

include hcomp hst in
private theorem exists_reynolds_open :
    ∃ ρ : Γ(X.left, U) →+ Γ(X.left, U),
      (∀ a, ρ a ∈ homogeneousSections (0 : M) X U) ∧
      (∀ a ∈ homogeneousSections (0 : M) X U, ρ a = a) ∧
      (∀ I : X.left.IdealSheafData,
        I.comap (actL (M := M) X) = I.comap (prL (M := M) X) →
        ∀ a ∈ I.ideal ⟨U, hU⟩, ρ a ∈ I.ideal ⟨U, hU⟩) := by
  letI := modObjA hU hcomp hst
  haveI : IsAffine (Gm k M ⊗ Xa X U).left := by
    haveI : IsAffine (Xa X U).left := inferInstanceAs (IsAffine (Spec (.of Γ(X.left, U))))
    haveI : IsAffineHom (Gm k M).hom := inferInstanceAs
      (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))))
    haveI : IsAffineHom (snd (Gm k M) (Xa X U)).left := by
      rw [Over.snd_left]
      exact MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback (Gm k M).hom (Xa X U).hom) inferInstance
    exact isAffine_of_isAffineHom (snd (Gm k M) (Xa X U)).left
  obtain ⟨ρ, h1, h2, h4⟩ := exists_reynolds (k := k) (M := M) Γ(X.left, U)
  refine ⟨ρ, fun a => (cmp hU hcomp hst (ρ a)).2 (h1 a),
    fun a ha => h2 a ((cmp hU hcomp hst a).1 ha), fun I hI => ?_⟩
  have hJJ' : (I.ideal ⟨U, hU⟩).map (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv.hom =
      (I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    have : I.ideal ⟨U, hU⟩ = ((I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv.hom :=
      Ideal.ext fun a => mem_ideal_iff hU I a
    rw [this]
    exact Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2 _
  have hJ : (I.ideal ⟨U, hU⟩).map ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv ≫
          (ModObj.smul (M := Gm k M) (X := Xa X U)).left.appTop).hom ≤
        (I.ideal ⟨U, hU⟩).map ((Scheme.ΓSpecIso (.of Γ(X.left, U))).inv ≫
          (snd (Gm k M) (Xa X U)).left.appTop).hom := by
    have this := stable_aux (I.comap hU.fromSpec) (smulLeft hU hcomp hst)
      (snd (Gm k M) (Xa X U)).left (comap_stable hU hcomp hst I hI)
    have hmc : ∀ {B C D : CommRingCat.{u}} (f : B ⟶ C) (g : C ⟶ D) (J : Ideal B),
        J.map (f ≫ g).hom = (J.map f.hom).map g.hom := fun f g J => (Ideal.map_map f.hom g.hom).symm
    calc _ = ((I.ideal ⟨U, hU⟩).map (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv.hom).map
            (smulLeft hU hcomp hst).appTop.hom := hmc _ _ _
      _ = ((I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).map
            (smulLeft hU hcomp hst).appTop.hom :=
          congrArg (fun J : Ideal _ => J.map (smulLeft hU hcomp hst).appTop.hom) hJJ'
      _ ≤ ((I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩).map
            (snd (Gm k M) (Xa X U)).left.appTop.hom := this
      _ = ((I.ideal ⟨U, hU⟩).map (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv.hom).map
            (snd (Gm k M) (Xa X U)).left.appTop.hom :=
          (congrArg (fun J : Ideal _ => J.map (snd (Gm k M) (Xa X U)).left.appTop.hom) hJJ').symm
      _ = _ := (hmc _ _ _).symm
  exact h4 _ hJ

end restrict

section cover

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
  [ModObj (Gm k M) X] {Y Y'' : Scheme.{u}} {π : X.left ⟶ Y}

private theorem preimage_stable (hinv : actL (M := M) X ≫ π = prL (M := M) X ≫ π)
    (V : Y.Opens) :
    actL (M := M) X ⁻¹ᵁ (π ⁻¹ᵁ V) = prL (M := M) X ⁻¹ᵁ (π ⁻¹ᵁ V) := by
  ext p
  show π (actL (M := M) X p) ∈ V ↔ π (prL (M := M) X p) ∈ V
  have e : π (actL (M := M) X p) = π (prL (M := M) X p) := by
    have := congr($(hinv) p)
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this
  rw [e]

/-- Pullbacks of sections along an invariant morphism are invariant. -/
private theorem appLE_mem_homogeneousSections (φ : X.left ⟶ Y'')
    (hφ : actL (M := M) X ≫ φ = prL (M := M) X ≫ φ) {W : Y''.Opens} {U : X.left.Opens}
    (h : U ≤ φ ⁻¹ᵁ W) (s : Γ(Y'', W)) :
    (φ.appLE W U h).hom s ∈ homogeneousSections (0 : M) X U := by
  rw [mem_zero_iff]
  have e1 := Scheme.Hom.appLE_comp_appLE (actL (M := M) X) φ W U
    (actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U) h inf_le_left
  have e2 := Scheme.Hom.appLE_comp_appLE (prL (M := M) X) φ W U
    (actL (M := M) X ⁻¹ᵁ U ⊓ prL (M := M) X ⁻¹ᵁ U) h inf_le_right
  have a1 := congr($(e1) s)
  have a2 := congr($(e2) s)
  simp only [CommRingCat.comp_apply] at a1 a2
  rw [a1, a2]
  exact congr($(appLE_congr_hom hφ W _ _ _) s)

/-- Every point of `Y` has an affine open neighbourhood `V` whose preimage maps into an affine
open of `Y''`. -/
private theorem exists_good_nhd (hπ : IsGoodQuotient M π) (φ : X.left ⟶ Y'')
    (hφ : actL (M := M) X ≫ φ = prL (M := M) X ≫ φ) (y : Y) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ y ∈ V ∧
      ∃ W : Y''.Opens, IsAffineOpen W ∧ π ⁻¹ᵁ V ≤ φ ⁻¹ᵁ W := by
  classical
  obtain ⟨haff, hinv, hV⟩ := hπ
  haveI : IsAffineHom π := haff
  obtain ⟨V, hVaff, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  set U := π ⁻¹ᵁ V with hUdef
  have hU : IsAffineOpen U := hVaff.preimage π
  have hst : actL (M := M) X ⁻¹ᵁ U = prL (M := M) X ⁻¹ᵁ U := preimage_stable hinv V
  letI : Algebra k Γ(X.left, U) := (algHom hU).toAlgebra
  have hcomp : hU.fromSpec ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) := fromSpec_comp_hom hU
  obtain ⟨ρ, hρ1, hρ2, hρ4⟩ := exists_reynolds_open hU hcomp hst
  obtain ⟨hinj, hrange⟩ := hV V hVaff
  have hrng : ∀ s, s ∈ homogeneousSections (0 : M) X U ↔ s ∈ Set.range (π.app V) := by
    intro s
    rw [hrange]
    rfl
  -- the stable ideal sheaves cutting out `X \ φ⁻¹ W`
  let Ib : Y''.Opens → X.left.IdealSheafData := fun W =>
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨(W : Set Y'')ᶜ, W.2.isClosed_compl⟩ : TopologicalSpace.Closeds Y'')).comap φ
  have hIb : ∀ W, (Ib W).comap (actL (M := M) X) = (Ib W).comap (prL (M := M) X) := by
    intro W
    simp only [Ib]
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hφ]
  have hsupp : ∀ (W : Y''.Opens) (x : X.left), x ∈ (Ib W).support ↔ φ x ∉ W := by
    intro W x
    have h1 : x ∈ (Ib W).support ↔ φ x ∈ (Scheme.IdealSheafData.vanishingIdeal
        (⟨(W : Set Y'')ᶜ, W.2.isClosed_compl⟩ : TopologicalSpace.Closeds Y'')).support := by
      simp only [Ib, Scheme.IdealSheafData.support_comap]
      rfl
    rw [h1]
    show φ x ∈ ((Scheme.IdealSheafData.vanishingIdeal
        (⟨(W : Set Y'')ᶜ, W.2.isClosed_compl⟩ : TopologicalSpace.Closeds Y'')).support :
        Set Y'') ↔ _
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let AO := {W : Y''.Opens // IsAffineOpen W}
  let J : AO → Ideal Γ(X.left, U) := fun W => (Ib W.1).ideal ⟨U, hU⟩
  have hone : (1 : Γ(X.left, U)) ∈ ⨆ W, J W := by
    by_contra hne
    have hne' : (⨆ W, J W) ≠ ⊤ := fun h => hne (by rw [h]; exact Submodule.mem_top)
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne'
    let ξ : PrimeSpectrum Γ(X.left, U) := ⟨𝔪, h𝔪.isPrime⟩
    have huU : hU.fromSpec ξ ∈ (U : Set X.left) := by
      rw [← hU.range_fromSpec]; exact ⟨ξ, rfl⟩
    obtain ⟨W, hW, hφuW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := φ (hU.fromSpec ξ)) (U := ⊤) trivial
    have hnot : hU.fromSpec ξ ∉ (Ib W).support := fun h => ((hsupp W _).1 h) hφuW
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) huU] at hnot
    apply hnot
    have h3 : ξ ∈ PrimeSpectrum.zeroLocus ((J ⟨W, hW⟩ : Ideal Γ(X.left, U)) : Set Γ(X.left, U)) :=
      (PrimeSpectrum.mem_zeroLocus _ _).2 ((le_iSup J ⟨W, hW⟩).trans hle)
    exact (Set.ext_iff.1 (hU.fromSpec_preimage_zeroLocus _) ξ).2 h3
  obtain ⟨f, hfJ, hf1⟩ := (Submodule.mem_iSup_iff_exists_finsupp J 1).1 hone
  have hb : ∀ i, ∃ c : Γ(Y, V), π.app V c = ρ (f i) := fun i => (hrng _).1 (hρ1 _)
  choose c hc using hb
  have hρ1' : ρ 1 = 1 := hρ2 1 ((hrng 1).2 ⟨1, map_one _⟩)
  have hsum : ∑ i ∈ f.support, c i = 1 := by
    apply hinj
    rw [map_sum, map_one]
    simp_rw [hc]
    rw [← map_sum]
    have : ∑ i ∈ f.support, f i = 1 := hf1
    rw [this, hρ1']
  have hfy := hVaff.fromSpec_primeIdealOf ⟨y, hyV⟩
  set p := hVaff.primeIdealOf ⟨y, hyV⟩ with hp
  obtain ⟨i, -, hip⟩ : ∃ i ∈ f.support, c i ∉ p.asIdeal := by
    by_contra! hall
    have : (1 : Γ(Y, V)) ∈ p.asIdeal := hsum ▸ Ideal.sum_mem _ hall
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  refine ⟨Y.basicOpen (c i), hVaff.basicOpen _, ?_, i.1, i.2, ?_⟩
  · have h2 : p ∈ hVaff.fromSpec ⁻¹ᵁ Y.basicOpen (c i) := by
      rw [hVaff.fromSpec_preimage_basicOpen]
      exact hip
    have hfy' : hVaff.fromSpec p = y := hfy
    rw [← hfy']
    exact h2
  · intro x hx
    rw [Scheme.preimage_basicOpen, hc i] at hx
    by_contra hφx
    have hxU : x ∈ (U : Set X.left) := Scheme.basicOpen_le _ _ hx
    have hsup : x ∈ (Ib i.1).support := (hsupp _ _).2 hφx
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU,
      Scheme.mem_zeroLocus_iff] at hsup
    exact hsup _ (hρ4 _ (hIb i.1) _ (hfJ i)) hx

end cover

end reynolds_data

/-- **Good quotients are categorical.** Let `π : X → Y` be a good quotient of a `k`-scheme `X`
by `Spec k[M]`, and let `φ : X → Y''` be a morphism of schemes with `φ ∘ act = φ ∘ pr₂`. Then
there is exactly one morphism `φ̄ : Y → Y''` with `φ̄ ∘ π = φ`. -/
@[mmp "lem_tzn1_qt_good_quotient_categorical"]
public theorem IsGoodQuotient.existsUnique_comp_eq {k : Type u} [Field k] [CharZero k]
    {M : Type u} [AddCommGroup M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    {Y'' : Scheme.{u}} (φ : X.left ⟶ Y'')
    (hφ : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ φ =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ φ) :
    ∃! φ' : Y ⟶ Y'', π ≫ φ' = φ := by
  have hs : Function.Surjective π := surj_aux hπ
  have hi : ∀ O : Y.Opens, Function.Injective (π.app O) :=
    app_injective_of_affine π (fun V hV => (hπ.2.2 V hV).1)
  obtain ⟨g, hg⟩ : ∃ g : Y ⟶ Y'', π ≫ g = φ := by
    refine exists_glue π φ hs hi
      (fun V => IsAffineOpen V ∧ ∃ W : Y''.Opens, IsAffineOpen W ∧ π ⁻¹ᵁ V ≤ φ ⁻¹ᵁ W)
      (fun y => ?_) (fun V hV => ?_)
    · obtain ⟨V, hV, hyV, hW⟩ := exists_good_nhd hπ φ hφ y
      exact ⟨V, ⟨hV, hW⟩, hyV⟩
    · obtain ⟨hVa, W, hW, h⟩ := hV
      haveI : IsAffineHom π := hπ.1
      refine exists_local_hom π φ hVa (hVa.preimage π) hW h (hπ.2.2 V hVa).1 (fun s => ?_)
      rw [(hπ.2.2 V hVa).2]
      exact appLE_mem_homogeneousSections (M := M) (X := X) φ hφ h s
  exact ⟨g, hg, fun g' hg' => epi_aux π hs hi g' g (hg'.trans hg.symm)⟩

end MMP
