module
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Closures of images and generizations

Let `h : X ⟶ Y` be a quasi-compact morphism of schemes and `F ⊆ X` a closed subset. Every point
of the closure of `h(F)` is a specialization of a point of `h(F)`. Equivalently, if no
generization of `y ∈ Y` (including `y` itself) lies in `h(F)`, then `y` is not in the closure
of `h(F)`.

## Main results

* `notMem_closure_image_of_forall_specializes`: if no generization of `y` lies in `h '' F`, then
  `y ∉ closure (h '' F)`.

## Implementation notes

The proof of `notMem_closure_image_of_forall_specializes` is affine-local. Choose an affine open
`U ≅ Spec R` of `Y` containing `y`. Since `h` is quasi-compact, `h⁻¹(U)` is a finite union of
affine opens of `X`. Fix one of them, `W ≅ Spec S`, and let `φ : R → S` be the ring map inducing
the restriction `W → U` of `h`. Then `F ∩ W = V(I)` for an ideal `I` of `S`, the closure of the
image of `V(I)` in `Spec R` is `V(φ⁻¹ I)`, and every prime `𝔭 ⊇ φ⁻¹ I` contains `φ⁻¹ 𝔮` for some
prime `𝔮 ⊇ I`. Hence a point of the closure of `h(F)` in `U` is a specialization of a point of
`h(F)`.

When `X` and `Y` are noetherian and `h` is of finite type, the statement also follows from
Chevalley's theorem: `h(F)` is constructible (Stacks, Tag 054K), and in the spectral space `Y` the
closure of a constructible set is the set of specializations of its points (Stacks, Tag 0903).
-/

namespace MMP

open AlgebraicGeometry CategoryTheory Topology

universe u

/-- The image of `F` meeting `T` is the union of the images of `F ∩ V i`, when the preimage of
`T` is the union of the `V i`. -/
public lemma image_inter_eq_biUnion_image {X Y : Scheme.{u}} (h : X ⟶ Y) (F : Set X)
    {ι : Type*} {s : Set ι} {T : Set Y} (V : ι → Set X) (hsU : h ⁻¹' T = ⋃ i ∈ s, V i) :
    h '' F ∩ T = ⋃ i ∈ s, h '' (F ∩ V i) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    have : x ∈ h ⁻¹' T := hz
    rw [hsU] at this
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp this
    exact ⟨i, hi, x, ⟨hx, hxi⟩, rfl⟩
  · rintro ⟨i, hi, x, ⟨hx, hxi⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, show x ∈ h ⁻¹' T from hsU ▸ Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩⟩

/-- **Closures of images and generizations.** Let `h : X ⟶ Y` be a quasi-compact morphism of
schemes, `F ⊆ X` closed and `y : Y` such that no generization of `y` lies in `h '' F`. Then `y`
does not lie in the closure of `h '' F`. -/
@[mmp "lem_tzn1_or_lib_constructible"]
public theorem notMem_closure_image_of_forall_specializes {X Y : Scheme.{u}} (h : X ⟶ Y)
    [QuasiCompact h] {F : Set X} (hF : IsClosed F) {y : Y}
    (hy : ∀ y' : Y, y' ⤳ y → y' ∉ h '' F) : y ∉ closure (h '' F) := by
  intro hyc
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hcomp : IsCompact (h ⁻¹' (U : Set Y)) := h.isCompact_preimage hU.isCompact
  obtain ⟨s, hs, hsU⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    ⟨hcomp, U.2.preimage h.continuous⟩
  have h1 : y ∈ closure (h '' F ∩ U) := by
    rw [Set.inter_comm]; exact U.2.inter_closure ⟨hyU, hyc⟩
  rw [image_inter_eq_biUnion_image h F (fun V : X.affineOpens => (V : Set X)) hsU,
    hs.closure_biUnion] at h1
  obtain ⟨V, hVs, hyV⟩ := Set.mem_iUnion₂.mp h1
  have hV : IsAffineOpen (V : X.Opens) := V.2
  have hVU : (V : X.Opens) ≤ h ⁻¹ᵁ U := fun x hx =>
    (hsU ▸ Set.mem_iUnion₂.mpr ⟨V, hVs, hx⟩ : x ∈ h ⁻¹' (U : Set Y))
  have hcomm := IsAffineOpen.SpecMap_appLE_fromSpec h hU hV hVU
  have hpt : ∀ p, hU.fromSpec (Spec.map (h.appLE U V hVU) p) = h (hV.fromSpec p) := by
    intro p
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  obtain ⟨q, rfl⟩ : y ∈ Set.range hU.fromSpec := hU.range_fromSpec ▸ hyU
  set Z := hV.fromSpec ⁻¹' F
  have hZ : IsClosed Z := hF.preimage hV.fromSpec.continuous
  have himage : h '' (F ∩ (V : Set X)) =
      hU.fromSpec '' (Spec.map (h.appLE U V hVU) '' Z) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
      obtain ⟨p, rfl⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hxV
      exact ⟨_, ⟨p, hx, rfl⟩, hpt p⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, ⟨hp, hV.range_fromSpec ▸ ⟨p, rfl⟩⟩, (hpt p).symm⟩
  have hq : q ∈ closure (Spec.map (h.appLE U V hVU) '' Z) := by
    rw [hU.fromSpec.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, ← himage]
    exact hyV
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  change q ∈ closure (PrimeSpectrum.comap (h.appLE U V hVU).hom '' Z) at hq
  rw [hI, PrimeSpectrum.closure_image_comap_zeroLocus] at hq
  have := PrimeSpectrum.isPrime (R := Γ(Y, U)) q
  have hq' : I.comap (h.appLE U V hVU).hom ≤ PrimeSpectrum.asIdeal (R := Γ(Y, U)) q := hq
  obtain ⟨Q, hIQ, hQ, hQq⟩ := Ideal.exists_ideal_comap_le_prime _ I hq'
  let p : PrimeSpectrum Γ(X, V) := ⟨Q, hQ⟩
  have hpZ : p ∈ Z := by rw [hI]; exact hIQ
  have hsp : Spec.map (h.appLE U V hVU) p ⤳ q :=
    (PrimeSpectrum.le_iff_specializes _ _).mp hQq
  exact hy _ (hsp.map hU.fromSpec.continuous) ⟨hV.fromSpec p, hpZ, (hpt p).symm⟩

end MMP
