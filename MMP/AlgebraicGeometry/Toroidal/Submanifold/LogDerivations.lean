module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.RingTheory.Derivation.Radical
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafResolution

/-!
# Logarithmic derivations along a closed subscheme

Let `B` be a scheme over a field `k` of characteristic zero, let `(W, D_W, f)` be a scheme over
`B` with boundary `D_W`, let `H ⊆ W` be a closed subscheme with ideal sheaf `𝓘_H`, and let `δ`
be a logarithmic derivation of `𝒪_W` relative to `B` over an open `W₀ ⊆ W` (a section of
`𝒟_{W/B}` over `W₀`) with `δ(𝓘_H) ⊆ 𝓘_H`. Then `δ` induces a derivation `δ_H` of
`𝒪_H = 𝒪_W / 𝓘_H` over `W₀ ∩ H`, given by `δ_H (ḡ) = \overline{δ g}`, and `δ_H` is a logarithmic
derivation of `H` relative to `B` along the boundary `D_H = (D_W ∩ H)_red`, i.e. a section of
`𝒟_{H/B}` over `W₀ ∩ H`.

The derivation `δ_H` kills `(f|_H)⁻¹ 𝒪_B` because `δ` kills `f⁻¹ 𝒪_B`; it preserves the image
of `𝓘_{D_W}` in `𝒪_H` because `δ` preserves `𝓘_{D_W}`; and it preserves the radical of the
image of `𝓘_{D_W}`, the ideal of `D_H`, because a derivation of a `ℚ`-algebra preserving an
ideal preserves its radical (`Derivation.map_mem_radical`).

## Main results

* `existsUnique_logDerivation_subscheme`: a logarithmic derivation `δ` of `W₀` with `δ(𝓘_H) ⊆ 𝓘_H`
  induces a unique derivation `δ_H` of `W₀ ∩ H` compatible with the closed immersion `W₀ ∩ H ⟶ W₀`,
  and `δ_H` is a logarithmic derivation along `(D_W ∩ H)_red`.

## Implementation notes

* Sections of `𝒟_{W/B}` over `W₀` are encoded as in `IsLogDerivation`: derivations of `𝒪_{W₀}`
  relative to `W₀.ι ≫ f` satisfying `IsLogDerivation (D_W.comap W₀.ι)`. The condition
  `δ(𝓘_H) ⊆ 𝓘_H` is `IsLogDerivation (H.comap W₀.ι) δ`.
* The open `W₀ ∩ H` of `H.subscheme` is `H.subschemeι ⁻¹ᵁ W₀`, the closed immersion `W₀ ∩ H ⟶ W₀`
  is the restriction `H.subschemeι ∣_ W₀`, the structure morphism of `H` is
  `f|_H = H.subschemeι ≫ f`, and its boundary is `(D_W.comap H.subschemeι).radical`, as in
  `IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`.
* The derivation `δ_H` induced by `δ` is the unique derivation with
  `δ_H (a|_{W₀ ∩ H}) = (δ a)|_{W₀ ∩ H}` for all local sections `a` of `𝒪_{W₀}`;
  `existsUnique_logDerivation_subscheme` states its existence and uniqueness together with its
  logarithmic property.
* The characteristic-zero assumption on `k` is needed for `δ_H` to preserve the radical of the
  image of `𝓘_{D_W}`; in characteristic `p` a derivation preserving an ideal need not preserve its
  radical, e.g. `d/dx` on `𝔽_p[x]` preserves `(x^p)` but not its radical `(x)`.
* Neither log smoothness of `(W, D_W, f)` nor the hypothesis that `H` is a `B`-submanifold is
  needed, so `existsUnique_logDerivation_subscheme` is stated for any closed subscheme `H` of any
  `B`-scheme `W`. When `H` is a `B`-submanifold of a log smooth `B`-scheme,
  `(H, (D_W ∩ H)_red, f|_H)` is log smooth by `IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`,
  and `δ_H` is a section of the sheaf `𝒟_{H/B}` of the log smooth `B`-scheme
  `(H, (D_W ∩ H)_red, f|_H)`.

## References

* [AT] D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

section Helpers

/-- The restriction map of the structure sheaf. -/
private abbrev resMap {X : Scheme.{u}} {W W' : X.Opens} (h : W' ≤ W) :
    Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem resMap_comp {X : Scheme.{u}} {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (s : Γ(X, W)) : resMap h' (resMap h s) = resMap (h'.trans h) s := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

/-- Sections of the structure sheaf that agree locally are equal. -/
private theorem ext_of_local {X : Scheme.{u}} {W : X.Opens} {s t : Γ(X, W)}
    (h : ∀ x ∈ W, ∃ (W' : X.Opens) (hW' : W' ≤ W), x ∈ W' ∧ resMap hW' s = resMap hW' t) :
    s = t := by
  choose! W' hW' hx hst using h
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun x : W => W' x) W
    (fun x => homOfLE (hW' x x.2)) ?_ s t (fun x => hst x x.2)
  intro x hxW
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxW⟩, hx x hxW⟩

private theorem resMap_appLE {U M : Scheme.{u}} (φ : U ⟶ M) {V : M.Opens} {W W' : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V) (h' : W' ≤ W) (a : Γ(M, V)) :
    resMap h' (φ.appLE V W h a) = φ.appLE V W' (h'.trans h) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE_map]

private theorem appLE_resMap {U M : Scheme.{u}} (φ : U ⟶ M) {V V' : M.Opens} {W : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V') (h' : V' ≤ V) (a : Γ(M, V)) :
    φ.appLE V' W h (resMap h' a) = φ.appLE V W (h.trans (φ.preimage_mono h')) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.map_appLE]

section Closed

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

private theorem res_app {V V' : X.Opens} (h : V' ≤ V) (a : Γ(X, V)) :
    resMap (g.preimage_mono h) (g.app V a) = g.app V' (resMap h a) := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, resMap_appLE, appLE_resMap]

private theorem exists_affine_pair [IsClosedImmersion g] {U : Y.Opens} {P : X.Opens} {y : Y}
    (hy : y ∈ U) (hyP : g y ∈ P) :
    ∃ V : X.Opens, IsAffineOpen V ∧ y ∈ g ⁻¹ᵁ V ∧ g ⁻¹ᵁ V ≤ U ∧ V ≤ P := by
  obtain ⟨O, hO, hOU⟩ := g.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  have hyO : g y ∈ (⟨O, hO⟩ : X.Opens) := by
    show g y ∈ O
    rw [← Set.mem_preimage, hOU]; exact hy
  obtain ⟨V, hV, hxV, hVO⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show g y ∈ (⟨O, hO⟩ ⊓ P : X.Opens) from ⟨hyO, hyP⟩)
  refine ⟨V, hV, hxV, ?_, hVO.trans inf_le_right⟩
  intro z hz
  have h2 : z ∈ g ⁻¹' O := (hVO hz : g z ∈ (⟨O, hO⟩ ⊓ P : X.Opens)).1
  rw [hOU] at h2
  exact h2

/-- A derivation of `𝒪_X` that preserves the kernel of the closed immersion `g`, as a family of
additive maps on the rings of sections. -/
private structure DerData (g : Y ⟶ X) where
  δ : ∀ V : X.Opens, Γ(X, V) →+ Γ(X, V)
  mul : ∀ (V : X.Opens) (a b : Γ(X, V)), δ V (a * b) = a * δ V b + b * δ V a
  res : ∀ {V V' : X.Opens} (h : V' ≤ V) (a : Γ(X, V)), resMap h (δ V a) = δ V' (resMap h a)
  ker : ∀ V : X.Opens, IsAffineOpen V → ∀ a : Γ(X, V), g.app V a = 0 → g.app V (δ V a) = 0

variable {g}

private theorem DerData.congr (D : DerData g) {V : X.Opens} (hV : IsAffineOpen V)
    {a b : Γ(X, V)} (h : g.app V a = g.app V b) : g.app V (D.δ V a) = g.app V (D.δ V b) := by
  have := D.ker V hV (a - b) (by rw [map_sub, h, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero] at this

private theorem DerData.res_app (D : DerData g) {V V' : X.Opens} (h : V' ≤ V) (a : Γ(X, V)) :
    resMap (g.preimage_mono h) (g.app V (D.δ V a)) = g.app V' (D.δ V' (resMap h a)) := by
  rw [MMP.res_app, D.res]

/-- `t` is the image of `s` under the induced derivation, locally. -/
private def LocRel (D : DerData g) (U : Y.Opens) (s t : Γ(Y, U)) : Prop :=
  ∀ y ∈ U, ∃ (V : X.Opens) (_ : IsAffineOpen V) (h : g ⁻¹ᵁ V ≤ U), y ∈ g ⁻¹ᵁ V ∧
    ∃ a : Γ(X, V), resMap h s = g.app V a ∧ resMap h t = g.app V (D.δ V a)

private theorem LocRel.shrink (D : DerData g) {U : Y.Opens} {s t : Γ(Y, U)} {V V₃ : X.Opens}
    (hVU : g ⁻¹ᵁ V ≤ U) (h3 : V₃ ≤ V) (h3U : g ⁻¹ᵁ V₃ ≤ U) {a : Γ(X, V)}
    (hs : resMap hVU s = g.app V a) (ht : resMap hVU t = g.app V (D.δ V a)) :
    resMap h3U s = g.app V₃ (resMap h3 a) ∧
      resMap h3U t = g.app V₃ (D.δ V₃ (resMap h3 a)) := by
  constructor
  · rw [← MMP.res_app, ← hs, resMap_comp]
  · rw [← D.res_app, ← ht, resMap_comp]

private theorem LocRel.unique [IsClosedImmersion g] (D : DerData g) {U : Y.Opens}
    {s t t' : Γ(Y, U)} (h : LocRel D U s t) (h' : LocRel D U s t') : t = t' := by
  apply ext_of_local
  intro y hy
  obtain ⟨V, hV, hVU, hyV, a, hs, ht⟩ := h y hy
  obtain ⟨V', hV', hVU', hyV', a', hs', ht'⟩ := h' y hy
  obtain ⟨V₃, hV₃, hyV₃, hV₃U, hV₃P⟩ :=
    exists_affine_pair g (U := U) (P := V ⊓ V') hy ⟨hyV, hyV'⟩
  have h3 : V₃ ≤ V := hV₃P.trans inf_le_left
  have h3' : V₃ ≤ V' := hV₃P.trans inf_le_right
  obtain ⟨e1, e2⟩ := LocRel.shrink D hVU h3 hV₃U hs ht
  obtain ⟨e1', e2'⟩ := LocRel.shrink D hVU' h3' hV₃U hs' ht'
  refine ⟨g ⁻¹ᵁ V₃, hV₃U, hyV₃, ?_⟩
  rw [e2, e2']
  exact D.congr hV₃ (by rw [← e1, ← e1'])

private theorem LocRel.exists [IsClosedImmersion g] (D : DerData g) (U : Y.Opens)
    (s : Γ(Y, U)) : ∃ t, LocRel D U s t := by
  have : ∀ y : U, ∃ V : X.Opens, IsAffineOpen V ∧ (y : Y) ∈ g ⁻¹ᵁ V ∧ g ⁻¹ᵁ V ≤ U := fun y => by
    obtain ⟨V, hV, h1, h2, -⟩ := exists_affine_pair g (U := U) (P := ⊤) y.2 trivial
    exact ⟨V, hV, h1, h2⟩
  choose V hV hyV hVU using this
  have ha : ∀ y : U, ∃ a : Γ(X, V y), g.app (V y) a = resMap (hVU y) s := fun y =>
    Scheme.Hom.app_surjective g _ (hV y) _
  choose a ha using ha
  let sf : ∀ y : U, Γ(Y, g ⁻¹ᵁ V y) := fun y => g.app (V y) (D.δ (V y) (a y))
  have hcomp : TopCat.Presheaf.IsCompatible Y.presheaf (fun y : U => g ⁻¹ᵁ V y) sf := by
    intro x y
    show resMap inf_le_left (sf x) = resMap inf_le_right (sf y)
    apply ext_of_local
    intro w hw
    obtain ⟨V₃, hV₃, hwV₃, hV₃U, hV₃P⟩ :=
      exists_affine_pair g (U := g ⁻¹ᵁ V x ⊓ g ⁻¹ᵁ V y) (P := V x ⊓ V y) hw ⟨hw.1, hw.2⟩
    have h3x : V₃ ≤ V x := hV₃P.trans inf_le_left
    have h3y : V₃ ≤ V y := hV₃P.trans inf_le_right
    refine ⟨g ⁻¹ᵁ V₃, hV₃U, hwV₃, ?_⟩
    rw [resMap_comp, resMap_comp]
    have ex : resMap (g.preimage_mono h3x) (sf x) = g.app V₃ (D.δ V₃ (resMap h3x (a x))) :=
      D.res_app h3x (a x)
    have ey : resMap (g.preimage_mono h3y) (sf y) = g.app V₃ (D.δ V₃ (resMap h3y (a y))) :=
      D.res_app h3y (a y)
    have ex' : g.app V₃ (resMap h3x (a x)) =
        resMap ((g.preimage_mono h3x).trans (hVU x)) s := by
      rw [← MMP.res_app, ha, resMap_comp]
    have ey' : g.app V₃ (resMap h3y (a y)) =
        resMap ((g.preimage_mono h3y).trans (hVU y)) s := by
      rw [← MMP.res_app, ha, resMap_comp]
    show resMap (hV₃U.trans inf_le_left) (sf x) = resMap (hV₃U.trans inf_le_right) (sf y)
    rw [show resMap (hV₃U.trans inf_le_left) (sf x) = resMap (g.preimage_mono h3x) (sf x) from rfl,
      show resMap (hV₃U.trans inf_le_right) (sf y) = resMap (g.preimage_mono h3y) (sf y) from rfl,
      ex, ey]
    exact D.congr hV₃ (by rw [ex', ey'])
  obtain ⟨t, ht'⟩ : ∃ t : Γ(Y, U), ∀ y : U, resMap (hVU y) t = sf y := by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf (fun y : U => g ⁻¹ᵁ V y) U
      (fun y => homOfLE (hVU y)) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩) sf hcomp
    exact ⟨t, ht⟩
  refine ⟨t, fun y hy => ?_⟩
  exact ⟨V ⟨y, hy⟩, hV _, hVU _, hyV _, a _, (ha _).symm, ht' _⟩

private theorem LocRel.add (D : DerData g) {U : Y.Opens} [IsClosedImmersion g]
    {s₁ s₂ t₁ t₂ : Γ(Y, U)} (h₁ : LocRel D U s₁ t₁) (h₂ : LocRel D U s₂ t₂) :
    LocRel D U (s₁ + s₂) (t₁ + t₂) := by
  intro y hy
  obtain ⟨V, hV, hVU, hyV, a, hs, ht⟩ := h₁ y hy
  obtain ⟨V', hV', hVU', hyV', a', hs', ht'⟩ := h₂ y hy
  obtain ⟨V₃, hV₃, hyV₃, hV₃U, hV₃P⟩ :=
    exists_affine_pair g (U := U) (P := V ⊓ V') hy ⟨hyV, hyV'⟩
  have h3 : V₃ ≤ V := hV₃P.trans inf_le_left
  have h3' : V₃ ≤ V' := hV₃P.trans inf_le_right
  obtain ⟨e1, e2⟩ := LocRel.shrink D hVU h3 hV₃U hs ht
  obtain ⟨e1', e2'⟩ := LocRel.shrink D hVU' h3' hV₃U hs' ht'
  refine ⟨V₃, hV₃, hV₃U, hyV₃, resMap h3 a + resMap h3' a', ?_, ?_⟩
  · rw [map_add, map_add, e1, e1']
  · simp only [map_add, e2, e2']

private theorem LocRel.mul (D : DerData g) {U : Y.Opens} [IsClosedImmersion g]
    {s₁ s₂ t₁ t₂ : Γ(Y, U)} (h₁ : LocRel D U s₁ t₁) (h₂ : LocRel D U s₂ t₂) :
    LocRel D U (s₁ * s₂) (s₁ * t₂ + s₂ * t₁) := by
  intro y hy
  obtain ⟨V, hV, hVU, hyV, a, hs, ht⟩ := h₁ y hy
  obtain ⟨V', hV', hVU', hyV', a', hs', ht'⟩ := h₂ y hy
  obtain ⟨V₃, hV₃, hyV₃, hV₃U, hV₃P⟩ :=
    exists_affine_pair g (U := U) (P := V ⊓ V') hy ⟨hyV, hyV'⟩
  have h3 : V₃ ≤ V := hV₃P.trans inf_le_left
  have h3' : V₃ ≤ V' := hV₃P.trans inf_le_right
  obtain ⟨e1, e2⟩ := LocRel.shrink D hVU h3 hV₃U hs ht
  obtain ⟨e1', e2'⟩ := LocRel.shrink D hVU' h3' hV₃U hs' ht'
  refine ⟨V₃, hV₃, hV₃U, hyV₃, resMap h3 a * resMap h3' a', ?_, ?_⟩
  · rw [map_mul, map_mul, e1, e1']
  · rw [map_add, map_mul, map_mul, e1, e1', e2, e2', D.mul, map_add, map_mul, map_mul]

private theorem LocRel.res (D : DerData g) {U U' : Y.Opens} [IsClosedImmersion g] (h : U' ≤ U)
    {s t : Γ(Y, U)} (h₁ : LocRel D U s t) : LocRel D U' (resMap h s) (resMap h t) := by
  intro y hy
  obtain ⟨V, hV, hVU, hyV, a, hs, ht⟩ := h₁ y (h hy)
  obtain ⟨V₃, hV₃, hyV₃, hV₃U, hV₃P⟩ := exists_affine_pair g (U := U') (P := V) hy hyV
  have hV₃U' : g ⁻¹ᵁ V₃ ≤ U := hV₃U.trans h
  obtain ⟨e1, e2⟩ := LocRel.shrink D hVU hV₃P hV₃U' hs ht
  refine ⟨V₃, hV₃, hV₃U, hyV₃, resMap hV₃P a, ?_, ?_⟩
  · rw [resMap_comp, e1]
  · rw [resMap_comp, e2]

private theorem LocRel.app [IsClosedImmersion g] (D : DerData g) (V : X.Opens) (a : Γ(X, V)) :
    LocRel D (g ⁻¹ᵁ V) (g.app V a) (g.app V (D.δ V a)) := by
  intro y hy
  obtain ⟨V₃, hV₃, hyV₃, hV₃U, hV₃P⟩ := exists_affine_pair g (U := g ⁻¹ᵁ V) (P := V) hy hy
  exact ⟨V₃, hV₃, hV₃U, hyV₃, resMap hV₃P a, MMP.res_app g hV₃P a, D.res_app hV₃P a⟩

/-- The induced derivation, at one open. -/
private noncomputable def extAt [IsClosedImmersion g] (D : DerData g) (U : Y.Opens)
    (s : Γ(Y, U)) : Γ(Y, U) :=
  (LocRel.exists D U s).choose

private theorem locRel_extAt [IsClosedImmersion g] (D : DerData g) (U : Y.Opens)
    (s : Γ(Y, U)) : LocRel D U s (extAt D U s) :=
  (LocRel.exists D U s).choose_spec

private theorem eq_extAt [IsClosedImmersion g] (D : DerData g) {U : Y.Opens} {s t : Γ(Y, U)}
    (h : LocRel D U s t) : t = extAt D U s :=
  LocRel.unique D h (locRel_extAt D U s)

private theorem extAt_add [IsClosedImmersion g] (D : DerData g) (U : Y.Opens)
    (s₁ s₂ : Γ(Y, U)) : extAt D U (s₁ + s₂) = extAt D U s₁ + extAt D U s₂ :=
  (eq_extAt D (LocRel.add D (locRel_extAt D U s₁) (locRel_extAt D U s₂))).symm

private theorem extAt_mul [IsClosedImmersion g] (D : DerData g) (U : Y.Opens)
    (s₁ s₂ : Γ(Y, U)) : extAt D U (s₁ * s₂) = s₁ * extAt D U s₂ + s₂ * extAt D U s₁ :=
  (eq_extAt D (LocRel.mul D (locRel_extAt D U s₁) (locRel_extAt D U s₂))).symm

private theorem extAt_res [IsClosedImmersion g] (D : DerData g) {U U' : Y.Opens} (h : U' ≤ U)
    (s : Γ(Y, U)) : resMap h (extAt D U s) = extAt D U' (resMap h s) :=
  eq_extAt D (LocRel.res D h (locRel_extAt D U s))

private theorem extAt_app [IsClosedImmersion g] (D : DerData g) (V : X.Opens) (a : Γ(X, V)) :
    extAt D (g ⁻¹ᵁ V) (g.app V a) = g.app V (D.δ V a) :=
  (eq_extAt D (LocRel.app D V a)).symm

end Closed

/-- **Derivations descend along a closed immersion.** A derivation of `𝒪_X` relative to
`q : X ⟶ B` which preserves the kernel of the closed immersion `g : Y ⟶ X` induces a unique
derivation of `𝒪_Y` relative to `p = g ≫ q`, compatible with `g`. -/
private theorem exists_derivation_of_closedImmersion {X Y B : Scheme.{u}} (g : Y ⟶ X)
    [IsClosedImmersion g] (q : X ⟶ B) (p : Y ⟶ B) (hp : g ≫ q = p)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation q.c)
    (hker : ∀ V : X.Opens, IsAffineOpen V → ∀ a : Γ(X, V),
      g.app V a = 0 → g.app V (δ.d (X := op V) a) = 0) :
    ∃ δH : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation p.c,
      (∀ (V : X.Opens) (a : Γ(X, V)),
        δH.d (X := op (g ⁻¹ᵁ V)) (g.app V a) = g.app V (δ.d (X := op V) a)) ∧
      (∀ δH' : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation p.c,
        (∀ (V : X.Opens) (a : Γ(X, V)),
          δH'.d (X := op (g ⁻¹ᵁ V)) (g.app V a) = g.app V (δ.d (X := op V) a)) →
          δH' = δH) := by
  subst hp
  let D : DerData g :=
    { δ := fun V => δ.d (X := op V)
      mul := fun V a b => δ.d_mul (X := op V) a b
      res := fun h a => (δ.d_map (homOfLE h).op a).symm
      ker := hker }
  refine ⟨{ d := fun {U} => AddMonoidHom.mk' (extAt D U.unop) (extAt_add D U.unop)
            d_mul := fun {U} a b => extAt_mul D U.unop a b
            d_map := fun {U U'} h x => (extAt_res D (leOfHom h.unop) x).symm
            d_app := fun {U} b => ?_ }, ?_, ?_⟩
  · show extAt D (g ⁻¹ᵁ (q ⁻¹ᵁ U.unop)) (g.app (q ⁻¹ᵁ U.unop) (q.c.app U b)) = 0
    rw [extAt_app]
    have h0 : δ.d (X := op (q ⁻¹ᵁ U.unop)) (q.c.app U b) = 0 := δ.d_app b
    show g.app (q ⁻¹ᵁ U.unop) (δ.d (X := op (q ⁻¹ᵁ U.unop)) (q.c.app U b)) = 0
    rw [h0]
    exact map_zero (g.app (q ⁻¹ᵁ U.unop)).hom
  · exact fun V a => extAt_app D V a
  · intro δH' hδH'
    apply PresheafOfModulesOfCommRing.Derivation.ext
    ext U s
    show δH'.d (X := op U.unop) s = extAt D U.unop s
    refine eq_extAt D ?_
    intro y hy
    obtain ⟨V, hV, hyV, hVU, -⟩ := exists_affine_pair g (U := U.unop) (P := ⊤) hy trivial
    obtain ⟨a, ha⟩ := Scheme.Hom.app_surjective g V hV (resMap hVU s)
    refine ⟨V, hV, hVU, hyV, a, ha.symm, ?_⟩
    have h1 : resMap hVU (δH'.d (X := op U.unop) s) =
        δH'.d (X := op (g ⁻¹ᵁ V)) (resMap hVU s) := (δH'.d_map (homOfLE hVU).op s).symm
    rw [h1, ← ha, hδH' V a]
    rfl

/-- Membership in an ideal sheaf is local: a section over an affine open lies in the ideal if
its restrictions to the members of an affine cover lie in the corresponding ideals. -/
private theorem mem_ideal_of_local {Z : Scheme.{u}} (K : Z.IdealSheafData) (V' : Z.affineOpens)
    (s : Γ(Z, V'.1))
    (h : ∀ y ∈ V'.1, ∃ (W : Z.affineOpens) (hW : W.1 ≤ V'.1), y ∈ W.1 ∧
      resMap hW s ∈ K.ideal W) : s ∈ K.ideal V' := by
  rw [← K.ker_subschemeι_app V', RingHom.mem_ker]
  apply ext_of_local
  intro x hx
  obtain ⟨W, hW, hxW, hs⟩ := h (K.subschemeι x) hx
  refine ⟨K.subschemeι ⁻¹ᵁ W.1, K.subschemeι.preimage_mono hW, hxW, ?_⟩
  have h0 : K.subschemeι.app W.1 (resMap hW s) = 0 := by
    rwa [← RingHom.mem_ker, K.ker_subschemeι_app]
  rw [MMP.res_app K.subschemeι hW s, h0, map_zero]

/-- A derivation of `𝒪_Y` induced from a logarithmic derivation of `𝒪_X` along the closed
immersion `g : Y ⟶ X` is logarithmic along the radical of the pull-back of the boundary. -/
private theorem isLogDerivation_radical_comap {X Y B : Scheme.{u}} (g : Y ⟶ X)
    [IsClosedImmersion g] {q : X ⟶ B} {p : Y ⟶ B} (D' : X.IdealSheafData)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation q.c)
    (hδ : IsLogDerivation D' δ)
    (δH : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation p.c)
    (hcompat : ∀ (V : X.Opens) (a : Γ(X, V)),
      δH.d (X := op (g ⁻¹ᵁ V)) (g.app V a) = g.app V (δ.d (X := op V) a))
    (hQ : ∀ V : Y.Opens, Algebra ℚ Γ(Y, V)) :
    IsLogDerivation (D'.comap g).radical δH := by
  intro V' a ha
  apply mem_ideal_of_local _ V' (δH.d (X := op V'.1) a)
  intro y hy
  obtain ⟨V, hV, hyV, hVV', -⟩ := exists_affine_pair g (U := V'.1) (P := ⊤) hy trivial
  refine ⟨⟨g ⁻¹ᵁ V, IsAffineHom.isAffine_preimage V hV⟩, hVV', hyV, ?_⟩
  have hres : resMap hVV' (δH.d (X := op V'.1) a) =
      δH.d (X := op (g ⁻¹ᵁ V)) (resMap hVV' a) := (δH.d_map (homOfLE hVV').op a).symm
  rw [hres]
  have ha' := (D'.comap g).radical.ideal_le_comap_ideal
    (U := (⟨g ⁻¹ᵁ V, IsAffineHom.isAffine_preimage V hV⟩ : Y.affineOpens)) (V := V') hVV' ha
  letI := hQ (g ⁻¹ᵁ V)
  have e : g.app V = g.appLE V (g ⁻¹ᵁ V) le_rfl := Scheme.Hom.app_eq_appLE g
  have hI : (D'.comap g).ideal ⟨g ⁻¹ᵁ V, IsAffineHom.isAffine_preimage V hV⟩ =
      Ideal.map (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom (D'.ideal ⟨V, hV⟩) :=
    Scheme.IdealSheafData.ideal_comap_of_isAffineOpen D' g ⟨V, hV⟩
      ⟨g ⁻¹ᵁ V, IsAffineHom.isAffine_preimage V hV⟩ le_rfl
  let Dz : _root_.Derivation ℤ Γ(Y, g ⁻¹ᵁ V) Γ(Y, g ⁻¹ᵁ V) :=
    Derivation.mk' (δH.d (X := op (g ⁻¹ᵁ V))).toIntLinearMap
      (fun a b => δH.d_mul (X := op (g ⁻¹ᵁ V)) a b)
  have hJ : ∀ x ∈ Ideal.map (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom (D'.ideal ⟨V, hV⟩), Dz x ∈
      Ideal.map (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom (D'.ideal ⟨V, hV⟩) := by
    intro x hx
    have hsurj : Function.Surjective (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom := by
      rw [← e]; exact Scheme.Hom.app_surjective g V hV
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hx
    have h1 : Dz ((g.appLE V (g ⁻¹ᵁ V) le_rfl).hom z) =
        (g.appLE V (g ⁻¹ᵁ V) le_rfl).hom (δ.d (X := op V) z) := by
      rw [← e]
      exact hcompat V z
    rw [h1]
    exact Ideal.mem_map_of_mem _ (hδ ⟨V, hV⟩ z hz)
  have := MMP.Derivation.map_mem_radical Dz _ hJ (x := resMap hVV' a) (by
    rw [← hI]; exact ha')
  rwa [← hI] at this

end Helpers

/-- **Derivations along a closed subscheme.** Let `f : W ⟶ B` be a morphism to a scheme `B`
over a field `k` of characteristic zero, `D_W` and `H` ideal sheaves on `W`, and `δ` a
logarithmic derivation along `D_W` of `𝒪_{W₀}` relative to `B` on an open `W₀ ⊆ W`, with
`δ(𝓘_H) ⊆ 𝓘_H`. Then there is a unique derivation `δ_H` of `𝒪_H` on `W₀ ∩ H`, relative to `B`,
with `δ_H (a|_H) = (δ a)|_H` for every local section `a` of `𝒪_{W₀}`, and `δ_H` is a
logarithmic derivation along `(D_W ∩ H)_red`. -/
@[mmp "lem_tzn1_submanifold_derivations"]
public theorem existsUnique_logDerivation_subscheme {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) {f : W ⟶ B} {DW : W.IdealSheafData}
    (H : W.IdealSheafData) {W₀ : W.Opens}
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (hδH : IsLogDerivation (H.comap W₀.ι) δ) :
    ∃ δH : (PresheafOfModulesOfCommRing.unit (H.subschemeι ⁻¹ᵁ W₀).toScheme.presheaf).Derivation
        ((H.subschemeι ⁻¹ᵁ W₀).ι ≫ H.subschemeι ≫ f).c,
      (∀ (V : W₀.toScheme.Opens) (a : Γ(W₀.toScheme, V)),
        δH.d (X := op ((H.subschemeι ∣_ W₀) ⁻¹ᵁ V)) ((H.subschemeι ∣_ W₀).app V a) =
          (H.subschemeι ∣_ W₀).app V (δ.d (X := op V) a)) ∧
      (∀ δH' : (PresheafOfModulesOfCommRing.unit
            (H.subschemeι ⁻¹ᵁ W₀).toScheme.presheaf).Derivation
            ((H.subschemeι ⁻¹ᵁ W₀).ι ≫ H.subschemeι ≫ f).c,
        (∀ (V : W₀.toScheme.Opens) (a : Γ(W₀.toScheme, V)),
          δH'.d (X := op ((H.subschemeι ∣_ W₀) ⁻¹ᵁ V)) ((H.subschemeι ∣_ W₀).app V a) =
            (H.subschemeι ∣_ W₀).app V (δ.d (X := op V) a)) → δH' = δH) ∧
      IsLogDerivation ((DW.comap H.subschemeι).radical.comap (H.subschemeι ⁻¹ᵁ W₀).ι) δH := by
  have hkerg : (H.subschemeι ∣_ W₀).ker = H.comap W₀.ι := by
    have h := isPullback_morphismRestrict H.subschemeι W₀
    have e : H.subschemeι ∣_ W₀ = h.isoPullback.hom ≫ Limits.pullback.fst W₀.ι H.subschemeι :=
      (h.isoPullback_hom_fst).symm
    rw [e, Scheme.Hom.ker_comp_of_isIso]
    rfl
  have hker : ∀ V : W₀.toScheme.Opens, IsAffineOpen V → ∀ a : Γ(W₀.toScheme, V),
      (H.subschemeι ∣_ W₀).app V a = 0 →
        (H.subschemeι ∣_ W₀).app V (δ.d (X := op V) a) = 0 := by
    intro V hV a ha
    have h1 : a ∈ (H.subschemeι ∣_ W₀).ker.ideal ⟨V, hV⟩ := by
      rw [Scheme.Hom.ker_apply]; exact ha
    rw [hkerg] at h1
    have h2 := hδH ⟨V, hV⟩ a h1
    rw [← hkerg, Scheme.Hom.ker_apply] at h2
    exact h2
  have hp : (H.subschemeι ∣_ W₀) ≫ (W₀.ι ≫ f) =
      (H.subschemeι ⁻¹ᵁ W₀).ι ≫ H.subschemeι ≫ f := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  obtain ⟨δH, hc, hu⟩ := exists_derivation_of_closedImmersion (H.subschemeι ∣_ W₀) (W₀.ι ≫ f)
    _ hp δ hker
  refine ⟨δH, hc, hu, ?_⟩
  have hQ : ∀ V : (H.subschemeι ⁻¹ᵁ W₀).toScheme.Opens,
      Algebra ℚ Γ((H.subschemeι ⁻¹ᵁ W₀).toScheme, V) := by
    intro V
    let qY : (H.subschemeι ⁻¹ᵁ W₀).toScheme ⟶ Spec (.of k) :=
      ((H.subschemeι ⁻¹ᵁ W₀).ι ≫ H.subschemeι ≫ f) ≫ sB
    let ρ : k →+* Γ((H.subschemeι ⁻¹ᵁ W₀).toScheme, V) :=
      ((H.subschemeι ⁻¹ᵁ W₀).toScheme.presheaf.map (homOfLE le_top).op).hom.comp
        (qY.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    exact (ρ.comp (algebraMap ℚ k)).toAlgebra
  have e1 : (DW.comap H.subschemeι).comap (H.subschemeι ⁻¹ᵁ W₀).ι =
      (DW.comap W₀.ι).comap (H.subschemeι ∣_ W₀) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hF : (DW.comap H.subschemeι).radical.comap (H.subschemeι ⁻¹ᵁ W₀).ι =
      ((DW.comap W₀.ι).comap (H.subschemeι ∣_ W₀)).radical := by
    refine Scheme.IdealSheafData.ext (funext fun V' => ?_)
    rw [← e1]
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    show _ = ((((DW.comap H.subschemeι).comap (H.subschemeι ⁻¹ᵁ W₀).ι).ideal V')).radical
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (DW.comap H.subschemeι)
      (H.subschemeι ⁻¹ᵁ W₀).ι V', ← Ideal.comap_radical]
    rfl
  rw [hF]
  exact isLogDerivation_radical_comap (H.subschemeι ∣_ W₀) (DW.comap W₀.ι) δ hδ δH hc hQ

end MMP
