module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support

/-!
# Taylor pairs

Fix a base scheme `B`. Let `(W, D_W, f)` and `(W̄, D_{W̄}, f_{W̄})` be log smooth `B`-schemes, with
structure morphisms `f`, `f_{W̄}` and boundaries `D_W`, `D_{W̄}`, and let `(ℐ, a)` be a marked
ideal on `W` (`MarkedIdeal`). For a global logarithmic derivation `∂ ∈ Γ(W, 𝒟_{W/B})`, a global
function `h ∈ Γ(W, 𝒪_W)`, an integer `N ≥ 1` and a local function `g` near a point `q ∈ W`, the
truncated Taylor expansion of `g` along `∂` with increment `h` is
`E^{∂,h}_N(g) = ∑_{k < N} (k!)⁻¹ ∂ᵏ(g) hᵏ`.

A *Taylor pair* for `(ℐ, a)` is a tuple `(ψ, χ, ∂, h, ∂⁻, h⁻)` of étale morphisms `ψ, χ : W̄ ⟶ W`
over `B` pulling `D_W` back to `D_{W̄}`, of global logarithmic derivations `∂, ∂⁻` and of global
sections `h, h⁻` of the derivative ideal `𝒟^{(≤ a-1)}_{W/B}(ℐ)` (`logDerivativeIdeal`), such that
for both quadruples `(φ₁, φ₂, ∂_*, h_*) ∈ {(ψ, χ, ∂, h), (χ, ψ, ∂⁻, h⁻)}` and every closed point
`q̄ ∈ W̄` with `φ₁(q̄) ∈ supp(ℐ, a)` (`MarkedIdeal.logSupport`), one has `φ₂(q̄) = φ₁(q̄) =: q` and
`φ₂^*(g) - φ₁^*(E^{∂_*,h_*}_N(g)) ∈ 𝔪_{q̄}^N` for all `N` and all `g ∈ 𝒪_{W,q}`. Equivalently, on
completed local rings at points of `W̄` lying over `supp(ℐ, a)`, `φ₂^*` is the formal Taylor
expansion `φ₁^* ∘ exp(h_* ∂_*)`.

## Main definitions

* `IsTaylorPair f D_W f_W̄ D_W̄ 𝔞 ψ χ ∂ h ∂⁻ h⁻`: the tuple `(ψ, χ, ∂, h, ∂⁻, h⁻)` is a
  Taylor pair for the marked ideal `𝔞 = (ℐ, a)`.

## Implementation notes

* A global section of `𝒟_{W/B}` is a derivation `∂` of `𝒪_W` relative to `f`
  (`(PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c`) with
  `IsLogDerivation D_W ∂`, viewed as a section over the open `⊤ ≅ W`.
* A global section `h` of the ideal sheaf `𝒟^{(≤ a-1)}_{W/B}(ℐ)` is a global function whose
  restriction to every affine open `V` lies in `𝒟^{(≤ a-1)}_{W/B}(ℐ)(V)`. The order `a - 1` is the
  truncated subtraction of `ℕ`; `IsTaylorPair` does not require `a ≥ 1`.
* A germ `g ∈ 𝒪_{W,q}` is represented by a section over an open neighbourhood `U` of `q`, and
  `∂_*`, the restriction of `h_*` and the pullbacks `φᵢ^*` act on sections over `U`; the
  condition `φ₂^*(g) - φ₁^*(E_N(g)) ∈ 𝔪_{q̄}^N` is stated for the germs at `q̄` of the sections
  `φ₂^*(g)` over `φ₂⁻¹(U)` and `φ₁^*(E_N(g))` over `φ₁⁻¹(U)`. Since `∂_*` commutes with
  restrictions, the condition does not depend on the open `U` representing `g`.
* The factor `(k!)⁻¹` is `Ring.inverse (k! : Γ(W, U))`. Over a field of characteristic zero
  `k!` is a unit, so `Ring.inverse (k! : Γ(W, U))` is the inverse of `k!`.
* For `N = 0` the condition `φ₂^*(g) - φ₁^*(E_N(g)) ∈ 𝔪_{q̄}^0` holds trivially since
  `𝔪_{q̄}^0` is the unit ideal, so `IsTaylorPair` states the condition for all `N`.
* The boundary condition `ψ⁻¹(D_W) = D_{W̄}` is the reduced preimage
  `(D_W.comap ψ).radical = D_{W̄}`; for étale `ψ` and reduced `D_W` the preimage `D_W.comap ψ` is
  already reduced.
* `IsTaylorPair` does not require `W` and `W̄` to be log smooth; for étale `ψ` with
  `D_{W̄} = ψ⁻¹(D_W)`, log smoothness of `W` implies that of `W̄`.

## References

* [ATW] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

/-- `(ψ, χ, ∂, h, ∂⁻, h⁻)` is a *Taylor pair* for the marked ideal `𝔞 = (ℐ, a)` on the
`B`-scheme `(W, D_W, f)`, where `ψ, χ : W̄ ⟶ W` and `W̄` is a `B`-scheme with structure morphism
`f_W̄` and boundary `D_W̄`: `ψ, χ` are étale, over `B`, pull `D_W` back to `D_W̄`, the
derivations `∂, ∂⁻` are logarithmic, `h, h⁻` are global sections of `𝒟^{(≤ a-1)}_{W/B}(ℐ)`,
and for `(φ₁, φ₂, ∂_*, h_*)` either `(ψ, χ, ∂, h)` or `(χ, ψ, ∂⁻, h⁻)` and every closed point
`q̄` of `W̄` with `φ₁(q̄) ∈ supp(ℐ, a)`, one has `φ₂(q̄) = φ₁(q̄)` and
`φ₂^*(g) ≡ φ₁^*(∑_{k < N} (k!)⁻¹ ∂_*ᵏ(g) h_*ᵏ) mod 𝔪_{q̄}^N` for every `N` and every local
function `g` near `φ₁(q̄)`. -/
@[mmp "def_tzn1_mk_taylor_pair"]
public structure IsTaylorPair {W W' B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (f' : W' ⟶ B) (DW' : W'.IdealSheafData) (𝔞 : MarkedIdeal W) (ψ χ : W' ⟶ W)
    (D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c) (h : Γ(W, ⊤))
    (D' : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c) (h' : Γ(W, ⊤)) :
    Prop where
  /-- The morphism `ψ` is étale. -/
  etale_left : Etale ψ
  /-- The morphism `χ` is étale. -/
  etale_right : Etale χ
  /-- The morphism `ψ` is a morphism over `B`. -/
  comp_left : ψ ≫ f = f'
  /-- The morphism `χ` is a morphism over `B`. -/
  comp_right : χ ≫ f = f'
  /-- The preimage of the boundary `D_W` under `ψ` is `D_W̄`. -/
  radical_comap_left : (DW.comap ψ).radical = DW'
  /-- The preimage of the boundary `D_W` under `χ` is `D_W̄`. -/
  radical_comap_right : (DW.comap χ).radical = DW'
  /-- The derivation `∂` is logarithmic. -/
  isLogDerivation : IsLogDerivation DW D
  /-- The derivation `∂⁻` is logarithmic. -/
  isLogDerivation' : IsLogDerivation DW D'
  /-- The function `h` is a global section of `𝒟^{(≤ a-1)}_{W/B}(ℐ)`. -/
  mem_logDerivativeIdeal : ∀ V : W.affineOpens,
    W.presheaf.map (homOfLE (le_top : (V : W.Opens) ≤ ⊤)).op h ∈
      (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal V
  /-- The function `h⁻` is a global section of `𝒟^{(≤ a-1)}_{W/B}(ℐ)`. -/
  mem_logDerivativeIdeal' : ∀ V : W.affineOpens,
    W.presheaf.map (homOfLE (le_top : (V : W.Opens) ≤ ⊤)).op h' ∈
      (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal V
  /-- The Taylor congruence for `(ψ, χ, ∂, h)`: at a closed point `q̄` with `ψ(q̄)` in the
  support, `χ(q̄) = ψ(q̄)` and `χ^*(g) ≡ ψ^*(E^{∂,h}_N(g)) mod 𝔪_{q̄}^N`. -/
  taylor : ∀ q : W', IsClosed ({q} : Set W') → ψ.base q ∈ 𝔞.logSupport f DW →
    χ.base q = ψ.base q ∧
      ∀ (U : W.Opens) (hψ : q ∈ ψ ⁻¹ᵁ U) (hχ : q ∈ χ ⁻¹ᵁ U) (g : Γ(W, U)) (N : ℕ),
        W'.presheaf.germ (χ ⁻¹ᵁ U) q hχ (χ.app U g) -
            W'.presheaf.germ (ψ ⁻¹ᵁ U) q hψ (ψ.app U (∑ k ∈ Finset.range N,
              Ring.inverse (k.factorial : Γ(W, U)) * (D.d (X := op U))^[k] g *
                W.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op h ^ k)) ∈
          IsLocalRing.maximalIdeal (W'.presheaf.stalk q) ^ N
  /-- The Taylor congruence for `(χ, ψ, ∂⁻, h⁻)`: at a closed point `q̄` with `χ(q̄)` in the
  support, `ψ(q̄) = χ(q̄)` and `ψ^*(g) ≡ χ^*(E^{∂⁻,h⁻}_N(g)) mod 𝔪_{q̄}^N`. -/
  taylor_symm : ∀ q : W', IsClosed ({q} : Set W') → χ.base q ∈ 𝔞.logSupport f DW →
    ψ.base q = χ.base q ∧
      ∀ (U : W.Opens) (hχ : q ∈ χ ⁻¹ᵁ U) (hψ : q ∈ ψ ⁻¹ᵁ U) (g : Γ(W, U)) (N : ℕ),
        W'.presheaf.germ (ψ ⁻¹ᵁ U) q hψ (ψ.app U g) -
            W'.presheaf.germ (χ ⁻¹ᵁ U) q hχ (χ.app U (∑ k ∈ Finset.range N,
              Ring.inverse (k.factorial : Γ(W, U)) * (D'.d (X := op U))^[k] g *
                W.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op h' ^ k)) ∈
          IsLocalRing.maximalIdeal (W'.presheaf.stalk q) ^ N

end MMP

end
