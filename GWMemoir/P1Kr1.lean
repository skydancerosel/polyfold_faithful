import GWMemoir.P1Kd18
import GWMemoir.P1Kg6
import GWMemoir.P1Kh6

/-!
# Theorem 1.12 on the space of all stable maps of genus `0`, three marked points and class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The comparisons of the bundle charts which `GWMemoir.P1Kh5` collects in `P1khInput` hold: for all
pairs of charts of the family (`p1kd18_loc_all`), and at the solutions with the charts of the finite
families (`p1kg_cmp`).  So the theorem holds without hypotheses.

* **`p1kr_input`**: the comparisons;
* **`p1kr_theorem_1_12`**: the theorem for the weights `p1mob8CT.δ`;
* **`p1kr_theorem_1_12_weights`**: the theorem for every sequence of weights.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-- **All comparisons of bundle charts hold** for the tree charts `p1hiBase0` and the bounds
`p1kdAll` of the radii. -/
theorem p1kr_input : P1khInput p1hiBase0 (p1kdAll p1hiBase0) where
  nk := (p1kdEx_all p1hiBase0).nk
  loc := p1kd18_loc_all p1hiBase0
  cmp := p1kg_cmp (p1kd18_loc_all p1hiBase0)

/-- **Theorem 1.12 on the space of all stable maps**, for the weights `p1mob8CT.δ`, without
hypotheses.  The space, the bundle, the section, the orientation, the invariant and the choices are
described at `p1kh_theorem_1_12`. -/
theorem p1kr_theorem_1_12 :
    Nonempty (P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))) ∧
    ∀ T : P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0)),
      P1khSpace p1kr_input.zh T ∧
      ∀ (k' : ℕ) (δ' : ℝ), P1khMemoir p1kr_input.zh T k' δ' ∧ P1khWhole p1kr_input.zh T k' δ' ∧
        ∃ (o : P1hpZOr p1kr_input.zh T k' δ') (ho : P1hpZNat p1kr_input.zh T o),
          (∀ o', P1hpZNat p1kr_input.zh T o' → o' = o) ∧
          P1hqStd p1kr_input.zh T (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho) ∧
          ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
            Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
              P1hqJ p1kr_input.zh T (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho) U
                ((p1jc_tame_iff J).2 hJ) :=
  p1kh_theorem_1_12 p1kr_input

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kr_input

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **HWZ, Memoirs AMS 1179, Theorem 1.12, the case `g = 0`, `m = 3`, `Q = S²`, `A = [ℙ¹]`,
evaluated on `2`-forms, on the space of all stable maps and for every sequence of weights:
`∫ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∫α₁ · ∫α₂ · ∫α₃`.**

Let `δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`.  The regularity is `(3, δ₀)`.  There
are locally finite shrinkings `T` of the family of charts, and for each of them:

1. the space on which the structure is built is the space `Z` of the isomorphism classes of all
   stable maps of class `(3, δ₀)`, arithmetic genus `0`, with three marked points, in the class
   `[ℙ¹]`, with its topology (`P1khSpace`).  The class is read through the area: `P1soClass` says
   that the total `ω`-area of the map is that of the identity.  That level `m` consists of the maps
   of class `(m + 3, δ_m)` is `p1kt_levels` (`GWMemoir.P1Kt6`);
2. `W → Z` is a strong bundle whose points are the classes `[α, ξ]` of a stable map `α` in `Z` and a
   `(0,1)`-form `ξ` for `jStd` along `α`, which is `H²_loc` and continuous off the nodal points, of
   class `(2, δ₀)` at them, with the value `0` there by convention; the section is
   `[α] ↦ [α, ∂̄ α]` for `jStd` (`P1khMemoir`, `P1khWhole`).  The fibres are identified as vector
   spaces; for the levels see `p1kt_wlevels` (`GWMemoir.P1Kt14`);
3. there is exactly one continuous orientation `o` of `∂̄` over the sc-smooth points of `Z` which is
   the complex orientation at every sc-smooth point with domain `S²` (`P1hpZNat`); it is invariant
   under the morphisms (`p1hpZ_inv`);
4. for it `∂Z = ∅`, the solution set is compact, the index is `6`, control pairs exist, for every
   control pair there are admissible perturbations with the orientation of `o`, and for all of them
   the integral of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the perturbed solution set is the product of
   the `∫_{S²} α_i`, for all smooth `2`-forms `α_i`; every solution is isomorphic to an object
   (`P1hqStd`);
5. for a smooth `J` on `S²` compatible with `ω` there are biholomorphic maps
   `ψ : (S², jStd) → (S², J)`.  The objects of `Z` are read as the maps `ψ ∘ u`, and `ev` as
   `ψ ∘ ev`.  Since `∂̄_J (ψ ∘ u) = dψ ∘ ∂̄ u` (`P1jcUnif.dbar`), `∂̄_J` is represented on the same `Z`
   and `W` by the same section with the same orientation.  For it the conclusions of 4 hold, the
   section is zero at `u` exactly when `ψ ∘ u` is `J`-holomorphic, and every `J`-holomorphic stable
   map of genus `0` and class `[ℙ¹]` is isomorphic to some `ψ ∘ u` (`P1hqJ`).  The bundle of the
   `(0,1)`-forms for `J`, the complex orientation for `J`, and the comparison of the polyfold
   structures of `Z` under `u ↦ ψ ∘ u` are the subject of `p1ks_theorem_1_12_J_Z_weights`
   (`GWMemoir.P1Ks14`) and not stated here.

There are no hypotheses besides those on `δ`.  For the multilinear map `Ψ` on cohomology
see `p1kt_theorem_1_12_coh` (`GWMemoir.P1Kt7`); `M̄_{0,3}`, which is a point, and the map to it are not
part of the statement.  The charts are those for one choice of
the tree charts (`p1hiBase0`) and of the bounds of the radii (`p1kdAll`); for every choice of the tree
charts, and for the independence of it, see `p1kk_theorem_1_12_weights` and `p1kk_indep_weights`.  They use local additions of
`S²` in place of the exponential map of the memoir's Definition 3.9: `(u + η)/|u + η|` at smooth maps,
and `A ∘ ex_{u₀} η` at maps with a nodal domain, where `ex` is the addition in stereographic charts
(`p1NLoc`) and `A` is a family in `PSL(2, ℂ)` depending on the point of the domain and constant near
the nodes.  For small radii the charts `⊕_a exp_u η` of Definition 3.9 are compatible with
these: `p1kjS_exists`, `p1kjN_all`, `p1kjT_all`, `p1kjC_all` and `p1kjZ_memoir_weights`
(`GWMemoir.P1Kj24`).  These charts alone cover `Z` and give its topology (`p1kvZ_memoir_weights`,
`GWMemoir.P1Kv21`), and the bundle charts of formula (3.9) over them are, for small radii, strongly
compatible with `W` (`p1kzZ_bundles_weights`, `GWMemoir.P1Kz5`).  The parameters `k'`, `δ'` are regularity parameters of the auxiliary representation of the
fibres; `Z`, `W` and the value do not depend on them.  See also `p1kh_theorem_1_12`. -/
theorem p1kr_theorem_1_12_weights : p1wtT.p1zfd δ hδ = δ 0 ∧
    Nonempty (P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
      (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)))) ∧
    ∀ T : P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
        (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ))),
      p1wtT.P1khSpace δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T ∧
      ∀ (k' : ℕ) (δ' : ℝ),
        P1khMemoir (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T k' δ' ∧
        P1khWhole (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T k' δ' ∧
        ∃ (o : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T k' δ')
          (ho : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T o),
          (∀ o', P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T o' → o' = o) ∧
          p1wtT.P1hqStd δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T
            (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho) ∧
          ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
            Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
              p1wtT.P1hqJ δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T
                (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho) U
                ((p1jc_tame_iff J).2 hJ) :=
  p1kh_theorem_1_12_weights δ hδ (p1wtT.p1kr_input δ hδ)

end GWMemoir
