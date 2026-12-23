import GWMemoir.P1Kj22

/-!
# The space of all stable maps with all the memoir's charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9, for
genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`.  The stable maps of this class have
four types of domains: `S²` (type `S`), two spheres with one node (types `N`, `T`) and the chain of
three spheres (type `C`).  For each type the memoir's charts `(a, η) ↦ ⊕_a exp_u(Θη)` at the centres
`u` which are smooth on the components are compatible with the charts of `Z`.

The slice points are those of the charts of `Z`.  For the type `T`, where the domain has a modulus,
the parameter is the position of a marked point and `j` is constant, in place of the family `j(v)`
with constant marked points of the memoir.

* `p1kjs_id`, `p1kjc_fold_smooth`: the conditions on the centres are satisfied;
* `P1kjIdxA`, `p1kjFamA`: the family of all these charts, with all centres, local additions, charts
  at the nodal values, frames, and radii;
* **`p1kjZ_memoirAll`**: this family can be added to the charts of `Z` without changing the topology
  or the sc-structure.

The charts exist for all small radii at every smooth centre: `p1kjS_exists`, `p1kjN_all`,
`p1kjT_all`, `p1kjC_all`; the conditions are satisfied by `p1kjs_id` (type `S`), `p1kj_fold_smooth`
(types `N`, `T`) and `p1kjc_fold_smooth` (type `C`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-! ## 1. The conditions are satisfied -/

/-- **A smooth map of the class with domain `S²`**: the identity. -/
def p1kjs_id : P1hsSm := ⟨ncMU, contMDiff_id, p1hs_class_id⟩

/-- **The conditions of `GWMemoir.P1kjCAll` are satisfied** by the map of the chain which is the
identity on `A` and constant on `B` and `C`. -/
theorem p1kjc_fold_smooth (B : P1hiBase) (m : Fin 3) :
    P1jcReg (chain3Dom (p1cdTau m)) 3 (B.CC.δ 0) ntCentre3.fold ∧
    (∀ x y, s(x, y) ∈ chain3.X.nodes → ntCentre3.fold x = ntCentre3.fold y) ∧
    (chain3Dom (p1cdTau m)).area omS2 ntCentre3.fold (NTSph.comp chain3.k 0 (pt 0)) = p1soA ∧
    (chain3Dom (p1cdTau m)).area omS2 ntCentre3.fold (NTSph.comp chain3.k 1 (pt 0)) = 0 ∧
    (chain3Dom (p1cdTau m)).area omS2 ntCentre3.fold (NTSph.comp chain3.k 2 (pt 0)) = 0 ∧
    ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp ntCentre3.fold i) := by
  have hr := (p1co_centre_reg B.CC p1Std).1
  have e : (fun x => p1Mob p1Std (ntCentre3.fold x)) = ntCentre3.fold :=
    funext fun x => p1Mob_std _
  rw [e] at hr
  have ha := p1hh_std_cls
  have e' : p1hhV (P1hdTw.of chain3.X p1Std) = ntCentre3.fold := funext fun x => p1Mob_std _
  obtain ⟨a0, a1, a2⟩ := ha
  rw [e'] at a0 a1 a2
  exact ⟨⟨hr.continuous, fun p hp x hx => hr.nodal x ⟨p, hp, hx⟩,
    fun x hx => hr.regular x fun ⟨p, hp, hxp⟩ => hx p hp hxp⟩,
    fun x y hxy => (ntCentre3.fold_nodal ⟨_, hxy, Sym2.mem_mk_left x y⟩).trans
      (ntCentre3.fold_nodal ⟨_, hxy, Sym2.mem_mk_right x y⟩).symm, a0, a1, a2, p1kjcBs_smooth⟩

/-! ## 2. The enlarged family -/

/-- **All the memoir's charts**: for the types `N`, `T` as in `GWMemoir.P1kjIdx`; for the type `C`
the centre `u` on the chain, the local addition `L`, affine in the charts `ψ₁`, `ψ₂` at the two
nodal values, the frame `Θ`, the marked points and the radii; for the type `S` the local addition
`L`, the smooth map `u` and the radius.  The radii are those for which the chart is the composition of
an sc-diffeomorphism onto an open set with one chart of `p1hiFam`; this holds for all small radii
(`p1kjS_exists`, `p1kjN_all`, `p1kjT_all`, `p1kjC_all`). -/
inductive P1kjIdxA (B : P1hiBase) (Q : P1hiExt B) : Type
  | NT (j : P1kjIdx B Q)
  | C (L : LocalAddition E2 S2) (u : chain3.X.S → S2) (Θ : chain3.X.S → E2 →L[ℝ] E2)
      (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (hC : P1kjCenC L u Θ ψ₁ ψ₂) (lab : Equiv.Perm (Fin 3))
      (r s : ℝ) (h : ∃ Ψ, P1kjChartC Q L u Θ ψ₁ ψ₂ lab r s Ψ)
  | S (L : LocalAddition E2 S2) (u : P1hsSm) (r : ℝ) (h : ∃ Ψ, P1kjChartS Q L u r Ψ)

/-- The family of all these charts. -/
def p1kjFamA {B : P1hiBase} {Q : P1hiExt B} : P1kjIdxA B Q → p1hmZCat.Uniformizer
  | .NT j => p1kjFam j
  | .C _ _ _ _ _ _ _ _ _ h => h.choose
  | .S _ _ _ h => h.choose

/-- **Every one of these charts is compatible with the family of `Z`.** -/
theorem p1kjFamA_sub {B : P1hiBase} {Q : P1hiExt B} :
    ∀ j : P1kjIdxA B Q, P1kjSub (p1hiFam (B := B) (Q := Q)) (p1kjFamA j)
  | .NT j => p1kjFam_sub j
  | .C _ _ _ _ _ _ _ _ _ h => p1kjC_sub h.choose_spec
  | .S _ _ _ h => p1kjS_sub h.choose_spec

/-- **All the memoir's charts added to the charts of `Z`**, for all choices `B` of the tree charts
and all conditions `Q` on the radii with `P1kcNk Q`, for instance `p1kcExt0` (`p1kcNk0`).  The
topology on the space of all stable maps is the same; the charts of the enlarged family have trivial
groups, are sc-smoothly compatible with each other, countably many of them cover `Z`, the graphs of
the isomorphisms are closed, and each of the memoir's charts is an open embedding. -/
theorem p1kjZ_memoirAll {B : P1hiBase} {Q : P1hiExt B} (hQ : P1kcNk Q) :
    p1hmTop (Sum.elim (p1hiFam (B := B) (Q := Q)) (p1kjFamA (B := B) (Q := Q))) =
      p1kcTop B Q ∧
    (∀ a, Subsingleton
      (Sum.elim (p1hiFam (B := B) (Q := Q)) (p1kjFamA (B := B) (Q := Q)) a).G) ∧
    P1hmCount (Sum.elim (p1hiFam (B := B) (Q := Q)) (p1kjFamA (B := B) (Q := Q))) ∧
    P1hmLoc (Sum.elim (p1hiFam (B := B) (Q := Q)) (p1kjFamA (B := B) (Q := Q))) ∧
    P1hmClosed (Sum.elim (p1hiFam (B := B) (Q := Q)) (p1kjFamA (B := B) (Q := Q))) ∧
    ∀ j : P1kjIdxA B Q, @Topology.IsOpenEmbedding _ _ _ (p1kcTop B Q)
      (p1hmπ (p1kjFamA (B := B) (Q := Q)) j) := by
  obtain ⟨h1, h2, -, h3, h4, h5, h6⟩ := p1kj_enlarge (p1kc_loc hQ) (p1kjFamA_sub (B := B) (Q := Q))
    (p1hi_hG _ _) (p1hi_hSC _ _) (p1hi_hct _ _) (p1kc_closed hQ)
  exact ⟨h1, h2, h3, h4, h5, fun j => h6 (Sum.inr j)⟩

end GWMemoir
