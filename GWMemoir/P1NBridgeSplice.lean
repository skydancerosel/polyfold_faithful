import GWMemoir.P1NBridge

/-!
# The splicing of a tree chart on `sphTree2` and the splicing of `twoSpheres`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50), the
splicing of p. 31 and Definition 3.9 (p. 70: the set `O`), for a tree chart
`C : NTChart sphTree2 ntCentre2` and its atlas `ntA2 C` on `twoSpheres` (`GWMemoir.P1NBridge`).

## The node pairs

`p1nbJ`, the node of `sphTree2`; `p1nb_ntNodeX`, `p1nb_ntNodeY`: the necks of the node are the
necks `glNodeX`, `glNodeY` of `twoSpheres`; **`p1nb_pair`**: the node pairs `ntPairE` of the
tree chart are the node pairs `nodePairE` of `twoSpheres`.

## The splicings

The splicing `ntProj C hβ (fun _ => a)` of the tree chart and the splicing `p1NProj a` of
`twoSpheres` are both `v ↦ v + ∑_k L_k (π_a - 1) P_k v` with the same `P_k` and `π_a`, but with
reinsertions `L_k` cut off at different heights (`ntSpSig C` from the far bound
`GWMemoir.ntExists_farBound`, `saSig` from `GWMemoir.exists_farBound`; each is a choice), so the
two operators are not identified here.  Their fixed points are:

* **`p1nb_proj_fix_iff`**: for `|a|` below both smallness constants (`ntSpA1 C`, `saA1`) and `v`,
  `w` with the same blocks, `π_a v = v` for the tree chart exactly when `π_a w = w` for
  `twoSpheres` (both mean: the anti-gluing part of the node pairs vanishes).

## The sets `O`

`P1NBLe C`: `E_c ⊆ E_{u₀}` on the block space (`p1nb_le_of_sig`: it holds when a stabilization
point of `C` is `inl e₁`); `p1nbIncl`: `E_c → E_{u₀}`, norm preserving (`p1nb_norm_incl`).

* **`p1nb_mem_p1NO`**: `(a, η) ∈ O` of the tree chart with `|a| < saA1` gives `(a, η) ∈ O` of
  `twoSpheres`;
* **`p1nb_mem_ntO`**: `(a, η) ∈ O` of `twoSpheres` with `|a| < ntSpA1 C` and `η ∈ E_c` gives
  `(a, η) ∈ O` of the tree chart; `p1nb_mem_ntEu_of_sig`: `η ∈ E_c` is automatic when all
  stabilization points of `C` are `inl e₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-- The node of `sphTree2`. -/
def p1nbJ : Fin sphTree2.k := ⟨0, by decide⟩

/-- `sphTree2` has one node. -/
lemma p1nb_fin_eq (j : Fin sphTree2.k) : j = p1nbJ := Fin.ext (by
  have := j.2
  change j.1 < 1 at this
  change j.1 = 0
  omega)

section Pair

variable {c : NTCentre sphTree2} (C : NTChart sphTree2 c)

/-- The neck of the first end of the node is the neck at `inl e₂`. -/
theorem p1nb_ntNodeX (j : Fin sphTree2.k) : ntNodeX C.A j = glNodeX (ntA2 C) :=
  p1nb_node_injective C ((ntNodeX_spec C.A j).trans (ntA2 C).exists_node_inl.choose_spec.symm)

/-- The neck of the second end of the node is the neck at `inr e₂`. -/
theorem p1nb_ntNodeY (j : Fin sphTree2.k) : ntNodeY C.A j = glNodeY (ntA2 C) :=
  p1nb_node_injective C ((ntNodeY_spec C.A j).trans
    (SectionAtlas.exists_node_inr (ntA2 C)).choose_spec.symm)

/-- **The node pairs of the tree chart are those of `twoSpheres`.** -/
theorem p1nb_pair (j : Fin sphTree2.k) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (n : ℕ) (k : Fin (Module.finrank ℝ E2)) :
    ntPairE δ h0 hmono (ntNodeX C.A j) (ntNodeY C.A j) n k =
      nodePairE (A := ntA2 C) δ h0 hmono n k := by
  rw [p1nb_ntNodeX, p1nb_ntNodeY]
  rfl

end Pair

section Core

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "hA2" => p1nb_isStdNeck C
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)

/-- **The fixed points of the splicings agree**: for `‖a‖` below both smallness constants,
`π_a v = v` for the splicing of the tree chart (with `a` at its node) exactly when
`π_a w = w` for the splicing of `twoSpheres`, `w` with the same blocks as `v`. -/
theorem p1nb_proj_fix_iff {a : ℂ} (h1 : ‖a‖ < ntSpA1 C) (h2 : ‖a‖ < saA1 (p1nb_glueCharts C))
    (v : (ntEuSc C) 0) (w : EU2 0) (hvw : v.1 = w.1) :
    ntProj C hβ (fun _ => a) v = v ↔
      p1NProj hA2 C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) hβ a w =
        w := by
  by_cases ha : a = 0
  · subst ha
    exact iff_of_true (ntProj_zero C hβ v) (p1NProj_zero _ _ _ _ _ _ _ hβ w)
  have hn : ‖(fun _ : Fin sphTree2.k => a)‖ < ntSpA1 C := by
    have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
    rwa [pi_norm_const]
  rw [ntProj_eq_self_iff C hβ hn, p1NProj_eq_self_iff _ _ _ _ _ _ _ hβ ha h2]
  have hP : ∀ k, ntSpPair C p1nbJ k 0 v =
      p1NPairOp hA2 C.δ C.h0 C.hmono (p1nb_dense C) k 0 w := fun k => by
    rw [ntSpPair_apply, p1nb_pair, hvw]
    rfl
  constructor
  · intro H k
    have h := H p1nbJ ha k
    rwa [hP] at h
  · intro H j ha' k
    obtain rfl := p1nb_fin_eq j
    rw [hP]
    exact H k

/-- The condition `E_c ⊆ E_{u₀}`, read on the block space. -/
def P1NBLe : Prop := ∀ v, v ∈ ntEu C → v ∈ p1NEu hA2 C.δ C.h0 C.hmono

/-- **`E_c ⊆ E_{u₀}`** when one of the stabilization points of `C` is `e₁` of the first
sphere. -/
theorem p1nb_le_of_sig {l₀ : Fin C.s} (hl₀ : C.σ l₀ = Sum.inl (pt 1)) : P1NBLe C :=
  fun _ hv => p1nb_ntEu_le C hl₀ hv

/-- **`E_{u₀} ⊆ E_c`** when all stabilization points of `C` are `e₁` of the first sphere. -/
theorem p1nb_mem_ntEu_of_sig {l₀ : Fin C.s} (hσ : ∀ l, C.σ l = Sum.inl (pt 1))
    {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hv : v ∈ p1NEu hA2 C.δ C.h0 C.hmono) : v ∈ ntEu C := by
  rw [p1nb_ntEu_eq C (l₀ := l₀) hσ]
  exact hv

/-- The point `v ∈ E_c` read in `E_{u₀}`, when `E_c ⊆ E_{u₀}`. -/
def p1nbIncl (hle : P1NBLe C) (v : (ntEuSc C) 0) : EU2 0 :=
  ⟨v.1, hle v.1 v.2⟩

/-- The point `v` read in `E_{u₀}` has the blocks of `v`. -/
lemma p1nbIncl_eq (hle : P1NBLe C) (v : (ntEuSc C) 0) :
    p1nbIncl C hle v = ⟨v.1, hle v.1 v.2⟩ := rfl

/-- The blocks of `p1nbIncl C hle v` are those of `v`. -/
lemma p1nbIncl_val (hle : P1NBLe C) (v : (ntEuSc C) 0) : (p1nbIncl C hle v).1 = v.1 :=
  congrArg Subtype.val (p1nbIncl_eq C hle v)

omit C in
/-- The norm on an sc-subspace is the norm of the block space. -/
lemma p1nb_norm_sub {F : ScBanach} {B : Submodule ℝ (F 0)} (hB : F.IsScSubspace B)
    (x : (F.ofSubspace hB) 0) : ‖x‖ = ‖x.1‖ := rfl

/-- `p1nbIncl` preserves the norm. -/
lemma p1nb_norm_incl (hle : P1NBLe C) (v : (ntEuSc C) 0) : ‖p1nbIncl C hle v‖ = ‖v‖ :=
  (p1nb_norm_sub _ _).trans ((congrArg norm (p1nbIncl_val C hle v)).trans (p1nb_norm_sub _ v).symm)

/-- **`O` of the tree chart lies in `O` of `twoSpheres`**: for `E_c ⊆ E_{u₀}`, a point `(a, η)`
of `O` with `|a| < a₁` (the smallness constant of `twoSpheres`) gives the point `(a, η)` of the
set `O` of `twoSpheres`. -/
theorem p1nb_mem_p1NO (hle : P1NBLe C) {r : ℝ}
    {x : ((ScBanach.const (Fin sphTree2.k → ℂ)).prod (ntEuSc C)) 0} (hx : x ∈ ntO C hβ r)
    (ha : ‖x.1‖ < saA1 (p1nb_glueCharts C)) :
    ((x.1 p1nbJ, p1nbIncl C hle x.2) : ((ScBanach.const ℂ).prod EU2) 0) ∈
      p1NO hA2 C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ r := by
  obtain ⟨h1, h2, h3⟩ := (ntO_mem_iff C hβ).1 hx
  have e : (fun _ : Fin sphTree2.k => x.1 p1nbJ) = x.1 := funext fun j => by rw [p1nb_fin_eq j]
  have hn : ‖x.1 p1nbJ‖ ≤ ‖x.1‖ := norm_le_pi_norm x.1 p1nbJ
  refine (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨hn.trans_lt ha, ?_, by
    change ‖p1nbIncl C hle x.2‖ < r
    rw [p1nb_norm_incl]; exact h3⟩
  refine (p1nb_proj_fix_iff C hβ (hn.trans_lt h1) (hn.trans_lt ha) x.2 _
    (p1nbIncl_val C hle x.2).symm).1 ?_
  rw [e]
  exact h2

/-- **The converse**: a point `(a, η)` of `O` of `twoSpheres` with `|a| < a₁` (the smallness
constant of the tree chart) and `η ∈ E_c` gives the point `(a, η)` of `O` of the tree chart. -/
theorem p1nb_mem_ntO {r : ℝ} {y : ((ScBanach.const ℂ).prod EU2) 0}
    (hy : y ∈ p1NO hA2 C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
      C.hδ0 hβ r) (ha : ‖y.1‖ < ntSpA1 C) (hE : y.2.1 ∈ ntEu C) :
    (((fun _ => y.1), (⟨y.2.1, hE⟩ : (ntEuSc C) 0)) :
      ((ScBanach.const (Fin sphTree2.k → ℂ)).prod (ntEuSc C)) 0) ∈ ntO C hβ r := by
  obtain ⟨h1, h2, h3⟩ := (mem_p1NO _ _ _ _ _ _ _ _ hβ).1 hy
  have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
  have hn : ‖(⟨y.2.1, hE⟩ : (ntEuSc C) 0)‖ = ‖y.2‖ :=
    (p1nb_norm_sub (nt_isScSubspace_Eu C) _).trans (p1nb_norm_sub _ y.2).symm
  refine (ntO_mem_iff C hβ).2 ⟨by rwa [pi_norm_const], ?_, by
    change ‖(⟨y.2.1, hE⟩ : (ntEuSc C) 0)‖ < r
    rw [hn]; exact h3⟩
  exact (p1nb_proj_fix_iff C hβ ha h1 (⟨y.2.1, hE⟩ : (ntEuSc C) 0) y.2 rfl).2 h2

end Core

end GWMemoir
