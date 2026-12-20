import GWMemoir.P1Inp15
import GWMemoir.GwIsoKCore
import GWMemoir.P1CSmTo7
import GWMemoir.P1CornerEv
import GWMemoir.P1Cls7Sup

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the holomorphic objects of a corner chart
over `a₁ = 0` near the node value of its centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the corner charts
`((a₁, a₂), η) ↦ (S_{(a₁, a₂)}, M_κ ∘ ⊕_{(a₁, a₂)} exp_{c}(η))` on the chain `chain3`),
Lemmas 3.14–3.17 (target composition by Möbius maps) and Theorem 1.12 (p. 9), for genus `0`,
three marked points, `Q = ℙ¹ = S²`.

On a chart `C` on the chain, the target composition `ζ_w` of the section `0` by the Möbius maps
`g_w = M_{P'(w)}` with `g_w(e₀) = e₀`, `g_w(e₁) = e₁` (`GWMemoir.p1inuFamT`) is the section
`y ↦ ex_{c(y)}⁻¹(g_w(c(y)))`: `g_w` read on the main sphere and the constant
`v_w = ex_{e₂}⁻¹(g_w(e₂))` on the two ghosts.  It lies in `E_c` (the stabilization points sit at
`e₀`, `e₁`).  On the neck of the second node both sides of `ζ_w` are the constant `v_w`, so the
neck remainders vanish and the anti-gluing part of the node pairs is `0`: `ζ_w` lies in the
splicing core over every `(0, a₂)`.  The glued map of type `01` at `(0, a₂)` glues two constant
ghosts and is the constant `g_w(e₂)` there, so the object at `((0, a₂), ζ_w)` has the map
`M_κ ∘ g_w ∘ u₀ = u_b`, `b = M_κ(P'(w))`: it is holomorphic, in the corner normal form over
`a₁ = 0` at `b` (the chain normal form for `a₂ = 0`), with the three marked values
`b₂ = M_κ(P₂(w))`.  Every `q` near `κ₂` is such a value.

## Main results

* `p1invZC`, `p1invζC`, `p1invZC_rep`, `p1invζC_ex`, `p1invζC_cont`, `p1invζC_match`,
  **`p1invZC_mem`**: `ζ_w` and its point of `E_c`;
* `p1inv_neckRep_zero`, **`p1invZC_core`**: `π_{(0, a₂)} ζ_w = ζ_w`;
* `p1inv_gl_const`: the gluing of a constant is that constant; **`p1inv_map01`**,
  **`p1inv_map00`**: the maps of types `01` and `00` at `ζ_w` are `u_b` and `M_b ∘ c.fold`;
* `p1invCPt`: the point `((0, a₂), ζ_w)` of a corner chart `C_{s,j}` of a family `D`;
  **`p1inv_C_obj`**: its object is a zero in the corner normal form `P1ClsC0NF s a₂` at `b`;
* `p1invUC`, **`p1invUC_mem_nhds`**: the node values reached at a centre `κ` with radius `r`,
  a neighbourhood of `κ₂` depending only on the chart, `κ` and `r`;
* **`p1inv_C_of_mem`**: every `q ∈ p1invUC D.CC κ_{s,j} r_{s,j}` and every `a₂` with
  `|a₂| < p1invRa D.CC` are reached: a zero with the marked values `(q, q, q)` whose label is in
  the normal form `P1ClsC0NF s a₂` at some `b` with `b₂ = q` (`p1inv_C0NF_ev`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The target composition on a chart on the chain -/

section Chain

variable (C : NTChart chain3 ntCentre3)

/-- **The target composition** `ζ_w = Φ(w, 0)` of the section `0` by `g_w = M_{P'(w)}`, on a
chart on the chain. -/
def p1invZC (w : Fin 4 → ℝ) : (mcB C) 0 := mcPhi (mcMobN C p1inuFamT) (w, 0)

/-- **The section** `ζ_w(y) = ex_{c(y)}⁻¹(g_w(c(y)))` along `c = ntCentre3.fold`. -/
def p1invζC (w : Fin 4 → ℝ) : Section E2 chain3.X :=
  fun y => mmTh p1inuFamT w (ntCentre3.fold y) 0

lemma continuous_p1invZC : Continuous (p1invZC C) :=
  (contDiff_mcPhiL (mcMobN C p1inuFamT) 0).continuous.comp (continuous_id.prodMk continuous_const)

lemma p1invZC_zero : p1invZC C 0 = 0 :=
  mcPhi_zero (mcMobN C p1inuFamT) (zero_mem (ntFu C))

lemma p1inv_zero_small : ‖(0 : (mcB C) 0)‖ < mmRad C p1inuFamT / mmKs C := by
  rw [norm_zero]; exact div_pos (mmRad_pos C p1inuFamT) (mmKs_pos C)

/-- **`ζ_w` is represented by `Φ(w, 0)`** for `‖w‖ < mmRad`. -/
theorem p1invZC_rep {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1invζC w)
      (p1invZC C w) :=
  mcMob_target_norm C p1inuFamT (mobNeckIn_std C) hw (η := 0) (x := 0)
    isContSection_zero isRep_zero (p1inv_zero_small C)

/-- **`exp_{c}(ζ_w) = g_w ∘ c`** for `‖w‖ < mmRad`. -/
theorem p1invζC_ex {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) (y : chain3.X.S) :
    p1NLoc.ex ⟨ntCentre3.fold y, p1invζC w y⟩ = p1Mob (p1inuPT w) (ntCentre3.fold y) := by
  have hs := mobSmallS_of_norm (C := C) (η := 0) (x := 0) isContSection_zero isRep_zero
    (mm_norm_small (p1inv_zero_small C))
  have himg := mm_img C p1inuFamT (mobNeckIn_std C) hw hs y
  have himg' : p1inuFamT.g (w, p1NLoc.ex ⟨ntCentre3.fold y, (0 : E2)⟩) ∈
      p1NLocImg (ntCentre3.fold y) := himg
  exact (mmTh_ex p1inuFamT himg').trans
    (congrArg (fun z => p1inuFamT.g (w, z)) (p1NLocEx_zero (ntCentre3.fold y)))

lemma p1invζC_cont {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    IsContSection ntCentre3.fold (p1invζC w) := by
  have hs := mobSmallS_of_norm (C := C) (η := 0) (x := 0) isContSection_zero isRep_zero
    (mm_norm_small (p1inv_zero_small C))
  exact mm_cont (c := ntCentre3) p1inuFamT (η := (0 : Section E2 chain3.X))
    isContSection_zero (mm_img C p1inuFamT (mobNeckIn_std C) hw hs)

lemma p1invζC_match (w : Fin 4 → ℝ) : IsMatchingSection chain3.X (p1invζC w) :=
  mm_match (c := ntCentre3) p1inuFamT (w := w) (η := (0 : Section E2 chain3.X))
    (fun _ _ _ => rfl)

/-- The centre at the stabilization points of a chart with `P1gcSig`: `e₀` or `e₁`. -/
lemma p1inv_fold_sig (hσ : P1gcSig C) (l : Fin C.s) :
    ntCentre3.fold (C.σ l) = pt 0 ∨ ntCentre3.fold (C.σ l) = pt 1 := by
  have hm := C.hσmain l
  rw [ntCentre3_main, Finset.mem_singleton] at hm
  have e : ntCentre3.fold (C.σ l) = (NTSph.proj chain3.k (C.σ l)).2 := by
    conv_lhs => rw [← NTSph.comp_proj chain3.k (C.σ l), hm]
    rw [ntCentre3.fold_comp_apply]
    exact congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) _
  rw [e]
  exact hσ l

/-- **`ζ_w` lies in `E_c`** for a chart whose stabilization points sit at `e₀`, `e₁`. -/
theorem p1invZC_mem (hσ : P1gcSig C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    p1invZC C w ∈ ntEu C := by
  refine mcMob_mem_ntEu_fix p1inuFamT (mobNeckIn_std C) hw (fun l => ?_) (zero_mem _)
    (p1inv_zero_small C)
  change p1inuFamT.g (w, ntCentre3.fold (C.σ l)) = ntCentre3.fold (C.σ l)
  rcases p1inv_fold_sig C hσ l with h | h <;> rw [h]
  · exact p1inuFamT_fix0 w
  · exact p1inuFamT_fix1 w

/-- **`ζ_w` as a point of `E_c`.** -/
def p1invEtaC (hσ : P1gcSig C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) : (ntEuSc C) 0 :=
  ⟨p1invZC C w, p1invZC_mem C hσ hw⟩

lemma p1invEtaC_norm (hσ : P1gcSig C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    ‖p1invEtaC C hσ hw‖ = ‖p1invZC C w‖ := rfl

/-- **The section of the point `ζ_w` of `E_c`** is `ζ_w`. -/
theorem p1invEtaC_eta (hσ : P1gcSig C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    ntocEta C (p1invEtaC C hσ hw) = p1invζC w :=
  (p1cev_eta _).trans (p1teSec_eq C (p1invζC_cont C hw) (p1invZC_rep C hw))

end Chain

/-! ## 2. The splicing core over `(0, a₂)` -/

section Core

variable (C : NTChart chain3 ntCentre3)

/-- **The neck remainders of `ζ_w` vanish at a nodal point of a ghost**: there the centre is the
constant `e₂` on both sides of the neck and `ζ_w` is the constant `ex_{e₂}⁻¹(g_w(e₂))`. -/
theorem p1inv_neckRep_zero (w : Fin 4 → ℝ) {jn : Fin C.A.nn} {vb : Fin (chain3.k + 1) × Bool}
    (hvb : C.A.node jn = chain3.endPt vb) (hv : vb.1 ≠ 0) (k : Fin (Module.finrank ℝ E2)) :
    neckRep C.ntAtlas jn k (p1invζC w) = 0 := by
  funext p
  have hP : chain3.X.polar (C.A.hol jn) (p.1 + C.A.s0 jn, p.2) =
      NTSph.comp chain3.k vb.1 ((ntSgnHol vb.2).symm (expPolar (p.1 + C.A.s0 jn, p.2))) :=
    ntoc_polar_eq (A := C.A) C.hA jn hvb (p.1 + C.A.s0 jn, p.2)
  have hg : vb.1 ∉ ntCentre3.main := p1cls_notMem_main hv
  have h1 : ntCentre3.fold (chain3.X.polar (C.A.hol jn) (p.1 + C.A.s0 jn, p.2)) = pt 2 := by
    rw [hP]
    exact ntCentre3.fold_ghost hg _
  have h2 : ntCentre3.fold (C.A.node jn) = pt 2 := by
    rw [hvb]
    exact ntCentre3.fold_ghost hg _
  have hT : ∀ v : E2, tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source _)
  change Real.smoothTransition p.1 *
    (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (ntCentre3.fold (chain3.X.polar (C.A.hol jn) (p.1 + C.A.s0 jn, p.2)))
      (ntCentre3.fold (C.A.node jn))
      (ntCentre3.fold (chain3.X.polar (C.A.hol jn) (p.1 + C.A.s0 jn, p.2)))
      (mmTh p1inuFamT w (ntCentre3.fold (chain3.X.polar (C.A.hol jn) (p.1 + C.A.s0 jn, p.2)))
        0)) - crd k (mmTh p1inuFamT w (ntCentre3.fold (C.A.node jn)) 0)) = 0
  rw [h1, h2, hT, sub_self, mul_zero]

/-- The neck remainder block of `ζ_w` at a nodal point of a ghost is `0`. -/
theorem p1inv_neckBlock_zero {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) {jn : Fin C.A.nn}
    {vb : Fin (chain3.k + 1) × Bool} (hvb : C.A.node jn = chain3.endPt vb) (hv : vb.1 ≠ 0)
    (k : Fin (Module.finrank ℝ E2)) :
    (neckBlock (A := C.ntAtlas) (p1invZC C w) jn k).2 = 0 := by
  refine H_ext_ae ?_
  have h := ((p1invZC_rep C hw).2 jn k).2
  rw [p1inv_neckRep_zero C w hvb hv k] at h
  exact h.trans val_zero_ae.symm

/-- **`ζ_w` lies in the splicing core over `(0, a₂)`**: at the second node both neck
remainders vanish, so the anti-gluing part of the node pairs is `0` (the first gluing parameter
is `0`). -/
theorem p1invZC_core (hσ : P1gcSig C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) {β : ℝ → ℝ}
    (hβ : IsCutoff β) {a₂ : ℂ} (h : ‖p1ccrPar (0, a₂)‖ < ntSpA1 C) :
    ntProj C hβ (p1ccrPar (0, a₂)) (p1invEtaC C hσ hw) = p1invEtaC C hσ hw := by
  refine ntProj_of_anti C hβ h _ fun j ha k => ?_
  fin_cases j
  · exact absurd (p1ccrPar_mg (0, a₂)) ha
  · rw [ntSpPair_apply]
    refine gwIsoK_anti_of_const hβ _ _ _ ?_ ?_
    · change Neck.qPo 3 C.δ C.h0 C.hmono 0
        (neckBlock (A := C.ntAtlas) (p1invZC C w) (ntNodeX C.A p1ccrGG) k).2 = 0
      rw [p1inv_neckBlock_zero C hw (ntNodeX_spec C.A p1ccrGG) (by decide) k, map_zero]
    · change Neck.qNo 3 C.δ C.h0 C.hmono 0 (reflH 0 0
        (neckBlock (A := C.ntAtlas) (p1invZC C w) (ntNodeY C.A p1ccrGG) k).2) = 0
      rw [p1inv_neckBlock_zero C hw (ntNodeY_spec C.A p1ccrGG) (by decide) k, map_zero, map_zero]

end Core

/-! ## 3. The maps at `ζ_w` -/

section Maps

/-- **The gluing of a constant map is that constant**, for a value other than `-e₂`. -/
theorem p1inv_gl_const (β : ℝ → ℝ) (a : ℂ) {W : twoSpheres.S → S2} {v : S2} (hv : v ≠ -pt 2)
    (hW : ∀ x, W x = v) (y : S2) : p1NGl β a W y = v := by
  by_cases hy : y = -pt 2
  · rw [show p1NGl β a W y = W (Sum.inl y) from if_pos (Or.inl hy)]
    exact hW _
  · have hl : W (Sum.inl y) ≠ -pt 2 := by
      have := hW (Sum.inl y : twoSpheres.S)
      exact fun h => hv (this.symm.trans h)
    rw [p1cg_gl_eq_chart a hy hl, p1cg_G_eq β a _ hy]
    obtain rfl : W = fun _ => v := funext hW
    beta_reduce
    rw [← add_smul, add_sub_cancel, one_smul, p1ng_symm_phi hv]

/-- `P₂(w) ≠ -e₂`. -/
lemma p1inv_P2_ne_neg (w : Fin 4 → ℝ) : p1intP2 w ≠ -pt 2 := by
  intro h
  have h1 := p1intP2_close w
  rw [h, p1c7_dist_neg] at h1
  norm_num at h1

variable (C : NTChart chain3 ntCentre3)

/-- **`exp_{c}(ζ_w) = g_w ∘ c`** for the local addition `p1NLoc`. -/
theorem p1inv_exp (hL : C.L = p1NLoc) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT)
    (y : chain3.X.S) :
    ntExp ntCentre3 C.L (p1invζC w) y = p1Mob (p1inuPT w) (ntCentre3.fold y) := by
  change C.L.ex ⟨ntCentre3.fold y, p1invζC w y⟩ = _
  rw [hL]
  exact p1invζC_ex C hw y

/-- **On the ghosts `exp_{c}(ζ_w)` is the constant `P₂(w)`.** -/
theorem p1inv_exp_ghost (hL : C.L = p1NLoc) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT)
    {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1cgCmp (ntExp ntCentre3 C.L (p1invζC w)) v z = p1intP2 w := by
  change ntExp ntCentre3 C.L (p1invζC w) (NTSph.comp chain3.k v z) = _
  rw [p1inv_exp C hL hw, ntCentre3.fold_comp_apply, p1cg_u_ghost hv, p1Mob_eval]
  rfl

/-- **The map of type `01` at `ζ_w`** is `u_b`, `b = M_κ(P'(w))`: the two constant ghosts glue
to the constant `P₂(w)`. -/
theorem p1inv_map01 (hL : C.L = p1NLoc) (κ : p1Conf3) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad C p1inuFamT) (β : ℝ → ℝ) (a₂ : ℂ) :
    p1CMap01 C.L κ β a₂ (p1invζC w) = p1NCentreU (p1intQ κ (p1inuPT w)) := by
  funext x
  rcases x with z | y
  · change p1Mob κ (ntExp ntCentre3 C.L (p1invζC w) (NTSph.comp chain3.k 0 z)) = _
    rw [p1NCentreU_inl, p1intQ_mob, p1inv_exp C hL hw, ntCentre3.fold_comp_apply, p1cg_u_main]
    rfl
  · change p1Mob κ (p1NGl β a₂ (p1cgW2 (ntExp ntCentre3 C.L (p1invζC w))) (gwIso_R y)) = _
    rw [p1NCentreU_inr, p1intQ_pt, p1inuPT_pt2]
    refine congrArg (p1Mob κ) (p1inv_gl_const β a₂ (p1inv_P2_ne_neg w) (fun x => ?_) _)
    rcases x with z | z
    · exact p1inv_exp_ghost C hL hw (by decide) _
    · exact p1inv_exp_ghost C hL hw (by decide) _

/-- **The map of type `00` at `ζ_w`** is `M_b ∘ c.fold`, `b = M_κ(P'(w))`. -/
theorem p1inv_map00 (hL : C.L = p1NLoc) (κ : p1Conf3) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad C p1inuFamT) :
    p1CMap00 C.L κ (p1invζC w) = fun x => p1Mob (p1intQ κ (p1inuPT w)) (ntCentre3.fold x) := by
  funext x
  change p1Mob κ (ntExp ntCentre3 C.L (p1invζC w) x) = _
  rw [p1inv_exp C hL hw, p1intQ_mob]
  rfl

end Maps

/-- The marked values of a stable map in the corner normal form at `c` are `(c₂, c₂, c₂)`. -/
theorem p1inv_C0NF_ev {k : ℕ} {δ : ℝ} {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ}
    {c : p1Conf3} (hα : P1ClsC0NF α m a₂ c) : p1cmObjEv α = (p1Pt c 2, p1Pt c 2, p1Pt c 2) :=
  Prod.ext (p1cls_C0NF_val hα 0) (Prod.ext (p1cls_C0NF_val hα 1) (p1cls_C0NF_val hα 2))

/-! ## 4. The points of a corner chart over `a₁ = 0` -/

/-- The bound on `a₂`: `min (ntSpA1 C) (p1cuRho C)`. -/
def p1invRa (C : NTChart chain3 ntCentre3) : ℝ := min (ntSpA1 C) (p1cuRho C)

lemma p1invRa_pos (C : NTChart chain3 ntCentre3) : 0 < p1invRa C :=
  lt_min (ntSpA1_pos C) (p1cuRho_pos C)

lemma p1inv_norm_pair (a₂ : ℂ) : ‖((0 : ℂ), a₂)‖ = ‖a₂‖ := by
  rw [Prod.norm_def, norm_zero]; exact max_eq_right (norm_nonneg _)

/-- **The node values reached at the centre `κ` with radius `r`** on the chart `C` on the
chain: the parameter `w = p1intHit κ (κ₀, q)` has `‖w‖ < mmRad`, `‖Φ(w, 0)‖ < r` and
`M_κ(P₂(w)) = q`. -/
def p1invUC (C : NTChart chain3 ntCentre3) (c : p1Conf3) (r : ℝ) : Set S2 :=
  {q | ‖p1intHit c (p1Pt c 0, q)‖ < mmRad C p1inuFamT ∧
    ‖p1invZC C (p1intHit c (p1Pt c 0, q))‖ < r ∧
    p1Mob c (p1intP2 (p1intHit c (p1Pt c 0, q))) = q}

/-- **`p1invUC C c r` is a neighbourhood of `c₂`** for `r > 0`. -/
theorem p1invUC_mem_nhds (C : NTChart chain3 ntCentre3) (c : p1Conf3) {r : ℝ} (hr : 0 < r) :
    p1invUC C c r ∈ 𝓝 (p1Pt c 2) := by
  have hf : Tendsto (fun q : S2 => ((p1Pt c 0, q) : S2 × S2)) (𝓝 (p1Pt c 2))
      (𝓝 (p1Pt c 0, p1Pt c 2)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have h1 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖w‖ < mmRad C p1inuFamT :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by rw [norm_zero]; exact mmRad_pos C p1inuFamT)
  have h2 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖p1invZC C w‖ < r :=
    (continuous_norm.comp (continuous_p1invZC C)).continuousAt.eventually_lt
      continuousAt_const (by simp only [Function.comp_apply, p1invZC_zero, norm_zero]; exact hr)
  filter_upwards [hf.eventually ((tendsto_p1intHit c).eventually (h1.and h2)),
    hf.eventually (p1intHit_spec c)] with q ⟨hw, hz⟩ ⟨_, e2⟩
  exact ⟨hw, hz, e2⟩

section DC

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (hσ : P1gcSig D.CC)

/-- **The point `((0, a₂), ζ_w)` of the corner chart `C_{s,j}`**, for `|a₂| < p1invRa` and
`‖Φ(w, 0)‖ < r_{s,j}`. -/
def p1invCPt (s : Fin 3) (j : Fin nC) {a₂ : ℂ} (ha : ‖a₂‖ < p1invRa D.CC) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad D.CC p1inuFamT) (hz : ‖p1invZC D.CC w‖ < D.rC s j) :
    (p1g2Psi D (.C s j)).O :=
  ULift.up ⟨(((0, a₂), p1invEtaC D.CC hσ hw) : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0),
    (p1cuO_mem_iff D.CC isCutoff_stdCutoff).2
      ⟨by rw [p1inv_norm_pair]; exact ha.trans_le (min_le_left _ _),
        p1invZC_core D.CC hσ hw isCutoff_stdCutoff (by
          rw [LinearIsometryEquiv.norm_map, p1inv_norm_pair]
          exact ha.trans_le (min_le_left _ _)),
        hz, by rw [p1inv_norm_pair]; exact ha.trans_le (min_le_right _ _)⟩⟩

end DC

/-! ## 5. The zeros of a corner chart over `a₁ = 0` -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  (hσ : P1gcSig D.CC)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **The object of `((0, a₂), ζ_w)` in `C_{s,j}` is a zero in the corner normal form
`P1ClsC0NF s a₂` at `b = M_{κ_{s,j}}(P'(w))`.** -/
theorem p1inv_C_obj (s : Fin 3) (j : Fin nC) {a₂ : ℂ} (ha : ‖a₂‖ < p1invRa D.CC)
    {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad D.CC p1inuFamT) (hz : ‖p1invZC D.CC w‖ < D.rC s j) :
    (⟨ULift.up (.C s j), p1invCPt hσ s j ha hw hz⟩ : (SA).Obj) ∈ ZS ∧
      P1ClsC0NF (LB ⟨ULift.up (.C s j), p1invCPt hσ s j ha hw hz⟩) s a₂
        (p1intQ (D.κC s j) (p1inuPT w)) := by
  set y := p1invCPt hσ s j ha hw hz with hy
  set b := p1intQ (D.κC s j) (p1inuPT w) with hb
  have hη : ntocEta D.CC (p1cuPt y.down).1.2 = p1invζC w := p1invEtaC_eta D.CC hσ hw
  have h₁ : (p1cuPt y.down).1.1.1 = 0 := rfl
  by_cases h₂ : a₂ = 0
  · have h₂' : (p1cuPt y.down).1.1.2 = 0 := h₂
    have e00 := p1CObj_of_00 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂'
    have hu : p1CMapE00 D.CC (D.κC s j) (p1cuPt y.down).1.2 =
        fun x => p1Mob b (ntCentre3.fold x) := by
      change p1CMap00 D.CC.L (D.κC s j) (ntocEta D.CC (p1cuPt y.down).1.2) = _
      rw [hη, p1inv_map00 D.CC D.hL (D.κC s j) hw]
    have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj y)).dbar jStd = 0 := by
      change (p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down)).dbar jStd = 0
      rw [e00]
      funext z
      have h' := (p1cls_chain_nf_hyps b).2.1 z
      rw [← hu] at h'
      exact h'
    refine ⟨(p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.C s j) (by simp) _ hdb), ?_⟩
    obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau s)) e00
      (p1CObj_forget (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) (p1cdTau s))
    have e' : LB ⟨ULift.up (.C s j), y⟩ = _ := e
    rw [e']
    exact Or.inl ⟨h₂, NodalSurface.Iso.refl _, fun x => (congrFun hu x).symm⟩
  · have h₂' : (p1cuPt y.down).1.1.2 ≠ 0 := h₂
    have e01 := p1CObj_of_01 (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) h₁ h₂'
    have hu : p1CMap01 D.CC.L (D.κC s j) stdCutoff a₂ (ntocEta D.CC (p1cuPt y.down).1.2) =
        p1NCentreU b := by
      rw [hη, p1inv_map01 D.CC D.hL (D.κC s j) hw]
    have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj y)).dbar jStd = 0 := by
      change (p1CObj (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down)).dbar jStd = 0
      rw [e01]
      funext z
      have h' := (p1cls_two_nf_hyps b).2.2.1 z
      rw [← hu] at h'
      exact h'
    refine ⟨(p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.C s j) (by simp) _ hdb), ?_⟩
    obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau s)) e01
      (p1CObj_forget (D.hRC s j) isCutoff_stdCutoff (p1cuPt y.down) (p1cdTau s))
    have e' : LB ⟨ULift.up (.C s j), y⟩ = _ := e
    rw [e']
    exact Or.inr ⟨h₂, p1co_half₂ (p1cuPt y.down), NodalSurface.Iso.refl _,
      fun x => (congrFun hu x).symm⟩

include hσ in
/-- **Every node value of `p1invUC D.CC κ_{s,j} r_{s,j}` and every `a₂` with
`|a₂| < p1invRa` are reached**: a zero with the marked values `(q, q, q)` whose label is in the
normal form `P1ClsC0NF s a₂` at some `b` with `b₂ = q`. -/
theorem p1inv_C_of_mem (s : Fin 3) (j : Fin nC) {q : S2}
    (hq : q ∈ p1invUC D.CC (D.κC s j) (D.rC s j)) {a₂ : ℂ} (ha : ‖a₂‖ < p1invRa D.CC) :
    ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB x) s a₂ b := by
  obtain ⟨hw, hz, e2⟩ := hq
  obtain ⟨hx, hnf⟩ := p1inv_C_obj D In h322 N hT k' δ' hσ s j ha hw hz
  have hb : p1Pt (p1intQ (D.κC s j) (p1inuPT (p1intHit (D.κC s j) (p1Pt (D.κC s j) 0, q)))) 2 =
      q := by
    rw [p1intQ_pt, p1inuPT_pt2]; exact e2
  exact ⟨_, hx, (p1inv_C0NF_ev hnf).trans (by rw [hb]), _, hb, hnf⟩

end Zero

end GWMemoir
