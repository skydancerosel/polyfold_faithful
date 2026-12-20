import GWMemoir.P1Inp11
import GWMemoir.P1BunW1

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the holomorphic objects of a chart at
`D₁₂₃` over `a = 0` near the node value of its centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at
`D₁₂₃`: `(κ, a, η) ↦ (S_a with three ghost points, M_c ∘ ⊕_a exp_{u₀}(η))`), Lemmas 3.14–3.17
(target composition by Möbius maps) and Theorem 1.12 (p. 9), for genus `0`, three marked points,
`Q = ℙ¹ = S²`.

The sections of `E_c` on the tree chart `C` at `D₁₂₃` vanish at `inl e₀` and `inl e₁`
(`P1TripObjE0`, `P1TripEc`).  The Möbius maps `g_w = M_{P'(w)}`, `P'(w) = (e₀, e₁, P₂(w))`
(`p1inuPT`), keep `e₀` and `e₁` in place, so the target composition `ζ_w` of the section `0`
by `g_w` (`p1inuZT`) lies in `E_c`, and `M_c ∘ exp_{u₀}(ζ_w) = M_c ∘ g_w ∘ u₀ = u_b`,
`b = M_c(P'(w))`: the object `(κ, 0, ζ_w)` of a chart `T_j` is holomorphic, in the normal form
`P1ClsTNF λ κ` at `b`, with the three marked values `b₂ = M_c(P₂(w))`.  Every `q` near `c₂` is
such a value.

## Main results

* `p1inuPT`, `contMDiff_p1inuPT`, `p1inuPT_zero`, `p1inuFamT`, `p1inuFamT_fix0`,
  `p1inuFamT_fix1`: the family `g_w`;
* `p1inuZT`, `p1inuζT`, `p1inuZT_rep`, `p1inuζT_ex`, `p1inuζT_cont`, `p1inuζT_match`,
  `p1inuζT_zero`, `p1inuζT_one`; **`p1inuZT_mem`**: `Φ(w, 0) ∈ E_c` under `P1TripEc C`;
* `p1inu_T_pt`: the point `(κ - κ_j, 0, ζ_w)` of `T_j`;
* `p1inu_TNF_of`: a normal form at `D₁₂₃` transported along `κ = κ'`;
* `p1inu_T_obj`: the object of this point is a zero, in the normal form `P1ClsTNF λ_j κ` at `b`;
* **`p1inu_T_local`**: every `q` near `c₂`, `c = c_{T_j}`, and every `κ ∈ Λ_j` are reached: a zero
  with the marked values `(q, q, q)` whose label is in the normal form `P1ClsTNF λ κ` at some `b`
  with `b₂ = q`, for every `λ` with `κ ∈ Λ_λ` (`P1ClsTNF.rescale`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The Möbius family fixing `e₀` and `e₁` -/

/-- **The path** `P'(w) = (e₀, e₁, φ₂⁻¹(ρ σ(w₂)))` in `Conf₃`. -/
def p1inuPT (w : Fin 4 → ℝ) : p1Conf3 :=
  ⟨(pt 0, pt 1, p1intP2 w),
    p1int_ne_of_close (by decide : (0 : Fin 3) ≠ 1) (p1int_dist_self_pt 0) (p1int_dist_self_pt 1),
    p1int_ne_of_close (by decide : (0 : Fin 3) ≠ 2) (p1int_dist_self_pt 0) (p1intP2_close w),
    p1int_ne_of_close (by decide : (1 : Fin 3) ≠ 2) (p1int_dist_self_pt 1) (p1intP2_close w)⟩

lemma p1inuPT_pt2 (w : Fin 4 → ℝ) : p1Pt (p1inuPT w) 2 = p1intP2 w := rfl

lemma contMDiff_p1inuPT : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) p1I3 ∞ p1inuPT := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have h2 : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, E2) ∞ p1intP2 :=
    (contMDiff_p1intφ_symm 2).comp (ContDiff.contMDiff (n := ∞)
      (f := fun w => p1intRho • p1intSq (p1intL2 w))
      ((contDiff_const (c := p1intRho)).smul (contDiff_p1intSq.comp contDiff_p1intL2)))
  exact contMDiff_const.prodMk (contMDiff_const.prodMk h2)

lemma p1inuPT_zero : p1inuPT 0 = p1Std := by
  apply Subtype.ext
  change (pt 0, pt 1, p1intP2 0) = (pt 0, pt 1, pt 2)
  have e2 : p1intL2 0 = 0 := by ext k; fin_cases k <;> rfl
  simp only [p1intP2, e2, p1intSq_zero, smul_zero, p1intφ_symm_zero]

/-- **The Möbius family** `g_w = M_{P'(w)}`, the identity at `w = 0`, fixing `e₀` and `e₁`. -/
def p1inuFamT : P1McFam 4 := p1mcMob p1inuPT contMDiff_p1inuPT p1inuPT_zero

lemma p1inuFamT_fix0 (w : Fin 4 → ℝ) : p1inuFamT.g (w, pt 0) = pt 0 := p1Mob_eval (p1inuPT w) 0

lemma p1inuFamT_fix1 (w : Fin 4 → ℝ) : p1inuFamT.g (w, pt 1) = pt 1 := p1Mob_eval (p1inuPT w) 1

/-! ## 2. The target composition on a tree chart at `ntCentre2` -/

section Tree

variable (C : NTChart sphTree2 ntCentre2)

/-- **The target composition** `ζ_w = Φ(w, 0)` of the section `0` by `g_w = M_{P'(w)}`. -/
def p1inuZT (w : Fin 4 → ℝ) : (mcB C) 0 := mcPhi (mcMobN C p1inuFamT) (w, 0)

/-- **The section** `ζ_w(y) = ex_{u₀(y)}⁻¹(g_w(u₀(y)))` along `u₀ = p1NFold`. -/
def p1inuζT (w : Fin 4 → ℝ) : Section E2 twoSpheres := fun y => mmTh p1inuFamT w (p1NFold y) 0

lemma continuous_p1inuZT : Continuous (p1inuZT C) :=
  (contDiff_mcPhiL (mcMobN C p1inuFamT) 0).continuous.comp (continuous_id.prodMk continuous_const)

lemma p1inuZT_zero : p1inuZT C 0 = 0 :=
  mcPhi_zero (mcMobN C p1inuFamT) (zero_mem (ntFu C))

lemma p1inu_zero_smallT : ‖(0 : (mcB C) 0)‖ < mmRad C p1inuFamT / mmKs C := by
  rw [norm_zero]; exact div_pos (mmRad_pos C p1inuFamT) (mmKs_pos C)

/-- **`ζ_w` is represented by `Φ(w, 0)`** for `‖w‖ < mmRad`. -/
theorem p1inuZT_rep {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (p1inuζT w)
      (p1inuZT C w) := by
  have h := mcMob_target_norm C p1inuFamT (mobNeckIn_std C) hw (η := 0) (x := 0)
    isContSection_zero isRep_zero (p1inu_zero_smallT C)
  have e : (fun y => mmTh p1inuFamT w (ntCentre2.fold y) ((0 : Section E2 sphTree2.X) y)) =
      p1inuζT w := by
    funext y
    exact congrArg (fun z => mmTh p1inuFamT w z 0) (congrFun ntCentre2_fold y)
  rw [e] at h
  exact h

/-- **`exp_{u₀}(ζ_w) = g_w ∘ u₀`** for `‖w‖ < mmRad`. -/
theorem p1inuζT_ex {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) (y : twoSpheres.S) :
    p1NLoc.ex ⟨p1NFold y, p1inuζT w y⟩ = p1Mob (p1inuPT w) (p1NFold y) := by
  have hs := mobSmallS_of_norm (C := C) (η := 0) (x := 0) isContSection_zero isRep_zero
    (mm_norm_small (p1inu_zero_smallT C))
  have himg := mm_img C p1inuFamT (mobNeckIn_std C) hw hs y
  rw [p1int_fold_eq] at himg
  have himg' : p1inuFamT.g (w, p1NLoc.ex ⟨p1NFold y, (0 : E2)⟩) ∈ p1NLocImg (p1NFold y) := himg
  exact (mmTh_ex p1inuFamT himg').trans
    (congrArg (fun z => p1inuFamT.g (w, z)) (p1NLocEx_zero (p1NFold y)))

lemma p1inuζT_cont {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    IsContSection p1NFold (p1inuζT w) := by
  have hs := mobSmallS_of_norm (C := C) (η := 0) (x := 0) isContSection_zero isRep_zero
    (mm_norm_small (p1inu_zero_smallT C))
  have h := mm_cont (c := ntCentre2) p1inuFamT (η := (0 : Section E2 sphTree2.X))
    isContSection_zero (mm_img C p1inuFamT (mobNeckIn_std C) hw hs)
  rw [ntCentre2_fold] at h
  exact h

lemma p1inuζT_match (w : Fin 4 → ℝ) : IsMatchingSection twoSpheres (p1inuζT w) := by
  have h := mm_match (c := ntCentre2) p1inuFamT (w := w) (η := (0 : Section E2 sphTree2.X))
    (fun _ _ _ => rfl)
  rw [ntCentre2_fold] at h
  exact p1nb_isMatching_iff.1 h

lemma p1inuζT_zero (w : Fin 4 → ℝ) : p1inuζT w (Sum.inl (pt 0)) = 0 :=
  mmTh_fix p1inuFamT (p1inuFamT_fix0 w)

lemma p1inuζT_one (w : Fin 4 → ℝ) : p1inuζT w (Sum.inl (pt 1)) = 0 :=
  mmTh_fix p1inuFamT (p1inuFamT_fix1 w)

/-- **`Φ(w, 0)` lies in `E_c`** when `E_c` contains the sections of `E_{u₀}` vanishing at
`inl e₀` (`P1TripEc C`). -/
theorem p1inuZT_mem (hEc : P1TripEc C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    p1inuZT C w ∈ ntEu C := by
  have hrep := (p1nb_isRep_iff C).1 (p1inuZT_rep C hw)
  refine hEc _ ((mem_p1NEu_iff (p1nb_isStdNeck C) C.δ C.h0 C.hmono).2
    ⟨p1inuζT w, p1inuζT_cont C hw, p1inuζT_match w, hrep, p1inuζT_one w⟩)
    ⟨p1inuζT w, p1inuζT_cont C hw, hrep, p1inuζT_zero w⟩

/-- **`ζ_w` as a point of `E_c`.** -/
def p1inuEtaT (hEc : P1TripEc C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    (ntEuSc C) 0 :=
  ⟨p1inuZT C w, p1inuZT_mem C hEc hw⟩

lemma p1inuEtaT_norm (hEc : P1TripEc C) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    ‖p1inuEtaT C hEc hw‖ = ‖p1inuZT C w‖ := rfl

/-- **The section of `ζ_w` read in `E_{u₀}`.** -/
theorem p1inuEtaT_eta (hle : P1NBLe C) (hEc : P1TripEc C) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad C p1inuFamT) :
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nbIncl C hle (p1inuEtaT C hEc hw)) = p1inuζT w := by
  refine p1NEta_eq _ _ _ _ _ (p1inuζT_cont C hw) ?_
  rw [p1nbIncl_val]
  exact (p1nb_isRep_iff C).1 (p1inuZT_rep C hw)

/-- **The map of the object at `(0, ζ_w)`**: `M_c ∘ exp_{u₀}(ζ_w) = u_{M_c(P'(w))}`. -/
theorem p1inu_map0T (c : p1Conf3) {w : Fin 4 → ℝ} (hw : ‖w‖ < mmRad C p1inuFamT) :
    p1NMap0 p1NLoc c (p1inuζT w) = p1NCentreU (p1intQ c (p1inuPT w)) := by
  funext y
  change p1Mob c (p1NLoc.ex ⟨p1NFold y, p1inuζT w y⟩) = p1Mob (p1intQ c (p1inuPT w)) (p1NFold y)
  rw [p1inuζT_ex C hw, p1intQ_mob]
  rfl

end Tree

/-! ## 3. The normal form at `D₁₂₃` of the objects over `a = 0` -/

/-- A normal form at `D₁₂₃` transported along `κ = κ'`. -/
lemma p1inu_TNF_of {k : ℕ} {δ : ℝ} {α : StableMap omS2 3 k δ} {l κ κ' : ℂ} {h : P1TripLam l κ}
    (h' : P1TripLam l κ') (e : κ = κ') {c : p1Conf3} (hα : P1ClsTNF α l κ h c) :
    P1ClsTNF α l κ' h' c := by
  subst e; exact hα

/-- **An object of a chart at `D₁₂₃` over `a = 0` with the map `u_b` is in the normal form
`P1ClsTNF λ κ` at `b`.** -/
theorem p1inu_TNF_NT (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ}
    (hβ : IsCutoff β) {l κ : ℂ} (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r) (x : ntO C hβ r)
    (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)) (ha0 : x.1.1 p1nbJ = 0) {b : p1Conf3}
    (hu : p1NMap0 p1NLoc c (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nbIncl C hle x.1.2)) = p1NCentreU b) :
    P1ClsTNF (p1TripObjNTF C hle hβ h hR x ha) l κ h b := by
  change P1ClsTNF (p1TripObjF h hR (p1toPt C hle hβ x ha)) l κ h b
  obtain ⟨hst, e⟩ := p1cls_forget_congr p1TripLab
    (p1TripObj_of_zero h hR (p1toPt C hle hβ x ha) ha0)
    (p1TripObj_forget_stable h hR (p1toPt C hle hβ x ha))
  have e' : p1TripObjF h hR (p1toPt C hle hβ x ha) = _ := e
  rw [e']
  exact ⟨NodalSurface.Iso.refl _, fun y => (congrFun hu y).symm⟩

/-- **An object of a chart at `D₁₂₃` over `a = 0` with the map `u_b` is holomorphic.** -/
theorem p1inu_T_dbar (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ}
    (hβ : IsCutoff β) {l κ : ℂ} (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r) (x : ntO C hβ r)
    (ha : ‖x.1.1‖ < saA1 (p1nb_glueCharts C)) (ha0 : x.1.1 p1nbJ = 0) {b : p1Conf3}
    (hu : p1NMap0 p1NLoc c (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (p1nbIncl C hle x.1.2)) = p1NCentreU b) :
    (p1TripObj h hR (p1toPt C hle hβ x ha)).dbar jStd = 0 := by
  rw [p1TripObj_of_zero h hR (p1toPt C hle hβ x ha) ha0]
  funext z
  have h' := (p1cls_two_nf_hyps b).2.2.1 z
  rw [← hu] at h'
  exact h'

/-! ## 4. The points of `T_j` over `a = 0` -/

section DT

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC}

/-- **The point `(κ - κ_j, 0, ζ_w)` of `T_j`**, for `κ ∈ Λ_j` and `‖Φ(w, 0)‖ < r_j`. -/
def p1inuTPt (j : Fin nT) {κ : ℂ} (hκ : κ ∈ D.ΛT j) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad D.CT p1inuFamT) (hz : ‖p1inuZT D.CT w‖ < D.rT j) :
    (p1g2Psi D (.T j)).O :=
  ULift.up ⟨(((κ - D.κT j, 0), p1inuEtaT D.CT D.hEc hw) :
      (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)) 0),
    ⟨(p1tuO_mem_iff D.CT isCutoff_stdCutoff).2
      ⟨by simpa using hκ,
        (ntO_mem_iff D.CT isCutoff_stdCutoff).2
          ⟨by simpa using ntSpA1_pos D.CT, ntProj_zero D.CT isCutoff_stdCutoff _, hz⟩,
        by simpa using saA1_pos (p1nb_glueCharts D.CT)⟩,
      by simpa using D.hρT j⟩⟩

end DT

/-! ## 5. The zeros of `T_j` over `a = 0` -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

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

/-- **The object of `(κ - κ_j, 0, ζ_w)` is a zero in the normal form `P1ClsTNF λ_j κ` at
`b = M_{c_j}(P'(w))`.** -/
theorem p1inu_T_obj (j : Fin nT) {κ : ℂ} (hκ : κ ∈ D.ΛT j) {w : Fin 4 → ℝ}
    (hw : ‖w‖ < mmRad D.CT p1inuFamT) (hz : ‖p1inuZT D.CT w‖ < D.rT j) :
    (⟨ULift.up (.T j), p1inuTPt j hκ hw hz⟩ : (SA).Obj) ∈ ZS ∧
      P1ClsTNF (LB ⟨ULift.up (.T j), p1inuTPt j hκ hw hz⟩) (D.lT j) κ (D.hΛT j hκ)
        (p1intQ (D.cT j) (p1inuPT w)) := by
  set y := p1inuTPt j hκ hw hz with hy
  have hu : p1NMap0 p1NLoc (D.cT j) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT) (p1nbIncl D.CT D.hle (p1tuPt (p1t1In y.down)).1.2)) =
      p1NCentreU (p1intQ (D.cT j) (p1inuPT w)) := by
    change p1NMap0 p1NLoc (D.cT j) (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
      (p1nb_dense D.CT) (p1nbIncl D.CT D.hle (p1inuEtaT D.CT D.hEc hw))) = _
    rw [p1inuEtaT_eta D.CT D.hle D.hEc hw]
    exact p1inu_map0T D.CT (D.cT j) hw
  have ha0 : (p1tuPt (p1t1In y.down)).1.1 p1nbJ = 0 := rfl
  have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj y)).dbar jStd = 0 :=
    p1inu_T_dbar D.CT D.hle isCutoff_stdCutoff (p1tuLam (D.hΛT j) (p1t1In y.down)) (D.hRT j)
      (p1tuPt (p1t1In y.down)) (p1tuPt_lt _) ha0 hu
  refine ⟨(p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.T j) (by simp) _ hdb), ?_⟩
  refine p1inu_TNF_of (h := p1tuLam (D.hΛT j) (p1t1In y.down)) (D.hΛT j hκ)
    (add_sub_cancel (D.κT j) κ) ?_
  exact p1inu_TNF_NT D.CT D.hle isCutoff_stdCutoff (p1tuLam (D.hΛT j) (p1t1In y.down))
    (D.hRT j) (p1tuPt (p1t1In y.down)) (p1tuPt_lt _) ha0 hu

/-- **The zeros of `T_j` over `a = 0` near the node value of its centre**: for every `q` near
`c₂`, `c = c_{T_j}`, every `κ ∈ Λ_j` and every `λ` with `κ ∈ Λ_λ`, there is a zero with the
marked values `(q, q, q)` whose label is in the normal form `P1ClsTNF λ κ` at some `b` with
`b₂ = q`. -/
theorem p1inu_T_local (j : Fin nT) :
    ∀ᶠ q in 𝓝 (p1Pt (D.cT j) 2), ∀ (κ : ℂ), κ ∈ D.ΛT j → ∀ (l : ℂ) (hl : P1TripLam l κ),
      ∃ x ∈ ZS, EVc x = (q, q, q) ∧ ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB x) l κ hl b := by
  set c := D.cT j with hc
  have hf : Tendsto (fun q : S2 => ((p1Pt c 0, q) : S2 × S2)) (𝓝 (p1Pt c 2))
      (𝓝 (p1Pt c 0, p1Pt c 2)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have h1 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖w‖ < mmRad D.CT p1inuFamT :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by rw [norm_zero]; exact mmRad_pos D.CT p1inuFamT)
  have h2 : ∀ᶠ w in 𝓝 (0 : Fin 4 → ℝ), ‖p1inuZT D.CT w‖ < D.rT j :=
    (continuous_norm.comp (continuous_p1inuZT D.CT)).continuousAt.eventually_lt
      continuousAt_const (by
        simp only [Function.comp_apply, p1inuZT_zero, norm_zero]; exact (D.hRT j).pos)
  filter_upwards [hf.eventually ((tendsto_p1intHit c).eventually (h1.and h2)),
    hf.eventually (p1intHit_spec c)] with q ⟨hw, hz⟩ ⟨_, e2⟩ κ hκ l hl
  obtain ⟨hx, hnf⟩ := p1inu_T_obj D In h322 N hT k' δ' j hκ hw hz
  have hb : p1Pt (p1intQ c (p1inuPT (p1intHit c (p1Pt c 0, q)))) 2 = q := by
    rw [p1intQ_pt, p1inuPT_pt2]; exact e2
  refine ⟨_, hx, ?_, _, hb, P1ClsTNF.rescale hnf hl⟩
  exact (p1cls_TNF_ev hnf).trans (by rw [hb])

end Zero

end GWMemoir
