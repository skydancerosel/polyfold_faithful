import GWMemoir.P1BunX8
import GWMemoir.P1BunT49

/-!
# Forms on the necks as forms on `S² ∪ S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60) and Lemma 3.17 (pp. 72–74).  A pair `(ω⁺, ω⁻)` of functions on the two sides of a neck,
read on `∂_s`, is cut off away from the discs of an atlas and extended by `0` to a form on
`S² ∪ S²`, anti-linear for `J₀`.

* `p1bxTh S`: the cut-off on `S²`, `0` for `s ≤ S` and `1` for `s ≥ S + 1` in the polar
  coordinates at `e₂`; `p1bxth S`: its reading;
* `p1bx9_exists_S`: the closed discs lie in `s < S`;
* `p1bx9_exists_form`: an anti-linear form on `S²` with prescribed values on a set `W` and prescribed
  reading on `∂_s` outside `W`;
* `p1bxEm`: the extension as an sc-operator into the fibre;
* **`p1bxEm_exists`**: the forms represented by its values.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck MeasureTheory

noncomputable section

namespace GWMemoir

local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The cut-off -/

section Cut

variable (S : ℝ)

/-- The cut-off on `S²`: `0` for `s ≤ S`, `1` for `s ≥ S + 1`. -/
def p1bxTh : S2 → ℝ := p1nsCut (p1nnHs S) (p1nnHs (S + 1))

/-- The reading of the cut-off. -/
def p1bxth (s : ℝ) : ℝ :=
  Real.smoothTransition ((p1nnHs s - p1nnHs S) / (p1nnHs (S + 1) - p1nnHs S))

lemma p1bx9_lt : p1nnHs S < p1nnHs (S + 1) := p1nnHs_strictMono (by linarith)

lemma p1bxTh_PS (q : ℝ × ℝ) : p1bxTh S (zyPS q) = p1bxth S q.1 := by
  rw [p1bxTh, p1nsCut, zyPS, p1nsHt_polar]; rfl

lemma contMDiff_p1bxTh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1bxTh S) := contMDiff_p1nsCut _ _

lemma contDiff_p1bxth : ContDiff ℝ ∞ (p1bxth S) :=
  Real.smoothTransition.contDiff.comp ((contDiff_p1nnHs.sub contDiff_const).div_const _)

lemma p1nnHs_mono' {a b : ℝ} (h : a ≤ b) : p1nnHs a ≤ p1nnHs b := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (p1nnHs_strictMono h).le]

variable {S}

lemma p1bxth_zero {s : ℝ} (h : s ≤ S) : p1bxth S s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith [p1nnHs_mono' h]) (by linarith [p1bx9_lt S]))

lemma p1bxth_one {s : ℝ} (h : S + 1 ≤ s) : p1bxth S s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [p1bx9_lt S])).2
    (by linarith [p1nnHs_mono' h]))

lemma p1bxTh_zero {y : S2} (h : p1nsHt y ≤ p1nnHs S) : p1bxTh S y = 0 :=
  p1nsCut_eq_zero (p1bx9_lt S) h

lemma p1bxTh_one {y : S2} (h : p1nnHs (S + 1) ≤ p1nsHt y) : p1bxTh S y = 1 :=
  p1nsCut_eq_one (p1bx9_lt S) h

variable (S) in
lemma p1bx_mult_th (m : ℕ) : Mult m (p1bxth S) := by
  refine mult_of_deriv (contDiff_p1bxth S) (C := 1) (fun s => ?_)
    (hasCompactSupport_deriv_of_locConst (a := S) (b := S + 1) fun s hs => ?_) m
  · exact st_abs_le _
  · simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with hs | hs
    · filter_upwards [Iio_mem_nhds hs] with y hy
      rw [p1bxth_zero hs.le, p1bxth_zero (le_of_lt hy)]
    · filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [p1bxth_one hs.le, p1bxth_one (le_of_lt hy)]

end Cut

/-! ## 2. The closed discs -/

section Disc

variable {q₀ : E2} (A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀))

/-- **The closed discs of the atlas lie in `s < S`**. -/
def P1bx9Disc (S : ℝ) : Prop := ∀ (i : Fin A.nd), ∀ p ∈ closedDisc,
  (∀ z, A.center i = Sum.inl z → p1nsHt (p1nsDp z (A.ε i) p) < p1nnHs S) ∧
  ∀ z, A.center i = Sum.inr z → p1nsHt (p1nsDp z (A.ε i) p) < p1nnHs S

lemma P1bx9Disc.mono {S S' : ℝ} (h : P1bx9Disc A S) (hS : S ≤ S') : P1bx9Disc A S' :=
  fun i p hp => ⟨fun z hz => ((h i p hp).1 z hz).trans_le (p1nnHs_mono' hS),
    fun z hz => ((h i p hp).2 z hz).trans_le (p1nnHs_mono' hS)⟩

lemma p1bx9_ht_lt {y : S2} (h : y ≠ pt 2) : p1nsHt y < 1 := by
  have h1 : p1nsHt y ≤ 1 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]
  refine lt_of_le_of_ne h1 fun h2 => h (Subtype.ext ?_)
  exact (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere y)
    (norm_eq_of_mem_sphere (pt 2 : S2))).1 h2

/-- A compact family of points off `e₂` lies in `s < S`. -/
lemma p1bx9_bound {K : Set (ℝ × ℝ)} (hK : IsCompact K) {f : ℝ × ℝ → S2} (hf : ContinuousOn f K)
    (hne : ∀ p ∈ K, f p ≠ pt 2) : ∃ S : ℝ, ∀ p ∈ K, p1nsHt (f p) < p1nnHs S := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · exact ⟨0, fun p hp => absurd hp (notMem_empty p)⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hKn
    (contMDiff_p1nsHt.continuous.comp_continuousOn hf)
  have h1 : p1nsHt (f p₀) < 1 := p1bx9_ht_lt (hne p₀ hp₀)
  have ht : Tendsto p1nnHs atTop (𝓝 1) := by
    have e : p1nnHs = fun s => 2 / (1 + Real.exp (-2 * Real.pi * s) ^ 2) - 1 := funext p1nnHs_eq
    have h0 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by nlinarith [Real.pi_pos]))
    have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (h0.pow 2)) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [e]
    norm_num at h2
    simpa using h2
  obtain ⟨S, hS⟩ := (ht.eventually (lt_mem_nhds h1)).exists
  exact ⟨S, fun p hp => lt_of_le_of_lt (hmax hp) hS⟩

/-- **A bound for the closed discs exists**, as large as wanted. -/
theorem p1bx9_exists_S (hG : GlueCharts A) (S₀ : ℝ) : ∃ S : ℝ, S₀ ≤ S ∧ P1bx9Disc A S := by
  have key : ∀ i : Fin A.nd, ∃ S : ℝ, ∀ p ∈ closedDisc,
      (∀ z, A.center i = Sum.inl z → p1nsHt (p1nsDp z (A.ε i) p) < p1nnHs S) ∧
      ∀ z, A.center i = Sum.inr z → p1nsHt (p1nsDp z (A.ε i) p) < p1nnHs S := by
    intro i
    have hav : ∀ p ∈ closedDisc, ∀ x : S2 ⊕ S2, (x = Sum.inl (pt 2) ∨ x = Sum.inr (pt 2)) →
        twoSpheres.discPt (A.center i) (A.ε i) p ≠ x := by
      intro p hp x hx
      have hn : ∃ q ∈ twoSpheres.nodes, x ∈ q := by
        rcases hx with rfl | rfl
        · exact ⟨_, rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨_, rfl, Sym2.mem_mk_right _ _⟩
      obtain ⟨q, hq, hxq⟩ := hn
      obtain ⟨j, hj⟩ := A.nodal_node q hq x hxq
      rw [← hj]
      exact hG.avoid i p hp j
    rcases hc : A.center i with z | z
    · obtain ⟨S, hS⟩ := p1bx9_bound isCompact_closedDisc
        ((contMDiff_p1nsDp z (A.ε i)).continuous.continuousOn) fun p hp h => by
          refine hav p hp _ (Or.inl rfl) ?_
          rw [hc, p1ns_discPt_inl, h]
      refine ⟨S, fun p hp => ⟨fun z' h => ?_, fun z' h => (Sum.inl_ne_inr h).elim⟩⟩
      rw [← Sum.inl.inj h]; exact hS p hp
    · obtain ⟨S, hS⟩ := p1bx9_bound isCompact_closedDisc
        ((contMDiff_p1nsDp z (A.ε i)).continuous.continuousOn) fun p hp h => by
          refine hav p hp _ (Or.inr rfl) ?_
          rw [hc, p1ns_discPt_inr, h]
      refine ⟨S, fun p hp => ⟨fun z' h => (Sum.inl_ne_inr h.symm).elim, fun z' h => ?_⟩⟩
      rw [← Sum.inr.inj h]; exact hS p hp
  choose S hS using key
  refine ⟨max S₀ (∑ i, |S i|), le_max_left _ _, fun i p hp => ?_⟩
  have h1 : S i ≤ max S₀ (∑ i, |S i|) := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |S i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_max_right _ _))
  exact ⟨fun z hz => ((hS i p hp).1 z hz).trans_le (p1nnHs_mono' h1),
    fun z hz => ((hS i p hp).2 z hz).trans_le (p1nnHs_mono' h1)⟩

end Disc

/-! ## 3. Anti-linear forms with a given reading -/

lemma p1bx9_rot_eq {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) (k : ℤ)
    (h : a = b + k) : a = b := by
  have b1 : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
  have b2 : (-1 : ℝ) < k := by linarith [ha.1, hb.2]
  have b1' : k < 1 := by exact_mod_cast b1
  have b2' : (-1 : ℤ) < k := by exact_mod_cast b2
  have : k = 0 := by omega
  rw [h, this, Int.cast_zero, add_zero]

lemma p1bx9_rot (t : ℝ) : Neck.rot (Neck.rot 0 t) 0 = Neck.rot t 0 := by
  obtain ⟨k, hk⟩ := Neck.rot_int (Neck.rot 0 t) 0
  obtain ⟨l, hl⟩ := Neck.rot_int 0 t
  obtain ⟨m, hm⟩ := Neck.rot_int t 0
  refine p1bx9_rot_eq (Neck.rot_mem _ _) (Neck.rot_mem _ _) (k - l - m) ?_
  rw [hk, hl, hm]; push_cast; ring

lemma p1bx9_rot_add (t : ℝ) : Neck.rot 0 (t + 1) = Neck.rot 0 t := by
  obtain ⟨k, hk⟩ := Neck.rot_int 0 (t + 1)
  obtain ⟨l, hl⟩ := Neck.rot_int 0 t
  refine p1bx9_rot_eq (Neck.rot_mem _ _) (Neck.rot_mem _ _) (1 + k - l) ?_
  rw [hk, hl]; push_cast; ring

lemma p1bx9_rot_idem (t : ℝ) : Neck.rot 0 (Neck.rot 0 t) = Neck.rot 0 t :=
  Neck.rot_of_mem (Neck.rot_mem 0 t)

lemma p1bx9_rot_idem' (t : ℝ) : Neck.rot (Neck.rot 0 t) 0 = Neck.rot t 0 := p1bx9_rot t

section Form

/-- `ζ` is anti-linear for `J₀` at `z`. -/
def P1bxAt (ζ : Form E2 sphere3) (z : S2) : Prop :=
  ∀ v : E2, p1ncJ0 (ζ z v) = -(ζ z (jStdMap z v))

/-- **An anti-linear form with given values on `W`** and a given reading on `∂_s` outside `W`. -/
theorem p1bx9_exists_form (f : ℝ × ℝ → E2) (W : Set S2) (g : Form E2 sphere3)
    (hg : ∀ z ∈ W, P1bxAt g z) :
    ∃ ν : Form E2 sphere3, (∀ z, P1bxAt ν z) ∧ (∀ z ∈ W, ν z = g z) ∧
      (∀ q, zyPS q ∉ W → ν (zyPS q) (zyDS q) = f (q.1, Neck.rot 0 q.2)) ∧
      ∀ z ∉ W, (∀ q, zyPS q = z → f (q.1, Neck.rot 0 q.2) = 0) → ν z = 0 := by
  classical
  set F : ℝ × ℝ → E2 := fun q => f (q.1, Neck.rot 0 q.2) with hF
  have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
    simp only [hF]
    congr 2
    exact p1bx9_rot_add t
  set c := neckCoef p1ncJ0 F with hc
  set ν₀ : Form E2 twoSpheres := neckFormN p1ncJ0 (nodeChart (Sum.inl (pt 2))) c with hν₀
  have hol : twoSpheres.IsHolChart (nodeChart (Sum.inl (pt 2))) (Sum.inl (pt 2)) :=
    isHolChart_inl
  obtain ⟨A, hA⟩ := exists_stdNeck_atlas (E := E2) (Q := E2) (0 : E2)
  have hread : ∀ q, ν₀ (Sum.inl (zyPS q)) (zyDS q) = F q := fun q => by
    rw [← zy_formInPolar_inl (0 : E2) ν₀ q, hν₀, formInPolar_neckFormN hol
      (nodeChart_target _) (contMDiff_nodeChart_symm _), cmulL_neckCoef p1ncJ0_sq hper]
  have hanti : ∀ z, P1bxAt (fun z => ν₀ (Sum.inl z)) z := fun z v => by
    have h := (NodalSurface.mem_antiLinearForms _ _).1
      (neckFormN_mem p1bvJ0 (q := (0 : E2)) hol c (Sum.inl z)) v
    exact h
  obtain ⟨ν, hpos, hneg⟩ : ∃ ν : S2 → E2 →L[ℝ] E2, (∀ z ∈ W, ν z = g z) ∧
      ∀ z ∉ W, ν z = ν₀ (Sum.inl z) :=
    ⟨fun z => if z ∈ W then g z else ν₀ (Sum.inl z), fun z hz => if_pos hz, fun z hz => if_neg hz⟩
  refine ⟨ν, fun z v => ?_, hpos, fun q hq => ?_, fun z hz h0 => ?_⟩
  · have key : ∀ T : E2 →L[ℝ] E2, ν z = T → p1ncJ0 (T v) = -(T (jStdMap z v)) →
        p1ncJ0 (ν z v) = -(ν z (jStdMap z v)) := fun T h h' => by rw [h]; exact h'
    by_cases hz : z ∈ W
    · exact key _ (hpos z hz) (hg z hz v)
    · exact key _ (hneg z hz) (hanti z v)
  · exact (congrArg (fun T : E2 →L[ℝ] E2 => T (zyDS q)) (hneg _ hq)).trans (hread q)
  · refine (hneg z hz).trans ?_
    by_cases hs : (Sum.inl z : S2 ⊕ S2) ∈ (nodeChart (Sum.inl (pt 2))).source
    · refine ContinuousLinearMap.ext fun v => ?_
      refine (neckFormN_apply_of_mem p1ncJ0 c hs v).trans ?_
      set w := nodeChart (Sum.inl (pt 2)) (Sum.inl z : S2 ⊕ S2) with hw
      have hcw : c w = 0 := by
        by_cases h : w = 0
        · rw [h, hc]; simp [neckCoef]
        · have hz' : zyPS (logE w) = z := by
            have h1 : (nodeChart (Sum.inl (pt 2))).symm w = Sum.inl z :=
              (nodeChart (Sum.inl (pt 2))).left_inv hs
            have h2 : twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (logE w) = Sum.inl z :=
              (congrArg (nodeChart (Sum.inl (pt 2))).symm (expPolar_logE h)).trans h1
            exact Sum.inl_injective h2
          have h3 : F (logE w) = 0 := h0 _ hz'
          rw [hc, neckCoef, h3, map_zero]
      exact (congrArg (cmulL p1ncJ0 _) hcw).trans (map_zero _)
    · exact if_neg hs

end Form

/-! ## 4. The extension -/

section Em

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (S h₁ : ℝ)
  (A : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2)))

local notation "Z2" => Zs δ h0 hmono 2
local notation "v2" => valCLM (2 + 0) (δ_nonneg δ h0 hmono 0)
local notation "N1" => p1bxN1 δ h0 hmono (Module.finrank ℝ E2)

/-- One side: `ω ↦ θ(s) ω(s - 1 - h₁, t)`. -/
def p1bxEp : ScOperator (Z2) (Z2) :=
  (ofValSc (fun m => mulHL (p1bxth S) (p1bx_mult_th S (2 + m))) fun _ x y h =>
    val_mulHL_eq _ _ _ x y h).comp (p1ndtSh δ h0 hmono 2 (1 + h₁, 0))

lemma p1bxEp_val (u : (Z2) 0) : (v2 (p1bxEp δ h0 hmono S h₁ 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    fun q => p1bxth S q.1 * v2 u (q.1 - (1 + h₁), Neck.rot 0 q.2) := by
  filter_upwards [val_mulHL (p1bxth S) (p1bx_mult_th S (2 + 0))
    (shH (1 + h₁) 0 u : H (2 + 0) (δ_nonneg δ h0 hmono 0)), val_shH (1 + h₁) 0 u] with q h1 h2
  refine h1.trans ?_
  rw [h2]; rfl

/-- The other side: `ω ↦ -θ(s) ω(1 + h₁ - s, -t)`. -/
def p1bxEn : ScOperator (Z2) (Z2) :=
  smulSc (-1) ((p1bxEp δ h0 hmono S h₁).comp (gkReflSc δ h0 hmono 2))

lemma p1bxEn_val (u : (Z2) 0) : (v2 (p1bxEn δ h0 hmono S h₁ 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    fun q => -(p1bxth S q.1 * v2 u (1 + h₁ - q.1, Neck.rot q.2 0)) := by
  have e : v2 (p1bxEn δ h0 hmono S h₁ 0 u) =
      -v2 (p1bxEp δ h0 hmono S h₁ 0 (reflH 0 0 u)) :=
    ((v2).map_smul (-1 : ℝ) (p1bxEp δ h0 hmono S h₁ 0 (reflH 0 0 u))).trans (neg_one_smul ℝ _)
  rw [e]
  filter_upwards [Lp.coeFn_neg (v2 (p1bxEp δ h0 hmono S h₁ 0 (reflH 0 0 u))),
    p1bxEp_val δ h0 hmono S h₁ (reflH 0 0 u),
    (measurePreserving_shT (1 + h₁) 0).quasiMeasurePreserving.ae (val_reflH 0 0 u)] with q h1 h2 h3
  refine h1.trans ((congrArg Neg.neg h2).trans ?_)
  refine congrArg (fun r : ℝ => -(p1bxth S q.1 * r)) (h3.trans ?_)
  refine congrArg (v2 u : ℝ × ℝ → ℝ) (Prod.ext ?_ ?_)
  · change 0 - (q.1 - (1 + h₁)) = 1 + h₁ - q.1; ring
  · change Neck.rot (Neck.rot 0 q.2) 0 = Neck.rot q.2 0
    exact p1bx9_rot q.2

open Classical in
/-- The component of the extension at the neck `j`, coordinate `k`. -/
def p1bxEmJ (j : Fin A.nn) (k : NN) : ScOperator ((N1).prod (N1)) (Z2) :=
  if A.node j = Sum.inl (pt 2) then
    (p1bxEp δ h0 hmono S h₁).comp ((gwIsoFib_projOp (fun _ => Z2) k).comp
      (ScBanach.prodFstOp _ _))
  else (p1bxEn δ h0 hmono S h₁).comp ((gwIsoFib_projOp (fun _ => Z2) k).comp
      (ScBanach.prodSndOp _ _))

/-- **The extension of a pair of forms on the neck**: `0` on the discs, `θ ω⁺(s - 1 - h₁, t)` on the
necks at `inl e₂`, `-θ ω⁻(1 + h₁ - s, -t)` on the necks at `inr e₂`. -/
def p1bxEm : ScOperator ((N1).prod (N1)) (fibreBlocks A δ h0 hmono) :=
  ScOperator.comp (inrSc _ _) (ntPtdTup fun jk : Fin A.nn × NN =>
    p1bxEmJ δ h0 hmono S h₁ A jk.1 jk.2)

lemma p1bxEmJ_inl {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2)) (k : NN)
    (om : ((N1).prod (N1)) 0) :
    p1bxEmJ δ h0 hmono S h₁ A j k 0 om = p1bxEp δ h0 hmono S h₁ 0 (om.1 k) := by
  rw [p1bxEmJ, if_pos hj]; rfl

lemma p1bxEmJ_inr {j : Fin A.nn} (hj : A.node j = Sum.inr (pt 2)) (k : NN)
    (om : ((N1).prod (N1)) 0) :
    p1bxEmJ δ h0 hmono S h₁ A j k 0 om = p1bxEn δ h0 hmono S h₁ 0 (om.2 k) := by
  rw [p1bxEmJ, if_neg (by rw [hj]; exact Sum.inr_ne_inl)]; rfl

variable {A S}

/-- **The forms represented by the values of the extension.**  `γ⁺`, `γ⁻` are forms on the two
spheres, anti-linear on `W⁺`, `W⁻` for `s > S`, whose readings there are `ω⁺`, `ω⁻`.  Then
`p1bxEm (ω⁺, ω⁻)` represents an anti-linear form equal to `θ γ^±` on `W^±`. -/
theorem p1bxEm_exists (hA : IsStdNeck A) (hs : ∀ j, A.s0 j = 1) (hS : P1bx9Disc A S)
    (hS2 : 2 ≤ S) (om : ((N1).prod (N1)) 0) (Wp Wm : Set S2) (γp γm : Form E2 sphere3)
    (hp : ∀ z ∈ Wp, p1nnHs S < p1nsHt z → P1bxAt γp z)
    (hm : ∀ z ∈ Wm, p1nnHs S < p1nsHt z → P1bxAt γm z)
    (hrp : ∀ᵐ q ∂cyl, zyPS q ∈ Wp → S < q.1 → ∀ k : NN, crd k (γp (zyPS q) (zyDS q)) =
      (v2 (om.1 k) : ℝ × ℝ → ℝ) (q.1 - (1 + h₁), Neck.rot 0 q.2))
    (hrm : ∀ᵐ q ∂cyl, zyPS q ∈ Wm → S < q.1 → ∀ k : NN, crd k (γm (zyPS q) (zyDS q)) =
      -(v2 (om.2 k) : ℝ × ℝ → ℝ) (1 + h₁ - q.1, Neck.rot q.2 0)) :
    ∃ ν : Form E2 twoSpheres, IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν ∧
      IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ν (p1bxEm δ h0 hmono S h₁ A 0 om) ∧
      (∀ z ∈ Wp, ν (Sum.inl z) = p1bxTh S z • γp z) ∧
      ∀ z ∈ Wm, ν (Sum.inr z) = p1bxTh S z • γm z := by
  classical
  -- the two sides
  have side : ∀ (W : Set S2) (γ : Form E2 sphere3) (f : ℝ × ℝ → NN → ℝ),
      (∀ z ∈ W, p1nnHs S < p1nsHt z → P1bxAt γ z) →
      (∀ᵐ q ∂cyl, zyPS q ∈ W → S < q.1 → ∀ k : NN, crd k (γ (zyPS q) (zyDS q)) = f q k) →
      ∃ ν : Form E2 sphere3, (∀ z, P1bxAt ν z) ∧ (∀ z ∈ W, ν z = p1bxTh S z • γ z) ∧
        (∀ z, p1nsHt z < p1nnHs S → ν z = 0) ∧
        ∀ k : NN, ∀ᵐ q ∂cyl, Real.smoothTransition (q.1 - 1) * crd k (ν (zyPS q) (zyDS q)) =
          p1bxth S q.1 * f q k := by
    intro W γ f h1 h2
    obtain ⟨ν, n1, n2, n3, n4⟩ := p1bx9_exists_form
      (fun q => p1bxth S q.1 • ncAny_vec (f q)) W (fun z => p1bxTh S z • γ z) fun z hz v => by
        change p1ncJ0 (p1bxTh S z • γ z v) = -(p1bxTh S z • γ z (jStdMap z v))
        by_cases h : p1nnHs S < p1nsHt z
        · rw [map_smul, h1 z hz h v, smul_neg]
        · rw [p1bxTh_zero (not_lt.1 h), zero_smul, zero_smul, map_zero, neg_zero]
    refine ⟨ν, n1, n2, fun z hz => ?_, fun k => ?_⟩
    · by_cases hW : z ∈ W
      · rw [n2 z hW, p1bxTh_zero hz.le, zero_smul]
      · refine n4 z hW fun q hq => ?_
        have : q.1 ≤ S := by
          by_contra hc
          rw [← hq, zyPS, p1nsHt_polar] at hz
          exact lt_asymm hz (p1nnHs_strictMono (not_le.1 hc))
        simp only [p1bxth_zero this, zero_smul]
    · filter_upwards [h2, Neck.ae_snd_mem] with q hq hq2
      have hθ : Real.smoothTransition (q.1 - 1) * p1bxth S q.1 = p1bxth S q.1 := by
        by_cases h : q.1 ≤ S
        · rw [p1bxth_zero h, mul_zero]
        · rw [Real.smoothTransition.one_of_one_le (by linarith [not_le.1 h]), one_mul]
      have hv : crd k (ν (zyPS q) (zyDS q)) = p1bxth S q.1 * f q k := by
        by_cases hW : zyPS q ∈ W
        · have e1 : ν (zyPS q) (zyDS q) = p1bxth S q.1 • γ (zyPS q) (zyDS q) := by
            rw [← p1bxTh_PS]
            exact congrArg (fun T : E2 →L[ℝ] E2 => T (zyDS q)) (n2 _ hW)
          rw [e1, map_smul, smul_eq_mul]
          by_cases h : q.1 ≤ S
          · rw [p1bxth_zero h, zero_mul, zero_mul]
          · rw [hq hW (not_le.1 h) k]
        · rw [n3 q hW]
          simp only [Neck.rot_of_mem hq2, map_smul, smul_eq_mul]
          rw [p1mc_crd_vec]
      rw [hv, ← mul_assoc, hθ]
  obtain ⟨νp, ap, bp, cp, dp⟩ := side Wp γp
    (fun q k => (v2 (om.1 k) : ℝ × ℝ → ℝ) (q.1 - (1 + h₁), Neck.rot 0 q.2)) hp hrp
  obtain ⟨νm, am, bm, cm, dm⟩ := side Wm γm
    (fun q k => -(v2 (om.2 k) : ℝ × ℝ → ℝ) (1 + h₁ - q.1, Neck.rot q.2 0)) hm hrm
  let ν : Form E2 twoSpheres := fun x => match x with
    | Sum.inl z => νp z
    | Sum.inr z => νm z
  refine ⟨ν, ?_, ⟨fun i d k => ?_, fun j k => ?_⟩, bp, bm⟩
  · rintro (z | z) -
    · exact (NodalSurface.mem_antiLinearForms _ _).2 (ap z)
    · exact (NodalSurface.mem_antiLinearForms _ _).2 (am z)
  · have hz : (H.val (fDiscBlock (p1bxEm δ h0 hmono S h₁ A 0 om) i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := by
      have e : v2 (fDiscBlock (p1bxEm δ h0 hmono S h₁ A 0 om) i d k) = 0 := (v2).map_zero
      change (v2 (fDiscBlock (p1bxEm δ h0 hmono S h₁ A 0 om) i d k) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0
      rw [e]
      exact Lp.coeFn_zero _ _ _
    refine hz.trans (EventuallyEq.of_eq (funext fun p => ?_))
    rcases hc : A.center i with z | z
    · rw [p1bv_discRep_inl A hc]
      exact (p1bvsD_eq_zero d k (fun p hp => cp _ ((hS i p hp).1 z hc)) p).symm
    · rw [p1bv_discRep_inr A hc]
      exact (p1bvsD_eq_zero d k (fun p hp => cm _ ((hS i p hp).2 z hc)) p).symm
  · rcases A.node_cases j with hj | hj
    · have e : fNeckBlock (p1bxEm δ h0 hmono S h₁ A 0 om) j k = p1bxEp δ h0 hmono S h₁ 0 (om.1 k) := by
        exact p1bxEmJ_inl δ h0 hmono S h₁ A hj k om
      change (v2 (fNeckBlock (p1bxEm δ h0 hmono S h₁ A 0 om) j k) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      rw [e]
      filter_upwards [p1bxEp_val δ h0 hmono S h₁ (om.1 k), dp k] with q h1 h2
      rw [h1, p1bv_neckS_inl A hA hj, p1bvsN, hs j, ← h2]
    · have e : fNeckBlock (p1bxEm δ h0 hmono S h₁ A 0 om) j k = p1bxEn δ h0 hmono S h₁ 0 (om.2 k) := by
        exact p1bxEmJ_inr δ h0 hmono S h₁ A hj k om
      change (v2 (fNeckBlock (p1bxEm δ h0 hmono S h₁ A 0 om) j k) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      rw [e]
      filter_upwards [p1bxEn_val δ h0 hmono S h₁ (om.2 k), dm k] with q h1 h2
      rw [h1, p1bv_neckS_inr A hA hj, p1bvsN, hs j, h2]; ring

end Em

end GWMemoir
