import SFT.Building.BuildingGlue
import SFT.Building.MapEvaluation
import GWMemoir.General.GluedDegeneration

/-!
# The limits of the values of glued maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 8.3 and 10.1.

The data `x_n = (r_n, a_n, ũ_n)` converge to `x = (r, a, ũ)`; the limits `r_m` may be zero for `r_{n,m} ≠ 0`. We compute the limits of the glued maps `w_n` at points `t_n`
of the glued surfaces with lifts `q_n → p` in `S`.

* `tendsto_preVec`, `tendsto_preVec_node`: the interpolation on the necks, for sequences.
* `tendsto_gluedShift_sub`: the differences of the shifts of two floors which are in one floor for `r`.
* **`GlueTendsto`**: `r_n → r`, `a_n → a`, the parameters of `ũ_n` converge, and the remainders `h_n` satisfy `h_n(q_n) → h(p)` for all `q_n → p`.
  `GlueTendsto.of_tendsto`: this holds for convergent sequences in the space of the triples.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. The interpolation on the necks -/

section PreVec

open GWMemoir.General.SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {cc : ι → PlumbingPar X}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ → ℝ} {V : ι → X.S → F} {V₀ : X.S → F} {p : X.S} {q : ι → X.S}

lemma tendsto_radius {z : ℂ} {ζ : ι → ℂ} (hz : z ≠ 0) (h : Tendsto ζ 𝒰 (𝓝 z)) : Tendsto (fun n => radius (ζ n)) 𝒰 (𝓝 (radius z)) :=
  (contDiffAt_radius hz).continuousAt.tendsto.comp h

lemma tendsto_radius_atTop {ζ : ι → ℂ} (h : Tendsto ζ 𝒰 (𝓝 0)) (h0 : ∀ᶠ n in 𝒰, ζ n ≠ 0) : Tendsto (fun n => radius (ζ n)) 𝒰 atTop := by
  have h1 : Tendsto (fun n => ‖ζ n‖) 𝒰 (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using h.norm, h0.mono fun n hn => norm_pos_iff.2 hn⟩
  have h2 := (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)).atTop_div_const (show (0 : ℝ) < 2 * Real.pi by positivity)
  exact h2

/-- `w A + (1 - w) B → L` for `A, B → L` and `w ∈ [0, 1]`. -/
lemma tendsto_convex {w : ι → ℝ} (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) {A A' : ι → F} {v : F} (h : Tendsto A 𝒰 (𝓝 v)) (h' : Tendsto A' 𝒰 (𝓝 v)) :
    Tendsto (fun n => w n • A n + (1 - w n) • A' n) 𝒰 (𝓝 v) := by
  have h1 : Tendsto (fun n => w n • (A n - A' n)) 𝒰 (𝓝 0) := by
    have h2 : Tendsto (fun n => A n - A' n) 𝒰 (𝓝 0) := by simpa using h.sub h'
    refine squeeze_zero_norm (fun n => ?_) (tendsto_norm_zero.comp h2)
    rw [norm_smul, Real.norm_of_nonneg (hw n).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw n).2
  have h3 := h1.add h'
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  rw [smul_sub, sub_smul, one_smul]; abel

/-- **The values of the interpolated maps at `q_n → p`**, for a point `p` of `S°` which is not nodal. -/
theorem tendsto_preVec (hβ : IsCutoff β) (hc : Tendsto cc 𝒰 (𝓝 c)) (hL : LongNecks c) (hq : Tendsto q 𝒰 (𝓝 p)) (hp : p ∈ 𝒟.dom c)
    (hn : p ∉ General.nodalPts X) (h1 : Tendsto (fun n => V n (q n)) 𝒰 (𝓝 (V₀ p)))
    (h2 : ∀ x p', 𝒟.RelAt c x p p' → ∀ q' : ι → X.S, Tendsto q' 𝒰 (𝓝 p') → Tendsto (fun n => V n (q' n)) 𝒰 (𝓝 (V₀ p'))) :
    Tendsto (fun n => preVec 𝒟 (cc n) β (V n) (q n)) 𝒰 (𝓝 (preVec 𝒟 c β V₀ p)) := by
  have hne : ∀ x, p ∈ 𝒟.cdisk x 1 → 𝒟.chart x p ≠ 0 := fun x hx h0 => hn (by
    have h3 : p = x.1 := (𝒟.chart x).injOn hx.1 (self_mem_cdisk (𝒟 := 𝒟) x zero_le_one).1 (h0.trans (𝒟.zero x).symm)
    exact h3 ▸ x.2)
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    have h3 := tendsto_at hc x
    have h4 := tendsto_chart (𝒟 := 𝒟) hq hx.1
    have h5 := hne x (disk_subset_cdisk _ _ hx)
    have hr := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
    have h6 := (tendsto_trans hc hr hq).2
    have h7 : Tendsto (fun n => weight β ((cc n).at' x) (𝒟.chart x (q n))) 𝒰 (𝓝 (weight β (c.at' x) (𝒟.chart x p))) :=
      hβ.smooth.continuous.continuousAt.tendsto.comp ((tendsto_radius h5 h4).sub ((tendsto_radius h0 h3).div_const 2))
    rw [preVec_of_mem h0 hx]
    refine ((h7.smul h1).add ((tendsto_const_nhds.sub h7).smul (h2 x _ hr _ h6))).congr' ?_
    filter_upwards [h3.eventually_ne h0, hq.eventually ((𝒟.isOpen_disk x 1).mem_nhds hx)] with n a b
    exact (preVec_of_mem a b).symm
  · push Not at h
    rw [preVec_of_notMem h]
    refine h1.congr' ?_
    have hfin := (finite_nodalPts X).to_subtype
    have key : ∀ x, ∀ᶠ n in 𝒰, (cc n).at' x ≠ 0 → q n ∈ 𝒟.disk x 1 → radius (𝒟.chart x (q n)) ≤ radius ((cc n).at' x) / 2 - 1 := fun x => by
      by_cases hx : ∀ᶠ n in 𝒰, (cc n).at' x ≠ 0 ∧ q n ∈ 𝒟.disk x 1
      · have h3 : p ∈ 𝒟.cdisk x 1 := (isClosed_cdisk x le_rfl).mem_of_tendsto hq (hx.mono fun n h => disk_subset_cdisk _ _ h.2)
        have h4 := tendsto_radius (hne x h3) (tendsto_chart (𝒟 := 𝒟) hq h3.1)
        have h5 := tendsto_at hc x
        by_cases h0 : c.at' x = 0
        · rw [h0] at h5
          have h6 := tendsto_radius_atTop h5 (hx.mono fun _ h => h.1)
          filter_upwards [h4.eventually_lt_const (lt_add_one _), h6.eventually_ge_atTop (2 * (radius (𝒟.chart x p) + 1) + 2)] with n a b _ _
          linarith
        · have h6 : radius (𝒟.chart x p) = 0 := (radius_eq_iff (hne x h3)).2 (by
            rw [mul_zero, Real.exp_zero]
            exact le_antisymm h3.2 (not_lt.1 fun h7 => h x h0 ⟨h3.1, h7⟩))
          rw [h6] at h4
          have h7 := hL x h0
          have h8 := ((tendsto_radius h0 h5).div_const 2).sub_const 1
          filter_upwards [h4.eventually_lt h8 (by linarith)] with n a _ _ using a.le
      · exact (Ultrafilter.eventually_not.2 hx).mono fun n h a b => absurd ⟨a, b⟩ h
    filter_upwards [eventually_all.2 key] with n hn
    by_cases hx : ∃ x, (cc n).at' x ≠ 0 ∧ q n ∈ 𝒟.disk x 1
    · obtain ⟨x, h0, hx⟩ := hx
      rw [preVec_of_mem h0 hx, weight_eq_one hβ (hn x h0 hx), sub_self, zero_smul, add_zero, one_smul]
    · exact (preVec_of_notMem fun x h0 hp => hx ⟨x, h0, hp⟩).symm

/-- **The values of the interpolated maps in the neck of a pair which is not glued in the limit.** -/
theorem tendsto_preVec_node (hβ : IsCutoff β) {x : nodalPts X} (hq : ∀ᶠ n in 𝒰, q n ∈ 𝒟.disk x 1) {v : F}
    (h1 : Tendsto (fun n => V n (q n)) 𝒰 (𝓝 v))
    (h2 : (∀ᶠ n in 𝒰, (cc n).at' x ≠ 0) → Tendsto (fun n => V n (𝒟.trans (cc n) x (q n))) 𝒰 (𝓝 v)) :
    Tendsto (fun n => preVec 𝒟 (cc n) β (V n) (q n)) 𝒰 (𝓝 v) := by
  by_cases h0 : ∀ᶠ n in 𝒰, (cc n).at' x ≠ 0
  · refine (tendsto_convex (fun n => weight_mem hβ ((cc n).at' x) (𝒟.chart x (q n))) h1 (h2 h0)).congr' ?_
    filter_upwards [h0, hq] with n a b using (preVec_of_mem a b).symm
  · refine h1.congr' ?_
    filter_upwards [Ultrafilter.eventually_not.2 h0, hq] with n a b
    exact (preVec_of_notMem fun y hy hq' => hy (eq_of_mem (disk_subset_cdisk _ _ hq') (disk_subset_cdisk _ _ b) ▸ not_not.1 a)).symm

end PreVec

/-! ## 2. The shifts of the floors -/

section Shift

variable {ι : Type} {𝒰 : Ultrafilter ι} {k : ℕ} {r₀ : Fin k → ℝ} {r : ι → Fin k → ℝ}

theorem floorIndex_congr {r r' : Fin k → ℝ} (h : ∀ m, r m = 0 ↔ r' m = 0) (i : ℕ) : floorIndex r i = floorIndex r' i := by
  simp only [floorIndex, h]

lemma tendsto_expProfile_atTop {t : ι → ℝ} (h : Tendsto t 𝒰 (𝓝 0)) (h0 : ∀ᶠ n in 𝒰, 0 < t n) : Tendsto (fun n => expProfile (t n)) 𝒰 atTop :=
  (tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero) : Tendsto expProfile (𝓝[>] 0) atTop).comp
    (tendsto_nhdsWithin_iff.2 ⟨h, h0⟩)

/-- **The differences of the shifts** of two floors of one floor for the parameters `r₀` converge. -/
theorem tendsto_gluedShift_sub (hr : Tendsto r 𝒰 (𝓝 r₀)) (h0 : ∀ m, 0 ≤ r₀ m) {i j : Fin (k + 1)} (h : floorIndex r₀ i = floorIndex r₀ j) :
    Tendsto (fun n => gluedShift (r n) j - gluedShift (r n) i) 𝒰 (𝓝 (gluedShift r₀ j - gluedShift r₀ i)) := by
  have key : ∀ i j : Fin (k + 1), i ≤ j → floorIndex r₀ i = floorIndex r₀ j →
      Tendsto (fun n => gluedShift (r n) j - gluedShift (r n) i) 𝒰 (𝓝 (gluedShift r₀ j - gluedShift r₀ i)) := by
    intro i j
    induction j using Fin.induction with
    | zero =>
      intro hij _
      obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
      simp
    | succ m ih =>
      intro hij h
      rcases hij.eq_or_lt with rfl | hlt
      · simp
      · have h1 : i ≤ m.castSucc := Fin.le_castSucc_iff.2 hlt
        have h2 := floorIndex_mono r₀ (show (i : ℕ) ≤ m from h1)
        have h3 := floorIndex_mono r₀ (Nat.le_succ (m : ℕ))
        rw [Fin.val_succ] at h
        have h4 : floorIndex r₀ i = floorIndex r₀ m := le_antisymm h2 (h ▸ h3)
        have h5 : r₀ m ≠ 0 := fun h6 => by have := floorIndex_succ_of_eq h6; omega
        have h6 := ((continuous_apply m).tendsto r₀).comp hr
        have h7 : Tendsto (fun n => expProfile (r n m)) 𝒰 (𝓝 (expProfile (r₀ m))) :=
          (contDiffOn_expProfile.contDiffAt (Ioi_mem_nhds ((h0 m).lt_of_ne' h5))).continuousAt.tendsto.comp h6
        have h8 := (ih h1 h4).add h7
        rw [(gluedShift_succ m).2 h5]
        refine (h8.congr' ?_).trans (by rw [sub_add_eq_add_sub])
        filter_upwards [h6.eventually_ne h5] with n hn
        rw [(gluedShift_succ m).2 hn]; ring
  rcases le_total i j with hij | hij
  · exact key i j hij h
  · refine ((key j i hij h.symm).neg.congr fun n => ?_).trans (by rw [neg_sub])
    rw [neg_sub]

end Shift

/-! ## 3. Convergent data -/

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {ι : Type} {𝒰 : Ultrafilter ι}

/-- The remainder `h` of `ũ = q_n + h`. -/
def restAt (v : (ZSp δ hB N) 0) (p : (NodedSurface.sigma Y).S) : Tgt N := (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 p (ZSp.rest v)

theorem continuous_restAt (v : (ZSp δ hB N) 0) : Continuous (restAt v) := (EndSystem.ev_mem (ZSp.rest v)).1

theorem restAt_punct (v : (ZSp δ hB N) 0) {p : (NodedSurface.sigma Y).S} (hp : p ∈ B.punct) : restAt v p = 0 :=
  (EndSystem.ev_mem (ZSp.rest v)).2.1 _ hp

/-- **The data `x_n = (r_n, a_n, ũ_n)` converge to `x₀`**: the parameters converge, and the remainders converge locally uniformly. -/
structure GlueTendsto (𝒰 : Ultrafilter ι) (x : ι → (GSp δ hB N) 0) (x₀ : (GSp δ hB N) 0) : Prop where
  r : Tendsto (fun n => (x n).1) 𝒰 (𝓝 x₀.1)
  a : Tendsto (fun n => (x n).2.1) 𝒰 (𝓝 x₀.2.1)
  par : Tendsto (fun n => ZSp.par (x n).2.2) 𝒰 (𝓝 (ZSp.par x₀.2.2))
  rest : ∀ p, ∀ q : ι → (NodedSurface.sigma Y).S, Tendsto q 𝒰 (𝓝 p) → Tendsto (fun n => restAt (x n).2.2 (q n)) 𝒰 (𝓝 (restAt x₀.2.2 p))

/-- **Convergence in the space of the triples** implies the convergence of the data. -/
theorem GlueTendsto.of_tendsto {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0} (h : Tendsto x 𝒰 (𝓝 x₀)) : GlueTendsto 𝒰 x x₀ := by
  have := hB.fintypeFree
  have h2 : Tendsto (fun n => (x n).2.2) 𝒰 (𝓝 x₀.2.2) := ((continuous_snd.comp continuous_snd).tendsto x₀).comp h
  have h3 : Tendsto (fun n => ZSp.rest (x n).2.2) 𝒰 (𝓝 (ZSp.rest x₀.2.2)) := (continuous_snd.tendsto x₀.2.2).comp h2
  refine ⟨(continuous_fst.tendsto x₀).comp h, ((continuous_fst.comp continuous_snd).tendsto x₀).comp h, (continuous_fst.tendsto x₀.2.2).comp h2, fun p q hq => ?_⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun p : (NodedSurface.sigma Y).S => (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 p) fun h => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (EndSystem.ev_mem h).1.continuousOn
    exact ⟨C, fun p => hC p (mem_univ p)⟩
  have h4 : Tendsto (fun n => (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 (q n) (ZSp.rest (x n).2.2 - ZSp.rest x₀.2.2)) 𝒰 (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C * ‖ZSp.rest (x n).2.2 - ZSp.rest x₀.2.2‖) (fun n => ?_) ?_
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    · have h5 : Tendsto (fun n => ZSp.rest (x n).2.2 - ZSp.rest x₀.2.2) 𝒰 (𝓝 0) := by simpa using h3.sub_const (ZSp.rest x₀.2.2)
      simpa using h5.norm.const_mul C
  have h6 := h4.add (((continuous_restAt x₀.2.2).tendsto p).comp hq)
  rw [zero_add] at h6
  refine h6.congr fun n => ?_
  rw [map_sub]
  exact sub_add_cancel _ _

/-- A constant family converges. -/
theorem GlueTendsto.const (x₀ : (GSp δ hB N) 0) : GlueTendsto 𝒰 (fun _ => x₀) x₀ := .of_tendsto tendsto_const_nhds

variable {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0}

/-- The gluing parameters converge. -/
theorem GlueTendsto.glPar (h : GlueTendsto 𝒰 x x₀) (h₀ : x₀ ∈ glueDom hB) (p : Sym2 (NodedSurface.sigma Y).S) :
    Tendsto (fun n => SFT.glPar (x n) p) 𝒰 (𝓝 (SFT.glPar x₀ p)) := by
  by_cases h1 : ∃ z : IfacePair B, s(z.1.1, z.1.2) = p
  · obtain ⟨z, rfl⟩ := h1
    simp only [glPar_iface]
    have h2 : Tendsto (fun n => (((x n).1 (ifaceIdx hB z), ifPar hB z (x n).2.2) : ℝ × W4)) 𝒰 (𝓝 (x₀.1 (ifaceIdx hB z), ifPar hB z x₀.2.2)) :=
      (((continuous_apply _).tendsto _).comp h.r).prodMk_nhds ((((continuous_apply z).comp continuous_fst).tendsto (ZSp.par x₀.2.2)).comp h.par)
    exact ((contDiffOn_parGl _).contDiffAt ((isOpen_parOpen _).mem_nhds (h₀.1.2.2 z))).continuousAt.tendsto.comp h2
  · by_cases h' : p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct
    · have e : ∀ x : (GSp δ hB N) 0, SFT.glPar x p = x.2.1 ⟨p, h'⟩ := fun x => glPar_node x ⟨p, h'⟩
      simp only [e]
      exact ((continuous_apply _).tendsto _).comp h.a
    · have e : ∀ x : (GSp δ hB N) 0, SFT.glPar x p = 0 := fun x => by rw [SFT.glPar, dif_neg h1, dif_neg h']
      simp only [e]
      exact tendsto_const_nhds

/-- The plumbing parameters converge. -/
theorem GlueTendsto.gluePar (h : GlueTendsto 𝒰 x x₀) (h₀ : x₀ ∈ glueDom hB) (hx : ∀ n, x n ∈ glueDom hB) (c : I) :
    Tendsto (fun n => SFT.gluePar (x n) c) 𝒰 (𝓝 (SFT.gluePar x₀ c)) := by
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨y, rfl⟩ := exists_nodeOf p
  have h1 : ∀ {x : (GSp δ hB N) 0}, x ∈ glueDom hB → (SFT.gluePar x c).1 (nodeOf y) =
      gluingConst (SFT.glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) := fun hx => gluePar_at hx c y
  rw [h1 h₀]
  exact ((continuous_gluingConst.tendsto _).comp (h.glPar h₀ _)).congr fun n => (h1 (hx n)).symm

/-- **The maps `ũ_n` at `q_n → p`**, off the punctures. -/
theorem GlueTendsto.mapOf (h : GlueTendsto 𝒰 x x₀) (𝔅 : BuildingDisks B) (L : BaseLoops B N) {p : (NodedSurface.sigma Y).S} (hp : p ∉ B.punct)
    {q : ι → (NodedSurface.sigma Y).S} (hq : Tendsto q 𝒰 (𝓝 p)) :
    Tendsto (fun n => SFT.mapOf δ 𝔅 L hB (x n).2.2 (q n)) 𝒰 (𝓝 (SFT.mapOf δ 𝔅 L hB x₀.2.2 p)) := by
  have := hB.fintypeFree
  simp only [mapOf_eq]
  exact (h.rest p q hq).add ((contMDiffAt_stdMap hB (q := (ZSp.par x₀.2.2, p)) hp).continuousAt.tendsto.comp (h.par.prodMk_nhds hq))

/-- The maps `s_i ∗ ũ_n`, shifted by a floor `e` which is in the same floor for `r`. -/
theorem GlueTendsto.shiftedMap (h : GlueTendsto 𝒰 x x₀) (h₀ : x₀ ∈ glueDom hB) (𝔅 : BuildingDisks B) (L : BaseLoops B N) {p : (NodedSurface.sigma Y).S}
    (hp : p ∉ B.punct) {q : ι → (NodedSurface.sigma Y).S} (hq : Tendsto q 𝒰 (𝓝 p)) {e : Fin (B.top + 1)} (he : floorIndex x₀.1 e = floorIndex x₀.1 (B.floor p)) :
    Tendsto (fun n => tShift (-gluedShift (x n).1 e) (SFT.shiftedMap 𝔅 L (x n) (q n))) 𝒰
      (𝓝 (tShift (-gluedShift x₀.1 e) (SFT.shiftedMap 𝔅 L x₀ p))) := by
  have h1 := h.mapOf 𝔅 L hp hq
  have h2 := tendsto_gluedShift_sub h.r h₀.2 (i := e) (j := flo hB p) he
  have h3 := (((continuous_fst.tendsto _).comp h1).add h2).prodMk_nhds ((continuous_snd.tendsto _).comp h1)
  rw [shiftedMap_apply 𝔅 L x₀ hp]
  refine (h3.congr' ?_).trans (by simp only [tShift]; rw [← sub_eq_add_neg, add_sub_assoc])
  have h4 : ∀ᶠ n in 𝒰, q n ∉ B.punct := hq.eventually (hB.finite_punct.isClosed.isOpen_compl.mem_nhds hp)
  have h5 : ∀ᶠ n in 𝒰, B.floor (q n) = B.floor p := hq.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const p)
  filter_upwards [h4, h5] with n a b
  rw [shiftedMap_apply 𝔅 L (x n) a, show flo hB (q n) = flo hB p from Fin.ext b]
  exact Prod.ext (by simp only [Function.comp, tShift]; ring) rfl

/-! ## 4. The limits of the glued maps off the punctures -/

variable {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)}
  {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)}

lemma preVec_tShift {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} (b : ℝ) (U : X.S → Tgt N) (p : X.S) :
    preVec 𝒟 c β (fun p => tShift b (U p)) p = tShift b (preVec 𝒟 c β U p) := by
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    rw [preVec_of_mem h0 hx, preVec_of_mem h0 hx, tShift_convex (by ring)]
  · push Not at h
    rw [preVec_of_notMem h, preVec_of_notMem h]

theorem floor_disc (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ) {c : I} {y : nodalPts (Y c)} {p : (Y c).S} (hp : p ∈ (𝔅.𝒟 c).cdisk y 1) :
    B.floor ⟨c, p⟩ = B.floor ⟨c, y.1⟩ :=
  hB.floor_const.apply_eq_of_isPreconnected (MultiDisks.isPreconnected_disc (𝒟 := 𝔅.𝒟) c y) ⟨_, hp, rfl⟩
    ⟨_, SmallDiskStructure.self_mem_cdisk y zero_le_one, rfl⟩

/-- **The glued maps at `t_n → t`**, where `t` is neither a puncture nor a node of the limit surface. -/
theorem GlueTendsto.glueMap (hβ : IsCutoff β) (h : GlueTendsto 𝒰 x x₀) (h₀ : x₀ ∈ glueDom hB) (hx : ∀ n, x n ∈ glueDom hB) {c : I} {p : (Y c).S}
    (hp : p ∈ (𝔅.𝒟 c).dom (SFT.gluePar x₀ c)) (hn : p ∉ General.nodalPts (Y c)) (hpu : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) {q : ι → (Y c).S}
    (hq : Tendsto q 𝒰 (𝓝 p)) {e : Fin (B.top + 1)} (he : floorIndex x₀.1 e = floorIndex x₀.1 (B.floor ⟨c, p⟩)) :
    Tendsto (fun n => tShift (-gluedShift (x n).1 e) (SFT.glueMap β 𝔅 L (hkk n) (x n) (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar (x n)) (hkk n) ⟨c, q n⟩))) 𝒰
      (𝓝 (tShift (-gluedShift x₀.1 e) (SFT.glueMap β 𝔅 L hk₀ x₀ (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar x₀) hk₀ ⟨c, p⟩)))) := by
  have hc := h.gluePar h₀ hx c
  have hin : ∀ {q' : ι → (Y c).S} {p' : (Y c).S}, Tendsto q' 𝒰 (𝓝 p') →
      Tendsto (fun n => (⟨c, q' n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 ⟨c, p'⟩) := fun h => (continuous_sigmaMk.tendsto _).comp h
  have key := tendsto_preVec (β := β) (𝒟 := 𝔅.𝒟 c) (V := fun n p => tShift (-gluedShift (x n).1 e) (SFT.shiftedMap 𝔅 L (x n) ⟨c, p⟩))
    (V₀ := fun p => tShift (-gluedShift x₀.1 e) (SFT.shiftedMap 𝔅 L x₀ ⟨c, p⟩)) hβ hc (longNecks_gluePar h₀ c) hq hp hn
    (h.shiftedMap h₀ 𝔅 L hpu (hin hq) he) fun y p' hr q' hq' => by
      have hr' : MultiDisks.Rel 𝔅.𝒟 (SFT.gluePar x₀) ⟨c, p⟩ ⟨c, p'⟩ := ⟨c, y, p, p', rfl, rfl, hr⟩
      refine h.shiftedMap h₀ 𝔅 L (fun h1 => ?_) (hin hq') ?_
      · exact hr'.symm.not_mem_core (hB.isShape.punct_subset_core (𝔅.free_subset_core _) ⟨h1, hr'.symm.mem_dom⟩)
      · have h1 := hB.isShape.floorIndex_eq (admissible_gluePar h₀) (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) (by rw [MultiPar.at_mk]; exact hr.1)
        rw [he, floor_disc 𝔅 hB (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.1), h1, floor_disc 𝔅 hB (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.2.1)]
  rw [glueMap_proj 𝔅 L hk₀ hβ x₀ hp, ← preVec_tShift]
  refine key.congr' ?_
  filter_upwards [General.mem_dom_of_tendsto hc hq hp hn] with n a
  rw [preVec_tShift, glueMap_proj 𝔅 L (hkk n) hβ (x n) a]

/-- **The glued maps on the necks at a node inside a floor** which is not glued in the limit. -/
theorem GlueTendsto.glueMap_node (hβ : IsCutoff β) (h : GlueTendsto 𝒰 x x₀) (h₀ : x₀ ∈ glueDom hB) {c : I} (y : nodalPts (Y c))
    (hy : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) {q : ι → (Y c).S} (hq : Tendsto q 𝒰 (𝓝 y.1))
    (hdom : ∀ᶠ n in 𝒰, q n ∈ (𝔅.𝒟 c).dom (SFT.gluePar (x n) c))
    (hq' : Tendsto (fun n => (SFT.gluePar (x n) c).at' y / (𝔅.𝒟 c).chart y (q n)) 𝒰 (𝓝 0))
    {e : Fin (B.top + 1)} (he : floorIndex x₀.1 e = floorIndex x₀.1 (B.floor ⟨c, y.1⟩)) :
    Tendsto (fun n => tShift (-gluedShift (x n).1 e) (SFT.glueMap β 𝔅 L (hkk n) (x n) (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar (x n)) (hkk n) ⟨c, q n⟩))) 𝒰
      (𝓝 (tShift (-gluedShift x₀.1 e) (SFT.shiftedMap 𝔅 L x₀ ⟨c, y.1⟩))) := by
  have hin : ∀ {q' : ι → (Y c).S} {p' : (Y c).S}, Tendsto q' 𝒰 (𝓝 p') →
      Tendsto (fun n => (⟨c, q' n⟩ : (NodedSurface.sigma Y).S)) 𝒰 (𝓝 ⟨c, p'⟩) := fun h => (continuous_sigmaMk.tendsto _).comp h
  have hn : s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩
  obtain ⟨hy', hf⟩ := notMem_punct_of_node hB hn hy
  have e1 : SFT.shiftedMap 𝔅 L x₀ ⟨c, (partner y).1⟩ = SFT.shiftedMap 𝔅 L x₀ ⟨c, y.1⟩ := by
    rw [shiftedMap_apply 𝔅 L x₀ hy, shiftedMap_apply 𝔅 L x₀ hy', mapOf_node 𝔅 L hn hy, show flo hB ⟨c, (partner y).1⟩ = flo hB ⟨c, y.1⟩ from Fin.ext hf.symm]
  have hd : ∀ᶠ n in 𝒰, q n ∈ (𝔅.𝒟 c).disk y 1 := hq.eventually (((𝔅.𝒟 c).isOpen_disk y 1).mem_nhds ((𝔅.𝒟 c).self_mem_disk y one_pos))
  have key := tendsto_preVec_node (β := β) (𝒟 := 𝔅.𝒟 c) (cc := fun n => SFT.gluePar (x n) c)
    (V := fun n p => tShift (-gluedShift (x n).1 e) (SFT.shiftedMap 𝔅 L (x n) ⟨c, p⟩)) hβ hd (h.shiftedMap h₀ 𝔅 L hy (hin hq) he) fun _ => by
      have h1 := General.tendsto_pt (𝒟 := 𝔅.𝒟 c) (x := partner y) hq' (by rw [norm_zero]; exact zero_le_one)
      rw [(𝔅.𝒟 c).pt_zero] at h1
      have h2 := h.shiftedMap h₀ 𝔅 L hy' (hin h1) (e := e) (by rw [he, hf])
      rwa [e1] at h2
  refine key.congr' ?_
  filter_upwards [hdom] with n a
  rw [preVec_tShift, glueMap_proj 𝔅 L (hkk n) hβ (x n) a]

/-! ## 5. The glued maps near the punctures -/

/-- The points of the disc of a puncture. -/
theorem polar_disc (𝔅 : BuildingDisks B) (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p ∈ (𝔅.chart e.pt).symm '' closedBall 0 1 ∧ 𝔅.chart e.pt ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) = expPolar p := by
  have h1 : expPolar p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  exact ⟨⟨_, h1, rfl⟩, (𝔅.chart e.pt).right_inv ((𝔅.isHolChart (Or.inl e.pt_mem)).2 h1)⟩

theorem polar_notMem_punct (𝔅 : BuildingDisks B) (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p ∉ B.punct := fun h => by
  obtain ⟨h1, h2⟩ := polar_disc 𝔅 e hp
  have h3 : (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p = e.pt := by
    by_contra hne
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl h) (Or.inl e.pt_mem) hne) (𝔅.mem_disc (Or.inl h)) h1
  rw [h3, (𝔅.isHolChart (Or.inl e.pt_mem)).1.2.1] at h2
  exact expPolar_ne_zero' p h2.symm

theorem floor_polar (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ) (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    B.floor ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) = B.floor e.pt :=
  hB.floor_const.apply_eq_of_isPreconnected ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
    ((𝔅.chart e.pt).continuousOn_symm.mono (𝔅.isHolChart (Or.inl e.pt_mem)).2)) (polar_disc 𝔅 e hp).1 (𝔅.mem_disc (Or.inl e.pt_mem))

/-- The asymptotic cylinder of `ũ` at the end `e`. -/
def endVal (L : BaseLoops B N) (e : PEnd B) (n : NPar B) (p : ℝ × ℝ) : Tgt N :=
  stdVal e.sgn (perOf B e.pt) (covOf B e.pt) (L.emb ∘ L.γ e.pt) (e.cst n) (e.phase n) p

/-- `s_i ∗ ũ` near a puncture. -/
theorem shiftedMap_polar (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x : (GSp δ hB N) 0) (e : PEnd B) {p : ℝ × ℝ} (hp : 1 ≤ p.1) :
    SFT.shiftedMap 𝔅 L x ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) = tShift (gluedShift x.1 (flo hB e.pt)) (endVal L e (ZSp.par x.2.2) p +
      restAt x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p)) := by
  have := hB.fintypeFree
  have hp0 : 0 ≤ p.1 := zero_le_one.trans hp
  rw [shiftedMap_apply 𝔅 L x (polar_notMem_punct 𝔅 e hp0), show flo hB ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) = flo hB e.pt from Fin.ext (floor_polar 𝔅 hB e hp0),
    mapOf_eq, stdMap_polar hB (ZSp.par x.2.2) e hp0, Real.smoothTransition.one_of_one_le hp, one_smul, add_comm]
  rfl

/-- **The asymptotic cylinders at the two ends of a glued interface pair** fit together. -/
theorem endVal_rev (L : BaseLoops B N) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (z : IfacePair B) (hr : x.1 (ifaceIdx hB z) ≠ 0) {a : ℂ}
    (ha : a = SFT.glPar x s(z.1.1, z.1.2)) (p : ℝ × ℝ) :
    tShift (gluedShift x.1 (flo hB z.1.2)) (endVal L (.inr (.inl z)) (ZSp.par x.2.2) (glLength a - p.1, glTwist a - p.2)) =
      tShift (gluedShift x.1 (flo hB z.1.1)) (endVal L (.inl z) (ZSp.par x.2.2) p) := by
  have eo := hB.orbit_iface _ _ z.2
  have eT : perOf B z.1.2 = perOf B z.1.1 := by rw [perOf, perOf, eo]
  have ek : covOf B z.1.2 = covOf B z.1.1 := by rw [covOf, covOf, eo]
  have eγ : L.γ z.1.2 = L.γ z.1.1 := (L.iface _ _ z.2).symm
  have hr0 : 0 < x.1 (ifaceIdx hB z) := (hx.2 _).lt_of_ne' hr
  have hf1 : flo hB z.1.1 = (ifaceIdx hB z).castSucc := Fin.ext rfl
  have hf2 : flo hB z.1.2 = (ifaceIdx hB z).succ := Fin.ext (by rw [Fin.val_succ]; exact z.2.2)
  have h1 := stdEnd_rev (γ := loopR (L.emb ∘ L.γ z.1.1)) (k := covOf B z.1.1) (P := ifPar hB z x.2.2) (loopR_per _) (perOf_pos (B := B) z.1.1) hr0
    (lengthDomain_subset_rhoDomain (perOf_pos z.1.1) (lengthDomain_of_mem hx z)) 0 p
  rw [Int.cast_zero, add_zero, ← glPar_iface, ← ha] at h1
  have h2 : endVal L (.inr (.inl z)) (ZSp.par x.2.2) (glLength a - p.1, glTwist a - p.2) = endVal L (.inl z) (ZSp.par x.2.2) p - (expProfile (x.1 (ifaceIdx hB z)), 0) := by
    refine (Eq.trans ?_ h1).trans (congrArg (· - _) (stdVal_pos _ _ _ _ _ _).symm)
    refine Eq.trans ?_ (stdVal_neg _ _ _ _ _ _)
    change stdVal (-1) (perOf B z.1.2) (covOf B z.1.2) (L.emb ∘ L.γ z.1.2) _ _ _ = _
    rw [eT, ek, eγ]; rfl
  rw [h2, hf1, hf2, (gluedShift_succ _).2 hr]
  exact Prod.ext (by simp only [tShift, Prod.fst_sub]; ring) (by simp only [tShift, Prod.snd_sub, sub_zero])

lemma tendsto_smul_zero {w : ι → ℝ} (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) {A : ι → Tgt N} (h : Tendsto A 𝒰 (𝓝 0)) : Tendsto (fun n => w n • A n) 𝒰 (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (tendsto_norm_zero.comp h)
  rw [norm_smul, Real.norm_of_nonneg (hw n).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw n).2

lemma tendsto_polar (𝔅 : BuildingDisks B) (e : PEnd B) {P : ι → ℝ × ℝ} (hP : Tendsto (fun n => (P n).1) 𝒰 atTop) :
    Tendsto (fun n => (NodedSurface.sigma Y).polar (𝔅.chart e.pt) (P n)) 𝒰 (𝓝 e.pt) := by
  have h1 := (𝔅.isHolChart (Or.inl e.pt_mem))
  have h0 : (0 : ℂ) ∈ (𝔅.chart e.pt).target := h1.2 (mem_closedBall_self zero_le_one)
  have h2 : Tendsto (fun n => expPolar (P n)) 𝒰 (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_expPolar']
    exact Real.tendsto_exp_atBot.comp (hP.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  have h3 := ((𝔅.chart e.pt).continuousAt_symm h0).tendsto.comp h2
  rwa [show (𝔅.chart e.pt).symm 0 = e.pt by rw [← h1.1.2.1]; exact (𝔅.chart e.pt).left_inv h1.1.1] at h3

/-- **The glued maps near a puncture of `S`**: on the discs, and in the necks at an interface pair which is glued only for the `x_n`, they are the asymptotic cylinders of `ũ_n`
up to a term which converges to `0`. -/
theorem GlueTendsto.glueMap_punct (hβ : IsCutoff β) (h : GlueTendsto 𝒰 x x₀) (hx : ∀ n, x n ∈ glueDom hB) (e : PEnd B) {P : ι → ℝ × ℝ}
    (hP : Tendsto (fun n => (P n).1) 𝒰 atTop)
    (hneck : ∀ c (y : nodalPts (Y c)), e.pt = ⟨c, y.1⟩ → Tendsto (fun n => (SFT.gluePar (x n) c).at' y / expPolar (P n)) 𝒰 (𝓝 0)) :
    ∃ err : ι → Tgt N, Tendsto err 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, SFT.glueMap β 𝔅 L (hkk n) (x n) (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar (x n)) (hkk n)
      ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (P n))) = tShift (gluedShift (x n).1 (flo hB e.pt)) (endVal L e (ZSp.par (x n).2.2) (P n) + err n) := by
  have hrest : ∀ (e : PEnd B) {P : ι → ℝ × ℝ}, Tendsto (fun n => (P n).1) 𝒰 atTop →
      Tendsto (fun n => restAt (x n).2.2 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (P n))) 𝒰 (𝓝 0) := fun e P hP => by
    have h1 := h.rest _ _ (tendsto_polar 𝔅 e hP)
    rwa [restAt_punct _ e.pt_mem] at h1
  -- on the core
  have hcore : (∀ᶠ n in 𝒰, (NodedSurface.sigma Y).polar (𝔅.chart e.pt) (P n) ∈ MultiDisks.core 𝔅.𝒟 (SFT.gluePar (x n))) → ∃ err : ι → Tgt N, Tendsto err 𝒰 (𝓝 0) ∧
      ∀ᶠ n in 𝒰, SFT.glueMap β 𝔅 L (hkk n) (x n) (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar (x n)) (hkk n)
        ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (P n))) = tShift (gluedShift (x n).1 (flo hB e.pt)) (endVal L e (ZSp.par (x n).2.2) (P n) + err n) := fun hc =>
    ⟨_, hrest e hP, by
      filter_upwards [hc, hP.eventually_ge_atTop 1] with n a b
      rw [glueMap_core 𝔅 L (hkk n) hβ (x n) a, shiftedMap_polar 𝔅 L (x n) e b]⟩
  by_cases hf : e.pt ∈ B.neg ∪ B.pos
  · refine hcore ?_
    filter_upwards [hP.eventually_ge_atTop 0] with n a
    refine MultiDisks.subset_core_of_disjoint (𝔅.free_nodal _ hf) ?_
    have := (polar_disc 𝔅 e a).1
    rwa [chart_free hf] at this ⊢
  -- interface pairs
  obtain ⟨c, y, hy⟩ : ∃ c, ∃ y : nodalPts (Y c), e.pt = ⟨c, y.1⟩ := ⟨e.pt.1, ⟨e.pt.2, (free_or_nodal (Or.inl e.pt_mem)).resolve_left hf⟩, rfl⟩
  have hf' : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := hy ▸ hf
  have hpol : ∀ p, (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p = ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ := fun p => by rw [hy]; exact polar_chart 𝔅 y p hB
  by_cases h0 : ∀ᶠ n in 𝒰, (SFT.gluePar (x n) c).at' y ≠ 0
  swap
  · refine hcore ?_
    filter_upwards [hP.eventually_ge_atTop 0, Ultrafilter.eventually_not.2 h0] with n a b
    rw [hpol]
    have hz : ‖expPolar (P n)‖ ≤ 1 := by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
    exact MultiDisks.disc_subset_core (not_not.1 b) ⟨_, SmallDiskStructure.pt_mem_cdisk hz hz, rfl⟩
  -- the other end of the pair
  set a : ι → ℂ := fun n => SFT.glPar (x n) s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) with ha
  obtain ⟨e', he', hrev⟩ : ∃ e' : PEnd B, e'.pt = ⟨c, (partner y).1⟩ ∧ ∀ n, (SFT.gluePar (x n) c).at' y ≠ 0 → ∀ p,
      tShift (gluedShift (x n).1 (flo hB e'.pt)) (endVal L e' (ZSp.par (x n).2.2) (glLength (a n) - p.1, glTwist (a n) - p.2)) =
        tShift (gluedShift (x n).1 (flo hB e.pt)) (endVal L e (ZSp.par (x n).2.2) p) := by
    have hne : ∀ n, (SFT.gluePar (x n) c).at' y ≠ 0 → a n ≠ 0 := fun n h1 h2 => h1 (by rw [gluePar_at (hx n)]; exact gluingConst_eq_zero_iff.2 h2)
    have hnode : ∀ {z : (NodedSurface.sigma Y).S}, s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), z) ∈ (NodedSurface.sigma Y).nodes → z = ⟨c, (partner y).1⟩ := fun h =>
      nodes_unique h (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩)
    rcases e with z | z | z
    · have h1 : z.1.1 = ⟨c, y.1⟩ := hy
      have h2 : z.1.2 = ⟨c, (partner y).1⟩ := hnode (h1 ▸ z.2.1)
      refine ⟨.inr (.inl z), h2, fun n hn p => endVal_rev L (hx n) z (fun h3 => hne n hn ?_) (by rw [ha, h1, h2]) p⟩
      have h4 := (glPar_iface_eq_zero_iff (hx n) z).2 h3
      rwa [h1, h2] at h4
    · have h1 : z.1.2 = ⟨c, y.1⟩ := hy
      have h2 : z.1.1 = ⟨c, (partner y).1⟩ := hnode (h1 ▸ Sym2.eq_swap ▸ z.2.1)
      have h3 : s(z.1.1, z.1.2) = s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) := by rw [h1, h2]; exact Sym2.eq_swap
      refine ⟨.inl z, h2, fun n hn p => ?_⟩
      refine (endVal_rev L (hx n) z (fun h4 => hne n hn ?_) (a := a n) (congrArg (SFT.glPar (x n)) h3.symm) _).symm.trans ?_
      · have h5 := (glPar_iface_eq_zero_iff (hx n) z).2 h4
        rwa [h3] at h5
      · simp only [sub_sub_cancel]; rfl
    · exact absurd z.2 hf
  have hpol' : ∀ p, (NodedSurface.sigma Y).polar (𝔅.chart e'.pt) p = ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar p)⟩ := fun p => by rw [he']; exact polar_chart 𝔅 _ p hB
  have hP' : Tendsto (fun n => glLength (a n) - (P n).1) 𝒰 atTop := by
    refine (tendsto_radius_atTop (hneck c y hy) (h0.mono fun n h1 => div_ne_zero h1 (expPolar_ne_zero' _))).congr' ?_
    filter_upwards [h0] with n h1
    have h2 : a n ≠ 0 := fun h2 => h1 (by rw [gluePar_at (hx n)]; exact gluingConst_eq_zero_iff.2 h2)
    rw [gluePar_at (hx n), gluingConst_eq h2, ← expPolar_sub, radius_expPolar]
  refine ⟨fun n => β ((P n).1 - glLength (a n) / 2) • restAt (x n).2.2 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (P n)) +
    β (-((P n).1 - glLength (a n) / 2)) • restAt (x n).2.2 ((NodedSurface.sigma Y).polar (𝔅.chart e'.pt) (glLength (a n) - (P n).1, glTwist (a n) - (P n).2)), ?_, ?_⟩
  · simpa using (tendsto_smul_zero (fun n => hβ.mem _) (hrest e hP)).add (tendsto_smul_zero (fun n => hβ.mem _) (hrest e' (P := fun n => (_, _)) hP'))
  · filter_upwards [h0, hP.eventually_ge_atTop 1, hP'.eventually_ge_atTop 1] with n h1 h2 h3
    have h4 : a n ≠ 0 := fun h2 => h1 (by rw [gluePar_at (hx n)]; exact gluingConst_eq_zero_iff.2 h2)
    have hs : β ((P n).1 - glLength (a n) / 2) + β (-((P n).1 - glLength (a n) / 2)) = 1 := (add_comm _ _).trans (hβ.symm _)
    rw [hpol, glueMap_neck 𝔅 L (hkk n) hβ (hx n) y rfl h4 (zero_le_one.trans h2) (by linarith), ← hpol, ← hpol' (glLength (a n) - (P n).1, glTwist (a n) - (P n).2),
      shiftedMap_polar 𝔅 L (x n) e h2, shiftedMap_polar 𝔅 L (x n) e' h3]
    have e1 : ∀ (s : ℝ) (v w : Tgt N), tShift s (v + w) = tShift s v + w := fun s v w => Prod.ext (by simp only [tShift, Prod.fst_add]; ring) rfl
    rw [e1, e1, e1, hrev n h1, smul_add, smul_add]
    have e2 : ∀ v : Tgt N, v = β ((P n).1 - glLength (a n) / 2) • v + β (-((P n).1 - glLength (a n) / 2)) • v := fun v => by rw [← add_smul, hs, one_smul]
    conv_rhs => rw [e2 (tShift _ (endVal L e _ _))]
    abel

end Data

end SFT
