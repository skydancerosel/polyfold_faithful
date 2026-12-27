import GWMemoir.General.DeformationFinite
import SFT.Orientation.VariationsRing

/-!
# Vector fields on a surface with necks, filled in over the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

A vector field `V` on a glued surface is a vector field on the original closed surface `S`, off small discs about the nodal points. Near the boundary of the disc `e` it is `H_e(z) ∂_z`, with `H_e` holomorphic on a ring. The field is continued to the discs by `fillFn H_e`, which is `H_e` for `|z| ≥ 3/4` and holomorphic for `|z| ≤ 5/8`, zero at `0`.

* `fillFn`, `fillField`: the functions and the field; `NeckField`: the assumptions on `V`.
* **`exists_fill_bound`**: the field is smooth, and its `∂̄` differs from the form `A = ∂̄ V` off the discs by a form of size `C m`, where `m` bounds the part of `H_e` which is not holomorphic at `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. The functions on the disc -/

/-- The cut-off function: `1` for `|z| ≤ 5/8`, `0` for `|z| ≥ 3/4`. -/
def fillBump : ContDiffBump (0 : ℂ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩

theorem fillBump_one {z : ℂ} (hz : ‖z‖ ≤ 5 / 8) : fillBump z = 1 := fillBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)

theorem fillBump_zero {z : ℂ} (hz : 3 / 4 ≤ ‖z‖) : fillBump z = 0 := fillBump.zero_of_le_dist (by rw [dist_zero_right]; exact hz)

/-- `H` for `|z| ≥ 3/4`, and the part of `H` which is holomorphic at `0` for `|z| ≤ 5/8`. -/
def fillFn (H : ℂ → ℂ) (z : ℂ) : ℂ := H z - fillBump z • (H z - cauchyDiff (7 / 8) H z)

theorem fillFn_inner (H : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 5 / 8) : fillFn H z = cauchyDiff (7 / 8) H z := by
  rw [fillFn, fillBump_one hz, one_smul, sub_sub_cancel]

theorem fillFn_outer (H : ℂ → ℂ) {z : ℂ} (hz : 3 / 4 ≤ ‖z‖) : fillFn H z = H z := by
  rw [fillFn, fillBump_zero hz, zero_smul, sub_zero]

theorem fillFn_zero (H : ℂ → ℂ) : fillFn H 0 = 0 := by
  rw [fillFn_inner H (by rw [norm_zero]; norm_num), cauchyDiff_zero]

private theorem eventually_norm_lt {z : ℂ} {r : ℝ} (h : ‖z‖ < r) : ∀ᶠ w in 𝓝 z, ‖w‖ < r := continuous_norm.continuousAt.eventually (gt_mem_nhds h)

private theorem eventually_lt_norm {z : ℂ} {r : ℝ} (h : r < ‖z‖) : ∀ᶠ w in 𝓝 z, r < ‖w‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds h)

private theorem contDiffAt_of_hol {f : ℂ → ℂ} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) : ContDiffAt ℝ ∞ f z :=
  ((DifferentiableOn.analyticAt (s := {w | DifferentiableAt ℂ f w}) (fun _ hw => hw.differentiableWithinAt) h).contDiffAt (n := ∞)).restrict_scalars ℝ

/-- **`fillFn` is smooth, and its `∂̄` is `-∂̄β (H - G)`.** -/
theorem fillFn_spec {H : ℂ → ℂ} (hH : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ H z) {z : ℂ} (hz : ‖z‖ < 7 / 8) :
    ContDiffAt ℝ ∞ (fillFn H) z ∧ dbar nodeKS_J (fillFn H) z = -(dbar nodeKS_J (fun w => (fillBump w : ℂ)) z * (H z - cauchyDiff (7 / 8) H z)) := by
  have hc : ContinuousOn H (sphere 0 (7 / 8)) := fun ζ hζ => by
    have e : ‖ζ‖ = 7 / 8 := by simpa using hζ
    exact (hH ζ (by rw [e]; norm_num) (by rw [e]; norm_num)).continuousAt.continuousWithinAt
  have hG : ∀ w : ℂ, ‖w‖ < 7 / 8 → DifferentiableAt ℂ (cauchyDiff (7 / 8) H) w := fun w hw =>
    (differentiableOn_cauchyDiff (by norm_num) hc).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
  have hG' : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (cauchyDiff (7 / 8) H) w := (eventually_norm_lt hz).mono hG
  by_cases h : ‖z‖ < 5 / 8
  · have e : fillFn H =ᶠ[𝓝 z] cauchyDiff (7 / 8) H := (eventually_norm_lt h).mono fun w hw => fillFn_inner H hw.le
    have e' : (fun w => (fillBump w : ℂ)) =ᶠ[𝓝 z] fun _ => 1 := (eventually_norm_lt h).mono fun w hw => by
      change ((fillBump w : ℝ) : ℂ) = 1
      rw [fillBump_one (le_of_lt hw), Complex.ofReal_one]
    exact ⟨(contDiffAt_of_hol hG').congr_of_eventuallyEq e, by rw [dbar_congr e, nodeKS_dbar_holo (hG z hz), dbar_congr e', nodeKS_dbar_holo (differentiableAt_const _), zero_mul, neg_zero]⟩
  · have h1 : 1 / 2 < ‖z‖ := by linarith [not_lt.1 h]
    have hH' : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ H w := ((eventually_norm_lt (hz.trans (by norm_num : (7 / 8 : ℝ) < 1))).and (eventually_lt_norm h1)).mono fun w hw => hH w hw.2 hw.1
    have hD : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w => H w - cauchyDiff (7 / 8) H w) w := (hH'.and hG').mono fun w hw => hw.1.sub hw.2
    have a1 := contDiffAt_of_hol hH'
    have a2 := contDiffAt_of_hol hD
    have a3 : ContDiffAt ℝ ∞ (fun w => fillBump w) z := fillBump.contDiff.contDiffAt
    have a4 := a3.smul a2
    refine ⟨a1.sub a4, ?_⟩
    have b1 := DiscAtlas.dbar_sub' (f := H) (g := fun w => fillBump w • (H w - cauchyDiff (7 / 8) H w)) (z := z) (a1.differentiableAt (by simp)) (a4.differentiableAt (by simp))
    have b2 := GWMemoir.General.dbar_smul (b := fun w => fillBump w) (f := fun w => H w - cauchyDiff (7 / 8) H w) (z := z) (a3.differentiableAt (by simp)) (a2.differentiableAt (by simp))
    refine b1.trans ?_
    rw [b2, nodeKS_dbar_holo hH'.self_of_nhds, nodeKS_dbar_holo hD.self_of_nhds, smul_zero, zero_add, zero_sub]

/-- The bound of `∂̄β`. -/
theorem exists_fillBar : ∃ C, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖dbar nodeKS_J (fun w => (fillBump w : ℂ)) z‖ ≤ C := by
  have h1 : ContDiff ℝ ∞ fun w => (fillBump w : ℂ) := Complex.ofRealCLM.contDiff.comp fillBump.contDiff
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (nodeKS_contDiff_dbar h1).continuous.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one)), fun z hz => hC z (mem_closedBall_zero_iff.2 hz)⟩

/-! ## 2. The field on the surface -/

variable {X : NodalSurface 0} {k : AlmostComplexStructure E2 X.S} {D : Type}

/-- The closed discs of radius `1` of the charts `χ_e` are disjoint. -/
def DisjointDiscs (χ : D → OpenPartialHomeomorph X.S ℂ) : Prop :=
  ∀ e e' p, p ∈ (χ e).source → ‖χ e p‖ ≤ 1 → p ∈ (χ e').source → ‖χ e' p‖ ≤ 1 → e = e'

open Classical in
/-- **The field `V`, filled in over the discs** `|χ_e| ≤ 3/4`. -/
def fillField (χ : D → OpenPartialHomeomorph X.S ℂ) (H : D → ℂ → ℂ) (V : X.S → E2) (p : X.S) : E2 :=
  if h : ∃ e, p ∈ (χ e).source ∧ ‖χ e p‖ ≤ 3 / 4 then dci (χ h.choose) p (fillFn (H h.choose) (χ h.choose p)) else V p

/-- **The assumptions on `V`**: off the discs of radius `3/4` it is smooth with `∂̄V = A`; on the rings `3/4 < |χ_e| < 1` it is `H_e`, and `H_e` is holomorphic there and a bit further inside; `A = 0` on the discs. -/
structure NeckField (χ : D → OpenPartialHomeomorph X.S ℂ) (A : Omega01 k) (H : D → ℂ → ℂ) (V : X.S → E2) : Prop where
  out : ∀ p, (∀ e, p ∈ (χ e).source → 3 / 4 < ‖χ e p‖) → ∃ φ : OpenPartialHomeomorph X.S ℂ, HolChart k φ ∧ p ∈ φ.source ∧ ContDiffAt ℝ ∞ (readV φ V) (φ p) ∧ dbar nodeKS_J (readV φ V) (φ p) = coeff φ A.val (φ p)
  hol : ∀ e, ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ (H e) z
  read : ∀ e, ∀ z : ℂ, 3 / 4 < ‖z‖ → ‖z‖ < 1 → readV (χ e) V z = H e z
  zero : ∀ e p, p ∈ (χ e).source → ‖χ e p‖ ≤ 1 → A.val p = 0

variable {χ : D → OpenPartialHomeomorph X.S ℂ} {A : Omega01 k} {H : D → ℂ → ℂ} {V : X.S → E2}

theorem fillField_off {p : X.S} (hp : ∀ e, p ∈ (χ e).source → 3 / 4 < ‖χ e p‖) : fillField χ H V p = V p :=
  dif_neg fun ⟨e, h1, h2⟩ => absurd (hp e h1) (not_lt.2 h2)

theorem fillField_on (hd : DisjointDiscs χ) {e : D} {p : X.S} (h1 : p ∈ (χ e).source) (h2 : ‖χ e p‖ ≤ 3 / 4) : fillField χ H V p = dci (χ e) p (fillFn (H e) (χ e p)) := by
  have h : ∃ e, p ∈ (χ e).source ∧ ‖χ e p‖ ≤ 3 / 4 := ⟨e, h1, h2⟩
  have e1 : h.choose = e := hd _ _ p h.choose_spec.1 (h.choose_spec.2.trans (by norm_num)) h1 (h2.trans (by norm_num))
  rw [fillField, dif_pos h, e1]

/-- In the disc `e` the field is `fillFn H_e`. -/
theorem NeckField.readV_fill (hV : NeckField χ A H V) (hχ : ∀ e, HolChart k (χ e)) (hd : DisjointDiscs χ) (e : D) {z : ℂ} (hz : z ∈ (χ e).target) (h1 : ‖z‖ < 1) : readV (χ e) (fillField χ H V) z = fillFn (H e) z := by
  have hs := (χ e).map_target hz
  have hr := (χ e).right_inv hz
  by_cases h : ‖z‖ ≤ 3 / 4
  · rw [readV, fillField_on hd hs (by rw [hr]; exact h), (hχ e).smoothChart.dc_dci hs, hr]
  · have h' := not_le.1 h
    rw [readV, fillField_off fun e' he' => ?_, fillFn_outer _ h'.le, ← hV.read e z h' h1, readV]
    by_contra h3
    have e1 := hd e e' _ hs (by rw [hr]; exact h1.le) he' ((not_lt.1 h3).trans (by norm_num))
    subst e1
    rw [hr] at h3; exact h3 h'

/-- Off the discs of radius `3/4` the field is `V`, also nearby. -/
theorem eventually_fillField_off [Finite D] (ht : ∀ e, closedBall 0 1 ⊆ (χ e).target) {p : X.S} (hp : ∀ e, p ∈ (χ e).source → 3 / 4 < ‖χ e p‖) : fillField χ H V =ᶠ[𝓝 p] V := by
  have h1 : ∀ e, ∀ᶠ q in 𝓝 p, q ∈ (χ e).source → 3 / 4 < ‖χ e q‖ := fun e => by
    have hK : IsClosed ((χ e).symm '' closedBall 0 (3 / 4)) := ((isCompact_closedBall (0 : ℂ) (3 / 4)).image_of_continuousOn ((χ e).continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans (ht e)))).isClosed
    have hx : p ∉ (χ e).symm '' closedBall 0 (3 / 4) := by
      rintro ⟨z, hz, rfl⟩
      have hz' := ht e (closedBall_subset_closedBall (by norm_num) hz)
      have h3 := hp e ((χ e).map_target hz')
      rw [(χ e).right_inv hz'] at h3
      exact absurd h3 (not_lt.2 (mem_closedBall_zero_iff.1 hz))
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with q hq hs
    by_contra h
    exact hq ⟨χ e q, mem_closedBall_zero_iff.2 (not_lt.1 h), (χ e).left_inv hs⟩
  exact (eventually_all.2 h1).mono fun q hq => fillField_off hq

/-- A form with the coefficient `0` at `x` is `0` at `x`. -/
theorem val_eq_zero_of_coeff {B : Omega01 k} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart k φ) {x : X.S} (hx : x ∈ φ.source) (h : coeff φ B.val (φ x) = 0) : B.val x = 0 := by
  refine ContinuousLinearMap.ext fun v => hφ.dC_injective hx ?_
  have h1 := readE_antilinear hφ B (φ.map_source hx) (dc φ x v)
  rw [readE_apply hx, hφ.smoothChart.dci_dc hx, h, zero_mul] at h1
  exact h1.trans (map_zero (dC φ x)).symm

/-- **The field is smooth, and its `∂̄` is `A + B` with a small form `B`.** The constant depends only on the charts and on the atlas `𝒜`. -/
theorem exists_fill_bound [Finite D] {Z : Set X.S} (𝒜 : DiscAtlas k Z) (hχ : ∀ e, HolChart k (χ e)) (ht : ∀ e, closedBall 0 1 ⊆ (χ e).target) (hd : DisjointDiscs χ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : Omega01 k) (H : D → ℂ → ℂ) (V : X.S → E2) (m : ℝ), NeckField χ A H V → 0 ≤ m → (∀ e, ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ < 7 / 8 → ‖H e z - cauchyDiff (7 / 8) (H e) z‖ ≤ m) →
      SmoothVectorField (fillField χ H V) ∧ ∃ B : Omega01 k, IsDbar k (fillField χ H V) (A + B).val ∧ 𝒜.BddE B.val (C * m) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_fillBar
  have := Fintype.ofFinite D
  choose c hc0 hc using fun (i : 𝒜.ι) (e : D) => exists_compare (𝒜.smooth i) (hχ e).smoothChart (isCompact_closedBall (0 : ℂ) 1) (isCompact_closedBall (0 : ℂ) 1) ((closedBall_subset_closedBall one_le_two).trans (𝒜.target i)) (ht e)
  have hle : ∀ i e, c i e ≤ ∑ i, ∑ e, c i e := fun i e =>
    (Finset.single_le_sum (fun e _ => hc0 i e) (Finset.mem_univ e)).trans (Finset.single_le_sum (f := fun i => ∑ e, c i e) (fun i _ => Finset.sum_nonneg fun e _ => hc0 i e) (Finset.mem_univ i))
  have hC1 : 0 ≤ ∑ i, ∑ e, c i e := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => hc0 i e
  refine ⟨(∑ i, ∑ e, c i e) * C₀, mul_nonneg hC1 hC₀, fun A H V m hV hm hH => ?_⟩
  -- the readings on the discs
  have key : ∀ e, ∀ x ∈ (χ e).source, ‖χ e x‖ < 7 / 8 → readV (χ e) (fillField χ H V) =ᶠ[𝓝 (χ e x)] fillFn (H e) := fun e x hx h1 => by
    filter_upwards [(χ e).open_target.mem_nhds ((χ e).map_source hx), eventually_norm_lt (h1.trans (by norm_num : (7 / 8 : ℝ) < 1))] with z hz hz'
    exact hV.readV_fill hχ hd e hz hz'
  have hout : ∀ x, (¬∃ e, x ∈ (χ e).source ∧ ‖χ e x‖ < 7 / 8) → ∀ e, x ∈ (χ e).source → 3 / 4 < ‖χ e x‖ := fun x h e hx => by
    by_contra h1
    exact h ⟨e, hx, (not_lt.1 h1).trans_lt (by norm_num)⟩
  have hs : SmoothVectorField (fillField χ H V) := smoothVectorField_of_read (F := ℂ) fun x => by
    by_cases h : ∃ e, x ∈ (χ e).source ∧ ‖χ e x‖ < 7 / 8
    · obtain ⟨e, hx, h1⟩ := h
      exact ⟨χ e, (hχ e).smoothChart, hx, (fillFn_spec (hV.hol e) h1).1.congr_of_eventuallyEq (key e x hx h1)⟩
    · obtain ⟨φ, hφ, hx, h1, -⟩ := hV.out x (hout x h)
      exact ⟨φ, hφ.smoothChart, hx, h1.congr_of_eventuallyEq (readV_congr φ hx (eventually_fillField_off ht (hout x h)))⟩
  obtain ⟨A', hA'⟩ := exists_isDbar k hs
  have hco := (isDbar_iff_coeff hs A').1 hA'
  have hsub : ∀ (φ : OpenPartialHomeomorph X.S ℂ) (z : ℂ), coeff φ (A' - A).val z = coeff φ A'.val z - coeff φ A.val z := fun φ z => by
    rw [coeff, DiscAtlas.readE_sub]; rfl
  refine ⟨hs, A' - A, by rw [add_sub_cancel]; exact hA', fun i z hz => ?_⟩
  have hzt := 𝒜.mem_target (i := i) (hz.trans one_le_two)
  set x := (𝒜.ψ i).symm z with hx
  have hxs : x ∈ (𝒜.ψ i).source := (𝒜.ψ i).map_target hzt
  have hxz : 𝒜.ψ i x = z := (𝒜.ψ i).right_inv hzt
  by_cases h : ∃ e, x ∈ (χ e).source ∧ ‖χ e x‖ < 7 / 8
  · obtain ⟨e, hxe, h1⟩ := h
    have h2 : ‖χ e x‖ ≤ 1 := h1.le.trans (by norm_num)
    have c1 : coeff (χ e) A.val (χ e x) = 0 := by
      rw [coeff, readE_apply hxe, hV.zero e x hxe h2]; exact map_zero _
    have c2 : ‖coeff (χ e) (A' - A).val (χ e x)‖ ≤ C₀ * m := by
      rw [hsub, c1, sub_zero, ← hco _ (hχ e) x hxe, dbar_congr (key e x hxe h1), (fillFn_spec (hV.hol e) h1).2, norm_neg, norm_mul]
      by_cases h3 : 1 / 2 ≤ ‖χ e x‖
      · exact mul_le_mul (hb _ h2) (hH e _ h3 h1) (norm_nonneg _) hC₀
      · have h4 : ‖χ e x‖ < 5 / 8 := (not_le.1 h3).trans (by norm_num)
        have e' : (fun w => (fillBump w : ℂ)) =ᶠ[𝓝 (χ e x)] fun _ => 1 := (eventually_norm_lt h4).mono fun w hw => by
          change ((fillBump w : ℝ) : ℂ) = 1
          rw [fillBump_one (le_of_lt hw), Complex.ofReal_one]
        rw [dbar_congr e', nodeKS_dbar_holo (differentiableAt_const _), norm_zero, zero_mul]
        positivity
    have c3 : ‖readE (χ e) (A' - A).val (χ e x)‖ ≤ C₀ * m := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_).trans c2
      rw [readE_antilinear (hχ e) _ ((χ e).map_source hxe), norm_mul, RCLike.norm_conj]
    have c4 := (hc i e x hxs (by rw [hxz]; exact mem_closedBall_zero_iff.2 hz) hxe (mem_closedBall_zero_iff.2 h2)).2 (A' - A).val
    rw [hxz] at c4
    rw [mul_assoc]
    exact c4.trans (mul_le_mul (hle i e) c3 (norm_nonneg _) hC1)
  · obtain ⟨φ, hφ, hxφ, -, h1⟩ := hV.out x (hout x h)
    have c1 : (A' - A).val x = 0 := val_eq_zero_of_coeff hφ hxφ (by
      rw [hsub, ← hco φ hφ x hxφ, dbar_congr (readV_congr φ hxφ (eventually_fillField_off ht (hout x h))), h1, sub_self])
    have c2 : readE (𝒜.ψ i) (A' - A).val z = 0 := by
      rw [← hxz]
      refine ContinuousLinearMap.ext fun w => ?_
      rw [readE_apply hxs, c1]; exact map_zero _
    rw [c2, norm_zero]
    positivity

end SFT
