import SFT.Building.StraightenDomainNeck
import SFT.Orbit.StraightenVaryClose

/-!
# Noded surfaces glued with varying coordinates at the nodal points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

Let `z_x` be the coordinates of a small disk structure at the nodal points `x` of a noded surface `S`.  New holomorphic coordinates `h_x = G_x(w, z_x)` at the nodal points, which depend on finitely
many parameters `w`, are given by diffeomorphisms `ψ_w` of `S`, equal to `z_x ↦ G_x(w, z_x)` in the disks and to the identity off the disks.  The surface `(S, j)` glued with the coordinates `h_x` is
the surface `(S, (ψ_w)_* j)` glued with the coordinates `z_x`.  So a family of surfaces with varying coordinates is a family with fixed coordinates and varying almost complex structures; the structure
`(ψ_w)_* j` is standard on the disks of a smaller radius.

* `NodalDiscs`: families `G_x`, `x` a nodal point, together with the inverse families.
* **`DiscFamily.exists_log`**: `G(w, z) = z exp V(w, z)` near `z = 0`, with `V` smooth, and holomorphic in `z`.
* `NodalDiscs.diffeo`: the diffeomorphisms `ψ_w`; `NodalDiscs.contMDiffAt_diffeo`: they are smooth in `(w, p)`.
* `NodalDiscs.str`: the structure `(ψ_w)_* j`; `NodalDiscs.intertwines_symm`, **`NodalDiscs.smoothJ_str`**, **`NodalDiscs.exists_agreesOn`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

lemma radS_four_lt_one : radS 4 < 1 := by
  rw [radS, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

/-- **New coordinates at the nodal points**: for every nodal point `x` a family `G_x(w, ·)` of maps of the disk, with the inverse family. -/
structure NodalDiscs (X : NodalSurface 0) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (O : Set W) where
  Γ : nodalPts X → DiscFamily W O
  Γ' : nodalPts X → DiscFamily W O
  right : ∀ x, ∀ w ∈ O, ∀ z, (Γ x).G (w, (Γ' x).G (w, z)) = z
  left : ∀ x, ∀ w ∈ O, ∀ z, (Γ' x).G (w, (Γ x).G (w, z)) = z

section Family

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W}

lemma DiscFamily.norm_le_one (Γ : DiscFamily W O) {w : W} (hw : w ∈ O) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Γ.G (w, z)‖ ≤ 1 := by
  rcases le_total ‖z‖ (radS 4) with h | h
  · exact (Γ.maps w hw z h).trans radS_four_lt_one.le
  · rwa [Γ.eq_self w hw z h]

lemma DiscFamily.norm_lt_one (Γ : DiscFamily W O) {w : W} (hw : w ∈ O) {z : ℂ} (hz : ‖z‖ < 1) : ‖Γ.G (w, z)‖ < 1 := by
  rcases le_total ‖z‖ (radS 4) with h | h
  · exact (Γ.maps w hw z h).trans_lt radS_four_lt_one
  · rwa [Γ.eq_self w hw z h]

/-- The identities. -/
def NodalDiscs.idDiscs (X : NodalSurface 0) (O : Set W) : NodalDiscs X W O where
  Γ _ := DiscFamily.idFam O
  Γ' _ := DiscFamily.idFam O
  right _ _ _ _ := rfl
  left _ _ _ _ := rfl

/-- The inverse families. -/
def NodalDiscs.symm {X : NodalSurface 0} (B : NodalDiscs X W O) : NodalDiscs X W O := ⟨B.Γ', B.Γ, B.left, B.right⟩

/-- **The coordinate `G(w, z)` is `z exp V(w, z)`** near `z = 0`, with `V` smooth, and holomorphic in `z`. -/
theorem DiscFamily.exists_log [FiniteDimensional ℝ W] (hO : IsOpen O) (Γ : DiscFamily W O) {w₀ : W} (hw₀ : w₀ ∈ O) : ∃ V : W × ℂ → ℂ,
    (∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), ContDiffAt ℝ ∞ V y) ∧ (∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), DifferentiableAt ℂ (fun z => V (y.1, z)) y.2) ∧
    ∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), Γ.G y = y.2 * Complex.exp (V y) := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (Γ.holo w₀ hw₀)
  have h1' : ∀ w z, dist w w₀ < ε → ‖z‖ < ε → DifferentiableAt ℂ (fun z => Γ.G (w, z)) z := fun w z a b =>
    h1 (w, z) (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]; exact max_lt a b)
  set ρ : ℝ := ε / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  let O' : Set W := ball w₀ ε ∩ O
  have hO' : IsOpen O' := isOpen_ball.inter hO
  have hw' : w₀ ∈ O' := ⟨mem_ball_self hε, hw₀⟩
  let L : W × ℂ → ℂ := fun y => Γ.G y * y.2⁻¹
  let Ω : Set (W × ℂ) := {y | y.1 ∈ O' ∧ y.2 ≠ 0}
  have hΩ : IsOpen Ω := (hO'.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hL : ContDiffOn ℝ ∞ L Ω := fun y hy => ((Γ.smooth y.1 hy.1.2 y.2).mul (contDiffAt_snd.inv hy.2)).contDiffWithinAt
  have hsp : ∀ w ∈ O', ∀ ξ ∈ sphere (0 : ℂ) ρ, (w, ξ) ∈ Ω := fun w hw ξ hξ => ⟨hw, fun h => by
    rw [mem_sphere_zero_iff_norm] at hξ
    have h' : ξ = 0 := h
    rw [h', norm_zero] at hξ; exact hρ0.ne hξ⟩
  let H : W × ℂ → ℂ := fun y => cauchyC ρ (fun ξ => L (y.1, ξ)) y.2
  have hH : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → ContDiffAt ℝ ∞ H (w, z) := fun w hw z hz => contDiffAt_cauchyC hΩ hL (hsp w hw) hz
  have hHd : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → DifferentiableAt ℂ (fun z => H (w, z)) z := fun w hw z hz => by
    refine differentiableAt_cauchyC (L := fun ξ => L (w, ξ)) hρ0 (fun ξ hξ => ?_) hz
    exact (ContinuousAt.comp (f := fun ξ : ℂ => (w, ξ)) (hL.contDiffAt (hΩ.mem_nhds (hsp w hw ξ hξ))).continuousAt (by fun_prop)).continuousWithinAt
  -- the Cauchy formula
  have hf : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → H (w, z) = dslope (fun z => Γ.G (w, z)) 0 z := fun w hw z hz => by
    have a1 : DifferentiableOn ℂ (dslope (fun z => Γ.G (w, z)) 0) (ball 0 ε) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hε))).2 fun z hz =>
        (h1' w z hw.1 (mem_ball_zero_iff.1 hz)).differentiableWithinAt
    have a2 : DiffContOnCl ℂ (dslope (fun z => Γ.G (w, z)) 0) (ball 0 ρ) :=
      a1.diffContOnCl_ball (closedBall_subset_ball (by rw [hρ]; linarith))
    have a3 := a2.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hz)
    rw [← a3]
    change (2 * Real.pi * Complex.I)⁻¹ * _ = _
    rw [smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr hρ0.le fun ξ hξ => ?_
    have a4 : ξ ≠ 0 := (hsp w hw ξ hξ).2
    simp only [smul_eq_mul]
    rw [dslope_of_ne _ a4, slope_def_field, Γ.zero w hw.2, sub_zero, sub_zero]
    simp only [L, div_eq_mul_inv]
  have hG : ∀ w ∈ O', ∀ z, ‖z‖ < ρ → Γ.G (w, z) = z * H (w, z) := fun w hw z hz => by
    rw [hf w hw z hz]
    have := sub_smul_dslope (fun z => Γ.G (w, z)) 0 z
    rw [Γ.zero w hw.2, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have h0 : H (w₀, 0) ≠ 0 := by
    rw [hf w₀ hw' 0 (by simpa using hρ0), dslope_same]
    exact deriv_ne_zero_of_injective (h1' w₀ 0 (by simpa using hε) (by simpa using hε)) (Γ.imm w₀ hw₀ 0)
  have hc : ContinuousAt H (w₀, 0) := (hH w₀ hw' 0 (by simpa using hρ0)).continuousAt
  have hs : ∀ᶠ y in 𝓝 (w₀, (0 : ℂ)), H y / H (w₀, 0) ∈ Complex.slitPlane := by
    have : ContinuousAt (fun y => H y / H (w₀, 0)) (w₀, 0) := hc.div_const _
    exact this.eventually (Complex.isOpen_slitPlane.mem_nhds (by
      change H (w₀, 0) / H (w₀, 0) ∈ _
      rw [div_self h0]; exact Complex.one_mem_slitPlane))
  have hn : ∀ᶠ y : W × ℂ in 𝓝 (w₀, (0 : ℂ)), y.1 ∈ O' ∧ ‖y.2‖ < ρ :=
    (continuousAt_fst.eventually (hO'.mem_nhds hw')).and
      ((continuous_snd.norm.continuousAt (x := (w₀, (0 : ℂ)))).eventually (gt_mem_nhds (by simpa using hρ0)))
  refine ⟨fun y => Complex.log (H y / H (w₀, 0)) + Complex.log (H (w₀, 0)), ?_, ?_, ?_⟩
  · filter_upwards [hs, hn] with y a1 a2
    exact (((Complex.contDiffAt_log a1).restrict_scalars ℝ).comp y ((hH y.1 a2.1 y.2 a2.2).div_const _)).add contDiffAt_const
  · filter_upwards [hs, hn] with y a1 a2
    exact (((hHd y.1 a2.1 y.2 a2.2).div_const _).clog a1).add_const _
  · filter_upwards [hs, hn] with y a1 a2
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero a1), Complex.exp_log h0, div_mul_cancel₀ _ h0]
    exact hG y.1 a2.1 y.2 a2.2

end Family

section Move

variable {X : NodalSurface 0} (𝒟 : SmallDiskStructure X) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} (B : NodalDiscs X W O)

open Classical in
/-- The map `z_x ↦ G_x(w, z_x)` in the disks, the identity off the disks. -/
def NodalDiscs.move (w : W) (p : X.S) : X.S := if h : ∃ x, p ∈ 𝒟.cdisk x 1 then 𝒟.pt h.choose ((B.Γ h.choose).G (w, 𝒟.chart h.choose p)) else p

namespace NodalDiscs

variable {𝒟} {w : W} {p : X.S} {x : nodalPts X}

lemma move_of_mem (hp : p ∈ 𝒟.cdisk x 1) : B.move 𝒟 w p = 𝒟.pt x ((B.Γ x).G (w, 𝒟.chart x p)) := by
  have h : ∃ x, p ∈ 𝒟.cdisk x 1 := ⟨x, hp⟩
  have e : h.choose = x := eq_of_mem h.choose_spec hp
  rw [move, dif_pos h, e]

lemma move_pt {z : ℂ} (hz : ‖z‖ ≤ 1) : B.move 𝒟 w (𝒟.pt x z) = 𝒟.pt x ((B.Γ x).G (w, z)) := by
  rw [B.move_of_mem (pt_mem_cdisk hz hz), chart_pt hz]

lemma move_of_far (hw : w ∈ O) (hp : ∀ x, p ∉ 𝒟.disk x (radS 4)) : B.move 𝒟 w p = p := by
  by_cases h : ∃ x, p ∈ 𝒟.cdisk x 1
  · obtain ⟨x, hx⟩ := h
    have h1 : radS 4 ≤ ‖𝒟.chart x p‖ := not_lt.1 fun h => hp x ⟨hx.1, h⟩
    rw [B.move_of_mem hx, (B.Γ x).eq_self w hw _ h1, pt_chart hx.1]
  · rw [move, dif_neg h]

lemma move_of_notMem (h : p ∉ 𝒟.union) : B.move 𝒟 w p = p := dif_neg fun ⟨_, hx⟩ => h (SmallDiskStructure.mem_union.2 ⟨_, hx⟩)

lemma move_node (hw : w ∈ O) (x : nodalPts X) : B.move 𝒟 w x.1 = x.1 := by
  rw [← pt_zero (𝒟 := 𝒟) x, B.move_pt (by simp), (B.Γ x).zero w hw]

lemma symm_move_move (hw : w ∈ O) (p : X.S) : B.symm.move 𝒟 w (B.move 𝒟 w p) = p := by
  by_cases h : ∃ x, p ∈ 𝒟.cdisk x 1
  · obtain ⟨x, hx⟩ := h
    rw [B.move_of_mem hx, B.symm.move_pt ((B.Γ x).norm_le_one hw hx.2)]
    change 𝒟.pt x ((B.Γ' x).G _) = p
    rw [B.left x w hw, pt_chart hx.1]
  · have h1 : p ∉ 𝒟.union := fun h' => h (SmallDiskStructure.mem_union.1 h')
    rw [B.move_of_notMem h1, B.symm.move_of_notMem h1]

/-- **The maps are smooth in `(w, p)`.** -/
theorem contMDiffAt_move (hO : IsOpen O) (hw : w ∈ O) (p : X.S) :
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : W × X.S => B.move 𝒟 q.1 q.2) (w, p) := by
  by_cases h : ∃ x, p ∈ 𝒟.disk x 1
  · obtain ⟨x, hx⟩ := h
    have h1 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, W × ℂ) ∞ (fun q : W × X.S => (q.1, 𝒟.chart x q.2)) (w, p) :=
      contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (w, p) (contMDiffAt_chart hx.1) contMDiffAt_snd)
    have h2 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : W × X.S => (B.Γ x).G (q.1, 𝒟.chart x q.2)) (w, p) :=
      ContMDiffAt.comp (w, p) (g := (B.Γ x).G) (f := fun q : W × X.S => (q.1, 𝒟.chart x q.2)) ((B.Γ x).smooth w hw _).contMDiffAt h1
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (𝒟.pt x) ((B.Γ x).G (w, 𝒟.chart x p)) := contMDiffAt_pt ((B.Γ x).norm_le_one hw hx.2.le)
    refine (ContMDiffAt.comp (w, p) (g := 𝒟.pt x) (f := fun q : W × X.S => (B.Γ x).G (q.1, 𝒟.chart x q.2)) h3 h2).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (w, p))).eventually ((isOpen_disk x 1).mem_nhds hx)] with q hq
    exact B.move_of_mem (disk_subset_cdisk _ _ hq)
  · have h1 : ∀ᶠ q : X.S in 𝓝 p, ∀ x, q ∉ 𝒟.cdisk x (radS 4) := eventually_all.2 fun x =>
      (isClosed_cdisk x radS_four_lt_one.le).isOpen_compl.mem_nhds fun hx => h ⟨x, cdisk_subset_disk radS_four_lt_one hx⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (w, p))).eventually h1, (continuousAt_fst (p := (w, p))).eventually (hO.mem_nhds hw)] with q h2 h3
    exact B.move_of_far h3 fun x hx => h2 x (disk_subset_cdisk _ _ hx)

lemma contMDiff_move_slice (hO : IsOpen O) (hw : w ∈ O) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (B.move 𝒟 w) := fun p =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) p (g := fun q : W × X.S => B.move 𝒟 q.1 q.2) (f := fun p : X.S => (w, p)) (B.contMDiffAt_move hO hw p)
    (contMDiffAt_const.prodMk contMDiffAt_id)

variable (𝒟) in
open Classical in
/-- **The diffeomorphism `ψ_w`**, for `w ∈ O`. -/
def diffeo (hO : IsOpen O) (w : W) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞ :=
  if hw : w ∈ O then
    { toFun := B.move 𝒟 w
      invFun := B.symm.move 𝒟 w
      left_inv := B.symm_move_move hw
      right_inv := B.symm.symm_move_move hw
      contMDiff_toFun := B.contMDiff_move_slice hO hw
      contMDiff_invFun := B.symm.contMDiff_move_slice hO hw }
  else Diffeomorph.refl _ _ _

variable {hO : IsOpen O}

lemma diffeo_apply (hw : w ∈ O) (p : X.S) : B.diffeo 𝒟 hO w p = B.move 𝒟 w p := by rw [diffeo, dif_pos hw]; rfl

lemma diffeo_symm_apply (hw : w ∈ O) (p : X.S) : (B.diffeo 𝒟 hO w).symm p = B.symm.move 𝒟 w p := by rw [diffeo, dif_pos hw]; rfl

theorem contMDiffAt_diffeo (hw : w ∈ O) (p : X.S) :
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : W × X.S => B.diffeo 𝒟 hO q.1 q.2) (w, p) := by
  refine (B.contMDiffAt_move (𝒟 := 𝒟) hO hw p).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := (w, p))).eventually (hO.mem_nhds hw)] with q hq using B.diffeo_apply hq q.2

theorem contMDiffAt_diffeo_symm (hw : w ∈ O) (p : X.S) :
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : W × X.S => (B.diffeo 𝒟 hO q.1).symm q.2) (w, p) := by
  refine (B.symm.contMDiffAt_move (𝒟 := 𝒟) hO hw p).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := (w, p))).eventually (hO.mem_nhds hw)] with q hq using B.diffeo_symm_apply hq q.2

/-! ## The almost complex structures -/

variable (𝒟) in
/-- **The structure `(ψ_w)_* j`.** -/
def str (hO : IsOpen O) (w : W) (j : AlmostComplexStructure E2 X.S) : AlmostComplexStructure E2 X.S := pushJ (B.diffeo 𝒟 hO w).symm.symm j

/-- `ψ_w⁻¹ : (S, (ψ_w)_* j) → (S, j)` is holomorphic. -/
theorem intertwines_symm (j : AlmostComplexStructure E2 X.S) (p : X.S) : Intertwines (B.str 𝒟 hO w j) j (B.diffeo 𝒟 hO w).symm p := intertwines_pull _ _ _

/-- `ψ_w : (S, j) → (S, (ψ_w)_* j)` is holomorphic. -/
theorem intertwines_diffeo (j : AlmostComplexStructure E2 X.S) (p : X.S) : Intertwines j (B.str 𝒟 hO w j) (B.diffeo 𝒟 hO w) p :=
  Intertwines.cancel (χ := (B.diffeo 𝒟 hO w).symm) (intertwines_id.congr (Eventually.of_forall fun q => (B.diffeo 𝒟 hO w).symm_apply_apply q)) (B.intertwines_symm j _)
    (immersive_diffeo _) ((B.diffeo 𝒟 hO w).contMDiffAt.mdifferentiableAt (by simp))

/-- **The structures `(ψ_{π(v)})_* j(v)` depend smoothly on `v`.** -/
theorem smoothJ_str {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : V → AlmostComplexStructure E2 X.S} {π : V → W} {v₀ : V} (hj : SmoothJ j v₀)
    (hπ : ContDiffAt ℝ ∞ π v₀) (hw : π v₀ ∈ O) : SmoothJ (fun v => B.str 𝒟 hO (π v) (j v)) v₀ :=
  smoothJ_of_intertwines hj fun p => ⟨fun z => (B.diffeo 𝒟 hO (π z.1)).symm z.2,
    ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (v₀, p) (g := fun q : W × X.S => (B.diffeo 𝒟 hO q.1).symm q.2) (f := fun z : V × X.S => (π z.1, z.2))
      (B.contMDiffAt_diffeo_symm hw p) ((ContMDiffAt.comp (I' := 𝓘(ℝ, V)) (v₀, p) hπ.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd),
    immersive_diffeo _, Eventually.of_forall fun _ => B.intertwines_symm _ _⟩

/-- A holomorphic function read in a disk is a holomorphic map. -/
theorem intertwines_read {h : ℂ → ℂ} (hp : p ∈ 𝒟.cdisk x 1) (hh : DifferentiableAt ℂ h (𝒟.chart x p)) (h1 : ‖h (𝒟.chart x p)‖ ≤ 1) :
    Intertwines X.j X.j (fun q => 𝒟.pt x (h (𝒟.chart x q))) p := by
  have a1 := (contMDiffAt_chart (𝒟 := 𝒟) hp.1).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have a2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (𝒟.chart x p) (fderiv ℝ h (𝒟.chart x p)) := (hh.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt
  have a3 := (contMDiffAt_pt (𝒟 := 𝒟) (x := x) h1).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have a4 : ∀ v : ℂ, fderiv ℝ h (𝒟.chart x p) v = deriv h (𝒟.chart x p) * v := fun v => by
    rw [hh.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  refine ⟨(𝒟.dpt x (h (𝒟.chart x p))).comp ((fderiv ℝ h (𝒟.chart x p)).comp (X.areaMD (𝒟.chart x) p)), a3.comp p (a2.comp p a1), fun v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [(𝒟.hol x).holo p hp.1, a4, a4, mul_left_comm]
  exact pt_holo h1 _

/-- **Near a parameter `w₀` the structures `(ψ_w)_* j` are standard on the disks of a smaller radius**, for all `j` which are standard on the disks. -/
theorem exists_agreesOn {w₀ : W} (hw₀ : w₀ ∈ O) : ∃ l₀ : ℝ, ∀ l : SphereScale, l₀ ≤ l.1 → ∀ᶠ w in 𝓝 w₀, ∀ j, 𝒟.AgreesOn j → (inner 𝒟 l).AgreesOn (B.str 𝒟 hO w j) := by
  have h1 : ∀ x : nodalPts X, ∃ ε : ℝ, 0 < ε ∧ ∀ w z, dist w w₀ < ε → ‖z‖ < ε → DifferentiableAt ℂ (fun z => (B.Γ' x).G (w, z)) z := fun x => by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 ((B.Γ' x).holo w₀ hw₀)
    exact ⟨ε, hε, fun w z a b => h (w, z) (by rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]; exact max_lt a b)⟩
  choose ε hε h1 using h1
  obtain ⟨l₀, hl₀⟩ := (finite_range fun x => (ε x)⁻¹ + 1).bddAbove
  refine ⟨l₀, fun l hl => ?_⟩
  have h2 : ∀ᶠ w in 𝓝 w₀, ∀ x, dist w w₀ < ε x := eventually_all.2 fun x => Metric.ball_mem_nhds w₀ (hε x)
  filter_upwards [h2, hO.mem_nhds hw₀] with w h3 hw j hj x p hp
  have h4 : p ∈ 𝒟.disk x 1 := inner_cdisk_subset x hp
  have h5 : l.1 * ‖𝒟.chart x p‖ ≤ 1 := by
    have := hp.2; rwa [inner_chart, l.norm_mul] at this
  have h6 : ‖𝒟.chart x p‖ < ε x := by
    have b1 : (ε x)⁻¹ < l.1 := by have := hl₀ ⟨x, rfl⟩; simp only at this; linarith
    have b2 : 1 < ε x * l.1 := by rwa [inv_lt_iff_one_lt_mul₀ (hε x), mul_comm] at b1
    have b3 := l.pos
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) b3.le]
  have h7 : ‖(B.Γ' x).G (w, 𝒟.chart x p)‖ ≤ 1 := (B.Γ' x).norm_le_one hw h4.2.le
  have h8 := intertwines_read (𝒟 := 𝒟) (x := x) (disk_subset_cdisk _ _ h4) (h1 x w _ (h3 x) h6) h7
  have h9 : ((B.diffeo 𝒟 hO w).symm : X.S → X.S) =ᶠ[𝓝 p] fun q => 𝒟.pt x ((B.Γ' x).G (w, 𝒟.chart x q)) := by
    filter_upwards [(isOpen_disk x 1).mem_nhds h4] with q hq
    exact (B.diffeo_symm_apply hw q).trans (B.symm.move_of_mem (disk_subset_cdisk _ _ hq))
  have h10 : Intertwines X.j j (B.diffeo 𝒟 hO w).symm p := (h8.congr h9).congr_target (by
    rw [h9.self_of_nhds]; exact hj x _ (pt_mem_cdisk h7 h7))
  exact (B.intertwines_symm j p).unique h10 (immersive_diffeo _)

end NodalDiscs

end Move

end SFT
