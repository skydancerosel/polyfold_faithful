import GWMemoir.NodeTwoLHolo

/-!
# Small disk structures with Möbius coordinates at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (small disk
structures, p. 13) and §2.4 (p. 43: the holomorphic polar coordinates `h_x`, `h_y`), at the
nodal pair of `twoSpheres`.

The standard small disk structure `nodeU_stdDisks` uses the coordinate `χ = σ₋₁` at both nodal
points.  Here the coordinate at `x` is `ζ_x = h_{β_x} ∘ χ` and at `y` it is
`ζ_y = h_{β_y} ∘ χ`, with

  `h_β(z) = z / (1 + β z)`,   `h_β(0) = 0`, `h_β'(0) = 1`, `β ≠ 0`, `|β| ≤ 1`,

a holomorphic germ which is not a scaling (`sdnl_h_not_linear`).  The disks are
`D'_x = {|ζ_x| ≤ e^{-2π}}`, with polar coordinates `σ'_x(s, t) = ζ_x⁻¹(e^{-2π(s + 1 + it)})`,
and likewise at `y` (`sdnl_coord_x`, `sdnl_coord_y`).

* `sdnl_map D F`: the transport of a small disk structure by an injective continuous map `F` of
  `S` fixing the nodal points (and keeping the marked points off the new disks); its disks are
  the images of those of `D` (`sdnl_map_Dx`, `sdnl_map_Dy`).
* `sdnl_M β = h_β⁻¹ : z ↦ z / (1 - β z)`, a Möbius map of `S²` fixing `e₂` (`sdnl_M_chi`), and
  **`sdnl_Disks β_x β_y`**: the structure `D'`, the transport of `nodeU_stdDisks` by
  `sdnl_M β_x ⊔ sdnl_M β_y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Transport of a small disk structure -/

section Map

variable (D : nodeU_Disks) {F : twoSpheres.S → twoSpheres.S} (hF : Injective F)
  (hFc : Continuous F) (hx : F nodeU_x = nodeU_x) (hy : F nodeU_y = nodeU_y)
  (hm : ∀ i, twoSpheres.marked i ∉ insert nodeU_x (range (F ∘ D.σx)) ∧
    twoSpheres.marked i ∉ insert nodeU_y (range (F ∘ D.σy)))

/-- **The transport of `D` by `F`**: polar coordinates `F ∘ σ_x`, `F ∘ σ_y`. -/
def sdnl_map : nodeU_Disks where
  σx := F ∘ D.σx
  σy := F ∘ D.σy
  injx := hF.comp D.injx
  injy := hF.comp D.injy
  disj p p' h := D.disj p p' (hF h)
  x_notx p h := D.x_notx p (hF (h.trans hx.symm))
  y_notx p h := D.y_notx p (hF (h.trans hy.symm))
  x_noty p h := D.x_noty p (hF (h.trans hx.symm))
  y_noty p h := D.y_noty p (hF (h.trans hy.symm))
  contx := hFc.comp D.contx
  conty := hFc.comp D.conty
  limx U hU := by
    obtain ⟨S, hS⟩ := D.limx _ (hFc.continuousAt.preimage_mem_nhds (by rwa [hx]))
    exact ⟨S, fun p hp => hS p hp⟩
  limy U hU := by
    obtain ⟨S, hS⟩ := D.limy _ (hFc.continuousAt.preimage_mem_nhds (by rwa [hy]))
    exact ⟨S, fun p hp => hS p hp⟩
  marked := hm

lemma sdnl_map_Dx : (sdnl_map D hF hFc hx hy hm).Dx = F '' D.Dx := by
  change insert nodeU_x (range (F ∘ D.σx)) = F '' insert nodeU_x (range D.σx)
  rw [image_insert_eq, range_comp, hx]

lemma sdnl_map_Dy : (sdnl_map D hF hFc hx hy hm).Dy = F '' D.Dy := by
  change insert nodeU_y (range (F ∘ D.σy)) = F '' insert nodeU_y (range D.σy)
  rw [image_insert_eq, range_comp, hy]

/-- `F` maps the core of `D` onto the core of the transported structure. -/
lemma sdnl_map_core (z : twoSpheres.S) :
    (z ∉ D.Dx ∧ z ∉ D.Dy) ↔
      (F z ∉ (sdnl_map D hF hFc hx hy hm).Dx ∧ F z ∉ (sdnl_map D hF hFc hx hy hm).Dy) := by
  rw [sdnl_map_Dx, sdnl_map_Dy, hF.mem_set_image, hF.mem_set_image]

end Map

/-! ## 2. The Möbius coordinate change `h_β(z) = z / (1 + β z)` -/

section Mob

/-- **The coordinate change at a nodal point**, `h_β(z) = z / (1 + β z)`. -/
def sdnl_h (β z : ℂ) : ℂ := z / (1 + β * z)

lemma sdnl_h_zero (β : ℂ) : sdnl_h β 0 = 0 := by simp [sdnl_h]

lemma sdnl_hasDerivAt_h (β : ℂ) : HasDerivAt (sdnl_h β) 1 0 := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + β * z) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul β).const_add 1
  have h2 := (hasDerivAt_id' (0 : ℂ)).div h1 (by simp)
  have h3 : ((fun x : ℂ => x) / fun z => 1 + β * z) = sdnl_h β := by funext z; rfl
  rw [h3] at h2
  exact h2.congr_deriv (by simp)

/-- **`h_β` is not a scaling** for `β ≠ 0`: no `λ` gives `h_β(z) = λ z` on a disc. -/
theorem sdnl_h_not_linear {β : ℂ} (hβ0 : β ≠ 0) (hβ : ‖β‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (l : ℂ) :
    ¬ ∀ z : ℂ, ‖z‖ < ε → sdnl_h β z = l * z := by
  intro h
  set r : ℝ := min ε 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr]; linarith [min_le_right ε 1]
  have hrε : r < ε := by rw [hr]; linarith [min_le_left ε 1]
  have hd : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → 1 + β * (s : ℂ) ≠ 0 := fun s hs hs2 h0 => by
    have : ‖β * (s : ℂ)‖ = 1 := by
      rw [show β * (s : ℂ) = -1 by linear_combination h0]; simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at this
    nlinarith [norm_nonneg β]
  have e : ∀ s : ℝ, 0 < s → s < ε → s ≤ 1 / 2 → l * (1 + β * (s : ℂ)) = 1 := by
    intro s hs hsε hs2
    have h1 := h s (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hsε)
    rw [sdnl_h, div_eq_iff (hd s hs hs2)] at h1
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    apply mul_left_cancel₀ hs0
    linear_combination -h1
  have e1 := e r hr0 hrε hr1
  have e2 := e (r / 2) (by positivity) (by linarith) (by linarith)
  have hl : l ≠ 0 := by rintro rfl; simp at e1
  have : l * β * ((r : ℂ) - ((r / 2 : ℝ) : ℂ)) = 0 := by linear_combination e1 - e2
  push_cast at this
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hl h2
    · exact hβ0 h2
  · have : (r : ℂ) = 0 := by linear_combination 2 * h1
    exact hr0.ne' (Complex.ofReal_eq_zero.1 this)

variable {β : ℂ}

/-- `M_β = h_β⁻¹ : z ↦ z / (1 - β z)` as a Möbius map of `S²`. -/
def sdnl_M (β : ℂ) : S2 → S2 := nodeSaMfd_mob 1 0 (-β) 1

lemma sdnl_det (β : ℂ) : (1 : ℂ) * 1 - 0 * -β ≠ 0 := by simp

/-- `M_β` as a holomorphic diffeomorphism of `S²` (`β ≠ 0`). -/
def sdnl_MD (hβ0 : β ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (neg_ne_zero.2 hβ0) (sdnl_det β)

lemma sdnl_MD_apply (hβ0 : β ≠ 0) (y : S2) : sdnl_MD hβ0 y = sdnl_M β y := rfl

/-- In the chart `χ`, `M_β(z) = z / (1 - β z)`. -/
lemma sdnl_M_chi (hβ0 : β ≠ 0) {w : ℂ} (hw : 1 - β * w ≠ 0) :
    sdnl_M β (nodeU_chart.symm w) = nodeU_chart.symm (w / (1 - β * w)) := by
  have hne : nodeU_chart (nodeU_chart.symm w) ≠ -1 / -β := by
    rw [nodeSa_chi_chi_symm]
    intro h
    rw [neg_div_neg_eq, eq_div_iff hβ0] at h
    exact hw (by linear_combination -h)
  rw [sdnl_M, nodeSaMfd_mob_of (nodeSa_chi_symm_ne w) hne, nodeSa_chi_chi_symm, nodeSaMfd_F]
  congr 1
  ring_nf

lemma sdnl_M_pt2 (hβ0 : β ≠ 0) : sdnl_M β (pt 2) = pt 2 := by
  rw [← nodeSa_chi_symm_zero, sdnl_M_chi hβ0 (by simp)]
  simp

/-- `h_β ∘ χ ∘ M_β = χ`: the coordinate `ζ = h_β ∘ χ` reads `M_β(χ⁻¹ w)` as `w`. -/
lemma sdnl_h_M (hβ0 : β ≠ 0) {w : ℂ} (hw : 1 - β * w ≠ 0) :
    sdnl_h β (nodeU_chart (sdnl_M β (nodeU_chart.symm w))) = w := by
  rw [sdnl_M_chi hβ0 hw, nodeSa_chi_chi_symm, sdnl_h]
  have h1 : 1 + β * (w / (1 - β * w)) = 1 / (1 - β * w) := by field_simp; ring
  rw [h1, div_div_eq_mul_div, div_one, div_mul_cancel₀ w hw]

lemma sdnl_exp_lt_half : Real.exp (-2 * Real.pi) < 1 / 2 := by
  have h1 := Real.add_one_lt_exp (show (2 * Real.pi) ≠ 0 by positivity)
  have h2 : Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 2 < Real.exp (2 * Real.pi) := by linarith [Real.pi_gt_three]
  have h4 := Real.exp_pos (-2 * Real.pi)
  nlinarith

lemma sdnl_den_ne {p : ℝ × S1} (hp : 0 ≤ p.1) (hβ : ‖β‖ ≤ 1) :
    1 / 2 < ‖1 - β * nodeU_ep p‖ := by
  have hw : ‖nodeU_ep p‖ ≤ Real.exp (-2 * Real.pi) := by
    rw [nodeU_norm_ep]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h1 : ‖β * nodeU_ep p‖ < 1 / 2 := by
    rw [norm_mul]
    calc ‖β‖ * ‖nodeU_ep p‖ ≤ 1 * Real.exp (-2 * Real.pi) :=
          mul_le_mul hβ hw (norm_nonneg _) zero_le_one
      _ < 1 / 2 := by rw [one_mul]; exact sdnl_exp_lt_half
  have h2 := norm_sub_norm_le (1 : ℂ) (β * nodeU_ep p)
  rw [norm_one] at h2
  linarith

/-- The image under `M_β` of the standard disc misses the marked points `e₀`, `e₁`. -/
lemma sdnl_M_disc_ne (hβ0 : β ≠ 0) (hβ : ‖β‖ ≤ 1) {p : ℝ × S1} (hp : 0 ≤ p.1) (i : Fin 3)
    (hi : i ≠ 2) : sdnl_M β (nodeU_chart.symm (nodeU_ep p)) ≠ pt i := by
  have hd := sdnl_den_ne hp hβ
  have hd0 : 1 - β * nodeU_ep p ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  rw [sdnl_M_chi hβ0 hd0]
  intro h
  have e := nodeU_chart_symm_eq (nodeU_pt_mem_source i hi) h
  have hn : ‖nodeU_ep p / (1 - β * nodeU_ep p)‖ = 1 := by
    rw [e]
    fin_cases i
    · simp [nodeU_chart_pt0]
    · simp [nodeU_chart_pt1]
    · exact absurd rfl hi
  have hw : ‖nodeU_ep p‖ ≤ Real.exp (-2 * Real.pi) := by
    rw [nodeU_norm_ep]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  rw [norm_div, div_eq_one_iff_eq (by linarith)] at hn
  linarith [sdnl_exp_lt_half]

end Mob

/-! ## 3. The small disk structure `D'` -/

section Disks

variable {βx βy : ℂ} (hβx0 : βx ≠ 0) (hβy0 : βy ≠ 0) (hβx : ‖βx‖ ≤ 1) (hβy : ‖βy‖ ≤ 1)

/-- `M_{β_x} ⊔ M_{β_y}` as a bijection of `S = S² ⊔ S²`. -/
def sdnl_E : twoSpheres.S ≃ twoSpheres.S :=
  Equiv.sumCongr (sdnl_MD hβx0).toEquiv (sdnl_MD hβy0).toEquiv

lemma sdnl_E_inl (y : S2) : sdnl_E hβx0 hβy0 (Sum.inl y) = Sum.inl (sdnl_M βx y) := rfl

lemma sdnl_E_inr (y : S2) : sdnl_E hβx0 hβy0 (Sum.inr y) = Sum.inr (sdnl_M βy y) := rfl

lemma sdnl_E_continuous : Continuous (sdnl_E hβx0 hβy0) :=
  (sdnl_MD hβx0).continuous.sumMap (sdnl_MD hβy0).continuous

include hβx hβy in
lemma sdnl_marked (i : Fin 4) :
    twoSpheres.marked i ∉ insert nodeU_x (range (sdnl_E hβx0 hβy0 ∘ nodeU_stdDisks.σx)) ∧
    twoSpheres.marked i ∉ insert nodeU_y (range (sdnl_E hβx0 hβy0 ∘ nodeU_stdDisks.σy)) := by
  have hx : ∀ j : Fin 3, j ≠ 2 → (Sum.inl (pt j) : S22) ∉
      insert nodeU_x (range (sdnl_E hβx0 hβy0 ∘ nodeU_stdDisks.σx)) := by
    rintro j hj (h | ⟨p, hp⟩)
    · exact hj (pt_injective (Sum.inl_injective h))
    · exact sdnl_M_disc_ne hβx0 hβx (p := (p.1.1, p.2)) p.1.2 j hj (Sum.inl_injective hp)
  have hy : ∀ j : Fin 3, j ≠ 2 → (Sum.inr (pt j) : S22) ∉
      insert nodeU_y (range (sdnl_E hβx0 hβy0 ∘ nodeU_stdDisks.σy)) := by
    rintro j hj (h | ⟨p, hp⟩)
    · exact hj (pt_injective (Sum.inr_injective h))
    · refine sdnl_M_disc_ne hβy0 hβy (p := (-p.1.1, -p.2)) ?_ j hj (Sum.inr_injective hp)
      have := p.1.2
      simp only [mem_Iic] at this
      simp only; linarith
  have hxr : ∀ j : Fin 3, (Sum.inr (pt j) : S22) ∉
      insert nodeU_x (range (sdnl_E hβx0 hβy0 ∘ nodeU_stdDisks.σx)) := by
    rintro j (h | ⟨p, hp⟩)
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr hp
  have hyl : ∀ j : Fin 3, (Sum.inl (pt j) : S22) ∉
      insert nodeU_y (range (sdnl_E hβx0 hβy0 ∘ nodeU_stdDisks.σy)) := by
    rintro j (h | ⟨p, hp⟩)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl hp
  fin_cases i
  · exact ⟨hx 0 (by decide), hyl 0⟩
  · exact ⟨hx 1 (by decide), hyl 1⟩
  · exact ⟨hxr 0, hy 0 (by decide)⟩
  · exact ⟨hxr 1, hy 1 (by decide)⟩

/-- **The small disk structure `D'` with the coordinates `ζ_x = h_{β_x} ∘ χ` at `x` and
`ζ_y = h_{β_y} ∘ χ` at `y`.** -/
def sdnl_Disks : nodeU_Disks :=
  sdnl_map nodeU_stdDisks (sdnl_E hβx0 hβy0).injective (sdnl_E_continuous hβx0 hβy0)
    (congrArg Sum.inl (sdnl_M_pt2 hβx0)) (congrArg Sum.inr (sdnl_M_pt2 hβy0))
    (sdnl_marked hβx0 hβy0 hβx hβy)

/-- **The polar coordinates of `D'` at `x`**: `ζ_x(σ'_x(s, t)) = e^{-2π(s + 1 + it)}`. -/
theorem sdnl_coord_x (p : HalfP) :
    ∃ q : S2, (sdnl_Disks hβx0 hβy0 hβx hβy).σx p = Sum.inl q ∧
      sdnl_h βx (nodeU_chart q) = nodeU_ep (p.1.1, p.2) := by
  have hd := sdnl_den_ne (p := (p.1.1, p.2)) p.1.2 hβx
  have hd0 : 1 - βx * nodeU_ep (p.1.1, p.2) ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  exact ⟨_, rfl, sdnl_h_M hβx0 hd0⟩

/-- **The polar coordinates of `D'` at `y`**: `ζ_y(σ'_y(s', t')) = e^{-2π(-s' + 1 - it')}`. -/
theorem sdnl_coord_y (p : HalfN) :
    ∃ q : S2, (sdnl_Disks hβx0 hβy0 hβx hβy).σy p = Sum.inr q ∧
      sdnl_h βy (nodeU_chart q) = nodeU_ep (-p.1.1, -p.2) := by
  have hp : 0 ≤ -p.1.1 := by have := p.1.2; simp only [mem_Iic] at this; linarith
  have hd := sdnl_den_ne (p := (-p.1.1, -p.2)) hp hβy
  have hd0 : 1 - βy * nodeU_ep (-p.1.1, -p.2) ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  exact ⟨_, rfl, sdnl_h_M hβy0 hd0⟩

/-- `D'` differs from the standard structure: `σ'_x ≠ σ_x`. -/
theorem sdnl_Disks_ne : (sdnl_Disks hβx0 hβy0 hβx hβy).σx ≠ nodeU_stdDisks.σx := by
  intro h
  set p : HalfP := (⟨0, mem_Ici.2 le_rfl⟩, 0)
  have hd := sdnl_den_ne (p := (p.1.1, p.2)) p.1.2 hβx
  have hd0 : 1 - βx * nodeU_ep (p.1.1, p.2) ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  have e := Sum.inl_injective (congrFun h p)
  change sdnl_M βx (nodeU_chart.symm (nodeU_ep (p.1.1, p.2))) =
    nodeU_chart.symm (nodeU_ep (p.1.1, p.2)) at e
  rw [sdnl_M_chi hβx0 hd0] at e
  have e2 := nodeU_chart_symm_injective e
  have hw := nodeU_ep_ne_zero (p.1.1, p.2)
  rw [div_eq_iff hd0] at e2
  have : βx * nodeU_ep (p.1.1, p.2) * nodeU_ep (p.1.1, p.2) = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hβx0 h2
    · exact hw h2
  · exact hw h1

end Disks

end GWMemoir
