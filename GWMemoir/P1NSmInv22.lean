import GWMemoir.P1NSmInv21

/-!
# The inverse chart map `Ψ_sm → N_s`: the margin of the target map near a point of the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The far and neck fields of the inverse (`GWMemoir.P1NSmInv16`) are built from the target map
`T'_x(y) = M_c⁻¹ M_{p(w)} ex_id(ξ)(Θ_{α(x)}⁻¹ y)` at the chart point `x = (w, ξ)`, under the margin
condition `2m ≤ 1 + ⟨c(y), T'_x(y)⟩` for all `y`.  Here:

* `(ξ, y) ↦ ex_id(ξ)(y)` is jointly continuous on `H ⊕ S²` (`p1nfi_continuous_ex`), from the
  uniform bound `‖ι_y ξ(y)‖ ≤ K ‖ξ‖` (`p1_incD_sup_bound`);
* the glued map `⊕_a exp_{u₀}(η)` takes its values `G(y)` in the domain `1 + ⟨c(y), G(y)⟩ ≠ 0` of
  `ex_y⁻¹` (`p1nfi_gl_mem_img`), so the margin is positive at `T' = G` (`p1nfi_margin_pos`);
* **`p1nfi_margin`**: if the margin is positive at `x₀` and `α` is continuous at `x₀` with values in
  `Λ` near `x₀`, then for some `m > 0` it is at least `2m` on a neighbourhood of `x₀`, uniformly
  in `y` (compactness of `S²`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Joint continuity of `ex_id(ξ)(y)` -/

section Ex

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- `y ↦ ι_y ξ(y)` is continuous for a continuous tangent field `ξ`. -/
lemma p1nfi_continuous_incD {ξ : Section E2 sphere3} (hc : IsContSection ncMU ξ) :
    Continuous fun y : S2 => incD y (ξ y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y (ξ y)) y₀ := hc y₀
  have h2 : ContinuousAt (fun y : S2 => extChartAt 𝓘(ℝ, E2) y₀ y) y₀ := continuousAt_extChartAt y₀
  have h3 : ContinuousAt (fun y : S2 => fderiv ℝ (s2Inc y₀) (extChartAt 𝓘(ℝ, E2) y₀ y)
      (tangentCoordChange 𝓘(ℝ, E2) y y₀ y (ξ y))) y₀ :=
    (((contDiff_s2Inc y₀).continuous_fderiv (by simp)).continuousAt.comp h2).clm_apply h1
  refine h3.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀] with y hy
  exact (p1ns_incD_chart y₀ y hy _).symm

/-- The uniform bound `‖ι_y ξ_x(y)‖ ≤ K ‖x‖` on the section space. -/
lemma p1nfi_incD_le (x : (s2SecSc hAs δs h0s hmonos) 0) (y : S2) :
    ‖incD y (p1H0Ev hAs δs h0s hmonos y x)‖ ≤ p1IncK As * ‖x‖ := by
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hAs δs h0s hmonos x
  exact p1_incD_sup_bound hc hr y

/-- **`(x, y) ↦ ι_y ξ_x(y)` is jointly continuous** on the section space times `S²`. -/
theorem p1nfi_continuous_incD₂ :
    Continuous fun p : (s2SecSc hAs δs h0s hmonos) 0 × S2 =>
      incD p.2 (p1H0Sec hAs δs h0s hmonos p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hh : Continuous fun y : S2 => incD y (p1H0Sec hAs δs h0s hmonos p₀.1 y) :=
    p1nfi_continuous_incD (p1H0Sec_spec hAs δs h0s hmonos p₀.1).1
  have hg : Tendsto (fun p : (s2SecSc hAs δs h0s hmonos) 0 × S2 =>
      incD p.2 (p1H0Ev hAs δs h0s hmonos p.2 (p.1 - p₀.1))) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun p => p1nfi_incD_le hAs δs h0s hmonos _ _) ?_
    have ht : Tendsto (fun p : (s2SecSc hAs δs h0s hmonos) 0 × S2 => ‖p.1 - p₀.1‖) (𝓝 p₀)
        (𝓝 0) := by
      have := ((continuous_fst.sub continuous_const).norm.tendsto p₀ :
        Tendsto (fun p : (s2SecSc hAs δs h0s hmonos) 0 × S2 => ‖p.1 - p₀.1‖) (𝓝 p₀)
          (𝓝 ‖p₀.1 - p₀.1‖))
      simpa using this
    simpa using ht.const_mul (p1IncK As)
  have hs := hg.add ((hh.comp continuous_snd).tendsto p₀)
  rw [zero_add] at hs
  refine hs.congr fun p => ?_
  simp only [Function.comp_apply, map_sub, p1H0Ev_apply]
  exact sub_add_cancel _ _

/-- **`(x, y) ↦ ex_id(ξ_x)(y)` is jointly continuous.** -/
theorem p1nfi_continuous_ex :
    Continuous fun p : (s2SecSc hAs δs h0s hmonos) 0 × S2 =>
      p1SmEx (p1H0Sec hAs δs h0s hmonos p.1) p.2 := by
  have hu : Continuous fun p : (s2SecSc hAs δs h0s hmonos) 0 × S2 =>
      ((p.2 : S2) : E3) + incD p.2 (p1H0Sec hAs δs h0s hmonos p.1 p.2) :=
    (continuous_subtype_val.comp continuous_snd).add (p1nfi_continuous_incD₂ hAs δs h0s hmonos)
  refine continuous_induced_rng.2 ?_
  refine ((hu.norm.inv₀ fun p => norm_ne_zero_iff.2 (ncM_lift_ne_zero _ _)).smul hu).congr
    fun p => ?_
  exact (ncM_localAddition_ex_coe p.2 _).symm

end Ex

/-! ## 2. The margin of the glued map -/

section Img

lemma p1nfi_pos_of_ne {u Y : E3} (hu : ‖u‖ = 1) (hY : ‖Y‖ = 1) (h : 1 + inner ℝ u Y ≠ 0) :
    0 < 1 + inner ℝ u Y := by
  have h1 : -1 ≤ inner ℝ u Y := by
    have := neg_abs_le (inner ℝ u Y)
    have h2 := abs_real_inner_le_norm u Y
    rw [hu, hY, one_mul] at h2
    linarith
  exact lt_of_le_of_ne (by linarith) (Ne.symm h)

/-- **The glued map takes values in the domain of `ex_y⁻¹`.** -/
theorem p1nfi_gl_mem_img {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (η : Section E2 twoSpheres) (y : S2) :
    p1NGl β a (p1NPre p1NLoc η) y ∈ p1NLocImg y := by
  by_cases hy : p1nsHt y ≤ 4 / 5
  · rw [p1ns_gl_far hβ ha _ hy]
    exact p1NLocEx_mem_img y _
  · have hy' : 1 / 2 ≤ p1nsHt y := by linarith
    intro h
    change 1 + inner ℝ (p1lCen (y : E3)) ((p1NGl β a (p1NPre p1NLoc η) y : S2) : E3) = 0 at h
    rw [p1ns_cen_eq hy', p1ns_gl_neck β a η (ζ := p1nfiZ η) (fun _ _ => rfl) (fun _ => rfl) hy']
      at h
    set Y : S2 := (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
      (nodeSec_b β (glLength a) (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y +
        nodeSec_G β a (p1nfiZ η) y) with hYdef
    refine p1ng_symm_ne (nodeSec_b β (glLength a) (nodeU_chart y) •
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y + nodeSec_G β a (p1nfiZ η) y) (Subtype.ext ?_)
    rw [← hYdef]
    have hn := p1m_one_sub_inner Y (-pt 2)
    have e : inner ℝ ((Y : S2) : E3) ((-pt 2 : S2) : E3) = 1 := by
      change inner ℝ ((Y : S2) : E3) (-((pt 2 : S2) : E3)) = 1
      rw [inner_neg_right, real_inner_comm]
      linarith
    rw [e, sub_self] at hn
    have h0 : ‖((Y : S2) : E3) - ((-pt 2 : S2) : E3)‖ = 0 := by
      have := sq_nonneg ‖((Y : S2) : E3) - ((-pt 2 : S2) : E3)‖
      nlinarith [norm_nonneg (((Y : S2) : E3) - ((-pt 2 : S2) : E3))]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- **The margin of the glued map is positive.** -/
theorem p1nfi_margin_pos {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : a ∈ t4kΛ)
    (η : Section E2 twoSpheres) (y : S2) :
    0 < 1 + inner ℝ (p1lCen (y : E3)) ((p1NGl β a (p1NPre p1NLoc η) y : S2) : E3) :=
  p1nfi_pos_of_ne (norm_p1lCen y) (norm_eq_of_mem_sphere _)
    (p1nfi_gl_mem_img hβ ha η y)

end Img

/-! ## 3. The margin near `x₀` -/

section Margin

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (s : Fin 3) (c p₀ : p1Conf3)

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- **The margin** `1 + ⟨c(y), T'_x(y)⟩` at the chart point `x = (w, ξ)`, gluing parameter
`α(x)`. -/
def p1nfiMg (α : EX 0 → ℂ) (x : EX 0) (y : S2) : ℝ :=
  1 + inner ℝ (p1lCen (y : E3))
    ((p1neTg s c p₀ (α x) x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y : S2) : E3)

/-- **The margin is jointly continuous at `x₀`** for `α` continuous at `x₀` with values in `Λ`
near `x₀`. -/
theorem p1nfi_continuousAt_mg {α : EX 0 → ℂ} {x₀ : EX 0} (hα : ContinuousAt α x₀)
    (hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ t4kΛ) (hw : x₀.1 ∈ (extChartAt p1I3 p₀).target) (y₀ : S2) :
    ContinuousAt (fun p : EX 0 × S2 => p1nfiMg hAs δs h0s hmonos s c p₀ α p.1 p.2) (x₀, y₀) := by
  have hΛ : α x₀ ∈ t4kΛ := hαΛ.self_of_nhds
  -- `Θ⁻¹`
  have hpr : ContinuousAt (fun p : EX 0 × S2 => ((α p.1, p.2) : ℂ × S2)) (x₀, y₀) :=
    (hα.comp continuousAt_fst).prodMk continuousAt_snd
  have hth : ContinuousAt (fun p : EX 0 × S2 => p1nseThif s (α p.1, p.2)) (x₀, y₀) :=
    ContinuousAt.comp (g := p1nseThif s) (x := (x₀, y₀))
      (contMDiffAt_p1nseThif s hΛ y₀).continuousAt hpr
  have hth' : ContinuousAt (fun p : EX 0 × S2 => p1nseThi s (α p.1) p.2) (x₀, y₀) := by
    refine hth.congr ?_
    filter_upwards [(continuousAt_fst (p := (x₀, y₀))).eventually hαΛ] with p hp
    exact (p1nseThi_eq_f s hp p.2).symm
  -- `ex_id(ξ)`
  have hex : ContinuousAt (fun p : EX 0 × S2 =>
      p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1nseThi s (α p.1) p.2)) (x₀, y₀) := by
    have hξ : Continuous fun p : EX 0 × S2 => (p.1.2.1 : (s2SecSc hAs δs h0s hmonos) 0) :=
      (continuous_subtype_val (p := fun x => x ∈ (p1H0Sub hAs δs h0s hmonos))).comp
        (continuous_snd.comp continuous_fst)
    exact ContinuousAt.comp (x := (x₀, y₀))
      (g := fun q : (s2SecSc hAs δs h0s hmonos) 0 × S2 =>
        p1SmEx (p1H0Sec hAs δs h0s hmonos q.1) q.2)
      (f := fun p : EX 0 × S2 =>
        ((p.1.2.1 : (s2SecSc hAs δs h0s hmonos) 0), p1nseThi s (α p.1) p.2))
      (p1nfi_continuous_ex hAs δs h0s hmonos).continuousAt (hξ.continuousAt.prodMk hth')
  -- `M_{p(w)}`
  have hcf : ContinuousAt (fun p : EX 0 × S2 => p1nsiCf p₀ p.1.1) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := (extChartAt p1I3 p₀).symm)
      (f := fun p : EX 0 × S2 => p.1.1) (continuousAt_extChartAt_symm'' hw)
      (continuous_fst.comp continuous_fst).continuousAt
  have hM : ContinuousAt (fun p : EX 0 × S2 => p1Mob (p1nsiCf p₀ p.1.1)
      (p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1nseThi s (α p.1) p.2))) (x₀, y₀) := by
    have h0 : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
    have hpair : ContinuousAt (fun p : EX 0 × S2 => ((p1nsiCf p₀ p.1.1,
        p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1nseThi s (α p.1) p.2)) : p1Conf3 × S2))
        (x₀, y₀) := hcf.prodMk hex
    have h0' : ContinuousAt (fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
        ((p1nsiCf p₀ x₀.1,
          p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1) (p1nseThi s (α x₀) y₀)) : p1Conf3 × S2) :=
      h0.continuousAt
    exact ContinuousAt.comp (x := (x₀, y₀)) (f := fun p : EX 0 × S2 => ((p1nsiCf p₀ p.1.1,
      p1SmEx (p1H0Sec hAs δs h0s hmonos p.1.2.1) (p1nseThi s (α p.1) p.2)) : p1Conf3 × S2))
      h0' hpair
  have hT : ContinuousAt (fun p : EX 0 × S2 => p1neTg s c p₀ (α p.1) p.1.1
      (p1H0Sec hAs δs h0s hmonos p.1.2.1) p.2) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := p1MobInv c)
      (contMDiff_p1MobInv_left c).continuous.continuousAt hM
  have hcen : ContinuousAt (fun p : EX 0 × S2 => p1lCen ((p.2 : S2) : E3)) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := p1lCen)
      (f := fun p : EX 0 × S2 => ((p.2 : S2) : E3)) (contDiffAt_p1lCen y₀).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hT' : ContinuousAt (fun p : EX 0 × S2 => ((p1neTg s c p₀ (α p.1) p.1.1
      (p1H0Sec hAs δs h0s hmonos p.1.2.1) p.2 : S2) : E3)) (x₀, y₀) :=
    ContinuousAt.comp (x := (x₀, y₀)) (g := fun y : S2 => (y : E3))
      continuous_subtype_val.continuousAt hT
  unfold p1nfiMg
  exact ContinuousAt.add continuousAt_const (ContinuousAt.inner hcen hT')

/-- **The margin is at least `2m` near `x₀`**, uniformly in `y`, if it is positive at `x₀`. -/
theorem p1nfi_margin {α : EX 0 → ℂ} {x₀ : EX 0} (hα : ContinuousAt α x₀)
    (hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ t4kΛ) (hw : x₀.1 ∈ (extChartAt p1I3 p₀).target)
    (hpos : ∀ y, 0 < p1nfiMg hAs δs h0s hmonos s c p₀ α x₀ y) :
    ∃ m : ℝ, 0 < m ∧ ∃ N : Set (EX 0), IsOpen N ∧ x₀ ∈ N ∧
      ∀ x ∈ N, ∀ y, 2 * m ≤ p1nfiMg hAs δs h0s hmonos s c p₀ α x y := by
  have hc0 : Continuous fun y => p1nfiMg hAs δs h0s hmonos s c p₀ α x₀ y := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (p1nfi_continuousAt_mg hAs δs h0s hmonos s c p₀ hα hαΛ hw y).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  set m₀ := p1nfiMg hAs δs h0s hmonos s c p₀ α x₀ y₁
  have hm₀ : 0 < m₀ := hpos y₁
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ (univ : Set S2),
      m₀ / 2 < p1nfiMg hAs δs h0s hmonos s c p₀ α x y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have h := p1nfi_continuousAt_mg hAs δs h0s hmonos s c p₀ hα hαΛ hw y
    refine h.eventually (lt_mem_nhds ?_)
    have := hy₁ (mem_univ y)
    change m₀ ≤ _ at this
    linarith
  obtain ⟨N, hNs, hNo, hx₀N⟩ := mem_nhds_iff.1 hev
  refine ⟨m₀ / 4, by positivity, N, hNo, hx₀N, fun x hx y => ?_⟩
  have := hNs hx y (mem_univ y)
  linarith

end Margin

end GWMemoir
