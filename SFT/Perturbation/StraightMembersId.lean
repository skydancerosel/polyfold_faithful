import SFT.Building.StraightenNodeConst

/-!
# The unchanged surface as a family of glued surfaces

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

If the coordinates at the nodal points are not changed, then the members `α_{(a, v)}` of a uniformizing family are glued from `(S, j(v))` by the projections, with the parameters `(a, v)` themselves.

* **`VaryGluing.idn`**: these data, with `b = a`, `v' = v`, `ϑ_y(p) = [p]`.
* `VaryGluing.idn_partMap`: the map on the surface which is glued at all nodes is the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type} {α : MarkedSurface L} (F : LocalFamily α) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O : Set (P × F.𝔡.E)}

namespace VaryId

open Classical in
/-- The parameter `(a, v)`, as an element of the domain of the family if it lies there. -/
def par (y : P × F.Param) : F.O := if h : y.2 ∈ F.O then ⟨y.2, h⟩ else 0

variable {F}

theorem par_val {y : P × F.Param} (h : y.2 ∈ F.O) : (par F y).1 = y.2 := by rw [par, dif_pos h]

theorem par_at {y : P × F.Param} (h : y.2 ∈ F.O) (x : nodalPts α.X) : (F.c .exponential (par F y)).at' x = gluingConst (y.2.1 (nodeOf x)) :=
  congrArg (fun o : F.Param => gluingConst (o.1 (nodeOf x))) (par_val h)

/-- The domains of the annuli. -/
abbrev Dom (O : Set (P × F.𝔡.E)) (r : ℝ) (y : P × F.Param) : Set α.X.S := (NodalDiscs.idDiscs α.X O).dom F.𝒟 r y.2.1 (y.1, y.2.2)

theorem mem_Dom {r : ℝ} {y : P × F.Param} {p : α.X.S} : p ∈ Dom O r y ↔ ∀ x, y.2.1 (nodeOf x) ≠ 0 → p ∈ F.𝒟.disk x 1 → ‖gluingConst (y.2.1 (nodeOf x))‖ < r * ‖F.𝒟.chart x p‖ := Iff.rfl

theorem dom_subset {r : ℝ} (hr : r ≤ 1) {y : P × F.Param} (h : y.2 ∈ F.O) {p : α.X.S} (hp : p ∈ Dom O r y) : p ∈ F.𝒟.dom (F.c .exponential (par F y)) := fun x hx hp' => by
  have h1 := hx
  rw [par_at h] at hx hp'
  have h2 : p ∈ F.𝒟.disk x 1 := ⟨hp'.1, hp'.2.trans_lt (by have := (F.c .exponential (par F y)).norm_lt x; rwa [par_at h] at this)⟩
  have h3 := mem_Dom.1 hp x (fun h => hx (by rw [h, gluingConst_zero])) h2
  have h4 := hp'.2
  nlinarith [norm_nonneg (F.𝒟.chart x p)]

theorem const_eventually {ε : ℝ} (hε : 0 < ε) (τ₀ : P) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, ‖gluingConst (y.2.1 e)‖ < ε := eventually_all.2 fun e => by
  have : ContinuousAt (fun y : P × F.Param => ‖gluingConst (y.2.1 e)‖) (τ₀, 0) :=
    ((contDiff_gluingConst.continuous.comp ((continuous_apply e).comp (continuous_fst.comp continuous_snd))).norm).continuousAt
  exact this.eventually (gt_mem_nhds (by change ‖gluingConst 0‖ < ε; rw [gluingConst_zero, norm_zero]; exact hε))

/-- Every point of the glued surface has a representative with `|z_x| > |c| / r`. -/
theorem surj {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : P × F.Param} (h : y.2 ∈ F.O) (hc : ∀ e, ‖gluingConst (y.2.1 e)‖ < r ^ 2) (ζ : F.𝒟.Glued (F.c .exponential (par F y))) : ∃ p ∈ Dom O r y, F.𝒟.proj (F.c .exponential (par F y)) p = ζ := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c .exponential (par F y))) ζ
  by_cases hd : p ∈ Dom O r y
  · exact ⟨p, hd, rfl⟩
  rw [mem_Dom] at hd
  push Not at hd
  obtain ⟨x, h0, h1, h2⟩ := hd
  have hc0 : gluingConst (y.2.1 (nodeOf x)) ≠ 0 := fun h => h0 (gluingConst_eq_zero_iff.1 h)
  have hat : (F.c .exponential (par F y)).at' x ≠ 0 := by rw [par_at h]; exact hc0
  have h3 : ‖gluingConst (y.2.1 (nodeOf x))‖ < ‖F.𝒟.chart x p‖ := not_le.1 fun h4 => hp x hat (by rw [par_at h]; exact ⟨h1.1, h4⟩)
  have hz : F.𝒟.chart x p ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h3)
  set w : ℂ := gluingConst (y.2.1 (nodeOf x)) / F.𝒟.chart x p with hw
  have hwn : ‖w‖ = ‖gluingConst (y.2.1 (nodeOf x))‖ / ‖F.𝒟.chart x p‖ := norm_div _ _
  have hw1 : ‖w‖ < 1 := by rw [hwn, div_lt_one (norm_pos_iff.2 hz)]; exact h3
  have hwr : r ≤ ‖w‖ := by rw [hwn, le_div_iff₀ (norm_pos_iff.2 hz)]; exact h2
  have hrel : F.𝒟.RelAt (F.c .exponential (par F y)) x p (F.𝒟.pt (partner x) w) := ⟨hat, h1, pt_mem_disk hw1.le hw1, by rw [chart_pt hw1.le, par_at h, hw, mul_div_cancel₀ _ hz]⟩
  refine ⟨F.𝒟.pt (partner x) w, mem_Dom.2 fun x' h4 h5 => ?_, hrel.proj_eq.symm⟩
  obtain rfl := eq_of_mem (disk_subset_cdisk _ _ h5) (pt_mem_cdisk (𝒟 := F.𝒟) (x := partner x) hw1.le hw1.le)
  rw [chart_pt hw1.le]
  exact (hc _).trans_le (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hwr hr.le)

theorem eq_iff {r : ℝ} (hr1 : r ≤ 1) {y : P × F.Param} (h : y.2 ∈ F.O) {p q : α.X.S} (hp : p ∈ Dom O r y) (hq : q ∈ Dom O r y) :
    F.𝒟.proj (F.c .exponential (par F y)) p = F.𝒟.proj (F.c .exponential (par F y)) q ↔ p = q ∨ ∃ x, (NodalDiscs.idDiscs α.X O).Rel F.𝒟 r y.2.1 (y.1, y.2.2) x p q := by
  rw [proj_eq_iff (dom_subset hr1 h hp) (dom_subset hr1 h hq)]
  refine or_congr_right (exists_congr fun x => ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ⟨?_, h2.1, h3.1, (show F.𝒟.chart x p * F.𝒟.chart (partner x) q = _ from h4).trans (par_at h x).symm⟩⟩)
  · rw [par_at h] at h1 h4
    have h0 : y.2.1 (nodeOf x) ≠ 0 := fun h => h1 (by rw [h, gluingConst_zero])
    have a1 := mem_Dom.1 hp x h0 h2
    have a2 := mem_Dom.1 hq (partner x) (by rwa [nodeOf_partner]) h3
    rw [nodeOf_partner] at a2
    rw [← h4, norm_mul] at a1 a2
    refine ⟨h0, ⟨h2, ?_⟩, ⟨h3, ?_⟩, h4⟩
    · change ‖F.𝒟.chart x p‖ < r
      by_contra h5
      rw [not_lt] at h5
      nlinarith [norm_nonneg (F.𝒟.chart (partner x) q)]
    · change ‖F.𝒟.chart (partner x) q‖ < r
      by_contra h5
      rw [not_lt] at h5
      nlinarith [norm_nonneg (F.𝒟.chart x p)]
  · rw [par_at h]; exact fun h => h1 (gluingConst_eq_zero_iff.1 h)

end VaryId

open VaryId

/-- **The surfaces `α_{(a, v)}` glued from `(S, j(v))` by the projections**, if the coordinates at the nodal points are not changed. -/
def VaryGluing.idn (hO : IsOpen O) {τ₀ : P} (h₀ : (τ₀, (0 : F.𝔡.E)) ∈ O) : VaryGluing F (NodalDiscs.idDiscs α.X O) τ₀ :=
  have hF : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2 ∈ F.O := (continuous_snd.tendsto (τ₀, (0 : F.Param))).eventually (F.isOpen_O.mem_nhds F.zero_mem)
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  { r := 1 / 2
    r_pos := hr
    r_lt := by norm_num
    o := par F
    o_val := hF.mono fun y h => par_val h
    b := fun y => y.2.1
    v := fun y => y.2.2
    smooth := Eventually.of_forall fun y => contDiffAt_snd
    mem := by
      have h1 : ContinuousAt (fun y : P × F.Param => (y.1, y.2.2)) (τ₀, 0) := by fun_prop
      filter_upwards [h1.eventually (hO.mem_nhds h₀), hF] with y a1 a2 using ⟨a1, (F.subset a2).2⟩
    b_eq_zero_iff := Eventually.of_forall fun y e => Iff.rfl
    const_lt := const_eventually (by norm_num) τ₀
    ident := Eventually.of_forall fun y h => ⟨h, rfl⟩
    A := fun y => y.2
    smooth_A := Eventually.of_forall fun y => contDiffAt_snd
    A_right := Eventually.of_forall fun y => rfl
    A_left := Eventually.of_forall fun y => rfl
    map := fun y p => F.𝒟.proj (F.c .exponential (par F y)) p
    surj := by filter_upwards [hF, const_eventually (F := F) (ε := (1 / 2) ^ 2) (by norm_num) τ₀] with y a1 a2 ζ using VaryId.surj hr hr1 a1 a2 ζ
    eq_iff := hF.mono fun y h p hp q hq => VaryId.eq_iff hr1 h hp hq
    hol := hF.mono fun y h p hp => by
      have h1 := intertwines_proj (F.agreesOn (par F y)) (dom_subset hr1 h hp)
      have h2 : F.𝔡.j (par F y).1.2 = F.𝔡.j y.2.2 := by rw [par_val h]
      rw [← h2]; exact h1
    mark := Eventually.of_forall fun y m hm => ⟨fun x _ h => absurd hm (disjoint_left.1 F.off_marks (mem_union.2 ⟨x, disk_subset_cdisk _ _ h⟩)), rfl⟩
    node := Eventually.of_forall fun y x hx => ⟨fun x' h1 h2 => absurd ((congrArg (fun x => y.2.1 (nodeOf x)) (eq_of_mem (disk_subset_cdisk _ _ h2) (self_mem_cdisk x zero_le_one))).trans hx) h1, rfl⟩
    map_ident := Eventually.of_forall fun y _ p => rfl
    U := fun _ _ => 0
    ρ := 1 / 2
    ρ_pos := hr
    ρ_lt := by norm_num
    smooth_U := fun _ => Eventually.of_forall fun _ => contDiffAt_const
    holo_U := fun _ => Eventually.of_forall fun _ => differentiableAt_const _
    U_zero := fun _ => rfl
    U_ident := Eventually.of_forall fun _ _ _ _ _ => rfl
    neck := hF.mono fun y h x z hz hz' => by
      have hz1 : ‖z‖ < 1 := hz.trans (by norm_num)
      have hd : F.𝒟.pt x z ∈ Dom O (1 / 2) y := mem_Dom.2 fun x' h1 h2 => by
        obtain rfl := eq_of_mem (disk_subset_cdisk _ _ h2) (pt_mem_cdisk (𝒟 := F.𝒟) (x := x) hz1.le hz1.le)
        rw [chart_pt hz1.le]
        have := hz' h1
        rw [div_lt_iff₀ (by norm_num)] at this
        linarith
      rw [Complex.exp_zero, mul_one]
      exact ⟨hd, hz1, dom_subset hr1 h hd, rfl⟩
    core := fun r₀ h h' => ⟨fun q => q.2, by
      filter_upwards [hF, const_eventually (F := F) (mul_pos hr h) τ₀] with y a1 a2 p hp
      have hd : p ∈ Dom O (1 / 2) y := mem_Dom.2 fun x _ h2 => (a2 _).trans_le (mul_le_mul_of_nonneg_left (not_lt.1 fun h3 => hp x ⟨h2.1, h3⟩) hr.le)
      exact ⟨contMDiffAt_snd, hd, dom_subset hr1 a1 hd, rfl, fun x hx => hp x (disk_mono (by linarith) hx), intertwines_id⟩,
      Eventually.of_forall fun y => injOn_id _, Eventually.of_forall fun y _ p _ => rfl⟩ }

/-- On the surface which is glued at all nodes the map is `[q] ↦ [q]`. -/
theorem VaryGluing.idn_partMap (hO : IsOpen O) {τ₀ : P} (h₀ : (τ₀, (0 : F.𝔡.E)) ∈ O) {y : P × F.Param} (h : y.2 ∈ F.O) (hc : ∀ e, ‖gluingConst (y.2.1 e)‖ < (1 / 2) ^ 2) (q : α.X.S) :
    (VaryGluing.idn F hO h₀).partMap univ y (F.𝒟.proj ((VaryGluing.idn F hO h₀).partPar univ y) q) = F.𝒟.proj (F.c .exponential ((VaryGluing.idn F hO h₀).o y)) q := by
  classical
  have e : (VaryGluing.idn F hO h₀).partPar univ y = F.c .exponential (par F y) := Subtype.ext (funext fun k => by
    obtain ⟨x, rfl⟩ := exists_nodeOf k
    have h1 : ‖gluingConst (y.2.1 (nodeOf x))‖ < 1 := (hc _).trans (by norm_num)
    exact (if_pos (show nodeOf x ∈ (univ : Set α.X.nodes) ∧ ‖gluingConst (y.2.1 (nodeOf x))‖ < 1 from ⟨mem_univ _, h1⟩)).trans (par_at h x).symm)
  have k1 : ∀ a : PlumbingPar α.X, a = F.c .exponential (par F y) → ∀ p : α.X.S, F.𝒟.proj a p = F.𝒟.proj a q → F.𝒟.proj (F.c .exponential (par F y)) p = F.𝒟.proj (F.c .exponential (par F y)) q := by
    rintro _ rfl p hp; exact hp
  have k2 : ∀ a : PlumbingPar α.X, a = F.c .exponential (par F y) → ∃ p ∈ Dom O (1 / 2) y, p ∈ F.𝒟.dom a ∧ F.𝒟.proj a p = F.𝒟.proj a q := by
    rintro _ rfl
    obtain ⟨p, hp, h2⟩ := VaryId.surj (O := O) (r := 1 / 2) (by norm_num) (by norm_num) h hc (F.𝒟.proj (F.c .exponential (par F y)) q)
    exact ⟨p, hp, dom_subset (by norm_num) h hp, h2⟩
  have hex := k2 _ e
  exact (dif_pos hex).trans (k1 _ e _ hex.choose_spec.2.2)

end SFT
