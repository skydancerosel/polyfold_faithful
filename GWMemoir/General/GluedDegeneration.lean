import GWMemoir.General.LimitIsomorphism
import GWMemoir.General.GluedCharts

/-!
# The glued surfaces `S_{c_n}` degenerate to `S_c` as `c_n → c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (Definitions 2.9–2.11) and
Appendix 5.2.  For a noded surface with a small disk structure `𝒟`, gluing parameters `c_n → c` and
almost complex structures `k_n → k` which agree with `j` on the discs, the glued noded surfaces
`(S_{c_n}, k_n)` form a `Degeneration` with limit `(S_c, k)`; the nodal points of the limit are the
nodal points with `c_x = 0`, and the nodes may or may not be glued for the indices `n`.

* **`ChartsConverge 𝒰 X k kk`**: the convergence of the almost complex structures `kk_n → k`, in the
  form used here: near every point which is not nodal there are holomorphic charts for `kk_n` which
  converge uniformly to a holomorphic chart for `k`.
* `GluedLim`: points `t_n ∈ S_{c_n}` converge to a point of `S_c`, if they have lifts to `S` which
  converge to a lift of the point.
* `halfDiscs`, `SmallDiskStructure.halfChart`: the discs `{|z_x| ≤ 1/2}` of the limit and the half necks,
  with the coordinates `2 z_x`; they are defined for every `k` which agrees with `j` on the closed discs.
* **`exists_gluedDegeneration`**: the glued surfaces form a degenerating family.
-/

set_option autoImplicit false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X : NodalSurface m}

/-- **The convergence `kk_n → k` of almost complex structures**, expressed by holomorphic charts, near
the points which are not nodal. -/
def ChartsConverge (𝒰 : Ultrafilter ι) (X : NodalSurface m) (k : AlmostComplexStructure E2 X.S)
    (kk : ι → AlmostComplexStructure E2 X.S) : Prop :=
  ∀ p ∉ nodalPts X, ∀ V ∈ 𝓝 p, ∃ (e : OpenPartialHomeomorph X.S ℂ)
    (E : ι → OpenPartialHomeomorph X.S ℂ),
    (P1soHolChart (withJ X k) e ∧ p ∈ e.source ∧ e p = 0 ∧ ball 0 1 ⊆ e.target ∧ e.source ⊆ V) ∧
    (∀ᶠ n in 𝒰, P1soHolChart (withJ X (kk n)) (E n) ∧ ball 0 1 ⊆ (E n).target ∧
      (E n).source ⊆ V) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) →
      Tendsto (fun n => (E n).symm (ζ n)) 𝒰 (𝓝 (e.symm z))) ∧
    ∀ z ∈ ball (0 : ℂ) 1, ∀ q : ι → X.S, Tendsto q 𝒰 (𝓝 (e.symm z)) →
      (∀ᶠ n in 𝒰, q n ∈ (E n).source) ∧ Tendsto (fun n => E n (q n)) 𝒰 (𝓝 z)

/-! ## 0. Charts onto the unit disc -/

/-- The chart `z / s`. -/
def scaleChart {M : Type} [TopologicalSpace M] (φ : OpenPartialHomeomorph M ℂ) (s : ℝ)
    (hs : (s : ℂ) ≠ 0) : OpenPartialHomeomorph M ℂ :=
  φ.trans (Homeomorph.mulLeft₀ (s : ℂ)⁻¹ (inv_ne_zero hs)).toOpenPartialHomeomorph

lemma scaleChart_symm {M : Type} [TopologicalSpace M] {φ : OpenPartialHomeomorph M ℂ} {s : ℝ}
    (hs : (s : ℂ) ≠ 0) (z : ℂ) : (scaleChart φ s hs).symm z = φ.symm (s * z) := by
  change φ.symm ((Homeomorph.mulLeft₀ (s : ℂ)⁻¹ (inv_ne_zero hs)).symm z) = _
  rw [Homeomorph.mulLeft₀_symm_apply, inv_inv]

lemma scaleChart_source {M : Type} [TopologicalSpace M] {φ : OpenPartialHomeomorph M ℂ} {s : ℝ}
    (hs : (s : ℂ) ≠ 0) : (scaleChart φ s hs).source = φ.source := by
  rw [scaleChart, OpenPartialHomeomorph.trans_source]; ext q; simp

lemma mem_scaleChart_target {M : Type} [TopologicalSpace M] {φ : OpenPartialHomeomorph M ℂ} {s : ℝ}
    (hs : (s : ℂ) ≠ 0) {z : ℂ} : z ∈ (scaleChart φ s hs).target ↔ (s : ℂ) * z ∈ φ.target := by
  constructor
  · intro hz
    have h1 := (scaleChart φ s hs).map_target hz
    rw [scaleChart_source, scaleChart_symm] at h1
    have h2 : (s : ℂ)⁻¹ * φ ((scaleChart φ s hs).symm z) = z := (scaleChart φ s hs).right_inv hz
    rw [scaleChart_symm] at h2
    rw [← (inv_mul_eq_iff_eq_mul₀ hs).1 h2]; exact φ.map_source h1
  · intro hz
    have h1 := (scaleChart φ s hs).map_source (x := φ.symm (s * z))
      (by rw [scaleChart_source]; exact φ.map_target hz)
    have h2 : scaleChart φ s hs (φ.symm (s * z)) = (s : ℂ)⁻¹ * φ (φ.symm (s * z)) := rfl
    rwa [h2, φ.right_inv hz, inv_mul_cancel_left₀ hs] at h1

lemma scaleChart_hol {Z : NodalSurface m} {φ : OpenPartialHomeomorph Z.S ℂ} {s : ℝ}
    (hs : (s : ℂ) ≠ 0) (hφ : P1soHolChart Z φ) : P1soHolChart Z (scaleChart φ s hs) where
  smooth q hq := by
    rw [scaleChart_source] at hq
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (s : ℂ)⁻¹ * z) (φ q) :=
      (contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt
    exact h1.comp q (hφ.smooth q hq)
  smooth_symm z hz := by
    rw [mem_scaleChart_target] at hz
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (s : ℂ) * z) z :=
      (contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt
    exact ((hφ.smooth_symm _ hz).comp z h1).congr_of_eventuallyEq
      (Eventually.of_forall fun w => scaleChart_symm hs w)
  holo q hq v := by
    rw [scaleChart_source] at hq
    have h1 : ∀ v, Z.areaMD (scaleChart φ s hs) q v = (s : ℂ)⁻¹ * Z.areaMD φ q v := fun v => by
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (s : ℂ)⁻¹ * z) (φ q)
          (((s : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) := by
        have h3 : HasFDerivAt (fun z : ℂ => (s : ℂ)⁻¹ * z)
            ((s : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) (φ q) := (hasFDerivAt_id _).const_mul _
        exact (h3.restrictScalars ℝ).hasMFDerivAt
      have h4 := (h2.comp q (hφ.mdiff hq).hasMFDerivAt).mfderiv
      exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) h4
    rw [h1, h1, hφ.holo q hq]; ring

/-- The chart `z / s` on the part `{|z| < s}` of the domain of the chart `z = φ`. -/
def discChart (φ : OpenPartialHomeomorph X.S ℂ) (s : ℝ) (hs : (s : ℂ) ≠ 0) :
    OpenPartialHomeomorph X.S ℂ :=
  scaleChart (φ.restrOpen (φ.source ∩ φ ⁻¹' ball 0 s) (φ.isOpen_inter_preimage isOpen_ball)) s hs

section DiscChart

variable {φ : OpenPartialHomeomorph X.S ℂ} {s : ℝ} (hs : (s : ℂ) ≠ 0)

@[simp] lemma discChart_apply (q : X.S) : discChart φ s hs q = (s : ℂ)⁻¹ * φ q := rfl

lemma discChart_symm (z : ℂ) : (discChart φ s hs).symm z = φ.symm (s * z) := scaleChart_symm hs z

lemma discChart_source : (discChart φ s hs).source = φ.source ∩ φ ⁻¹' ball 0 s := by
  rw [discChart, scaleChart_source, OpenPartialHomeomorph.restrOpen_source]
  ext q; simp

lemma discChart_target : (discChart φ s hs).target =
    {z | (s : ℂ) * z ∈ φ.target ∧ ‖(s : ℂ) * z‖ < s} := by
  ext z
  constructor
  · intro hz
    have h1 := (discChart φ s hs).map_target hz
    rw [discChart_source, discChart_symm] at h1
    have h2 := (discChart φ s hs).right_inv hz
    rw [discChart_symm, discChart_apply] at h2
    have h3 : φ (φ.symm (s * z)) = s * z := (inv_mul_eq_iff_eq_mul₀ hs).1 h2
    refine ⟨h3 ▸ φ.map_source h1.1, ?_⟩
    have := h1.2
    rwa [mem_preimage, h3, mem_ball_zero_iff] at this
  · rintro ⟨h1, h2⟩
    have h3 : φ.symm (s * z) ∈ (discChart φ s hs).source := by
      rw [discChart_source]
      exact ⟨φ.map_target h1, by rw [mem_preimage, φ.right_inv h1, mem_ball_zero_iff]; exact h2⟩
    have h4 := (discChart φ s hs).map_source h3
    rwa [discChart_apply, φ.right_inv h1, inv_mul_cancel_left₀ hs] at h4

lemma ball_subset_discChart_target (h0 : 0 < s) (h : ball 0 s ⊆ φ.target) :
    ball 0 1 ⊆ (discChart φ s hs).target := fun z hz => by
  have h1 : ‖(s : ℂ) * z‖ < s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact mul_lt_of_lt_one_right h0 (mem_ball_zero_iff.1 hz)
  rw [discChart_target]; exact ⟨h (mem_ball_zero_iff.2 h1), h1⟩

lemma discChart_hol {Z : NodalSurface m} {φ : OpenPartialHomeomorph Z.S ℂ}
    (hφ : P1soHolChart Z φ) : P1soHolChart Z (discChart φ s hs) :=
  scaleChart_hol hs (P1soHolChart_restrOpen hφ _)

end DiscChart

/-- Constant sequences converge. -/
theorem chartsConverge_const (k : AlmostComplexStructure E2 X.S) :
    ChartsConverge 𝒰 X k fun _ => k := by
  intro p _ V hV
  obtain ⟨φ, hφ, hp, h0⟩ := p1so_exists_holChart (withJ X k) p
  have h0t : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hp
  have hs0 : φ.symm 0 = p := by rw [← h0, φ.left_inv hp]
  have hV' : V ∈ 𝓝 (φ.symm 0) := by rw [hs0]; exact hV
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.1
    ((φ.open_target.eventually_mem h0t).and ((φ.continuousAt_symm h0t).eventually hV'))
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsz : ∀ z ∈ ball (0 : ℂ) 1, (s : ℂ) * z ∈ ball (0 : ℂ) s := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (mem_ball_zero_iff.1 hz)
  have hsV : (discChart φ s hsc).source ⊆ V := fun q hq => by
    rw [discChart_source] at hq
    have : φ.symm (φ q) ∈ V := (hsb _ hq.2).2
    rwa [φ.left_inv hq.1] at this
  have hst := ball_subset_discChart_target (φ := φ) hsc hs fun z hz => (hsb z hz).1
  refine ⟨discChart φ s hsc, fun _ => discChart φ s hsc,
    ⟨discChart_hol (Z := withJ X k) hsc hφ, ?_, by simp [h0], hst, hsV⟩,
    Eventually.of_forall fun _ => ⟨discChart_hol (Z := withJ X k) hsc hφ, hst, hsV⟩,
    fun z hz ζ hζ => ?_, fun z hz q hq => ?_⟩
  · rw [discChart_source]; exact ⟨hp, by rw [mem_preimage, h0]; exact mem_ball_self hs⟩
  · exact ((discChart φ s hsc).continuousAt_symm (hst hz)).tendsto.comp hζ
  · have h1 := (discChart φ s hsc).map_target (hst hz)
    refine ⟨hq.eventually ((discChart φ s hsc).open_source.mem_nhds h1), ?_⟩
    have := ((discChart φ s hsc).continuousAt h1).tendsto.comp hq
    rwa [(discChart φ s hsc).right_inv (hst hz)] at this

variable {𝒟 : SmallDiskStructure X}

/-! ## 1. Lifts -/

/-- A point of `S°` which is not nodal has a neighbourhood without identified points, for all gluing
parameters. -/
lemma exists_nbhd {c : PlumbingPar X} {p : X.S} (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ (∀ᶠ c' in 𝓝 c, V ⊆ 𝒟.dom c') ∧ (∀ q ∈ V, q ∉ nodalPts X) ∧
      ∀ c' : PlumbingPar X, V ⊆ 𝒟.dom c' → InjOn (𝒟.proj c') V := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (eventually_mem_dom hp hn)
  obtain ⟨B', hB', hBo, hpB⟩ := mem_nhds_iff.1 hB
  have hfin := (finite_nodalPts X).to_subtype
  set D : Set X.S := ⋃ x : {x : nodalPts X // p ∉ 𝒟.cdisk x 1}, 𝒟.cdisk x.1 1 with hD
  have hDc : IsClosed D := isClosed_iUnion_of_finite fun x => isClosed_cdisk x.1 le_rfl
  have hpD : p ∉ D := fun h => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 h; exact x.2 hx
  refine ⟨B' ∩ (Dᶜ ∩ (nodalPts X)ᶜ), ?_, ?_, ?_, fun q hq => hq.2.2, ?_⟩
  · exact inter_mem (hBo.mem_nhds hpB) (inter_mem (hDc.isOpen_compl.mem_nhds hpD)
      ((finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hn))
  · exact hBo.inter (hDc.isOpen_compl.inter (finite_nodalPts X).isClosed.isOpen_compl)
  · filter_upwards [hA] with c' hc' q hq using hAB (mk_mem_prod hc' (hB' hq.1))
  · intro c' hc' q hq q' hq' h
    refine ((proj_eq_iff (hc' hq) (hc' hq')).1 h).resolve_right ?_
    rintro ⟨x, hr⟩
    have key : ∀ y, ∀ r ∈ B' ∩ (Dᶜ ∩ (nodalPts X)ᶜ), r ∈ 𝒟.cdisk y 1 → p ∈ 𝒟.cdisk y 1 := by
      intro y r hr hry
      by_contra hcon
      exact hr.2.1 (mem_iUnion.2 ⟨⟨y, hcon⟩, hry⟩)
    exact partner_ne x (eq_of_mem (key _ q' hq' (disk_subset_cdisk _ _ hr.2.2.1))
      (key _ q hq (disk_subset_cdisk _ _ hr.2.1)))

lemma tendsto_at {c : PlumbingPar X} {cc : ι → PlumbingPar X} (hc : Tendsto cc 𝒰 (𝓝 c))
    (x : nodalPts X) : Tendsto (fun n => (cc n).at' x) 𝒰 (𝓝 (c.at' x)) :=
  ((PlumbingPar.continuous_at' x).tendsto c).comp hc

lemma tendsto_chart {q : ι → X.S} {p : X.S} (hq : Tendsto q 𝒰 (𝓝 p)) {x : nodalPts X}
    (hp : p ∈ (𝒟.chart x).source) :
    Tendsto (fun n => 𝒟.chart x (q n)) 𝒰 (𝓝 (𝒟.chart x p)) :=
  ((𝒟.chart x).continuousAt hp).tendsto.comp hq

lemma tendsto_pt {ζ : ι → ℂ} {z : ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 z)) {x : nodalPts X} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun n => 𝒟.pt x (ζ n)) 𝒰 (𝓝 (𝒟.pt x z)) :=
  ((𝒟.chart x).continuousAt_symm (𝒟.mem_target hz)).tendsto.comp hζ

/-- The second lifts converge, too. -/
lemma tendsto_trans {c : PlumbingPar X} {cc : ι → PlumbingPar X} (hc : Tendsto cc 𝒰 (𝓝 c))
    {x : nodalPts X} {p p' : X.S} (h : 𝒟.RelAt c x p p') {q : ι → X.S}
    (hq : Tendsto q 𝒰 (𝓝 p)) : (∀ᶠ n in 𝒰, 𝒟.RelAt (cc n) x (q n) (𝒟.trans (cc n) x (q n))) ∧
      Tendsto (fun n => 𝒟.trans (cc n) x (q n)) 𝒰 (𝓝 p') := by
  have h1 := tendsto_at hc x
  have h2 := tendsto_chart (𝒟 := 𝒟) hq h.2.1.1
  constructor
  · filter_upwards [h1.eventually_ne h.1, hq.eventually ((𝒟.isOpen_disk x 1).mem_nhds h.2.1),
      h1.norm.eventually_lt h2.norm h.lt_norm] with n a b c' using relAt_trans a b c'
  · rw [h.eq_trans]
    refine tendsto_pt (h1.div h2 h.chart_ne_zero) ?_
    rw [norm_div]; exact div_le_one_of_le₀ h.lt_norm.le (norm_nonneg _)

/-- **Points `t_n ∈ S_{c_n}` converge to a point of `S_c` which is not nodal.** -/
def GluedLim (𝒟 : SmallDiskStructure X) (𝒰 : Ultrafilter ι) (c : PlumbingPar X)
    (cc : ι → PlumbingPar X) (t : ∀ n, 𝒟.Glued (cc n)) (ζ : 𝒟.Glued c) : Prop :=
  ∃ p ∈ 𝒟.dom c, p ∉ nodalPts X ∧ 𝒟.proj c p = ζ ∧ ∃ q : ι → X.S, Tendsto q 𝒰 (𝓝 p) ∧
    ∀ᶠ n in 𝒰, t n = 𝒟.proj (cc n) (q n)

section Lim

variable {c : PlumbingPar X} {cc : ι → PlumbingPar X} (hc : Tendsto cc 𝒰 (𝓝 c))

include hc in
/-- The lift of the limit can be prescribed. -/
lemma GluedLim.exists_lift {t : ∀ n, 𝒟.Glued (cc n)} {p : X.S} (hp : p ∈ 𝒟.dom c)
    (h : GluedLim 𝒟 𝒰 c cc t (𝒟.proj c p)) : ∃ q : ι → X.S, Tendsto q 𝒰 (𝓝 p) ∧
      ∀ᶠ n in 𝒰, t n = 𝒟.proj (cc n) (q n) := by
  obtain ⟨p', hp', hn, he, q, hq, ht⟩ := h
  rcases (proj_eq_iff hp' hp).1 he with rfl | ⟨x, hr⟩
  · exact ⟨q, hq, ht⟩
  · obtain ⟨h1, h2⟩ := tendsto_trans hc hr hq
    refine ⟨_, h2, ?_⟩
    filter_upwards [ht, h1] with n a b using a.trans b.proj_eq

include hc in
lemma mem_dom_of_tendsto {q : ι → X.S} {p : X.S} (hq : Tendsto q 𝒰 (𝓝 p)) (hp : p ∈ 𝒟.dom c)
    (hn : p ∉ nodalPts X) : ∀ᶠ n in 𝒰, q n ∈ 𝒟.dom (cc n) :=
  (hc.prodMk_nhds hq).eventually (eventually_mem_dom hp hn)

include hc in
lemma gluedLim_unique {t : ∀ n, 𝒟.Glued (cc n)} {ζ ζ' : 𝒟.Glued c}
    (h : GluedLim 𝒟 𝒰 c cc t ζ) (h' : GluedLim 𝒟 𝒰 c cc t ζ') : ζ = ζ' := by
  obtain ⟨p, hp, hn, rfl, q, hq, ht⟩ := h
  obtain ⟨p', hp', hn', rfl, q', hq', ht'⟩ := h'
  have h1 : ∀ᶠ n in 𝒰, q n = q' n ∨ ∃ x, 𝒟.RelAt (cc n) x (q n) (q' n) := by
    filter_upwards [ht, ht', mem_dom_of_tendsto hc hq hp hn, mem_dom_of_tendsto hc hq' hp' hn']
      with n a b c d
    exact (proj_eq_iff c d).1 (a.symm.trans b)
  rcases Ultrafilter.eventually_or.1 h1 with h2 | h2
  · rw [tendsto_nhds_unique (hq.congr' h2) hq']
  · have := (finite_nodalPts X).to_subtype
    obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.1 h2
    -- the relation passes to the limit
    have a1 : p ∈ 𝒟.cdisk x 1 := (isClosed_cdisk x le_rfl).mem_of_tendsto hq
      (hx.mono fun n h => disk_subset_cdisk _ _ h.2.1)
    have a2 : p' ∈ 𝒟.cdisk (partner x) 1 := (isClosed_cdisk _ le_rfl).mem_of_tendsto hq'
      (hx.mono fun n h => disk_subset_cdisk _ _ h.2.2.1)
    have a3 : 𝒟.chart x p * 𝒟.chart (partner x) p' = c.at' x :=
      tendsto_nhds_unique ((tendsto_chart hq a1.1).mul (tendsto_chart hq' a2.1))
        ((tendsto_at hc x).congr' (hx.mono fun n h => h.2.2.2.symm))
    have b1 := ne_zero_of_notMem hn a1.1
    have b2 := ne_zero_of_notMem hn' a2.1
    have h0 : c.at' x ≠ 0 := a3 ▸ mul_ne_zero b1 b2
    have c1 := (mem_dom_iff a1).1 hp h0
    have c2 := (mem_dom_iff a2).1 hp' (by rwa [c.at_partner])
    rw [← a3, norm_mul] at c1
    rw [c.at_partner, ← a3, norm_mul] at c2
    have d1 := norm_pos_iff.2 b1
    have d2 := norm_pos_iff.2 b2
    refine RelAt.proj_eq (x := x) ⟨h0, ⟨a1.1, ?_⟩, ⟨a2.1, ?_⟩, a3⟩
    · by_contra hcon; nlinarith
    · by_contra hcon; nlinarith

/-- A nodal point of `S_c` in terms of `S`. -/
lemma proj_notMem_nodalPts {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k) {p : X.S}
    (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) : 𝒟.proj c p ∉ nodalPts (𝒟.glueC c k hk) := fun h => by
  obtain ⟨y, h0, h1⟩ := (mem_nodalPts_glueC hk).1 h
  exact hn ((proj_nodal_eq_iff h0 hp).1 h1 ▸ y.2)

lemma pt_mem_dom_of_unglued {x : nodalPts X} (h0 : c.at' x = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    𝒟.pt x z ∈ 𝒟.dom c :=
  (away_spec h0 (cdisk_subset_away _ (pt_mem_cdisk hz hz))).1

end Lim

/-! ## 2. The coordinates of the necks -/

section Neck

variable {c : PlumbingPar X}

lemma annulusChart_symm (x : nodalPts X) (z : ℂ) :
    (𝒟.annulusChart c x).symm z = 𝒟.proj c (𝒟.pt x z) := rfl

lemma disk_subset_dom {x : nodalPts X} (h0 : c.at' x = 0) : 𝒟.disk x 1 ⊆ 𝒟.dom c := fun _ hp =>
  (away_spec h0 (cdisk_subset_away _ (disk_subset_cdisk _ _ hp))).1

lemma mem_annulusChart_target (x : nodalPts X) (z : ℂ) :
    z ∈ (𝒟.annulusChart c x).target ↔ ‖z‖ < 1 ∧ (c.at' x = 0 ∨ ‖c.at' x‖ < ‖z‖) := by
  by_cases h0 : c.at' x = 0
  · rw [annulusChart, pushChart_target, ← OpenPartialHomeomorph.image_source_eq_target,
      annulusS_source, inter_eq_right.2 (disk_subset_dom h0)]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp.2, Or.inl h0⟩
    · rintro ⟨hz, -⟩; exact ⟨𝒟.pt x z, pt_mem_disk hz.le hz, chart_pt hz.le⟩
  · rw [annulusChart_target h0]
    simp only [h0, false_or, mem_ofPred_eq]; exact and_comm

/-- A point of the neck has a lift in the disc. -/
lemma exists_lift_of_mem {x : nodalPts X} {t : 𝒟.Glued c} (h : t ∈ (𝒟.annulusChart c x).source) :
    ∃ p ∈ 𝒟.dom c, p ∈ 𝒟.disk x 1 ∧ 𝒟.proj c p = t ∧ 𝒟.annulusChart c x t = 𝒟.chart x p := by
  rw [annulusChart_source] at h
  obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨p, h1, h2, rfl, annulusChart_proj h1 h2⟩

lemma mem_annulusChart_source {x : nodalPts X} {p : X.S} (h1 : p ∈ 𝒟.dom c)
    (h2 : p ∈ 𝒟.disk x 1) : 𝒟.proj c p ∈ (𝒟.annulusChart c x).source := by
  rw [annulusChart_source]; exact mem_image_of_mem _ ⟨h1, h2⟩

lemma annulus_disjoint {x y : nodalPts X} {t : 𝒟.Glued c}
    (h : t ∈ (𝒟.annulusChart c x).source) (h' : t ∈ (𝒟.annulusChart c y).source) :
    y = x ∨ (y = partner x ∧ c.at' x ≠ 0) := by
  obtain ⟨p, h1, h2, rfl, -⟩ := exists_lift_of_mem h
  obtain ⟨p', h1', h2', h3, -⟩ := exists_lift_of_mem h'
  rcases (proj_eq_iff h1' h1).1 h3 with rfl | ⟨w, hr⟩
  · exact Or.inl (eq_of_mem (disk_subset_cdisk _ _ h2') (disk_subset_cdisk _ _ h2))
  · have e1 := eq_of_mem (disk_subset_cdisk _ _ hr.2.1) (disk_subset_cdisk _ _ h2')
    have e2 := eq_of_mem (disk_subset_cdisk _ _ hr.2.2.1) (disk_subset_cdisk _ _ h2)
    subst e1 e2
    exact Or.inr ⟨(partner_partner _).symm, by rw [c.at_partner]; exact hr.1⟩

lemma annulusChart_symm_partner {x : nodalPts X} (h0 : c.at' x ≠ 0) {z : ℂ}
    (h1 : ‖c.at' x‖ < ‖z‖) (h2 : ‖z‖ < 1) : (𝒟.annulusChart c x).symm z =
      (𝒟.annulusChart c (partner x)).symm (c.at' x / z) := by
  have hz : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  have h3 : ‖c.at' x / z‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hz)).2 h1
  exact (relAt_pt h0 h2 h3 (mul_div_cancel₀ _ hz)).proj_eq

lemma half_ne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num

variable (𝒟 c) in
/-- **The coordinate `2 z_x` of the half neck** `{2|c_x| < |z_x| < 1/2}` (`{|z_x| < 1/2}` for an unglued
pair). -/
def SmallDiskStructure.halfChart (x : nodalPts X) : OpenPartialHomeomorph (𝒟.Glued c) ℂ :=
  scaleChart ((𝒟.annulusChart c x).restrOpen
    ((𝒟.annulusChart c x).source ∩ (𝒟.annulusChart c x) ⁻¹'
      {z | ‖z‖ < 1 / 2 ∧ (c.at' x = 0 ∨ 2 * ‖c.at' x‖ < ‖z‖)})
    ((𝒟.annulusChart c x).isOpen_inter_preimage ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_const.union (isOpen_lt continuous_const continuous_norm))))) (1 / 2) half_ne

lemma halfChart_apply (x : nodalPts X) (t : 𝒟.Glued c) :
    𝒟.halfChart c x t = 2 * 𝒟.annulusChart c x t := by
  change ((1 / 2 : ℝ) : ℂ)⁻¹ * _ = _
  norm_num

lemma halfChart_symm (x : nodalPts X) (z : ℂ) :
    (𝒟.halfChart c x).symm z = 𝒟.proj c (𝒟.pt x (z / 2)) := by
  rw [SmallDiskStructure.halfChart, scaleChart_symm]
  change 𝒟.proj c (𝒟.pt x _) = _
  congr 2; push_cast; ring

lemma mem_halfChart_source {x : nodalPts X} {t : 𝒟.Glued c} : t ∈ (𝒟.halfChart c x).source ↔
    t ∈ (𝒟.annulusChart c x).source ∧ ‖𝒟.annulusChart c x t‖ < 1 / 2 ∧
      (c.at' x = 0 ∨ 2 * ‖c.at' x‖ < ‖𝒟.annulusChart c x t‖) := by
  rw [SmallDiskStructure.halfChart, scaleChart_source, OpenPartialHomeomorph.restrOpen_source]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma mem_halfChart_target (x : nodalPts X) (z : ℂ) : z ∈ (𝒟.halfChart c x).target ↔
    ‖z‖ < 1 ∧ (4 * c.at' x = 0 ∨ ‖4 * c.at' x‖ < ‖z‖) := by
  have e : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div]; norm_num
  have e4 : ‖4 * c.at' x‖ = 4 * ‖c.at' x‖ := by rw [norm_mul]; norm_num
  have e0 : 4 * c.at' x = 0 ↔ c.at' x = 0 := by simp
  rw [e4, e0]
  constructor
  · intro hz
    have h1 := mem_halfChart_source.1 ((𝒟.halfChart c x).map_target hz)
    have h2 := (𝒟.halfChart c x).right_inv hz
    rw [halfChart_apply] at h2
    have h3 : 𝒟.annulusChart c x ((𝒟.halfChart c x).symm z) = z / 2 := by
      rw [eq_div_iff two_ne_zero, mul_comm]; exact h2
    rw [h3, e] at h1
    exact ⟨by linarith [h1.2.1], h1.2.2.imp id fun h => by linarith⟩
  · rintro ⟨h1, h2⟩
    have h3 : z / 2 ∈ (𝒟.annulusChart c x).target := (mem_annulusChart_target x _).2
      ⟨by rw [e]; linarith, h2.imp id fun h => by rw [e]; linarith [norm_nonneg (c.at' x)]⟩
    have h4 := (𝒟.annulusChart c x).right_inv h3
    have h5 := (𝒟.halfChart c x).map_source (mem_halfChart_source.2
      ⟨(𝒟.annulusChart c x).map_target h3, by rw [h4, e]; linarith,
        h2.imp id fun h => by rw [h4, e]; linarith⟩)
    rwa [halfChart_apply, h4, mul_div_cancel₀ _ two_ne_zero] at h5

end Neck

/-! ## 3. The degenerating family -/

section Family

variable {c : PlumbingPar X} {cc : ι → PlumbingPar X} {k : AlmostComplexStructure E2 X.S}
  {kk : ι → AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)
  (hkk : ∀ n, 𝒟.AgreesOn (kk n))

lemma unglued_partner (ξ : nodalPts (𝒟.glueC c k hk)) :
    unglued hk (partner ξ) = partner (unglued hk ξ) := by
  have h0 := unglued_at hk ξ
  have h1 : s(ξ.1, (⟨𝒟.proj c (partner (unglued hk ξ)).1, (mem_nodalPts_glueC hk).2
      ⟨_, by rw [c.at_partner]; exact h0, rfl⟩⟩ : nodalPts (𝒟.glueC c k hk)).1) ∈
      (𝒟.glueC c k hk).nodes := ⟨unglued hk ξ, h0, by rw [proj_unglued]⟩
  have h2 := mem_nodes_iff.1 h1
  have h3 : 𝒟.proj c (unglued hk (partner ξ)).1 = 𝒟.proj c (partner (unglued hk ξ)).1 := by
    rw [proj_unglued, ← h2]
  exact Subtype.ext ((proj_nodal_eq_iff (unglued_at hk _) ((nodal_mem_dom_iff _).2
    (by rw [c.at_partner]; exact h0))).1 h3)

lemma exists_unglued_eq {x : nodalPts X} (h0 : c.at' x = 0) :
    ∃ ξ : nodalPts (𝒟.glueC c k hk), unglued hk ξ = x := by
  refine ⟨⟨𝒟.proj c x.1, (mem_nodalPts_glueC hk).2 ⟨x, h0, rfl⟩⟩, ?_⟩
  exact Subtype.ext ((proj_nodal_eq_iff (unglued_at hk _) ((nodal_mem_dom_iff _).2 h0)).1
    (proj_unglued hk _))

/-- The coordinate `z_x` on the open disc. -/
def openDiscChart (𝒟 : SmallDiskStructure X) (x : nodalPts X) : OpenPartialHomeomorph X.S ℂ :=
  (𝒟.chart x).restrOpen (𝒟.disk x 1) (𝒟.isOpen_disk x 1)

lemma openDiscChart_source (x : nodalPts X) : (openDiscChart 𝒟 x).source = 𝒟.disk x 1 := by
  rw [openDiscChart, OpenPartialHomeomorph.restrOpen_source]
  exact inter_eq_right.2 fun p hp => hp.1

lemma injOn_disk {x : nodalPts X} (h0 : c.at' x = 0) : InjOn (𝒟.proj c) (𝒟.disk x 1) :=
  (injOn_away h0).mono ((disk_subset_cdisk _ _).trans (cdisk_subset_away _))

/-- The coordinate `z_x` of the glued surface, on the open disc at an unglued nodal point. -/
def pushDisc (ξ : nodalPts (𝒟.glueC c k hk)) : OpenPartialHomeomorph (𝒟.Glued c) ℂ :=
  pushChart (openDiscChart 𝒟 (unglued hk ξ))
    (by rw [openDiscChart_source]; exact disk_subset_dom (unglued_at hk ξ))
    (by rw [openDiscChart_source]; exact injOn_disk (unglued_at hk ξ))

lemma half_disc_eq (ξ : nodalPts (𝒟.glueC c k hk)) (z : ℂ) :
    (scaleChart (pushDisc hk ξ) (1 / 2) half_ne).symm z =
      𝒟.proj c (𝒟.pt (unglued hk ξ) (z / 2)) := by
  rw [scaleChart_symm]
  change 𝒟.proj c (𝒟.pt _ _) = _
  congr 2; push_cast; ring

lemma half_disc_image (ξ : nodalPts (𝒟.glueC c k hk)) {ζ : 𝒟.Glued c}
    (h : ζ ∈ (scaleChart (pushDisc hk ξ) (1 / 2) half_ne).symm '' closedBall 0 1) :
    ∃ p ∈ 𝒟.cdisk (unglued hk ξ) 1, 𝒟.proj c p = ζ := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [half_disc_eq]
  have h1 : ‖z / 2‖ ≤ 1 := by
    rw [norm_div]
    have : ‖z‖ ≤ 1 := by simpa using hz
    norm_num; linarith
  exact ⟨_, pt_mem_cdisk h1 h1, rfl⟩

/-- **The discs `{|z_x| ≤ 1/2}` at the unglued nodal points**, with the coordinate `2 z_x`, as a small
disk structure of the glued surface.  It is defined for every structure `k` which agrees with `j` on
the closed discs `D_x`. -/
def halfDiscs : SmallDiskStructure (𝒟.glueC c k hk) where
  chart ξ := scaleChart (pushDisc hk ξ) (1 / 2) half_ne
  hol ξ := scaleChart_hol (Z := 𝒟.glueC c k hk) half_ne (pushChart_hol _ _ hk
    (holChart_withJ (P1soHolChart_restrOpen (𝒟.hol _) _) fun p hp => hk _ p (by
      have hp' : p ∈ (openDiscChart 𝒟 (unglued hk ξ)).source := hp
      rw [openDiscChart_source] at hp'
      exact disk_subset_cdisk _ _ hp')))
  mem ξ := by
    rw [scaleChart_source, pushDisc, pushChart_source, openDiscChart_source]
    exact ⟨_, 𝒟.self_mem_disk _ one_pos, proj_unglued hk ξ⟩
  zero ξ := by
    have h := pushChart_proj (𝒟 := 𝒟) (c := c) (φ := openDiscChart 𝒟 (unglued hk ξ))
      (by rw [openDiscChart_source]; exact disk_subset_dom (unglued_at hk ξ))
      (by rw [openDiscChart_source]; exact injOn_disk (unglued_at hk ξ))
      (p := (unglued hk ξ).1) (by rw [openDiscChart_source]; exact 𝒟.self_mem_disk _ one_pos)
    rw [proj_unglued hk ξ] at h
    have h2 : pushDisc hk ξ ξ.1 = 0 := h.trans (𝒟.zero _)
    change ((1 / 2 : ℝ) : ℂ)⁻¹ * pushDisc hk ξ ξ.1 = 0
    rw [h2, mul_zero]
  target ξ z hz := by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have h1 : ‖((1 / 2 : ℝ) : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real]; norm_num; linarith
    rw [mem_scaleChart_target, pushDisc, pushChart_target,
      ← OpenPartialHomeomorph.image_source_eq_target, openDiscChart_source]
    exact ⟨_, 𝒟.pt_mem_disk h1.le h1, 𝒟.chart_pt h1.le⟩
  disjoint ξ ξ' h := by
    rw [Set.disjoint_left]
    intro ζ h1 h2
    obtain ⟨p, hp, rfl⟩ := half_disc_image hk ξ h1
    obtain ⟨q, hq, hqp⟩ := half_disc_image hk ξ' h2
    have h1 := away_spec (unglued_at hk ξ) (cdisk_subset_away _ hp)
    have h2 := away_spec (unglued_at hk ξ') (cdisk_subset_away _ hq)
    have h3 : q = p := ((proj_eq_iff h2.1 h1.1).1 hqp).resolve_right fun ⟨y, h⟩ => h2.2 y p h
    exact h (unglued_injective hk (eq_of_mem hp (h3 ▸ hq)))
  marked ξ i hi := by
    obtain ⟨p, hp, hpi⟩ := half_disc_image hk ξ hi
    have h1 := away_spec (unglued_at hk ξ) (cdisk_subset_away _ hp)
    have h3 : p = X.marked i := ((proj_eq_iff h1.1 (marked_mem_dom i)).1 hpi).resolve_right
      fun ⟨y, h⟩ => h1.2 y _ h
    exact marked_not_mem _ i (h3 ▸ hp)

lemma halfDiscs_pt (ξ : nodalPts (𝒟.glueC c k hk)) (z : ℂ) :
    (halfDiscs hk).pt ξ z = 𝒟.proj c (𝒟.pt (unglued hk ξ) (z / 2)) := half_disc_eq hk ξ z

/-- **The glued surfaces `(S_{c_n}, k_n)` degenerate to `(S_c, k)`.** -/
theorem exists_gluedDegeneration (hc : Tendsto cc 𝒰 (𝓝 c)) (hK : ChartsConverge 𝒰 X k kk) :
    ∃ Φ : Degeneration 𝒰 (halfDiscs (c := c) hk) (fun n => 𝒟.glueC (cc n) (kk n) (hkk n)),
      (∀ t ζ, Φ.Lim t ζ ↔ GluedLim 𝒟 𝒰 c cc t ζ) ∧
      (∀ ξ n, Φ.c ξ n = 4 * (cc n).at' (unglued hk ξ)) ∧
      ∀ ξ n, Φ.W ξ n = 𝒟.halfChart (cc n) (unglued hk ξ) := by
  classical
  have hfin := (finite_nodalPts X).to_subtype
  -- the coordinates at the points which are not nodal
  have hcoord : ∀ ζ : 𝒟.Glued c, ∃ (e : OpenPartialHomeomorph (𝒟.Glued c) ℂ)
      (E : ∀ n, OpenPartialHomeomorph (𝒟.Glued (cc n)) ℂ), ζ ∉ nodalPts (𝒟.glueC c k hk) →
      (P1soHolChart (𝒟.glueC c k hk) e ∧ ζ ∈ e.source ∧ e ζ = 0 ∧ ball 0 1 ⊆ e.target) ∧
      (∀ᶠ n in 𝒰, P1soHolChart (𝒟.glueC (cc n) (kk n) (hkk n)) (E n) ∧ ball 0 1 ⊆ (E n).target) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w : ι → ℂ, Tendsto w 𝒰 (𝓝 z) →
        GluedLim 𝒟 𝒰 c cc (fun n => (E n).symm (w n)) (e.symm z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ t, GluedLim 𝒟 𝒰 c cc t (e.symm z) →
        (∀ᶠ n in 𝒰, t n ∈ (E n).source) ∧ Tendsto (fun n => E n (t n)) 𝒰 (𝓝 z) := by
    intro ζ
    by_cases hζ : ζ ∉ nodalPts (𝒟.glueC c k hk)
    swap
    · obtain ⟨e₀, -⟩ := p1so_exists_holChart (𝒟.glueC c k hk) ζ
      have h1 : ∀ n, Nonempty (OpenPartialHomeomorph (𝒟.Glued (cc n)) ℂ) := fun n =>
        have x₀ : (𝒟.glueC (cc n) (kk n) (hkk n)).S := Classical.arbitrary _
        ⟨(p1so_exists_holChart (𝒟.glueC (cc n) (kk n) (hkk n)) x₀).choose⟩
      exact ⟨e₀, fun n => (h1 n).some, fun h => absurd h hζ⟩
    obtain ⟨p, hp, rfl⟩ := lifts_nonempty ζ
    have hpN : p ∉ nodalPts X := fun h => hζ ((mem_nodalPts_glueC hk).2
      ⟨⟨p, h⟩, (nodal_mem_dom_iff ⟨p, h⟩).1 hp, rfl⟩)
    obtain ⟨V, hV, -, hVd, hVN, hVi⟩ := exists_nbhd hp hpN
    obtain ⟨e, E, ⟨e1, e2, e3, e4, e5⟩, hE, h1, h2⟩ := hK p hpN V hV
    have hVc : V ⊆ 𝒟.dom c := hVd.self_of_nhds
    have hEn : ∀ n, ∃ E' : OpenPartialHomeomorph (𝒟.Glued (cc n)) ℂ,
        ∀ (hd : (E n).source ⊆ 𝒟.dom (cc n)) (hi : InjOn (𝒟.proj (cc n)) (E n).source),
          E' = pushChart (E n) hd hi := fun n => by
      by_cases h : (E n).source ⊆ 𝒟.dom (cc n) ∧ InjOn (𝒟.proj (cc n)) (E n).source
      · exact ⟨pushChart (E n) h.1 h.2, fun _ _ => rfl⟩
      · have x₀ : (𝒟.glueC (cc n) (kk n) (hkk n)).S := Classical.arbitrary _
        exact ⟨(p1so_exists_holChart (𝒟.glueC (cc n) (kk n) (hkk n)) x₀).choose,
          fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
    choose E' hE' using hEn
    have hgood : ∀ᶠ n in 𝒰, ∃ (hd : (E n).source ⊆ 𝒟.dom (cc n))
        (hi : InjOn (𝒟.proj (cc n)) (E n).source), E' n = pushChart (E n) hd hi := by
      filter_upwards [hE, hc.eventually hVd] with n a b
      exact ⟨a.2.2.trans b, (hVi _ b).mono a.2.2, hE' n _ _⟩
    have hd := e5.trans hVc
    have hi := (hVi c hVc).mono e5
    refine ⟨pushChart e hd hi, E', fun _ => ⟨⟨pushChart_hol _ _ hk e1, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
    · rw [pushChart_source]; exact mem_image_of_mem _ e2
    · rw [pushChart_proj _ _ e2, e3]
    · rw [pushChart_target]; exact e4
    · filter_upwards [hgood, hE] with n ⟨a, b, he⟩ d
      rw [he, pushChart_target]
      exact ⟨pushChart_hol _ _ (hkk n) d.1, d.2.1⟩
    · intro z hz w hw
      have hzs := e.map_target (e4 hz)
      refine ⟨e.symm z, hd hzs, hVN _ (e5 hzs), rfl, _, h1 z hz w hw, ?_⟩
      filter_upwards [hgood] with n ⟨a, b, he⟩
      rw [he]; rfl
    · intro z hz t ht
      have hzs := e.map_target (e4 hz)
      obtain ⟨q, hq, htq⟩ := ht.exists_lift hc (hd hzs)
      obtain ⟨m1, m2⟩ := h2 z hz q hq
      have key : ∀ᶠ n in 𝒰, t n ∈ (E' n).source ∧ E' n (t n) = E n (q n) := by
        filter_upwards [hgood, htq, m1] with n ⟨a, b, he⟩ h3 h4
        rw [he, h3, pushChart_source, pushChart_proj _ _ h4]
        exact ⟨mem_image_of_mem _ h4, rfl⟩
      exact ⟨key.mono fun _ h => h.1, m2.congr' (key.mono fun _ h => h.2.symm)⟩
  choose e E hcoord using hcoord
  -- points with lifts near a nodal point which is not glued in the limit
  have hzero : ∀ ξ : nodalPts (𝒟.glueC c k hk),
      Tendsto (fun n => (cc n).at' (unglued hk ξ)) 𝒰 (𝓝 0) := fun ξ => by
    have := tendsto_at hc (unglued hk ξ)
    rwa [unglued_at hk ξ] at this
  -- points of the discs
  have hptlim : ∀ x : nodalPts X, c.at' x = 0 → ∀ z ≠ 0, ‖z‖ ≤ 1 → ∀ w : ι → ℂ,
      Tendsto w 𝒰 (𝓝 z) → GluedLim 𝒟 𝒰 c cc (fun n => 𝒟.proj (cc n) (𝒟.pt x (w n)))
        (𝒟.proj c (𝒟.pt x z)) := fun x h0 z hz hz1 w hw =>
    ⟨𝒟.pt x z, pt_mem_dom_of_unglued h0 hz1, pt_notMem hz hz1, rfl, _, tendsto_pt hw hz1,
      Eventually.of_forall fun _ => rfl⟩
  have hdich : ∀ t : ∀ n, 𝒟.Glued (cc n), (∃ q, GluedLim 𝒟 𝒰 c cc t q) ∨
      ∃ ξ : nodalPts (𝒟.glueC c k hk),
        (∀ᶠ n in 𝒰, t n ∈ (𝒟.annulusChart (cc n) (unglued hk ξ)).source) ∧
        Tendsto (fun n => 𝒟.annulusChart (cc n) (unglued hk ξ) (t n)) 𝒰 (𝓝 0) ∧
        Tendsto (fun n => (cc n).at' (unglued hk ξ) /
          𝒟.annulusChart (cc n) (unglued hk ξ) (t n)) 𝒰 (𝓝 0) := by
    intro t
    choose q hq using fun n => lifts_nonempty (𝒟 := 𝒟) (c := cc n) (t n)
    obtain ⟨p, -, hp⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (t := q) isCompact_univ
      (Eventually.of_forall fun _ => mem_univ _)
    by_cases hpd : p ∈ 𝒟.dom c ∧ p ∉ nodalPts X
    · exact Or.inl ⟨_, p, hpd.1, hpd.2, rfl, q, hp, Eventually.of_forall fun n => (hq n).2.symm⟩
    -- a disc in which `p` lies
    obtain ⟨x, hx1, hx2⟩ : ∃ x : nodalPts X, p ∈ 𝒟.disk x 1 ∧ ‖𝒟.chart x p‖ ≤ ‖c.at' x‖ := by
      by_cases hpN : p ∈ nodalPts X
      · exact ⟨⟨p, hpN⟩, 𝒟.self_mem_disk ⟨p, hpN⟩ one_pos, by
          rw [𝒟.zero ⟨p, hpN⟩, norm_zero]; exact norm_nonneg _⟩
      · have h1 : p ∉ 𝒟.dom c := fun h => hpd ⟨h, hpN⟩
        simp only [dom, mem_ofPred_eq, not_forall, not_not] at h1
        obtain ⟨x, -, hx⟩ := h1
        exact ⟨x, cdisk_subset_disk (c.norm_lt x) hx, hx.2⟩
    have hWlim := tendsto_chart (𝒟 := 𝒟) hp hx1.1
    have hqx : ∀ᶠ n in 𝒰, q n ∈ 𝒟.disk x 1 := hp.eventually ((𝒟.isOpen_disk x 1).mem_nhds hx1)
    have hlt : ∀ᶠ n in 𝒰, (cc n).at' x ≠ 0 → ‖(cc n).at' x‖ < ‖𝒟.chart x (q n)‖ := by
      filter_upwards [hqx] with n h1
      exact (mem_dom_iff (disk_subset_cdisk _ _ h1)).1 (hq n).1
    -- the coordinate of the second lift
    have hbd : ∀ᶠ n in 𝒰, (cc n).at' x / 𝒟.chart x (q n) ∈ closedBall (0 : ℂ) 1 := by
      filter_upwards [hlt] with n h1
      rw [mem_closedBall_zero_iff, norm_div]
      by_cases h0 : (cc n).at' x = 0
      · rw [h0, norm_zero, zero_div]; exact zero_le_one
      · exact div_le_one_of_le₀ (h1 h0).le (norm_nonneg _)
    obtain ⟨z', hz', hlim'⟩ := exists_tendsto_of_mem_compact (isCompact_closedBall (0 : ℂ) 1) hbd
    rw [mem_closedBall_zero_iff] at hz'
    by_cases h0' : z' = 0
    · -- escape
      subst h0'
      have hW0 : 𝒟.chart x p = 0 := by
        by_contra hne
        have h1 := (tendsto_at hc x).div hWlim hne
        have h2 := tendsto_nhds_unique h1 hlim'
        have h3 : c.at' x = 0 := (div_eq_zero_iff.1 h2).resolve_right hne
        rw [h3, norm_zero] at hx2
        exact hne (norm_le_zero_iff.1 hx2)
      have h0 : c.at' x = 0 := by
        by_contra hne
        have h1 : Tendsto (fun n => (cc n).at' x / 𝒟.chart x (q n) * 𝒟.chart x (q n)) 𝒰
            (𝓝 (0 * 𝒟.chart x p)) := hlim'.mul hWlim
        rw [zero_mul] at h1
        refine hne (tendsto_nhds_unique ((tendsto_at hc x).congr' ?_) h1)
        filter_upwards [hlt, (tendsto_at hc x).eventually_ne hne] with n h2 h3
        rw [div_mul_cancel₀ _ (norm_pos_iff.1 ((norm_nonneg _).trans_lt (h2 h3)))]
      obtain ⟨ξ, rfl⟩ := exists_unglued_eq (𝒟 := 𝒟) hk h0
      have key : ∀ᶠ n in 𝒰, t n ∈ (𝒟.annulusChart (cc n) (unglued hk ξ)).source ∧
          𝒟.annulusChart (cc n) (unglued hk ξ) (t n) = 𝒟.chart (unglued hk ξ) (q n) := by
        filter_upwards [hqx] with n h1
        rw [← (hq n).2]
        exact ⟨mem_annulusChart_source (hq n).1 h1, annulusChart_proj (hq n).1 h1⟩
      refine Or.inr ⟨ξ, key.mono fun _ h => h.1, ?_, ?_⟩
      · rw [hW0] at hWlim
        exact hWlim.congr' (key.mono fun _ h => h.2.symm)
      · exact hlim'.congr' (key.mono fun n h => by simp only [h.2])
    · -- the second lift converges to a point of `S°`
      left
      have hne : ∀ᶠ n in 𝒰, (cc n).at' x ≠ 0 := by
        filter_upwards [hlim'.eventually_ne h0'] with n h1 h2
        exact h1 (by simp only [h2, zero_div])
      have hdm : 𝒟.pt (partner x) z' ∈ 𝒟.dom c := by
        rw [mem_dom_iff (pt_mem_cdisk hz' hz'), chart_pt hz', c.at_partner]
        intro h0
        have h1 : c.at' x = z' * 𝒟.chart x p := by
          refine tendsto_nhds_unique ((tendsto_at hc x).congr' ?_) (hlim'.mul hWlim)
          filter_upwards [hlt, hne] with n h2 h3
          rw [div_mul_cancel₀ _ (norm_pos_iff.1 ((norm_nonneg _).trans_lt (h2 h3)))]
        have h2 : ‖c.at' x‖ = ‖z'‖ * ‖𝒟.chart x p‖ := by rw [h1, norm_mul]
        have h3 := norm_pos_iff.2 h0
        have h4 := norm_pos_iff.2 h0'
        have h5 := c.norm_lt x
        have h6 : ‖𝒟.chart x p‖ < 1 := hx1.2
        nlinarith
      refine ⟨_, 𝒟.pt (partner x) z', hdm, pt_notMem h0' hz', rfl, _,
        tendsto_pt (x := partner x) hlim' hz', ?_⟩
      filter_upwards [hqx, hlt, hne] with n h1 h2 h3
      rw [← (hq n).2]
      exact (relAt_trans h3 h1 (h2 h3)).proj_eq
  refine ⟨
    { Lim := GluedLim 𝒟 𝒰 c cc
      lim_congr := fun {t t' ζ} ⟨p, h1, h2, h3, q, h4, h5⟩ he =>
        ⟨p, h1, h2, h3, q, h4, by filter_upwards [h5, he] with n a b using b.symm.trans a⟩
      lim_unique := fun h h' => gluedLim_unique hc h h'
      lim_notMem := fun {t ζ} ⟨p, h1, h2, h3, _⟩ => h3 ▸ proj_notMem_nodalPts hk h1 h2
      coord := e
      coords := E
      coord_hol := fun ζ hζ => (hcoord ζ hζ).1
      coords_hol := fun ζ hζ => (hcoord ζ hζ).2.1
      lim_coords := fun ζ hζ => (hcoord ζ hζ).2.2.1
      coords_lim := fun ζ hζ => (hcoord ζ hζ).2.2.2
      c := fun ξ n => 4 * (cc n).at' (unglued hk ξ)
      W := fun ξ n => 𝒟.halfChart (cc n) (unglued hk ξ)
      c_partner := fun ξ n => by rw [unglued_partner, (cc n).at_partner]
      c_lim := fun ξ => by simpa using (hzero ξ).const_mul 4
      W_hol := fun ξ => Eventually.of_forall fun n => scaleChart_hol
        (Z := 𝒟.glueC (cc n) (kk n) (hkk n)) half_ne
        (P1soHolChart_restrOpen (annulusChart_hol (hkk n)) _)
      W_target := fun ξ => Eventually.of_forall fun n z => mem_halfChart_target _ z
      W_partner := fun ξ => Eventually.of_forall fun n h0 z h1 h2 => by
        have hz : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
        have h0' : (cc n).at' (unglued hk ξ) ≠ 0 := fun h => h0 (by rw [h, mul_zero])
        have e4 : ‖4 * (cc n).at' (unglued hk ξ)‖ = 4 * ‖(cc n).at' (unglued hk ξ)‖ := by
          rw [norm_mul]; norm_num
        have e2 : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div]; norm_num
        rw [unglued_partner, halfChart_symm, halfChart_symm]
        have := annulusChart_symm_partner (𝒟 := 𝒟) h0' (z := z / 2)
          (by rw [e2]; linarith [norm_nonneg ((cc n).at' (unglued hk ξ))]) (by rw [e2]; linarith)
        rw [annulusChart_symm, annulusChart_symm] at this
        rw [this]; congr 2; field_simp; ring
      W_disjoint := fun ξ η => Eventually.of_forall fun n t h h' => by
        rcases annulus_disjoint (mem_halfChart_source.1 h).1 (mem_halfChart_source.1 h').1 with
          h1 | ⟨h1, h2⟩
        · exact Or.inl (unglued_injective hk h1)
        · exact Or.inr ⟨unglued_injective hk (h1.trans (unglued_partner hk ξ).symm),
            mul_ne_zero (by norm_num) h2⟩
      W_nodes := ?_
      lim_W := fun ξ z hz hz1 w hw => ?_
      W_lim := ?_
      lim_or_esc := fun t => ?_
      not_lim_esc := ?_
      lim_marked := fun i => ⟨X.marked i, marked_mem_dom i, marked_not_mem_nodalPts i, rfl,
        fun _ => X.marked i, tendsto_const_nhds, Eventually.of_forall fun _ => rfl⟩ },
    fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · -- the nodal pairs
    have h1 : ∀ᶠ n in 𝒰, ∀ x : nodalPts X, c.at' x ≠ 0 → (cc n).at' x ≠ 0 :=
      eventually_all.2 fun x => by
        by_cases h0 : c.at' x = 0
        · exact Eventually.of_forall fun n h => absurd h0 h
        · exact ((tendsto_at hc x).eventually_ne h0).mono fun n h _ => h
    filter_upwards [h1] with n h1 p
    have e0 : ∀ x : nodalPts X, (𝒟.halfChart (cc n) x).symm 0 = 𝒟.proj (cc n) x.1 := fun x => by
      rw [halfChart_symm, zero_div]
      congr 1
      rw [← 𝒟.zero x]; exact pt_chart (𝒟.mem x)
    constructor
    · rintro ⟨x, h0, rfl⟩
      obtain ⟨ξ, rfl⟩ := exists_unglued_eq (𝒟 := 𝒟) (c := c) hk (x := x)
        (by by_contra h; exact h1 x h h0)
      exact ⟨ξ, by rw [h0, mul_zero], by rw [unglued_partner, e0, e0]⟩
    · rintro ⟨ξ, h0, rfl⟩
      exact ⟨unglued hk ξ, (mul_eq_zero.1 h0).resolve_left (by norm_num),
        by rw [unglued_partner, e0, e0]⟩
  · rw [halfDiscs_pt]
    simp only [halfChart_symm]
    refine hptlim _ (unglued_at hk ξ) (z / 2) (div_ne_zero hz two_ne_zero) ?_ _ (hw.div_const 2)
    rw [norm_div]; norm_num; linarith
  · intro ξ z hz hz1 t ht
    rw [halfDiscs_pt] at ht
    have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
    have e2 : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div]; norm_num
    have hz3 : ‖z / 2‖ < 1 / 2 := by rw [e2]; linarith
    have hz4 : ‖z / 2‖ < 1 := by linarith
    have hdm := pt_mem_dom_of_unglued (𝒟 := 𝒟) (unglued_at hk ξ) hz4.le
    obtain ⟨q, hq, htq⟩ := GluedLim.exists_lift hc hdm ht
    have h1 := mem_dom_of_tendsto hc hq hdm (pt_notMem hz2 hz4.le)
    have h2 := hq.eventually ((𝒟.isOpen_disk _ 1).mem_nhds (𝒟.pt_mem_disk hz4.le hz4))
    have key : ∀ᶠ n in 𝒰, t n ∈ (𝒟.annulusChart (cc n) (unglued hk ξ)).source ∧
        𝒟.annulusChart (cc n) (unglued hk ξ) (t n) = 𝒟.chart (unglued hk ξ) (q n) := by
      filter_upwards [htq, h1, h2] with n a b d
      rw [a]; exact ⟨mem_annulusChart_source b d, annulusChart_proj b d⟩
    have h3 := tendsto_chart (𝒟 := 𝒟) hq (𝒟.pt_mem_source hz4.le)
    rw [𝒟.chart_pt hz4.le] at h3
    have h4 := h3.congr' (key.mono fun _ h => h.2.symm)
    constructor
    · have h5 : Tendsto (fun n => 2 * ‖(cc n).at' (unglued hk ξ)‖) 𝒰 (𝓝 0) := by
        simpa using (hzero ξ).norm.const_mul 2
      filter_upwards [key, h4.norm.eventually_lt_const hz3,
        h5.eventually_lt h4.norm (norm_pos_iff.2 hz2)] with n a b d
      exact mem_halfChart_source.2 ⟨a.1, b, Or.inr d⟩
    · simp only [halfChart_apply]
      have h6 := h4.const_mul 2
      rwa [mul_div_cancel₀ _ two_ne_zero] at h6
  · refine (hdich t).imp id fun ⟨ξ, h1, h2, h3⟩ => ⟨ξ, ?_, ?_, ?_⟩
    · have h4 : ∀ᶠ n in 𝒰, ‖(cc n).at' (unglued hk ξ) /
          𝒟.annulusChart (cc n) (unglued hk ξ) (t n)‖ < 1 / 2 := by
        have := h3.norm; rw [norm_zero] at this
        exact this.eventually_lt_const (by norm_num)
      have h5 : ∀ᶠ n in 𝒰, ‖𝒟.annulusChart (cc n) (unglued hk ξ) (t n)‖ < 1 / 2 := by
        have := h2.norm; rw [norm_zero] at this
        exact this.eventually_lt_const (by norm_num)
      filter_upwards [h1, h4, h5] with n a b d
      refine mem_halfChart_source.2 ⟨a, d, ?_⟩
      have h6 := ((mem_annulusChart_target _ _).1 ((𝒟.annulusChart (cc n) _).map_source a)).2
      refine h6.imp id fun h => ?_
      rw [norm_div, div_lt_iff₀ ((norm_nonneg _).trans_lt h)] at b
      linarith
    · simp only [halfChart_apply]; simpa using h2.const_mul 2
    · simp only [halfChart_apply]
      have h4 := h3.const_mul 2
      rw [mul_zero] at h4
      refine h4.congr fun n => ?_
      rw [mul_div_mul_comm, mul_div_assoc']; norm_num; ring
  · rintro t ζ ξ ⟨p, hp, hpN, -, q, hq, htq⟩ ⟨g1, g2, g2'⟩
    have h1 := g1.mono fun n h => (mem_halfChart_source.1 h).1
    have h2 : Tendsto (fun n => 𝒟.annulusChart (cc n) (unglued hk ξ) (t n)) 𝒰 (𝓝 0) := by
      have := g2.const_mul (1 / 2)
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [halfChart_apply]; ring
    have h2' : Tendsto (fun n => (cc n).at' (unglued hk ξ) /
        𝒟.annulusChart (cc n) (unglued hk ξ) (t n)) 𝒰 (𝓝 0) := by
      have := g2'.const_mul (1 / 2)
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [halfChart_apply, mul_div_mul_comm, mul_div_assoc']; norm_num; ring
    have hq' : ∀ᶠ n in 𝒰, ∃ q', q' ∈ 𝒟.dom (cc n) ∧ q' ∈ 𝒟.disk (unglued hk ξ) 1 ∧
        𝒟.proj (cc n) q' = t n ∧ 𝒟.annulusChart (cc n) (unglued hk ξ) (t n) =
          𝒟.chart (unglued hk ξ) q' := h1.mono fun n h => by
      obtain ⟨p, a, b, d, e⟩ := exists_lift_of_mem h; exact ⟨p, a, b, d, e⟩
    have := nonempty_nodalSurface X
    obtain ⟨q', hq'⟩ := hq'.choice
    have h3 : Tendsto (fun n => 𝒟.chart (unglued hk ξ) (q' n)) 𝒰 (𝓝 0) :=
      h2.congr' (hq'.mono fun n h => h.2.2.2)
    have hx0 : ∀ x : nodalPts X, 𝒟.pt x 0 = x.1 := fun x => by
      rw [← 𝒟.zero x]; exact pt_chart (𝒟.mem x)
    have h4 : ∀ᶠ n in 𝒰, q' n = q n ∨ ∃ x, 𝒟.RelAt (cc n) x (q' n) (q n) := by
      filter_upwards [hq', htq, mem_dom_of_tendsto hc hq hp hpN] with n a b d
      exact (proj_eq_iff a.1 d).1 (a.2.2.1.trans b)
    rcases Ultrafilter.eventually_or.1 h4 with h5 | h5
    · have h6 : Tendsto q 𝒰 (𝓝 (𝒟.pt (unglued hk ξ) 0)) := by
        refine (tendsto_pt h3 (by simp)).congr' ?_
        filter_upwards [h5, hq'] with n a b
        rw [← a]; exact pt_chart b.2.1.1
      rw [hx0] at h6
      exact hpN (tendsto_nhds_unique hq h6 ▸ (unglued hk ξ).2)
    · obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.1 h5
      have hxe : x = unglued hk ξ := by
        obtain ⟨n, a, b⟩ := (hx.and hq').exists
        exact eq_of_mem (disk_subset_cdisk _ _ a.2.1) (disk_subset_cdisk _ _ b.2.1)
      subst hxe
      -- `c_n / W → 0` is the coordinate of `q n` in the other disc
      have h6 : Tendsto q 𝒰 (𝓝 (𝒟.pt (partner (unglued hk ξ)) 0)) := by
        refine (tendsto_pt h2' (by simp)).congr' ?_
        filter_upwards [hx, hq'] with n a b
        rw [b.2.2.2]; exact a.eq_trans.symm
      rw [hx0] at h6
      exact hpN (tendsto_nhds_unique hq h6 ▸ (partner (unglued hk ξ)).2)

end Family

end GWMemoir.General
