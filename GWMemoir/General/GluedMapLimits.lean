import GWMemoir.General.GluedDegeneration
import GWMemoir.General.IsomorphismLimits
import GWMemoir.General.GluedMap

/-!
# Convergence of the glued maps `⊕_{a_n} f_n`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing `⊕_a`) and §3.1,
Propositions 3.3, 3.5 and Lemma 3.4, where the maps of the stable maps `α_{q_n}`, `q_n → q`, are
compared with the map of `α_q`.

Let `c_n → c` be plumbing parameters of a noded surface with small discs, and `f_n → f` maps
`S → Q`, in the sense that `f_n(q_n) → f(p)` if `q_n → p`.

* `tendsto_weight`, `eventually_radius_chart_le`: the weights of the gluing for `c_n → c`;
* **`tendsto_preGlue`**: `(⊕_{c_n} f_n)(q_n) → (⊕_c f)(p)` for `q_n → p`, `p` not nodal;
* `tendsto_preGlue_nodal`: the same at the nodal points at which `S_c` is not glued;
* **`mapsTend_gluedMap`**: the maps `⊕_{c_n} f_n : S_{c_n} → Q` converge to `⊕_c f : S_c → Q` in the
  sense of `MapsTend`, on the core and along the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X}
  {β : ℝ → ℝ} {ψ : nodalPts X → OpenPartialHomeomorph Q E}

/-! ## 1. The weights -/

lemma tendsto_radius {z : ℂ} (hz : z ≠ 0) {ζ : ι → ℂ} (h : Tendsto ζ 𝒰 (𝓝 z)) :
    Tendsto (fun n => radius (ζ n)) 𝒰 (𝓝 (radius z)) :=
  (contDiffAt_radius hz).continuousAt.tendsto.comp h

/-- `R(c_n) → ∞` for `c_n → 0`. -/
lemma eventually_lt_radius (R : ℝ) {c : ι → ℂ} (h : Tendsto c 𝒰 (𝓝 0)) :
    ∀ᶠ n in 𝒰, c n ≠ 0 → R < radius (c n) := by
  have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_lt_const
    (Real.exp_pos (-2 * Real.pi * R))
  filter_upwards [h1] with n hn h0 using (lt_radius_iff h0).2 hn

lemma tendsto_weight (hβ : IsCutoff β) {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) {cc ζ : ι → ℂ}
    (h : Tendsto cc 𝒰 (𝓝 c)) (h' : Tendsto ζ 𝒰 (𝓝 z)) :
    Tendsto (fun n => weight β (cc n) (ζ n)) 𝒰 (𝓝 (weight β c z)) :=
  (hβ.smooth.continuous.tendsto _).comp
    ((tendsto_radius hz h').sub ((tendsto_radius hc h).div_const 2))

/-- Convex combinations of two families with the same limit. -/
lemma tendsto_convex {w w' : ι → E} {e : E} {t : ι → ℝ} (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (h : Tendsto w 𝒰 (𝓝 e)) (h' : Tendsto w' 𝒰 (𝓝 e)) :
    Tendsto (fun n => t n • w n + (1 - t n) • w' n) 𝒰 (𝓝 e) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h h' ⊢
  have h1 := h.add h'
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  have e1 : t n • w n + (1 - t n) • w' n - e = t n • (w n - e) + (1 - t n) • (w' n - e) := by module
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht n).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht n).2
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(ht n).2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(ht n).1])

section Lim

variable {c : PlumbingPar X} {cc : ι → PlumbingPar X} (hc : Tendsto cc 𝒰 (𝓝 c))
  {f : X.S → Q} {ff : ι → X.S → Q}

include hc in
/-- Off the glued discs of `S_c` the formula of `⊕_{c_n} f_n` is that of `f_n`, near a point which is
not nodal. -/
lemma eventually_radius_chart_le (hl : LongNecks c) {p : X.S} (hn : p ∉ nodalPts X)
    (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) {q : ι → X.S} (hq : Tendsto q 𝒰 (𝓝 p)) :
    ∀ᶠ n in 𝒰, ∀ x, (cc n).at' x ≠ 0 → q n ∈ 𝒟.disk x 1 →
      radius (𝒟.chart x (q n)) ≤ radius ((cc n).at' x) / 2 - 1 := by
  have := (finite_nodalPts X).to_subtype
  refine eventually_all.2 fun x => ?_
  have h1 := tendsto_at hc x
  by_cases hp : p ∈ 𝒟.cdisk x 1
  · have hz := ne_zero_of_notMem hn hp.1
    have h2 := tendsto_radius hz (tendsto_chart hq hp.1)
    by_cases h0 : c.at' x = 0
    · rw [h0] at h1
      filter_upwards [eventually_lt_radius (2 * (radius (𝒟.chart x p) + 1) + 2) h1,
        h2.eventually_lt_const (lt_add_one _)] with n a b ha _
      have := a ha
      linarith
    · have h3 : radius (𝒟.chart x p) ≤ 0 := by
        have h4 : (1 : ℝ) ≤ ‖𝒟.chart x p‖ := by
          by_contra hcon; exact h x h0 ⟨hp.1, not_le.1 hcon⟩
        by_contra hcon
        have := (lt_radius_iff hz).1 (not_le.1 hcon)
        rw [mul_zero, Real.exp_zero] at this
        linarith
      have h4 := hl x h0
      have h5 : radius (𝒟.chart x p) < radius (c.at' x) / 2 - 1 := by linarith
      filter_upwards [h2.eventually_lt (((tendsto_radius h0 h1).div_const 2).sub_const 1) h5]
        with n a _ _ using a.le
  · filter_upwards [hq.eventually ((isClosed_cdisk x le_rfl).isOpen_compl.mem_nhds hp)] with n a _ b
    exact absurd (disk_subset_cdisk _ _ b) a

variable (hf : ∀ (q : ι → X.S) (p : X.S), Tendsto q 𝒰 (𝓝 p) →
  Tendsto (fun n => ff n (q n)) 𝒰 (𝓝 (f p)))

include hc hf in
/-- **`(⊕_{c_n} f_n)(q_n) → (⊕_c f)(p)`** for `q_n → p`, a point of `S°_c` which is not nodal. -/
theorem tendsto_preGlue (hβ : IsCutoff β) (hψ : ∀ n, 𝒟.GlueCharts ψ (ff n)) (hψ₀ : 𝒟.GlueCharts ψ f)
    (hl : LongNecks c) {p : X.S} (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) {q : ι → X.S}
    (hq : Tendsto q 𝒰 (𝓝 p)) :
    Tendsto (fun n => 𝒟.preGlue (cc n) β ψ (ff n) (q n)) 𝒰 (𝓝 (𝒟.preGlue c β ψ f p)) := by
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    have hr := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
    obtain ⟨h1, h2⟩ := tendsto_trans hc hr hq
    have hz := ne_zero_of_notMem hn hx.1
    have hw := tendsto_weight hβ h0 hz (tendsto_at hc x) (tendsto_chart hq hx.1)
    have hs1 : f p ∈ (ψ x).source := hψ₀.maps x p (disk_subset_cdisk _ _ hx)
    have hs2 : f (𝒟.trans c x p) ∈ (ψ x).source := by
      rw [← hψ₀.partner]; exact hψ₀.maps _ _ (disk_subset_cdisk _ _ hr.2.2.1)
    have e1 := ((ψ x).continuousAt hs1).tendsto.comp (hf q p hq)
    have e2 := ((ψ x).continuousAt hs2).tendsto.comp (hf _ _ h2)
    have e3 := (hw.smul e1).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hw |>.smul e2)
    have ht : ∀ e : E, e ∈ (ψ x).target := fun e => by rw [hψ₀.onto x]; trivial
    have e4 := ((ψ x).continuousAt_symm (ht _)).tendsto.comp e3
    rw [preGlue_of_mem h0 hx]
    refine e4.congr' ?_
    filter_upwards [h1] with n a
    rw [preGlue_of_mem a.1 a.2.1]; rfl
  · have h' : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1 := fun x h0 hx => h ⟨x, h0, hx⟩
    rw [preGlue_of_notMem h']
    refine (hf q p hq).congr' ?_
    filter_upwards [eventually_radius_chart_le (𝒟 := 𝒟) hc hl hn h' hq] with n a
    exact (preGlue_eq_self hβ (hψ n) a).symm

include hc hf in
/-- **At a nodal point `x` with `c_x = 0`**: `(⊕_{c_n} f_n)(q_n) → f(x)`, if `q_n → x` and the second
lifts converge to the other point of the pair. -/
theorem tendsto_preGlue_nodal (hβ : IsCutoff β) (hψ : ∀ n, 𝒟.GlueCharts ψ (ff n))
    (hψ₀ : 𝒟.GlueCharts ψ f) {x : nodalPts X} (hm : f (partner x).1 = f x.1)
    {q : ι → X.S} (hq : Tendsto q 𝒰 (𝓝 x.1))
    (hq' : Tendsto (fun n => 𝒟.trans (cc n) x (q n)) 𝒰 (𝓝 (partner x).1)) :
    Tendsto (fun n => 𝒟.preGlue (cc n) β ψ (ff n) (q n)) 𝒰 (𝓝 (f x.1)) := by
  have hs1 : f x.1 ∈ (ψ x).source := hψ₀.maps x _ (self_mem_cdisk x zero_le_one)
  have e1 := ((ψ x).continuousAt hs1).tendsto.comp (hf q _ hq)
  have e2 : Tendsto (fun n => ψ x (ff n (𝒟.trans (cc n) x (q n)))) 𝒰 (𝓝 (ψ x (f x.1))) :=
    ((ψ x).continuousAt hs1).tendsto.comp (hm ▸ hf _ _ hq')
  have ht : ∀ e : E, e ∈ (ψ x).target := fun e => by rw [hψ₀.onto x]; trivial
  have e3 := tendsto_convex (t := fun n => weight β ((cc n).at' x) (𝒟.chart x (q n)))
    (fun n => weight_mem hβ _ _) e1 e2
  have e4 := ((ψ x).continuousAt_symm (ht _)).tendsto.comp e3
  rw [(ψ x).left_inv hs1] at e4
  have hd : ∀ᶠ n in 𝒰, q n ∈ 𝒟.disk x 1 :=
    hq.eventually ((𝒟.isOpen_disk x 1).mem_nhds (self_mem_disk x one_pos))
  -- on the indices without gluing at `x` the value is that of `f_n`
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => em ((cc n).at' x = 0)) with h | h
  · refine (hf q _ hq).congr' ?_
    filter_upwards [h, hd] with n a b
    refine (preGlue_of_notMem fun y h0 hy => h0 ?_).symm
    rwa [eq_of_mem (disk_subset_cdisk _ _ hy) (disk_subset_cdisk _ _ b)]
  · refine e4.congr' ?_
    filter_upwards [h, hd] with n a b
    rw [preGlue_of_mem a b]; rfl

variable {k : AlmostComplexStructure E2 X.S} {kk : ι → AlmostComplexStructure E2 X.S}
  {hk : 𝒟.AgreesOn k} {hkk : ∀ n, 𝒟.AgreesOn (kk n)}

include hc hf in
/-- **The glued maps converge**: `⊕_{c_n} f_n → ⊕_c f` in `C⁰`, on the core and along the necks. -/
theorem mapsTend_gluedMap (hβ : IsCutoff β) (hψ : ∀ n, 𝒟.GlueCharts ψ (ff n))
    (hψ₀ : 𝒟.GlueCharts ψ f) (hl : LongNecks c) (hfc : Continuous f)
    (hm : ∀ x : nodalPts X, f (partner x).1 = f x.1)
    (Φ : Degeneration 𝒰 (halfDiscs (c := c) hk) (fun n => 𝒟.glueC (cc n) (kk n) (hkk n)))
    (h1 : ∀ t ζ, Φ.Lim t ζ ↔ GluedLim 𝒟 𝒰 c cc t ζ)
    (h2 : ∀ ξ n, Φ.c ξ n = 4 * (cc n).at' (unglued hk ξ))
    (h3 : ∀ ξ n, Φ.W ξ n = 𝒟.halfChart (cc n) (unglued hk ξ)) :
    MapsTend Φ (fun n => 𝒟.gluedMap (cc n) β ψ (ff n)) (𝒟.gluedMap c β ψ f) where
  cont := by
    have h := continuous_gluedMap_family (T := Unit) (H := fun _ => f) hβ (fun _ => hψ₀) hl
      (hfc.comp continuous_snd)
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z : 𝒟.Glued c => ((), z))
  lim t ζ ht := by
    obtain ⟨p, hp, hpn, rfl, q, hq, htq⟩ := (h1 t ζ).1 ht
    rw [gluedMap_proj hβ hψ₀ hp]
    refine (tendsto_preGlue hc hf hβ hψ hψ₀ hl hp hpn hq).congr' ?_
    filter_upwards [htq, mem_dom_of_tendsto hc hq hp hpn] with n a b
    rw [a, gluedMap_proj hβ (hψ n) b]
  esc t ξ ht := by
    obtain ⟨a1, a2, a3⟩ := ht
    simp only [h2, h3, halfChart_apply] at a1 a2 a3
    replace a1 := a1.mono fun n h => (mem_halfChart_source.1 h).1
    have a2 : Tendsto (fun n => 𝒟.annulusChart (cc n) (unglued hk ξ) (t n)) 𝒰 (𝓝 0) := by
      have h := a2.const_mul (1 / 2 : ℂ)
      rw [mul_zero] at h
      exact h.congr fun n => by ring
    have a3 : Tendsto (fun n => (cc n).at' (unglued hk ξ) /
        𝒟.annulusChart (cc n) (unglued hk ξ) (t n)) 𝒰 (𝓝 0) := by
      have h := a3.const_mul (1 / 2 : ℂ)
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      rw [mul_div_mul_comm]; ring
    set x := unglued hk ξ with hx
    have hq' : ∀ᶠ n in 𝒰, ∃ q', q' ∈ 𝒟.dom (cc n) ∧ q' ∈ 𝒟.disk x 1 ∧
        𝒟.proj (cc n) q' = t n ∧ 𝒟.annulusChart (cc n) x (t n) = 𝒟.chart x q' :=
      a1.mono fun n h => by
        obtain ⟨p, a, b, d, e⟩ := exists_lift_of_mem h; exact ⟨p, a, b, d, e⟩
    have := nonempty_nodalSurface X
    obtain ⟨q, hq⟩ := hq'.choice
    have hx0 : ∀ y : nodalPts X, 𝒟.pt y 0 = y.1 := fun y => by
      rw [← 𝒟.zero y]; exact pt_chart (𝒟.mem y)
    have b1 : Tendsto q 𝒰 (𝓝 x.1) := by
      rw [← hx0 x]
      refine (tendsto_pt (a2.congr' (hq.mono fun n h => h.2.2.2)) (by simp)).congr' ?_
      filter_upwards [hq] with n a using pt_chart a.2.1.1
    have b2 : Tendsto (fun n => 𝒟.trans (cc n) x (q n)) 𝒰 (𝓝 (partner x).1) := by
      rw [← hx0 (partner x)]
      refine (tendsto_pt a3 (by simp)).congr' ?_
      filter_upwards [hq] with n a
      rw [a.2.2.2]; rfl
    have h0 : c.at' x = 0 := unglued_at hk ξ
    have e : 𝒟.gluedMap c β ψ f ξ.1 = f x.1 := by
      have := gluedMap_nodal (𝒟 := 𝒟) hβ hψ₀ h0
      rw [← this]; congr 1
      exact (proj_unglued hk ξ).symm
    rw [e]
    refine (tendsto_preGlue_nodal hc hf hβ hψ hψ₀ (hm x) b1 b2).congr' ?_
    filter_upwards [hq] with n a
    rw [← a.2.2.1, gluedMap_proj hβ (hψ n) a.1]

end Lim

end GWMemoir.General
