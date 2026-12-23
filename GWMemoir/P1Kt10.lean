import GWMemoir.P1Kt9

/-!
# Forms of class `(r, δ)`: isomorphisms, and the representatives in the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7), §3.1 (pp. 66–67).

* **`P1ktForm.pull`**, `p1kt_form_iso`: `ξ ↦ ξ ∘ Tf` preserves the forms of class `(r, δ)`;
* `P1ktFB A r δ ξ`: the representatives of the form `ξ` in the atlas `A` lie in `H^{r,δ}(ℝ × S¹)`;
* **`p1kt_fb_iff`**: along a map of class `K ≥ r`, a form of class `(2, δ')` has representatives in
  `H^{r,δ}` if and only if it is of class `(r, δ)`;
* **`p1kt_flvl_iff`**: a tuple of blocks which represents `ξ` comes from level `k` of the block space
  if and only if the representatives of `ξ` lie in `H^{2+k,δ_k}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.AreaR

noncomputable section

namespace GWMemoir

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

/-! ## 1. Isomorphisms -/

section Iso

variable {r : ℕ} {m : ℕ} {X Y : NodalSurface m} {u : X.S → S2} {ξ : Form E2 X}

/-- **The class `H^r_loc` of a continuous form** in charts. -/
theorem p1ktw_formHloc_iff {x : X.S} (hu : ContinuousAt u x)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (formAt u x ξ) y) :
    X.IsFormHlocNear r u ξ x ↔ SobInvHloc r (formAt u x ξ) x := by
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  have hsy : ψ.symm (ψ x) = x := ψ.left_inv (mem_extChartAt_source x)
  have hcs : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) x).tendsto
    rwa [hsy] at this
  have hsrc : ∀ᶠ y in 𝓝 x, u y ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source :=
    hu.preimage_mem_nhds (extChartAt_source_mem_nhds (u x))
  have htg : ∀ᶠ v in 𝓝 (ψ x), v ∈ ψ.target :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  constructor
  · rintro ⟨ε, hε, -, hH⟩
    have hcc : ∀ᶠ v in 𝓝 (ψ x), ContinuousAt (formAt u x ξ ∘ ψ.symm) v := by
      filter_upwards [hcs.eventually hc, htg] with v h1 h2
      exact ContinuousAt.comp h1 (continuousAt_extChartAt_symm'' h2)
    have h2 : ∀ i : Fin 2, SobInvAt sobInv_LE2 r
        (fun v => (formAt u x ξ ∘ ψ.symm) v (EuclideanSpace.single i 1)) (ψ x) := fun i =>
      p1wi_of_memH' (hcc.mono fun v hv => hv.clm_apply continuousAt_const) hε fun ℓ => hH i ℓ
    have h3 := (gwIsoIR_sobInvAt_clm (h2 0)
      (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 0))).add
      (gwIsoIR_sobInvAt_clm (h2 1) (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 1)))
    refine h3.congr (Eventually.of_forall fun v => ContinuousLinearMap.ext fun w => ?_)
    conv_rhs => rw [← single_add_single_eq w, single_eq_smul 0 (w 0), single_eq_smul 1 (w 1),
      map_add, map_smul, map_smul]
    rfl
  · intro h
    have hpl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
        X.place x ε p ∈ ψ.target ∧ u (ψ.symm (X.place x ε p)) ∈
          (extChartAt 𝓘(ℝ, E2) (u x)).source := by
      obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 (htg.and (hcs.eventually hsrc))
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r / 4 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [this, self_mem_nhdsWithin] with ε hε hε0 p hp
      have hε0 : 0 < ε := hε0
      refine hrs ?_
      obtain ⟨h1, h2⟩ := sobInv_K_bdd (p := p) (show _ ≤ (1 / 8 : ℝ) from hp.le)
      rw [dist_eq_norm]
      change ‖ψ x + ε • (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2)) -
        ψ x‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have h3 : ‖(EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)‖ ≤
          |p.1| + |p.2 - 1/2| := by
        refine (norm_add_le _ _).trans ?_
        simp
      nlinarith [norm_nonneg
        (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)]
    obtain ⟨ε, ⟨hg, hpl⟩, hε⟩ := ((h.2.and hpl).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, hpl, fun i ℓ =>
      (hg (ℓ.comp (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single i 1)))).memH⟩

variable (f : X.Iso Y) {v : Y.S → S2} {ζ : Form E2 Y}

/-- **The class `H^r_loc` of the pull-back.** -/
theorem p1ktw_formHloc_iso (hr : 2 ≤ r) {x : X.S} (h : SobInvHloc r (formAt v (f.φ x) ζ) (f.φ x)) :
    SobInvHloc r (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x := by
  have P := p1wi_par_chartG x
  have P' : P1WiPar (fun a => f.φ ((extChartAt 𝓘(ℝ, E2) x).symm a))
      (fun y => extChartAt 𝓘(ℝ, E2) x (f.φ.symm y)) (extChartAt 𝓘(ℝ, E2) x x) := by
    have hc : Tendsto f.φ.symm (𝓝 (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x))))
        (𝓝 ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x))) := by
      have := f.φ.symm.continuous.tendsto
        (f.φ ((extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x)))
      rwa [f.φ.symm_apply_apply] at this
    refine ⟨P.smooth.mono fun a ha => f.φ.contMDiff.contMDiffAt.comp a ha,
      (hc.eventually P.smooth_inv).mono fun y hy => hy.comp y f.φ.symm.contMDiff.contMDiffAt,
      P.left.mono fun a ha => ?_, (hc.eventually P.right).mono fun y hy => ?_⟩
    · exact (congrArg (extChartAt 𝓘(ℝ, E2) x) (f.φ.symm_apply_apply _)).trans ha
    · exact (congrArg f.φ hy).trans (f.φ.apply_symm_apply y)
  have h1 := p1wi_fun_change (L := sobInv_LE2) (L' := sobInv_LE2) (p1wi_par_chartG (f.φ x)) P'
    (by rw [extChartAt_to_inv, extChartAt_to_inv]) (f := formAt v (f.φ x) ζ) h
  have _ : Fact (3 ≤ max 3 r) := ⟨le_max_left _ _⟩
  have _ : P1ktKr (max 3 r) r := ⟨hr, le_max_right _ _⟩
  have h2 : SobInvAt sobInv_LE2 (max 3 r) (fderiv ℝ (p1wiFc f x)) (extChartAt 𝓘(ℝ, E2) x x) :=
    p1wi_smooth ((p1wi_fc_smooth f x).mono fun a ha =>
      ha.2.2.fderiv_right (m := ∞) (n := ∞) (by simp))
  refine SobInvAt.congr (p1ktw_clm23 h1 h2) ((p1wi_fc_smooth f x).mono fun a ha => ?_)
  exact (p1wi_formAt_iso f ha.1 ha.2.1).symm

/-- **The pull-back `ξ ∘ Tf` of a form of class `(r, δ)`** is of class `(r, δ)`. -/
theorem P1ktForm.pull (hr : 2 ≤ r) (hv : Continuous v) {δ : ℝ} (h : P1ktForm r Y v δ ζ) :
    P1ktForm r X (v ∘ f.φ) δ (f.pullbackForm ζ) := by
  have hn : ∀ x ∉ X.nodalPts, f.φ x ∉ Y.nodalPts := fun x hx h => hx ((p1wi_nodal_iso f x).1 h)
  have hvf : Continuous (v ∘ f.φ) := hv.comp f.φ.continuous
  have hS : ∀ x ∉ X.nodalPts, SobInvHloc r (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x := by
    intro x hx
    refine p1ktw_formHloc_iso f hr ((p1ktw_formHloc_iff hv.continuousAt ?_).1 (h.reg _ (hn x hx)))
    refine p1wi_formAt_near hv ?_
    filter_upwards [Y.finite_nodalPts.isClosed.isOpen_compl.mem_nhds (hn x hx)] with y hy
    exact h.cont y hy
  have hcont : ∀ x ∉ X.nodalPts, ContinuousAt (formAt (v ∘ f.φ) x (f.pullbackForm ζ)) x :=
    fun x hx => (hS x hx).continuousAt
  refine ⟨fun x hx => f.pullbackForm_mem jStd (h.anti _ (hn x hx)), fun x hx => ?_, hcont,
    fun x hx => p1wi_formNear_iso f (h.node _ ((p1wi_nodal_iso f x).2 hx)), fun x hx => ?_⟩
  · refine (p1ktw_formHloc_iff hvf.continuousAt ?_).2 (hS x hx)
    refine p1wi_formAt_near hvf ?_
    filter_upwards [X.finite_nodalPts.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hcont y hy
  · change (ζ (f.φ x)).comp (f.T x) = 0
    rw [h.zero _ ((p1wi_nodal_iso f x).2 hx), ContinuousLinearMap.zero_comp]

/-- **The class of the forms is invariant under isomorphisms of stable maps.** -/
theorem p1kt_form_iso (hr : 2 ≤ r) {k : ℕ} {d δ : ℝ} {α α' : StableMap omS2 m k d} (g : α.Iso α')
    {ζ : Form E2 α.dom} : P1ktForm r α'.dom α'.u δ (g.symm.φ.pullbackForm ζ) ↔
      P1ktForm r α.dom α.u δ ζ := by
  have key : ∀ {α α' : StableMap omS2 m k d} (g : α.Iso α') {ζ : Form E2 α.dom},
      P1ktForm r α.dom α.u δ ζ → P1ktForm r α'.dom α'.u δ (g.symm.φ.pullbackForm ζ) := by
    intro α α' g ζ h
    have h1 := h.pull g.symm.φ hr α.continuous
    have h2 : α.u ∘ g.symm.φ.φ = α'.u := funext fun y => g.symm.comm y
    rwa [h2] at h1
  refine ⟨fun h => ?_, key g⟩
  have h1 := key g.symm h
  have e : g.symm.symm.φ.pullbackForm (g.symm.φ.pullbackForm ζ) = ζ := by
    rw [← NodalSurface.Iso.pullbackForm_trans]
    exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => g.φ.φ.symm_apply_apply x) ζ
  rwa [e] at h1

end Iso

/-! ## 2. The representatives of a form of class `(r, δ)` -/

section Rep

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]
variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)

section Disc

variable {u₀ : X.S → S2} {A : SectionAtlas (E := E2) X u₀} {ξ : Form E2 X}

include hC in
/-- **A form of class `r` near the points of the closed disc** `i` has representatives there. -/
theorem p1ktw_disc_rep {i : Fin A.nd} {w : ι} {z : S2} (hz : c w z = A.center i)
    (hs : ∀ p ∈ sobInv_K, u₀ (X.discPt (A.center i) (A.ε i) p) ∈
      (extChartAt 𝓘(ℝ, E2) (u₀ (A.center i))).source)
    (hu3 : ∀ p ∈ sobInv_K, P1ktwU K (u₀ ∘ c w) (p1wiDi z (A.ε i) p))
    (hξ : ∀ p ∈ sobInv_K, P1ktwF r (u₀ ∘ c w) (fun y => ξ (c w y)) (p1wiDi z (A.ε i) p))
    {σ : ℝ} (hσ : 0 ≤ σ) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    ∃ a : H r hσ, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A i d k ξ := by
  have hε := (A.ε_pos i).ne'
  set u : S2 → S2 := u₀ ∘ c w with hudef
  have hsrc : ∀ q ∈ sobInv_K, u (p1wiDi z (A.ε i) q) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source :=
    fun q hq => by
      have := hs q hq
      rw [← hz, hC.disc] at this
      exact this
  have hF0 : ∀ q, formDiscRep A i d k ξ q = discCut q * crd k
      (formAt (X := sphere3) u z (fun y => ξ (c w y)) (p1wiDi z (A.ε i) q)
        (EuclideanSpace.single d 1)) := fun q => by
    rw [formDiscRep, ← hz, hC.disc, (hC.cmp w).formAt]; rfl
  refine gwIsoIL_good sobInv_isCompact_K (fun q hq => ⟨mem_univ _, ?_⟩) (fun q hq => ?_)
    (fun p hp => ?_) hσ
  · obtain ⟨-, h2⟩ := sobInv_K_bdd hq
    rw [abs_le] at h2
    have h3 : (q.2 - 1 / 2) ^ 2 ≤ 1 / 8 := by
      have : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hq
      nlinarith [sq_nonneg q.1]
    constructor <;> nlinarith
  · rw [hF0, show discCut q = 0 from sobInv_χ_eq_zero hq, zero_mul]
  · obtain ⟨-, f2, -, f4⟩ := p1ktw_disc_fac hε (hu3 p hp) (hsrc p hp)
    have h1 := p1wi_disc_U hε (hξ p hp)
    have h2 := p1ktw_clm32 f2 (p1ktw_clm23 h1 f4)
    have h3 : SobInvAt saGL r (fun q => formAt (X := sphere3) u z (fun y => ξ (c w y))
        (p1wiDi z (A.ε i) q)) p := by
      refine h2.congr ?_
      have hc : ContinuousAt (fun q => (u (p1wiDi z (A.ε i) q) : E3)) p :=
        (p1wi_disc_U hε (hu3 p hp)).1
      have hc' : ContinuousAt (fun q => u (p1wiDi z (A.ε i) q)) p :=
        Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc
      filter_upwards [hc'.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (hsrc p hp))]
        with q hq
      exact (p1wi_formAt_hat (ξ := fun y => ξ (c w y)) (p1wi_disc_src q) hq).symm
    have h4 := gwIsoIR_sobInvAt_clm h3 ((p1wiCo E2 k).comp
      (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single d (1 : ℝ))))
    have h5 : SobInvAt saGL K discCut p :=
      p1wi_smooth (Eventually.of_forall fun _ => sobInv_contDiff_χ.contDiffAt)
    exact (p1ktw_mul h5 h4).congr (Eventually.of_forall fun q => (hF0 q).symm)

end Disc

/-- **The local class and the class at the end** give an element of `H^{r,δ}`. -/
theorem p1ktw_H_glue {F : ℝ × ℝ → ℝ} {s₀ δ : ℝ} (hc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → SobInvAt saGL r F p)
    (hp : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t)) (he : P1WiEnd r δ F) :
    P1WiH r δ fun p => β (p.1 - s₀) * F p := by
  have hδ := he.nonneg
  obtain ⟨s₁, -, -, h3⟩ := he
  set s := max s₁ (s₀ + 1) with hs
  have hs1 : s₁ ≤ s := le_max_left _ _
  have hs0 : s₀ + 1 ≤ s := le_max_right _ _
  have h4 := h3 s hs1 (ContinuousLinearMap.id ℝ ℝ)
  set G : ℝ × ℝ → ℝ := fun p => (β (p.1 - s₀) - β (p.1 - s)) * F p with hG
  have h5 : P1WiH r δ G := by
    have h6 := gwIsoIL_good_per (k := r) (F := G) (a := s₀) (b := s + 1) (fun a t n => ?_)
      (fun x hx => ?_) (fun z => ?_) hδ
    · exact ⟨hδ, h6⟩
    · simp only [hG]
      by_cases ha : s₀ ≤ a
      · have hper : Function.Periodic (fun t => F (a, t)) 1 := fun t => hp a t ha
        have h7 := hper.int_mul n t
        rw [mul_one] at h7
        have h7 : F (a, t + n) = F (a, t) := h7
        rw [h7]
      · push Not at ha
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul, zero_mul]
    · simp only [hG]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul]
      · rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
    · by_cases hz : s₀ ≤ z.1
      · exact ((hc z hz).smul (h := fun p : ℝ × ℝ => β (p.1 - s₀) - β (p.1 - s))
          (Eventually.of_forall fun p =>
            ((p1wi_beta_smooth s₀).sub (p1wi_beta_smooth s)).contDiffAt)).congr
          (Eventually.of_forall fun p => rfl)
      · push Not at hz
        refine (sobInvAt_const saGL (0 : ℝ) z).congr ?_
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hz)] with q hq
        have hq : q.1 < s₀ := hq
        simp only [hG]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul]
  refine (h5.add h4).congr' fun p => ?_
  simp only [hG, ContinuousLinearMap.id_apply]; ring

variable (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {A : SectionAtlas (E := E2) X u}

include hC hJ in
/-- The representative of a form of class `(r, δ)` in a neck. -/
theorem p1ktw_neck_rep (hB : P1ktwBase K c u) (hA : P1WiAtl A) {σ : ℝ} {ξ : Form E2 X}
    (hξ : P1ktwOn r c u σ ξ) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) :
    P1WiH r σ (formNeckRep A j k ξ) := by
  obtain ⟨w, z, hz⟩ := hC.surj (A.node j)
  obtain ⟨hψ, hzs, hz0, hd⟩ := p1wi_neck_data hC hJ hz
  set ψ := p1wiPs hC A j w with hψd
  have hnod : c w z ∈ X.nodalPts := by rw [hz]; exact A.node_nodal j
  have hEq : ∀ p : ℝ × ℝ, expPolar p ∈ ψ.target →
      u (c w (p1wiSg ψ p)) ∈ (extChartAt 𝓘(ℝ, E2) (u (A.node j))).source →
      crdL k (p1wiT1 (u (A.node j)) (u (c w (p1wiSg ψ p)))
        (p1wiRd ψ (u ∘ c w) (fun y => ξ (c w y)) p)) =
        crdL k (X.formInPolar u ξ (A.hol j) (A.node j) p) := fun p h1 h2 => by
    rw [p1wi_polar_T1 (hC.cmp w) hψ (A.node j) h1 h2]
  rw [hz] at hd
  refine p1ktw_H_glue (F := fun p => crdL k (X.formInPolar u ξ (A.hol j) (A.node j) p))
    (fun p hp => ?_) (fun s t hs => ?_) ?_
  · obtain ⟨h2, h3, h4⟩ := hd p hp
    have hn : c w (p1wiSg ψ p) ∉ X.nodalPts := by rw [h3]; exact hA.pol j p hp
    have h5 := p1wi_sg_class (f := fun y => (u (c w y) : E3)) hψ h2 (hB.reg w _ hn)
    have h6 := p1wi_sg_class hψ h2 (hξ.reg w _ hn).1
    have h7 : SobInvAt saGL r (p1wiRd ψ (u ∘ c w) fun y => ξ (c w y)) p :=
      p1ktw_bilin (ContinuousLinearMap.apply ℝ E3 (E := E3)) (p1wi_smooth (k := K)
        (p1wi_sg_smooth hψ h2).2) h6
    have h8 := p1ktw_bilin (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E2))
      (p1ktw_comp h5 (T := p1wiT1 (u (A.node j))) (p1wiT1_smooth h4)) h7
    refine (gwIsoIR_sobInvAt_clm h8 (crdL k)).congr ?_
    have hsc : ContinuousAt (fun q => u (c w (p1wiSg ψ q))) p :=
      (hB.cont.comp (hC.cmp w).oe.continuous).continuousAt.comp
        ((hψ.smooth_symm _ h2).continuousAt.comp
          p1wi_contDiff_expPolar.continuous.continuousAt)
    filter_upwards [p1wi_contDiff_expPolar.continuous.continuousAt.preimage_mem_nhds
      (ψ.open_target.mem_nhds h2), hsc.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds h4)] with q hq hq'
    exact hEq q hq hq'
  · obtain ⟨h2, h3, h4⟩ := hd (s, t) hs
    obtain ⟨h2', h3', h4'⟩ := hd (s, t + 1) hs
    rw [← hEq _ h2 h4, ← hEq _ h2' h4', p1wi_rd_per', (p1wi_sg_per ψ s t).1]
  · have h1 := hB.node w z hnod _ hψ hzs hz0
    have h2 := h1.comp (T := p1wiT1 (u (c w z))) (p1wiT1_smooth (mem_extChartAt_source _))
    refine ((h2.bilin (hξ.node w z hnod ψ hψ hzs hz0)
      (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E2))).clm (crdL k)).congr (s₁ := A.s0 j) fun p hp => ?_
    obtain ⟨h2, h3, h4⟩ := hd p hp
    rw [← hEq p h2 h4, ← hz]
    rfl

/-- **The representatives of `ξ` in the atlas `A` lie in `H^{r,δ}(ℝ × S¹)`.** -/
def P1ktFB {u : X.S → S2} (A : SectionAtlas (E := E2) X u) (r : ℕ) (δ : ℝ) (ξ : Form E2 X) : Prop :=
  (∀ i d k, P1WiH r δ (formDiscRep A i d k ξ)) ∧ ∀ j k, P1WiH r δ (formNeckRep A j k ξ)

include hC hJ in
/-- **From the form to the representatives.** -/
theorem p1kt_fb_of_on (hB : P1ktwBase K c u) (hA : P1WiAtl A) {σ : ℝ} (hσ : 0 ≤ σ) {ξ : Form E2 X}
    (hξ : P1ktwOn r c u σ ξ) : P1ktFB A r σ ξ := by
  refine ⟨fun i d k => ?_, fun j k => p1ktw_neck_rep hC hJ hB hA hξ j k⟩
  obtain ⟨w, z, hz⟩ := hC.surj (A.center i)
  have hn : ∀ p ∈ sobInv_K, c w (p1wiDi z (A.ε i) p) ∉ X.nodalPts := fun p hp => by
    rw [← hC.disc, hz]; exact hA.disc i p hp
  exact ⟨hσ, p1ktw_disc_rep hC hz (hA.src i) (fun p hp => hB.reg w _ (hn p hp))
    (fun p hp => (hξ.reg w _ (hn p hp)).1) hσ d k⟩

end Rep

/-! ## 3. From the representatives to the form -/

section FB

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]

/-- The reading in the charts at `z` and `v(z)` is continuous where the one in `ℝ³` is. -/
lemma p1kt_ch_cont {v : S2 → S2} (hv : Continuous v) {ζ : S2 → E2 →L[ℝ] E2} {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) (hs : v y ∈ (extChartAt 𝓘(ℝ, E2) (v z)).source)
    (h : ContinuousAt (p1wiHF v ζ) y) :
    ContinuousAt (p1wiCh v ζ z (v z)) (extChartAt 𝓘(ℝ, E2) z y) := by
  have e1 : ∀ᶠ q in 𝓝 y, q ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    (isOpen_extChartAt_source z).mem_nhds hy
  have e2 : ∀ᶠ q in 𝓝 y, v q ∈ (extChartAt 𝓘(ℝ, E2) (v z)).source :=
    hv.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds hs)
  have h1 : ContinuousAt (formAt (X := sphere3) v z ζ) y := by
    refine ContinuousAt.congr ?_ (e1.mp (e2.mono fun q hq hq' => (p1wi_formAt_hat hq' hq).symm))
    refine ContinuousAt.clm_comp ?_ (h.clm_comp ?_)
    · refine ContinuousAt.comp (g := p1wiT1 (v z)) (f := fun x => (v x : E3)) ?_
        (continuous_subtype_val.continuousAt.comp hv.continuousAt)
      exact (p1wiT1_smooth hs).self_of_nhds.continuousAt
    · exact (contDiff_p1wiT2 z).continuous.continuousAt.comp (continuousAt_extChartAt' hy)
  have hsc : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y) :=
    (contMDiff_s2_symm z).continuous.continuousAt
  have e : (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z y) = y :=
    (extChartAt 𝓘(ℝ, E2) z).left_inv hy
  exact ContinuousAt.comp (g := formAt (X := sphere3) v z ζ) (by rw [e]; exact h1) hsc

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℝ} {ξ : Form E2 X}

include hC in
/-- **The class of the form on the cores of the discs.** -/
theorem p1kt_fb_disc (hB : P1ktwBase K c u) (hA : P1WiAtl A) (hb : P1ktFB A r δ ξ)
    {i : Fin A.nd} {w : ι} {z : S2} (hz : c w z = A.center i) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16)
    (hc : ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) (p1wiDi z (A.ε i) p₁)) :
    P1ktwF r (u ∘ c w) (fun y => ξ (c w y)) (p1wiDi z (A.ε i) p₁) := by
  choose hδ a ha using hb.1 i
  have hδ0 : 0 ≤ δ := hδ 0 ⟨0, by simp⟩
  set v : S2 → S2 := u ∘ c w with hv
  set ζ : S2 → E2 →L[ℝ] E2 := fun y => ξ (c w y) with hζ
  set ε := A.ε i
  set z₀ := extChartAt 𝓘(ℝ, E2) z z
  set w₁ := sobInv_pl sobInv_LE2 z₀ ε p₁
  have hK : p₁ ∈ sobInv_K := by
    change p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 8; linarith
  have hsrc : v (p1wiDi z ε p₁) ∈ (extChartAt 𝓘(ℝ, E2) (v z)).source := by
    have := hA.src i p₁ hK
    rw [← hz, hC.disc] at this
    exact this
  have hn : c w (p1wiDi z ε p₁) ∉ X.nodalPts := by
    rw [← hC.disc, hz]; exact hA.disc i p₁ hK
  have hw₁ : extChartAt 𝓘(ℝ, E2) z (p1wiDi z ε p₁) = w₁ :=
    (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z _)
  have hcont := p1kt_ch_cont (hB.cont.comp (hC.cmp w).oe.continuous) (p1wi_disc_src p₁) hsrc hc
  rw [hw₁] at hcont
  have hk : ∀ d k, (H.val (a d k) : ℝ × ℝ → ℝ) =ᵐ[cyl] sobInv_cut sobInv_LE2
      (fun x => p1wiCh v ζ z (v z) x (EuclideanSpace.single d 1)) (crdL k) z₀ ε := fun d k =>
    (ha d k).trans (Eventually.of_forall fun q => by
      rw [formDiscRep, ← hz, hC.disc, (hC.cmp w).formAt]; rfl)
  have hAt : ∀ d : Fin 2, SobInvAt sobInv_LE2 r
      (fun x => p1wiCh v ζ z (v z) x (EuclideanSpace.single d 1)) w₁ := fun d => by
    refine saG_sobInvAt_of_cut (hcont.clm_apply continuousAt_const)
      (mul_pos (A.ε_pos i) (by norm_num)) fun ℓ => saG_recentre (ε := ε) ?_ hp₁
    exact saG_good_of_ae hδ0 _ ((saG_val_sum hδ0 Finset.univ
      (fun k => ℓ (Module.finBasis ℝ E2 k)) (a d) (hk d)).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  have h3 := (gwIsoIR_sobInvAt_clm (hAt 0)
    (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 0))).add
    (gwIsoIR_sobInvAt_clm (hAt 1) (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 1)))
  refine (p1ktw_form_chart (c := z) (q₀ := v z) (hB.reg w _ hn) (p1wi_disc_src p₁) hsrc ζ).2 ?_
  rw [hw₁]
  refine h3.congr (Eventually.of_forall fun x => ContinuousLinearMap.ext fun b => ?_)
  conv_rhs => rw [← single_add_single_eq b, single_eq_smul 0 (b 0), single_eq_smul 1 (b 1),
    map_add, map_smul, map_smul]
  rfl

/-- The value of the form in polar coordinates at the node `j`, in the chart of the target. -/
def p1ktG (A : SectionAtlas (E := E2) X u) (ξ : Form E2 X) (j : Fin A.nn) (w : ι) (p : ℝ × ℝ) : E2 :=
  p1wiT1 (u (A.node j)) (u (c w (p1wiSg (p1wiPs hC A j w) p)))
    (p1wiRd (p1wiPs hC A j w) (u ∘ c w) (fun y => ξ (c w y)) p)

include hJ in
lemma p1ktG_eq {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) {p : ℝ × ℝ}
    (hp : A.s0 j ≤ p.1) : X.formInPolar u ξ (A.hol j) (A.node j) p = p1ktG hC A ξ j w p ∧
      p1wiRd (p1wiPs hC A j w) (u ∘ c w) (fun y => ξ (c w y)) p = p1wiT2 (u (A.node j))
        (extChartAt 𝓘(ℝ, E2) (u (A.node j)) (u (c w (p1wiSg (p1wiPs hC A j w) p))))
          (p1ktG hC A ξ j w p) := by
  obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz
  rw [hz] at hd
  obtain ⟨h1, h2, h3⟩ := hd p hp
  have e := p1wi_polar_T1 (hC.cmp w) hψ (ξ := ξ) (A.node j) h1 h3
  exact ⟨e, by rw [p1wi_polar_T2 (hC.cmp w) hψ (A.node j) h1 h3, e]; rfl⟩

lemma p1ktG_per (j : Fin A.nn) (w : ι) (s t : ℝ) :
    p1ktG hC A ξ j w (s, t + 1) = p1ktG hC A ξ j w (s, t) := by
  simp only [p1ktG, p1wi_rd_per', (p1wi_sg_per _ s t).1]

include hJ in
lemma p1ktG_rep {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) (k) (p : ℝ × ℝ) :
    formNeckRep A j k ξ p = β (p.1 - A.s0 j) * crd k (p1ktG hC A ξ j w p) := by
  rw [formNeckRep]
  by_cases hp : A.s0 j ≤ p.1
  · rw [(p1ktG_eq hC hJ hz hp).1]
  · push Not at hp
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]

include hJ in
lemma p1ktG_cont (hu : Continuous u) (hA : P1WiAtl A) {j : Fin A.nn} {w : ι} {z : S2}
    (hz : c w z = A.node j) (hc : ∀ w z, c w z ∉ X.nodalPts →
      ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z) {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    ContinuousAt (p1ktG hC A ξ j w) p := by
  obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz
  rw [hz] at hd
  obtain ⟨h1, h2, h3⟩ := hd p hp
  have hn : c w (p1wiSg (p1wiPs hC A j w) p) ∉ X.nodalPts := by rw [h2]; exact hA.pol j p hp
  have h5 : ContinuousAt (p1wiSg (p1wiPs hC A j w)) p :=
    ((p1wiPs hC A j w).continuousAt_symm h1).comp p1wi_contDiff_expPolar.continuous.continuousAt
  have h6 : ContinuousAt (fun p => (u (c w (p1wiSg (p1wiPs hC A j w) p)) : E3)) p :=
    continuous_subtype_val.continuousAt.comp
      ((hu.comp (hC.cmp w).oe.continuous).continuousAt.comp h5)
  have h7 : ContinuousAt (p1wiT1 (u (A.node j))) (u (c w (p1wiSg (p1wiPs hC A j w) p)) : E3) :=
    (p1wiT1_smooth h3).self_of_nhds.continuousAt
  refine (ContinuousAt.comp (g := p1wiT1 (u (A.node j)))
    (f := fun p => (u (c w (p1wiSg (p1wiPs hC A j w) p)) : E3)) h7 h6).clm_apply ?_
  exact (ContinuousAt.comp (g := p1wiHF (u ∘ c w) fun y => ξ (c w y))
    (f := p1wiSg (p1wiPs hC A j w)) (hc w _ hn) h5).clm_apply
      (p1wi_sg_smooth hψ h1).2.self_of_nhds.continuousAt

include hJ in
/-- **The class of the form on the necks.** -/
theorem p1kt_fb_neck (hB : P1ktwBase K c u) (hA : P1WiAtl A) (hb : P1ktFB A r δ ξ)
    (ha : ∀ w z, c w z ∉ X.nodalPts →
      (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z)))
    (hc : ∀ w z, c w z ∉ X.nodalPts → ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z)
    {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) {p : ℝ × ℝ} (hp : A.s0 j + 1 ≤ p.1) :
    P1ktwF r (u ∘ c w) (fun y => ξ (c w y)) (p1wiSg (p1wiPs hC A j w) p) := by
  choose hδ a ha' using hb.2 j
  have hδ0 : 0 ≤ δ := hδ ⟨0, by simp⟩
  obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz
  rw [hz] at hd
  set ψ := p1wiPs hC A j w with hψd
  have hp0 : A.s0 j ≤ p.1 := by linarith
  obtain ⟨h2, h3, h4⟩ := hd p hp0
  have hper : ∀ s t (n : ℤ), p1ktG hC A ξ j w (s, t + n) = p1ktG hC A ξ j w (s, t) := fun s t n => by
    have hper : Function.Periodic (fun t => p1ktG hC A ξ j w (s, t)) 1 := fun t =>
      p1ktG_per hC j w s t
    have h7 := hper.int_mul n t
    rwa [mul_one] at h7
  have hG : SobInvAt saGL r (p1ktG hC A ξ j w) p := by
    refine saG_neck_sobInvAt (c := (0 : E2)) hp hper (p1ktG_cont hC hJ hB.cont hA hz hc hp0) hδ0
      (fun k => Neck.shH (-A.s0 j) 0 (a k)) fun k => ?_
    have h1 : (H.val (Neck.shH (-A.s0 j) 0 (a k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => (H.val (a k) : ℝ × ℝ → ℝ) (Neck.shT (-A.s0 j) 0 x) := Neck.val_shH _ _ _
    have h2 := (Neck.measurePreserving_shT (-A.s0 j) 0).quasiMeasurePreserving.ae_eq_comp (ha' k)
    refine h1.trans (h2.trans (Eventually.of_forall fun x => ?_))
    obtain ⟨n, hn⟩ := Neck.rot_int 0 x.2
    simp only [Function.comp, Neck.shT, p1ktG_rep hC hJ hz]
    rw [hn, hper, map_zero, sub_zero, sub_zero, sub_neg_eq_add, add_sub_cancel_right]
  have hn : ∀ q : ℝ × ℝ, A.s0 j ≤ q.1 → c w (p1wiSg ψ q) ∉ X.nodalPts := fun q hq => by
    rw [(hd q hq).2.1]; exact hA.pol j q hq
  have hU := p1wi_sg_class (f := fun y => (u (c w y) : E3)) hψ h2 (hB.reg w _ (hn p hp0))
  have hT2 : SobInvAt saGL K (fun q => p1wiT2 (u (A.node j)) (extChartAt 𝓘(ℝ, E2) (u (A.node j))
      (u (c w (p1wiSg ψ q))))) p :=
    (p1ktw_comp hU (T := fun e => p1wiT2 (u (A.node j)) (extChartAt 𝓘(ℝ, E2) (u (A.node j))
      (retr e))) ((p1wi_chart_retr h4).mono fun e he =>
        (contDiff_p1wiT2 _).contDiffAt.comp e he)).congr
      (Eventually.of_forall fun q => by simp only [retr_coe])
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, A.s0 j ≤ q.1 :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds (show A.s0 j < p.1 by linarith))).mono
      fun q hq => le_of_lt hq
  have hR : SobInvAt saGL r (p1wiRd ψ (u ∘ c w) fun y => ξ (c w y)) p :=
    (p1ktw_bilin (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E3)) hT2 hG).congr
      (hev.mono fun q hq => ((p1ktG_eq hC hJ hz hq).2).symm)
  have hAx := p1ktw_ax_class (y := p1wiSg ψ) (q := fun q => u (c w (p1wiSg ψ q)))
    (p1wi_ve_ne hψ h2) (p1wi_sg_smooth hψ h2).2 (p1wi_sg_smooth hψ h2).1 hU hR
  obtain ⟨ρ, P⟩ := p1wi_par_sg hψ h2
  have hF : SobInvAt saGL r ((p1wiHF (u ∘ c w) fun y => ξ (c w y)) ∘ p1wiSg ψ) p :=
    hAx.congr (hev.mono fun q hq => (p1wi_hat_of_rd' hψ (hd q hq).1 (ha w _ (hn q hq))).symm)
  exact p1wi_fun_change (L := saGL) (L' := sobInv_LE2) P (p1wi_par_chart _ _)
    (extChartAt_to_inv _).symm hF

include hJ in
/-- **The class of the form at the nodal points.** -/
theorem p1kt_fb_end (hB : P1ktwBase K c u) (hA : P1WiAtl A) (hb : P1ktFB A r δ ξ)
    (hc : ∀ w z, c w z ∉ X.nodalPts → ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z)
    {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) :
    P1WiEnd r δ (p1wiRd (p1wiPs hC A j w) (u ∘ c w) fun y => ξ (c w y)) := by
  have hδ0 : 0 ≤ δ := (hb.2 j ⟨0, by simp⟩).choose
  obtain ⟨hψ, hzs, hz0, -⟩ := p1wi_neck_data hC hJ hz
  have hG : P1WiEnd r δ (p1ktG hC A ξ j w) := by
    refine p1wi_end_of hδ0 (s₀ := A.s0 j) (fun p hp => p1ktG_cont hC hJ hB.cont hA hz hc hp)
      (fun s t _ => p1ktG_per hC j w s t) fun ℓ => ?_
    refine ((P1WiH.sum Finset.univ hδ0 fun k _ => (hb.2 j k).smul
      (ℓ (Module.finBasis ℝ E2 k))).congr' fun p => ?_).memH
    rw [saG_clm_expand ℓ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [p1ktG_rep hC hJ hz]
    ring
  have hnod : c w z ∈ X.nodalPts := by rw [hz]; exact A.node_nodal j
  have h1 := (hB.node w z hnod _ hψ hzs hz0).comp (T := fun e =>
      p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z)) (retr e)))
    ((p1wi_chart_retr (mem_extChartAt_source _)).mono fun e he =>
      (contDiff_p1wiT2 _).contDiffAt.comp e he)
  refine (h1.bilin hG (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E3))).congr (s₁ := A.s0 j) fun p hp => ?_
  rw [(p1ktG_eq hC hJ hz hp).2, ← hz]
  simp only [retr_coe]
  rfl

include hC hJ in
/-- **From the representatives to the form.** -/
theorem p1kt_on_of_fb (hB : P1ktwBase K c u) (hA : P1WiAtl A) (hb : P1ktFB A r δ ξ)
    (ha : ∀ w z, c w z ∉ X.nodalPts →
      (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z)))
    (hc : ∀ w z, c w z ∉ X.nodalPts → ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z) :
    P1ktwOn r c u δ ξ := by
  refine ⟨ha, fun w z hz => ⟨?_, hc w z hz⟩, fun w z hz ψ hψ hzs hz0 => ?_⟩
  · rcases A.cover (c w z) with ⟨i, p, hp, hx⟩ | ⟨j, hx | ⟨p, hp, hx⟩⟩
    · obtain ⟨w', z', hz'⟩ := hC.surj (A.center i)
      rw [← hz', hC.disc] at hx
      obtain ⟨h1, h2⟩ := hC.inj hx
      subst h1; subst h2
      exact p1kt_fb_disc hC hB hA hb hz' hp (hc w _ hz)
    · exact absurd (by rw [hx]; exact A.node_nodal j) hz
    · obtain ⟨w', z', hz'⟩ := hC.surj (A.node j)
      obtain ⟨-, -, -, hd⟩ := p1wi_neck_data hC hJ hz'
      rw [← (hd p (by linarith)).2.1] at hx
      obtain ⟨h1, h2⟩ := hC.inj hx
      subst h1; subst h2
      exact p1kt_fb_neck hC hJ hB hA hb ha hc hz' hp
  · obtain ⟨a, ha', hza⟩ := hz
    obtain ⟨j, hj⟩ := A.nodal_node a ha' _ hza
    obtain ⟨hψj, hzj, hzj0, hd⟩ := p1wi_neck_data hC hJ hj.symm
    exact p1ktw_node_change hψj hψ hzj hzs hzj0 hz0
      (hB.cont.comp (hC.cmp w).oe.continuous).continuousAt
      (hB.node w z ⟨a, ha', hza⟩ _ hψj hzj hzj0)
      ((p1wi_near_nodal hC w z).mono fun y hy => ha w y hy)
      (p1kt_fb_end hC hJ hB hA hb hc hj.symm)

include hC hJ in
/-- **The representatives of a form and its class.**  Let `u` be of class `K ≥ r`, and `ξ` a form of
class `(2, δ')` along `u`.  The representatives of `ξ` in the atlas `A` lie in `H^{r,δ}(ℝ × S¹)` if and
only if `ξ` is of class `(r, δ)`. -/
theorem p1kt_fb_iff (hB : P1ktwBase K c u) (hA : P1WiAtl A) (hδ : 0 ≤ δ) {δ' : ℝ}
    (hξ : P1WiOn c u δ' ξ) : P1ktFB A r δ ξ ↔ P1ktwOn r c u δ ξ :=
  ⟨fun h => p1kt_on_of_fb hC hJ hB hA h hξ.anti fun w z hz => (hξ.reg w z hz).2,
    p1kt_fb_of_on hC hJ hB hA hδ⟩

end FB

/-! ## 4. The levels of the block space -/

section Levels

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma p1kt_fdisc_toBase (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n)
    (e : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2)) :
    ((fibreBlocks A δ h0 hmono).toBase n w).1 e = (Neck.scCylOff 2 δ h0 hmono).toBase n (w.1 e) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2) => Neck.scCylOff 2 δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylOff 2 δ h0 hmono) n w
  have e2 := finPiScale_toBase (fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2) =>
    (Neck.scCylOff 2 δ h0 hmono).toScScale) n w.1
  change (((finPiSc _).prod (finPiSc _)).toBase n w).1 e = _
  rw [e1]
  exact congrFun e2 e

lemma p1kt_fneck_toBase (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n)
    (e : Fin A.nn × Fin (Module.finrank ℝ E2)) :
    ((fibreBlocks A δ h0 hmono).toBase n w).2 e = (Neck.scCylOff 2 δ h0 hmono).toBase n (w.2 e) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2) => Neck.scCylOff 2 δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylOff 2 δ h0 hmono) n w
  have e2 := finPiScale_toBase (fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) =>
    (Neck.scCylOff 2 δ h0 hmono).toScScale) n w.2
  change (((finPiSc _).prod (finPiSc _)).toBase n w).2 e = _
  rw [e1]
  exact congrFun e2 e

/-- An element of `H^{2,δ₀}` whose function lies in `H^{2+n,δ_n}` comes from level `n`. -/
lemma p1kt_cyl2_lift (n : ℕ) {a : (Neck.scCylOff 2 δ h0 hmono) 0} {f : ℝ × ℝ → ℝ}
    (ha : (H.val (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0) a : ℝ × ℝ → ℝ) =ᵐ[cyl] f)
    (h : P1WiH (2 + n) (δ n) f) :
    ∃ b : (Neck.scCylOff 2 δ h0 hmono) n, (Neck.scCylOff 2 δ h0 hmono).toBase n b = a := by
  obtain ⟨hδ, b, hb⟩ := h
  have h1 : H.val (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      ((Neck.scCylOff 2 δ h0 hmono).toBase n b) =
      H.val (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0) a :=
    (Neck.val_toBaseOff 2 δ h0 hmono n b).trans (Lp.ext (hb.trans ha.symm))
  exact ⟨b, Subtype.ext h1⟩

/-- **The levels of the block space of the fibre**: a tuple of blocks `v` which represents the form
`ξ` comes from level `n` if and only if all representatives of `ξ` lie in `H^{2+n,δ_n}(ℝ × S¹)`. -/
theorem p1kt_flvl_iff (n : ℕ) {ξ : Form E2 X} {v : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep ξ v) :
    v ∈ range ((fibreBlocks A δ h0 hmono).toBase n) ↔ P1ktFB A (2 + n) (δ n) ξ := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun i d k => ⟨Neck.δ_nonneg δ h0 hmono n, w.1 (i, d, k), ?_⟩,
      fun j k => ⟨Neck.δ_nonneg δ h0 hmono n, w.2 (j, k), ?_⟩⟩
    · have h1 := hr.1 i d k
      rw [fDiscBlock, p1kt_fdisc_toBase] at h1
      rwa [← Neck.val_toBaseOff 2 δ h0 hmono n (w.1 (i, d, k))]
    · have h1 := hr.2 j k
      rw [fNeckBlock, p1kt_fneck_toBase] at h1
      rwa [← Neck.val_toBaseOff 2 δ h0 hmono n (w.2 (j, k))]
  · intro h
    choose f hf using fun e : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E2) =>
      p1kt_cyl2_lift n (a := v.1 e) (hr.1 e.1 e.2.1 e.2.2) (h.1 e.1 e.2.1 e.2.2)
    choose g hg using fun e : Fin A.nn × Fin (Module.finrank ℝ E2) =>
      p1kt_cyl2_lift n (a := v.2 e) (hr.2 e.1 e.2) (h.2 e.1 e.2)
    refine ⟨(f, g), Prod.ext (funext fun e => ?_) (funext fun e => ?_)⟩
    · exact (p1kt_fdisc_toBase n _ e).trans (hf e)
    · exact (p1kt_fneck_toBase n _ e).trans (hg e)

end Levels


end GWMemoir
