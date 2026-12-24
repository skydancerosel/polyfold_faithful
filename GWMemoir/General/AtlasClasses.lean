import GWMemoir.General.LocalClasses
import GWMemoir.General.SectionClassRep

/-!
# The classes `H^{k,δ}` on the strip and on the half-cylinder, and `(0,1)`-forms read there

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and §3.1 (pp. 66–67).

* `discH_of_local`, `disc_local_of_H`, `neckH_of_local`, `neck_local_of_H`, `neck_end_of_H`: the
  cut-off of a function lies in `H^{k,δ}(ℝ × S¹)` if and only if the function is of class `H^k_loc`
  (and of class `(k, δ)` at the end).
* `hloc_iff_strip`, `hloc_iff_polar`: the local class read in `κ⁻¹(4(s + i(t-1/2)))` and in
  `κ⁻¹(e^{-2π(s+it)})`.
* `formReg_iff_strip`, `formReg_iff_polar`: the local class of an anti-linear form, read by its value
  on `∂_s` in these coordinates; `formCont_iff_strip`, `formCont_iff_polar`: its continuity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

/-! ## 1. Functions on the strip and on the half-cylinder -/

section Fun

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} {δ : ℝ} {G : ℝ × ℝ → V}

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

/-- A function of the local class on the closed disc gives an element of `H^{k,δ}`. -/
theorem discH_of_local (h : ∀ p ∈ closedDisc, SobInvAt saGL k G p) (hδ : 0 ≤ δ) (ℓ : V →L[ℝ] ℝ) :
    P1WiH k δ fun p => discCut p * ℓ (G p) := by
  refine ⟨hδ, gwIsoIL_good (k := k) isCompact_closedDisc closedDisc_sub
    (fun x hx => by simp only [discCut_eq_zero hx, zero_mul]) (fun p hp => ?_) hδ⟩
  exact (gwIsoIR_sobInvAt_clm (h p hp) ℓ).smul (h := discCut)
    (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)

/-- The value of the representative in the open disc. -/
theorem disc_rep_eq (hc : ContinuousOn G discD) {hδ : 0 ≤ δ} {ℓ : V →L[ℝ] ℝ} (a : H 2 hδ)
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * ℓ (G p)) {p : ℝ × ℝ}
    (hp : p ∈ discD) : gwIsoQ_repH a p = discCut p * ℓ (G p) := by
  refine gwIsoIL_eqOn_of_ae isOpen_discD
    (fun q hq => ⟨mem_univ _, (discD_sub hq).2.1, (discD_sub hq).2.2.le⟩) (gwIsoQ_repH_continuous a).continuousOn ?_
    ((gwIsoQ_repH_ae a).symm.trans ha) hp
  exact contDiff_discCut.continuous.continuousOn.mul (ℓ.continuous.comp_continuousOn hc)

/-- **Conversely**, a cut-off function in `H^{k,δ}` is of the local class in the open disc. -/
theorem disc_local_of_H (hk : 2 ≤ k) (hc : ContinuousOn G discD)
    (h : ∀ i, P1WiH k δ fun p => discCut p * p1wiCo V i (G p)) {p : ℝ × ℝ} (hp : p ∈ discD) :
    SobInvAt saGL k G p := by
  refine p1wi_of_coord fun i => ?_
  obtain ⟨hδ, a, ha⟩ := h i
  have e : H.val (inclH hδ hδ hk le_rfl a) = H.val a := valCLM_inclH hδ hδ hk le_rfl a
  have h1 := g2b_repH_class (inclH hδ hδ hk le_rfl a) a e.symm p
  have h2 : ∀ q ∈ discD, gwIsoQ_repH (inclH hδ hδ hk le_rfl a) q =
      discCut q * p1wiCo V i (G q) := fun q hq =>
    disc_rep_eq hc _ (by rw [e]; exact ha) hq
  have h3 : ∀ᶠ q in 𝓝 p, q ∈ discD := isOpen_discD.mem_nhds hp
  refine (h1.smul (h := fun q => (discCut q)⁻¹) (h3.mono fun q hq =>
    contDiff_discCut.contDiffAt.inv (discCut_pos hq).ne')).congr ?_
  filter_upwards [h3] with q hq
  rw [h2 q hq, smul_eq_mul, inv_mul_cancel_left₀ (discCut_pos hq).ne']

/-- A function of the local class for `s ≥ 0` and of the class at the end gives an element of
`H^{k,δ}`. -/
theorem neckH_of_local (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → SobInvAt saGL k G p)
    (hp : ∀ s t, 0 ≤ s → G (s, t + 1) = G (s, t)) (he : P1WiEnd k δ G) (ℓ : V →L[ℝ] ℝ) :
    P1WiH k δ fun p => β p.1 * ℓ (G p) := by
  have h1 := cylH_glue (F := fun p => ℓ (G p)) (s₀ := 0) (fun p hp0 => gwIsoIR_sobInvAt_clm (h p hp0) ℓ)
    (fun s t hs => by simp only [hp s t hs]) (he.clm ℓ)
  simpa only [sub_zero] using h1

lemma neck_cont (hc : ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt G p) (hb : ∀ p : ℝ × ℝ, p.1 = 0 →
    ContinuousAt G p) (ℓ : V →L[ℝ] ℝ) : Continuous fun p : ℝ × ℝ => β p.1 * ℓ (G p) := by
  have := p1wi_rd_cont (f := fun p => ℓ (G p)) (s₀ := 0) (s := 0) (fun p hp => ?_) le_rfl
  · simpa only [sub_zero] using this
  · rcases hp.lt_or_eq with h | h
    · exact ℓ.continuous.continuousAt.comp (hc p h)
    · exact ℓ.continuous.continuousAt.comp (hb p h.symm)

/-- **Conversely**, a cut-off periodic function in `H^{k,δ}` is of the local class for `s > 0`. -/
theorem neck_local_of_H (hc : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContinuousAt G p)
    (hp : ∀ s t, 0 ≤ s → G (s, t + 1) = G (s, t))
    (h : ∀ i, P1WiH k δ fun p => β p.1 * p1wiCo V i (G p)) {p : ℝ × ℝ} (hp0 : 0 < p.1) :
    SobInvAt saGL k G p := by
  refine p1wi_of_coord fun i => ?_
  have hper : ∀ s t, (fun p : ℝ × ℝ => β p.1 * p1wiCo V i (G p)) (s, t + 1) =
      (fun p : ℝ × ℝ => β p.1 * p1wiCo V i (G p)) (s, t) := fun s t => by
    have := p1wi_rd_per (s₀ := 0) (s := 0) hp le_rfl (p1wiCo V i) s t
    simpa only [sub_zero] using this
  have h1 := cylH_local (h i) (neck_cont (fun p hp => hc p hp.le) (fun p hp => hc p hp.ge) _)
    hper p
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds hp0)
  refine (h1.smul (h := fun q => (β q.1)⁻¹) (h3.mono fun q hq =>
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt.inv
      (Real.smoothTransition.pos_of_pos hq).ne')).congr ?_
  filter_upwards [h3] with q hq
  rw [smul_eq_mul, inv_mul_cancel_left₀ (Real.smoothTransition.pos_of_pos hq).ne']

/-- **Conversely**, a cut-off periodic function in `H^{k,δ}` is of the class at the end. -/
theorem neck_end_of_H (hc : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContinuousAt G p)
    (hp : ∀ s t, 0 ≤ s → G (s, t + 1) = G (s, t)) (hδ : 0 ≤ δ)
    (h : ∀ i, P1WiH k δ fun p => β p.1 * p1wiCo V i (G p)) : P1WiEnd k δ G := by
  refine ⟨1, fun p hp1 => hc p (by linarith), fun s t hs => hp s t (by linarith),
    fun s hs ℓ => ?_⟩
  refine (P1WiH.sum Finset.univ hδ fun i _ =>
    ((h i).cut s).smul (ℓ (Module.finBasis ℝ V i))).congr' fun p => ?_
  conv_rhs => rw [← p1wiCo_sum (G p)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := p1wi_beta_mul (a := 0) (b := s) (x := p.1) (by linarith) (p1wiCo V i (G p))
  rw [sub_zero] at h1
  rw [h1]; ring

end Fun

/-! ## 2. The local class in the coordinates of a disc and of a neck -/

section Param

variable {m : ℕ} {X : NodalSurface m} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ} {κ : OpenPartialHomeomorph X.S ℂ}

lemma hloc_iff_chart (hκ : P1soHolChart X κ) {z : ℂ} (hz : z ∈ κ.target) (f : X.S → V) :
    SobInvHloc k f (κ.symm z) ↔ SobInvAt sobInv_Lℂ k (fun z => f (κ.symm z)) z := by
  have := sobInvHloc_iff_chart (k := k) sobInv_Lℂ κ hκ.smooth hκ.smooth_symm (κ.map_target hz) f
  rwa [κ.right_inv hz] at this

lemma sobInvAt_strip {F : ℂ → V} {p : ℝ × ℝ} :
    SobInvAt sobInv_Lℂ k F (stripDisc p) ↔ SobInvAt saGL k (fun p => F (stripDisc p)) p := by
  constructor
  · intro h
    exact h.comp (ψ := stripDisc) (φ := discStrip) rfl (Eventually.of_forall fun q =>
      ⟨contDiff_stripDisc.contDiffAt, discStrip_stripDisc q,
        contDiff_discStrip.differentiable (by simp) _⟩)
  · intro h
    have h1 := h.comp (L₁ := sobInv_Lℂ) (ψ := discStrip) (φ := stripDisc) (w := stripDisc p)
      (discStrip_stripDisc p) (Eventually.of_forall fun q =>
      ⟨contDiff_discStrip.contDiffAt, stripDisc_discStrip q,
        contDiff_stripDisc.differentiable (by simp) _⟩)
    exact h1.congr (Eventually.of_forall fun z => by simp only [comp_apply, stripDisc_discStrip])

lemma sobInvAt_polar {F : ℂ → V} {p : ℝ × ℝ} :
    SobInvAt sobInv_Lℂ k F (expPolar p) ↔ SobInvAt saGL k (fun p => F (expPolar p)) p :=
  ⟨fun h => gwIsoIR_sobInvAt_expPolar h, fun h => saG_sobInvAt_expPolar h⟩

theorem hloc_iff_strip (hκ : P1soHolChart X κ) {p : ℝ × ℝ} (hp : stripDisc p ∈ κ.target)
    (f : X.S → V) : SobInvHloc k f (κ.symm (stripDisc p)) ↔
      SobInvAt saGL k (fun p => f (κ.symm (stripDisc p))) p :=
  (hloc_iff_chart hκ hp f).trans sobInvAt_strip

theorem hloc_iff_polar (hκ : P1soHolChart X κ) {p : ℝ × ℝ} (hp : expPolar p ∈ κ.target)
    (f : X.S → V) : SobInvHloc k f (κ.symm (expPolar p)) ↔
      SobInvAt saGL k (fun p => f (κ.symm (expPolar p))) p :=
  (hloc_iff_chart hκ hp f).trans sobInvAt_polar

end Param

/-! ## 3. Forms in the coordinates of a disc and of a neck -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {JJ : ComplexAlong (E := E) u}
  {κ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Q E} {e e' : ℝ × ℝ → ℂ}
  {ξ : Form E X} {p : ℝ × ℝ}

theorem formRead_eq (hκ : P1soHolChart X κ) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source) (he : e' p ≠ 0)
    (h : JJ.IsAnti ξ (κ.symm (e p))) : formRead u κ ψ ξ (κ.symm (e p)) =
      cmat (e' p)⁻¹ (JJ.mat ψ (κ.symm (e p))) (paramRead u κ ψ e e' ξ p) := by
  rw [paramRead_eq hκ hψ hp hy h, cmat_mul (JJ.mat_sq hψ hy), inv_mul_cancel₀ he, cmat_one]; rfl

lemma smooth_cmat_param (hu : Continuous u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (he : ContDiff ℝ ∞ e)
    (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source) {c : ℝ × ℝ → ℂ}
    (hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun q => cmat (c q) (JJ.mat ψ (κ.symm (e q)))) q := by
  filter_upwards [hc, (JJ.smoothNear_mat hu hψ hy).comp_param hκ he hp] with q h1 h2
  exact (contDiff_cmat.contDiffAt (x := (c q, _))).comp q (h1.prodMk h2)

lemma eventually_param (hu : Continuous u) (he : Continuous e) (hp : e p ∈ κ.target)
    (hy : u (κ.symm (e p)) ∈ ψ.source) {P : X.S → Prop} (hP : ∀ᶠ y in 𝓝 (κ.symm (e p)), P y) :
    ∀ᶠ q in 𝓝 p, e q ∈ κ.target ∧ u (κ.symm (e q)) ∈ ψ.source ∧ P (κ.symm (e q)) := by
  have h1 := he.continuousAt.preimage_mem_nhds (κ.open_target.mem_nhds hp)
  have h2 : ContinuousAt (fun q => κ.symm (e q)) p :=
    ContinuousAt.comp (g := κ.symm) (κ.continuousAt_symm hp) he.continuousAt
  filter_upwards [h1, h2.eventually (eventually_source hu hy), h2.eventually hP] with q a b c
  exact ⟨a, b, c⟩

theorem sobInvAt_param_iff (hu : Continuous u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e')
    (hne : ∀ q, e' q ≠ 0) (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source)
    (hξ : ∀ᶠ y in 𝓝 (κ.symm (e p)), JJ.IsAnti ξ y) :
    SobInvAt saGL k (fun q => formRead u κ ψ ξ (κ.symm (e q))) p ↔
      SobInvAt saGL k (paramRead u κ ψ e e' ξ) p := by
  have hev := eventually_param hu he.continuous hp hy hξ
  constructor <;> intro h
  · refine (sobInvAt_mul (smooth_cmat_param (JJ := JJ) hu hκ hψ he hp hy
      (Eventually.of_forall fun q => he'.contDiffAt)) h).congr ?_
    filter_upwards [hev] with q ⟨a, b, c⟩
    exact (paramRead_eq hκ hψ a b c).symm
  · refine (sobInvAt_mul (smooth_cmat_param (JJ := JJ) hu hκ hψ he hp hy
      (Eventually.of_forall fun q => he'.contDiffAt.inv (hne q))) h).congr ?_
    filter_upwards [hev] with q ⟨a, b, c⟩
    exact (formRead_eq hκ hψ a b (hne q) c).symm

variable (u) in
/-- `ξ` is continuous at `y`, read in some charts. -/
def FormCont (ξ : Form E X) (y : X.S) : Prop :=
  ∃ κ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X κ ∧ y ∈ κ.source ∧
    ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source ∧
      ContinuousAt (formRead u κ ψ ξ) y

lemma SmoothNear.continuousAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X.S → V}
    {y : X.S} (h : SmoothNear f y) : ContinuousAt f y := h.self_of_nhds.continuousAt

theorem FormCont.all (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {y : X.S}
    (hξ : ∀ᶠ z in 𝓝 y, JJ.IsAnti ξ z) (h : FormCont u ξ y) (hκ : P1soHolChart X κ)
    (hyκ : y ∈ κ.source) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u y ∈ ψ.source) :
    ContinuousAt (formRead u κ ψ ξ) y := by
  obtain ⟨κ₀, hκ₀, hyκ₀, ψ₀, hψ₀, hy₀, h⟩ := h
  refine (ContinuousAt.clm_apply ((smoothNear_chg hu hψ₀ hψ hy₀ hy).clm_comp
    (smoothNear_cmat (smoothNear_holFactor hκ₀ hκ hyκ₀ hyκ)
      (JJ.smoothNear_mat hu.continuous hψ₀ hy₀))).continuousAt h).congr ?_
  filter_upwards [eventually_source hu.continuous hy₀, eventually_source hu.continuous hy,
    κ₀.open_source.mem_nhds hyκ₀, hξ] with z hz hz' hzκ hzξ
  exact (formRead_change hκ₀ hψ₀ hψ hzκ hz hz' hzξ).symm

lemma hloc_continuousAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : X.S → V} {y : X.S} (h : SobInvHloc k f y) : ContinuousAt f y := by
  obtain ⟨κ, hκ, hy, -⟩ := p1so_exists_holChart X y
  have h1 := ((sobInvHloc_iff_chart sobInv_Lℂ κ hκ.smooth hκ.smooth_symm hy f).1 h).1
  refine (ContinuousAt.comp (f := κ) (g := f ∘ κ.symm) h1 (κ.continuousAt hy)).congr ?_
  filter_upwards [κ.open_source.mem_nhds hy] with z hz
  simp only [comp_apply, κ.left_inv hz]

lemma FormReg.cont {y : X.S} (h : FormReg u k ξ y) : FormCont u ξ y := by
  obtain ⟨κ, hκ, hyκ, ψ, hψ, hy, h⟩ := h
  exact ⟨κ, hκ, hyκ, ψ, hψ, hy, hloc_continuousAt h⟩

/-- Continuity of the reading in the coordinates `κ⁻¹ ∘ e`. -/
theorem FormCont.param (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e')
    (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source)
    (hξ : ∀ᶠ y in 𝓝 (κ.symm (e p)), JJ.IsAnti ξ y) (h : FormCont u ξ (κ.symm (e p))) :
    ContinuousAt (paramRead u κ ψ e e' ξ) p := by
  have h1 := h.all hu hξ hκ (κ.map_target hp) hψ hy
  have h2 : ContinuousAt (fun q => κ.symm (e q)) p :=
    ContinuousAt.comp (g := κ.symm) (κ.continuousAt_symm hp) he.continuous.continuousAt
  refine (ContinuousAt.clm_apply (smooth_cmat_param (JJ := JJ) hu.continuous hκ hψ he hp hy
      (Eventually.of_forall fun q => he'.contDiffAt)).self_of_nhds.continuousAt
      (ContinuousAt.comp (g := formRead u κ ψ ξ) h1 h2)).congr ?_
  filter_upwards [eventually_param hu.continuous he.continuous hp hy hξ] with q ⟨a, b, c⟩
  exact (paramRead_eq hκ hψ a b c).symm

theorem formCont_of_param (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e')
    (hne : ∀ q, e' q ≠ 0)
    (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source)
    (hξ : ∀ᶠ y in 𝓝 (κ.symm (e p)), JJ.IsAnti ξ y)
    (h : ContinuousAt (paramRead u κ ψ e e' ξ) p) :
    ContinuousAt (fun q => formRead u κ ψ ξ (κ.symm (e q))) p := by
  refine (ContinuousAt.clm_apply (smooth_cmat_param (JJ := JJ) hu.continuous hκ hψ he hp hy
      (Eventually.of_forall fun q => he'.contDiffAt.inv (hne q))).self_of_nhds.continuousAt
      h).congr ?_
  filter_upwards [eventually_param hu.continuous he.continuous hp hy hξ] with q ⟨a, b, c⟩
  exact (formRead_eq hκ hψ a b (hne q) c).symm

lemma contDiff_polarCoord : ContDiff ℝ ∞ expPolar := by
  exact p1wi_contDiff_expPolar

lemma contDiff_dPolar : ContDiff ℝ ∞ dPolar := contDiff_const.mul contDiff_polarCoord

lemma dPolar_ne (p : ℝ × ℝ) : dPolar p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) (expPolar_ne_zero p)

/-- `∂_s` of the strip coordinate of a disc. -/
def dStrip (_ : ℝ × ℝ) : ℂ := 4

/-- The local class in the strip coordinate of a disc. -/
theorem formReg_iff_strip (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hp : stripDisc p ∈ κ.target)
    (hy : u (κ.symm (stripDisc p)) ∈ ψ.source)
    (hξ : ∀ᶠ y in 𝓝 (κ.symm (stripDisc p)), JJ.IsAnti ξ y) :
    FormReg u k ξ (κ.symm (stripDisc p)) ↔
      SobInvAt saGL k (paramRead u κ ψ stripDisc dStrip ξ) p := by
  rw [← sobInvAt_param_iff hu.continuous hκ hψ contDiff_stripDisc (e' := dStrip) contDiff_const
    (fun _ => by norm_num [dStrip]) hp hy hξ, ← hloc_iff_strip hκ hp]
  exact ⟨fun h => h.all hu hξ hκ (κ.map_target hp) hψ hy,
    fun h => ⟨κ, hκ, κ.map_target hp, ψ, hψ, hy, h⟩⟩

/-- The local class in polar coordinates. -/
theorem formReg_iff_polar (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hκ : P1soHolChart X κ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hp : expPolar p ∈ κ.target)
    (hy : u (κ.symm (expPolar p)) ∈ ψ.source)
    (hξ : ∀ᶠ y in 𝓝 (κ.symm (expPolar p)), JJ.IsAnti ξ y) :
    FormReg u k ξ (κ.symm (expPolar p)) ↔ SobInvAt saGL k (polarRead u κ ψ ξ) p := by
  rw [polarRead, ← sobInvAt_param_iff hu.continuous hκ hψ contDiff_polarCoord contDiff_dPolar
    dPolar_ne hp hy hξ, ← hloc_iff_polar hκ hp]
  exact ⟨fun h => h.all hu hξ hκ (κ.map_target hp) hψ hy,
    fun h => ⟨κ, hκ, κ.map_target hp, ψ, hψ, hy, h⟩⟩

/-- Continuity on the surface from continuity in the strip coordinate. -/
lemma continuousAt_of_strip {V : Type*} [TopologicalSpace V] {f : X.S → V}
    (hp : stripDisc p ∈ κ.target)
    (h : ContinuousAt (fun q => f (κ.symm (stripDisc q))) p) :
    ContinuousAt f (κ.symm (stripDisc p)) := by
  have hy := κ.map_target hp
  have h1 : ContinuousAt (fun y => discStrip (κ y)) (κ.symm (stripDisc p)) :=
    contDiff_discStrip.continuous.continuousAt.comp (κ.continuousAt hy)
  have h2 : discStrip (κ (κ.symm (stripDisc p))) = p := by
    rw [κ.right_inv hp, discStrip_stripDisc]
  refine (ContinuousAt.comp_of_eq (f := fun y => discStrip (κ y)) h h1 h2).congr ?_
  filter_upwards [κ.open_source.mem_nhds hy] with z hz
  simp only [comp_apply, stripDisc_discStrip, κ.left_inv hz]

/-- Continuity on the surface from continuity in polar coordinates. -/
lemma continuousAt_of_polar {V : Type*} [TopologicalSpace V] {f : X.S → V}
    (hp : expPolar p ∈ κ.target)
    (h : ContinuousAt (fun q => f (κ.symm (expPolar q))) p) :
    ContinuousAt f (κ.symm (expPolar p)) := by
  have hy := κ.map_target hp
  have h1 : ContinuousAt (fun z => f (κ.symm z)) (expPolar p) :=
    continuousAt_of_comp_isOpenMap isOpenMap_expPolar h
  refine (ContinuousAt.comp_of_eq (f := κ) h1 (κ.continuousAt hy) (κ.right_inv hp)).congr ?_
  filter_upwards [κ.open_source.mem_nhds hy] with z hz
  simp only [comp_apply, κ.left_inv hz]

end Forms

end GWMemoir.General
