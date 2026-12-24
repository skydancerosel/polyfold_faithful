import GWMemoir.General.CompactnessFamilyConvergence
import GWMemoir.General.FormSectionScales
import GWMemoir.General.ContractionFormBlocks
import GWMemoir.General.GoodFamily

/-!
# The sections of a convergent sequence tend to zero

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, (3.1), and Proposition 4.9.

Let the stable maps `α_n` converge to `α` in the coordinates of the good family of `D` (`FamilyConvergence`).

* `eventually_norm_lt_of_jets`: functions with support in a compact set of the strip whose jets tend to zero tend to zero
  in `H^{k,δ}`.
* **`FamilyConvergence.InverseSection`**: the section `η_n` with `⊕_{a_n} exp_u(η_n) = u_n` and `η_n` in the kernel of the
  anti-gluing; `eventually_exists_inverseSection`.
* `eventually_disc_lt`, `eventually_neck_lt`, **`eventually_sec_lt`**: `η_n → 0` in `H^{3,δ₀}_c(S, u^*TQ)`.
* **`FamilyConvergence.exists_params`**: `α_n` is isomorphic to the member `α_{q_n}` of the family, with `q_n → 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter MeasureTheory Metric Module
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)
open GWMemoir.General.HolAtlas (rd rdInv rd_rdInv rdInv_rd rd_injective stripK isCompact_stripK lt_of_discCut_ne)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Functions with compact support -/

/-- **Functions with support in a compact set of the strip whose jets tend to zero** tend to zero in `H^{k,δ}`. -/
theorem eventually_norm_lt_of_jets {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openStrip) {F : ℕ → ℝ × ℝ → ℝ}
    (h0 : ∀ n, ∀ p ∉ K, F n p = 0) (h : ∀ p ∈ K, PointJetConv ⊤ atTop F (fun _ => 0) p) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F n → ‖u‖ < ε := by
  obtain ⟨C, hC, key⟩ := exists_norm_le_of_decay k hδ (lt_add_one δ)
  obtain ⟨S, hS⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => p.1) continuous_fst.continuousOn
  set ε₁ := ε / (2 * C) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have h1 := eventually_forall_compact hK (P := fun n p => ContDiffAt ℝ ∞ (F n) p) fun p hp => (h p hp).smooth
  have h2 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k + 1), ∀ p ∈ K,
      ‖iteratedFDeriv ℝ i (F n) p‖ < ε₁ * Real.exp (-((δ + 1) * S)) := by
    rw [Filter.eventually_all_finset]
    intro i _
    refine eventually_forall_compact hK (P := fun n p => ‖iteratedFDeriv ℝ i (F n) p‖ < ε₁ * Real.exp (-((δ + 1) * S)))
      fun p hp => ?_
    have a1 := ((h p hp).tendsto i le_top).norm
    have a2 : iteratedFDeriv ℝ i (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := by
      have := iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (n := i)
      exact congrFun this p
    rw [a2, norm_zero] at a1
    exact a1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2] with n h1 h2 u hu
  have h3 : ∀ p ∉ K, F n =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq using h0 n q hq
  have h4 : ContDiff ℝ ∞ (F n) := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ K
    · exact h1 p hp
    · exact contDiffAt_const.congr_of_eventuallyEq (h3 p hp)
  have h5 : tsupport (F n) ⊆ K := closure_minimal (fun p hp => by
    by_contra h; exact hp (h0 n p h)) hK.isClosed
  refine (key (F n) ε₁ h4 (ChartChange.hasWeakDeriv_of_supp hK hKs h4 h5) hε₁0.le (fun i hi p => ?_) u hu).trans_lt ?_
  · by_cases hp : p ∈ K
    · refine (h2 i (Finset.mem_range.2 (by omega)) p hp).le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε₁0.le)
      have := hS p hp
      rw [Real.norm_eq_abs] at this
      nlinarith
    · rw [((h3 p hp).iteratedFDeriv ℝ i).self_of_nhds]
      have := congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (n := i)) p
      rw [this]; simp only [Pi.zero_apply, norm_zero]; positivity
  · rw [hε₁]; field_simp; norm_num

lemma stripK_subset : stripK ⊆ openStrip := fun p hp => by
  simp only [stripK, mem_ofPred_eq] at hp
  refine ⟨trivial, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]

lemma discCut_eq_zero {p : ℝ × ℝ} (hp : p ∉ stripK) : discCut p = 0 := by
  by_contra h; exact hp (lt_of_discCut_ne h).le

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {δ : ℕ → ℝ}
  {α : StableMap om m 3 (δ 0)}

/-- The inverse exponential in a chart, `(e, e') ↦ Tψ(exp_q^{-1}(q'))`, `e = ψ(q)`, `e' = ψ(q')`. -/
def logRead {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g) (ψ : OpenPartialHomeomorph Q E) (e : E × E) : E :=
  vecCoord ψ (ρ.log (ψ.symm e.1, ψ.symm e.2))

lemma logRead_diag {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g) (ψ : OpenPartialHomeomorph Q E) (e : E) :
    logRead ρ ψ (e, e) = 0 := by
  simp only [logRead, ρ.log_self]; exact map_zero (dchart ψ _)

lemma eventually_contDiffAt_logRead {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source) :
    ∀ᶠ e in 𝓝 (ψ q, ψ q), ContDiffAt ℝ ∞ (logRead ρ ψ) e := by
  have h1 : ContinuousAt (fun e : E × E => (ψ.symm e.1, ψ.symm e.2)) (ψ q, ψ q) :=
    (ContinuousAt.comp (g := ψ.symm) (f := Prod.fst) (ψ.continuousAt_symm (ψ.map_source hq)) continuousAt_fst).prodMk
      (ContinuousAt.comp (g := ψ.symm) (f := Prod.snd) (ψ.continuousAt_symm (ψ.map_source hq)) continuousAt_snd)
  have h2 : ρ.pair.target ∈ 𝓝 (ψ.symm (ψ q), ψ.symm (ψ q)) := ρ.pair.open_target.mem_nhds (ρ.diag_mem _)
  filter_upwards [h1.preimage_mem_nhds h2, (ψ.open_target.prod ψ.open_target).mem_nhds
    ⟨ψ.map_source hq, ψ.map_source hq⟩] with e h3 h4
  have h5 : ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun e : E × E => (ψ.symm e.1, ψ.symm e.2)) e :=
    ((contMDiffAt_symm_of_mem_maximalAtlas hψ h4.1).comp e contMDiffAt_fst_vec).prodMk
      ((contMDiffAt_symm_of_mem_maximalAtlas hψ h4.2).comp e contMDiffAt_snd_vec)
  have h6 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (vecCoord ψ) (ρ.log (ψ.symm e.1, ψ.symm e.2)) :=
    (contMDiffOn_vecCoord hψ).contMDiffAt ((isOpen_over ψ).mem_nhds (by
      change (ρ.log _).proj ∈ ψ.source
      rw [ρ.log_proj h3]; exact ψ.map_target h4.1))
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := vecCoord ψ) e h6
    (ContMDiffAt.comp (g := ρ.log) e (ρ.contMDiffAt_log h3) h5))
where
  contMDiffAt_fst_vec {e : E × E} : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun e : E × E => e.1) e :=
    contMDiffAt_iff_contDiffAt.2 contDiffAt_fst
  contMDiffAt_snd_vec {e : E × E} : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun e : E × E => e.2) e :=
    contMDiffAt_iff_contDiffAt.2 contDiffAt_snd

/-! ## 2. The sections `η_n` -/

namespace FamilyConvergence

variable {D : GoodData α} {αs : ℕ → StableMap om m 3 (δ 0)} (C : FamilyConvergence J D αs)
  (β : ℝ → ℝ) (ρ : ExpRadius D.L D.g)

/-- **The section `η_n` with `⊕_{a_n} exp_u(η_n) = u_n`** whose anti-gluing vanishes, and its values. -/
structure InverseSection (n : ℕ) (η : Section E α.dom) : Prop where
  matching : IsMatchingSection α.dom η
  proj : HolAtlas.projSec D.A β (C.a n).1 η = η
  cls : SecClass 3 (δ 0) α.u η
  ex : ∀ ζ, D.L.ex ⟨D.𝒟.gluedMap (C.a n).toPlumbing β D.A.neckQ α.u ζ,
    D.𝒟.glueSection (E := E) D.A β (C.a n) η ζ⟩ = C.map n ζ
  core : ∀ p ∈ D.𝒟.dom (C.a n).toPlumbing, (∀ x, (C.a n).toPlumbing.at' x ≠ 0 → p ∈ D.𝒟.disk x 1 →
    (logE (D.𝒟.chart x p)).1 ≤ HolAtlas.lenAt (C.a n).1 x / 2 - 1) →
      (α.u p, C.pull n p) ∈ ρ.pair.target ∧ (η p : E) = (ρ.log (α.u p, C.pull n p)).2
  neck : ∀ x, (C.a n).toPlumbing.at' x ≠ 0 → ∃ M : E,
    M = (∫ t in Ioc (0 : ℝ) 1, (D.A.neckQ x (C.pull n (D.A.neckPt x (HolAtlas.lenAt (C.a n).1 x / 2, t))) -
      glueVal β (HolAtlas.lenAt (C.a n).1 x) (glTwist ((C.a n).1 (nodeOf x))) (D.A.neckU x) (D.A.neckU (partner x))
        (HolAtlas.lenAt (C.a n).1 x / 2, t))) ∧
    rd (D.A.neckQ x) (α.u x.1) (η x.1) = M ∧
    (∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ HolAtlas.lenAt (C.a n).1 x / 2 + 1 →
      D.A.nv η x q = unglueVal β (HolAtlas.lenAt (C.a n).1 x) M (fun q => D.A.neckQ x (C.pull n (D.A.neckPt x q)) -
        glueVal β (HolAtlas.lenAt (C.a n).1 x) (glTwist ((C.a n).1 (nodeOf x))) (D.A.neckU x) (D.A.neckU (partner x)) q) q) ∧
    ∀ q : ℝ × ℝ, HolAtlas.lenAt (C.a n).1 x / 2 + 1 ≤ q.1 → D.A.nv η x q = M

variable {β ρ}

/-- The exponential map of the good data is the addition in the charts at the nodal points. -/
lemma addsIn_neckQ (x : nodalPts α.dom) : AddsIn D.L (D.A.neckQ x) := fun v h1 h2 => by
  rw [D.neckQ_eq] at h1 h2 ⊢
  exact D.ex_eq _ (sliceValues_nodal x) v h1 h2

variable [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {K : ℝ≥0∞} (hU : IsHolSeq om J (fun n => (αs n).u) K)

include hJ hU in
/-- **Existence of the sections `η_n`** for all large `n`. -/
theorem eventually_exists_inverseSection (hβ : IsCutoff β) : ∀ᶠ n in atTop, ∃ η, C.InverseSection β ρ n η := by
  have hN : ∀ q : Q, ρ.pair.target ∈ 𝓝 (q, q) := fun q => ρ.pair.open_target.mem_nhds (ρ.diag_mem q)
  filter_upwards [C.eventually_close hβ hJ hU hN, C.eventually_smallFor] with n h1 h2
  have hw : MapClass (X := D.𝒟.glue (C.a n) (D.family.𝔡.j (C.b n).2) (D.agreesOn_par (C.mem n))) (E := E) 3 (δ 0) (C.map n) :=
    (StableMap.mapClass le_rfl D.centre.pos.le (αs n)).comp_iso (C.iso n)
  have hwn : ∀ x y, s(x, y) ∈ (D.𝒟.glue (C.a n) (D.family.𝔡.j (C.b n).2) (D.agreesOn_par (C.mem n))).nodes →
      C.map n x = C.map n y := fun x y hxy =>
    (αs n).matching _ _ (by
      rw [← (C.iso n).nodes]; exact ⟨_, hxy, rfl⟩)
  obtain ⟨η, -, a2, a3, a4, a5, a6, a7⟩ := SmallDiskStructure.exists_glued_section D.isGluingData hβ le_rfl D.centre.pos.le
    (StableMap.mapClass le_rfl D.centre.pos.le α) α.matching D.deep (HolAtlas.smallFor_of_lt h2) (D.agreesOn_par (C.mem n)) ρ
    addsIn_neckQ (fun x p hp => (norm_neckQ_lt x hp).trans (by norm_num)) hw hwn h1
  refine ⟨η, a2, a3, a4, a5, fun p hp hx => ⟨?_, a6 p hp hx⟩, a7⟩
  have := h1 (D.𝒟.proj (C.a n).toPlumbing p)
  rwa [SmallDiskStructure.gluedMap_near D.isGluingData hβ hp hx] at this

/-! ## 3. The discs -/

lemma hasLimit_disc {i : D.A.ι} {p : ℝ × ℝ} (hp : p ∈ stripK) :
    PointJetConv ⊤ atTop (fun n q => (D.A.discQ i (α.u (D.A.discPt i q)), D.A.discQ i (C.pull n (D.A.discPt i q))))
      (fun q => (D.A.discQ i (α.u (D.A.discPt i q)), D.A.discQ i (α.u (D.A.discPt i q)))) p := by
  have hz : stripDisc p ∈ (D.A.disc i).target := D.A.disc_target i (mem_closedBall_zero_iff.2
    (norm_stripDisc_le_two ((show p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 from hp).trans (by norm_num))))
  have hy : (D.A.disc i).symm (stripDisc p) ∈ (D.A.disc i).source := (D.A.disc i).map_target hz
  have hn : (D.A.disc i).symm (stripDisc p) ∉ nodalPts α.dom := fun h => disjoint_left.1 (D.A.disc_avoid i) hy h
  have hq := D.A.disc_image i _ hy
  have key : ∀ f : ℕ → α.dom.S → Q, SmoothConvAt E2 E atTop f α.u ((D.A.disc i).symm (stripDisc p)) →
      PointJetConv ⊤ atTop (fun n q => D.A.discQ i (f n (D.A.discPt i q)))
        (fun q => D.A.discQ i (α.u (D.A.discPt i q))) p := fun f hf => by
    have h1 := smoothConvAt_symm_chart (D.A.disc_hol i) hz hf
    have h2 : SmoothConvAt E E (atTop : Filter ℕ) (fun _ => D.A.discQ i) (D.A.discQ i)
        (α.u ((D.A.disc i).symm (stripDisc p))) := smoothConvAt_const (by
      filter_upwards [(D.A.discQ i).open_source.mem_nhds hq] with q hq using
        contMDiffAt_of_mem_maximalAtlas (D.A.discQ_mem i) hq)
    have h3 : SmoothConvAt ℂ E atTop (fun n z => D.A.discQ i (f n ((D.A.disc i).symm z)))
        (fun z => D.A.discQ i (α.u ((D.A.disc i).symm z))) (stripDisc p) :=
      SmoothConvAt.comp (f₂ := fun _ => D.A.discQ i) (g₂ := D.A.discQ i) (g := fun z => α.u ((D.A.disc i).symm z)) h2 h1
    exact PointJetConv.comp_smooth (g := stripDisc) (smoothConvAt_iff_pointJetConv.1 h3)
      (.of_forall fun q => contDiff_stripDisc.contDiffAt)
  exact (key (fun _ => α.u) (smoothConvAt_const (.of_forall fun y => D.centre.smooth.contMDiffAt))).prodMk
    (key C.pull (C.conv _ hn))

/-- Points outside the parts `s ≥ σ` of the necks lie in the core for large `n`. -/
theorem eventually_core {T : Set α.dom.S} (hT : ∀ y ∈ T, ∀ x, y ∉ D.A.deep x D.σ) :
    ∀ᶠ n in atTop, ∀ y ∈ T, y ∈ D.𝒟.dom (C.a n).toPlumbing ∧ ∀ x, (C.a n).toPlumbing.at' x ≠ 0 → y ∈ D.𝒟.disk x 1 →
      (logE (D.𝒟.chart x y)).1 ≤ HolAtlas.lenAt (C.a n).1 x / 2 - 1 := by
  filter_upwards [eventually_all.2 fun x => C.eventually_lt_lenAt x (2 * (D.σ + 1))] with n h1 y hy
  have key : ∀ x, y ∈ D.𝒟.cdisk x 1 → Real.exp (-(2 * Real.pi) * D.σ) < ‖D.𝒟.chart x y‖ := fun x hx => by
    by_contra h
    exact hT y hy x ⟨by rw [D.neck_eq]; exact hx.1, by rw [D.neck_eq]; have := not_lt.1 h; rwa [← neg_mul] at this⟩
  refine ⟨fun x h0 hx => ?_, fun x h0 hx => ?_⟩
  · have hx1 : y ∈ D.𝒟.cdisk x 1 := ⟨hx.1, hx.2.trans ((C.a n).toPlumbing.norm_lt x).le⟩
    have h2 := key x hx1
    have h3 := h1 x h0
    have h4 : ‖(C.a n).toPlumbing.at' x‖ = Real.exp (-(2 * Real.pi) * HolAtlas.lenAt (C.a n).1 x) := by
      rw [SmallDiskStructure.at_eq_expPolar h0, norm_expPolar_eq]
    have h5 : Real.exp (-(2 * Real.pi) * HolAtlas.lenAt (C.a n).1 x) ≤ Real.exp (-(2 * Real.pi) * D.σ) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, D.deep.nonneg])
    exact absurd hx.2 (not_le.2 (by rw [h4]; exact h5.trans_lt h2))
  · have h2 := key x (SmallDiskStructure.disk_subset_cdisk _ _ hx)
    have hne : D.𝒟.chart x y ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact absurd h2 (not_lt.2 (Real.exp_pos _).le)
    rw [← expPolar_logE hne, norm_expPolar_eq, Real.exp_lt_exp] at h2
    have h3 := h1 x h0
    have h4 : (logE (D.𝒟.chart x y)).1 < D.σ := by nlinarith [Real.pi_pos]
    linarith

/-- The discs of the atlas lie in the part of `S` where `η_n` is the inverse exponential. -/
lemma eventually_disc_core : ∀ᶠ n in atTop, ∀ (i : D.A.ι) (p : ℝ × ℝ), discCut p ≠ 0 →
    D.A.discPt i p ∈ D.𝒟.dom (C.a n).toPlumbing ∧ ∀ x, (C.a n).toPlumbing.at' x ≠ 0 → D.A.discPt i p ∈ D.𝒟.disk x 1 →
      (logE (D.𝒟.chart x (D.A.discPt i p))).1 ≤ HolAtlas.lenAt (C.a n).1 x / 2 - 1 :=
  (C.eventually_core (T := {y | ∀ x, y ∉ D.A.deep x D.σ}) fun y hy => hy).mono fun n h i p hp =>
    h _ fun x => D.deep.disc i p x hp

/-- **The disc representatives of `η_n` tend to zero.** -/
theorem eventually_disc_lt {η : ℕ → Section E α.dom} (hη : ∀ᶠ n in atTop, C.InverseSection β ρ n (η n)) (i : D.A.ι)
    (l : Fin (finrank ℝ E)) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : H k hd, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] D.A.discRep i l (η n) → ‖u‖ < ε := by
  refine eventually_norm_lt_of_jets isCompact_stripK stripK_subset (fun n p hp => ?_) (fun p hp => ?_) hd k hε
  · rw [HolAtlas.discRep_apply, discCut_eq_zero hp, zero_mul]
  · have h1 := C.hasLimit_disc (i := i) hp
    have hz : stripDisc p ∈ (D.A.disc i).target := D.A.disc_target i (mem_closedBall_zero_iff.2
      (norm_stripDisc_le_two ((show p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 from hp).trans (by norm_num))))
    have hq : ∀ q, stripDisc q ∈ (D.A.disc i).target → α.u (D.A.discPt i q) ∈ (D.A.discQ i).source := fun q hq =>
      D.A.disc_image i _ ((D.A.disc i).map_target hq)
    have h2 := PointJetConv.smooth_comp (g := fun q => (D.A.discQ i (α.u (D.A.discPt i q)), D.A.discQ i (α.u (D.A.discPt i q))))
      (eventually_contDiffAt_logRead ρ (D.A.discQ_mem i) (hq p hz)) h1
    have h3 : PointJetConv ⊤ atTop (fun n q => discCut q * crdL l (logRead ρ (D.A.discQ i)
        (D.A.discQ i (α.u (D.A.discPt i q)), D.A.discQ i (C.pull n (D.A.discPt i q)))))
        (fun q => discCut q * crdL l (logRead ρ (D.A.discQ i)
          (D.A.discQ i (α.u (D.A.discPt i q)), D.A.discQ i (α.u (D.A.discPt i q))))) p :=
      PointJetConv.smooth_comp (g₂ := fun e : ℝ × E => e.1 * crdL l e.2)
        (.of_forall fun e => (contDiff_fst.mul ((crdL l).contDiff.comp contDiff_snd)).contDiffAt)
        ((PointJetConv.const (.of_forall fun q => contDiff_discCut.contDiffAt)).prodMk h2)
    have hop : ∀ᶠ q in 𝓝 p, stripDisc q ∈ (D.A.disc i).target :=
      contDiff_stripDisc.continuous.continuousAt.eventually ((D.A.disc i).open_target.mem_nhds hz)
    refine h3.congr ?_ (.of_forall fun q => ?_)
    · have hn : D.A.discPt i p ∉ nodalPts α.dom := fun h =>
        disjoint_left.1 (D.A.disc_avoid i) ((D.A.disc i).map_target hz) h
      have h4 : Tendsto (fun x : ℕ × (ℝ × ℝ) => (x.1, D.A.discPt i x.2)) (atTop ×ˢ 𝓝 p) (atTop ×ˢ 𝓝 (D.A.discPt i p)) :=
        tendsto_fst.prodMk ((ContinuousAt.tendsto (ContinuousAt.comp (g := (D.A.disc i).symm)
          ((D.A.disc i).continuousAt_symm hz) contDiff_stripDisc.continuous.continuousAt)).comp tendsto_snd)
      have h5 := ((C.conv _ hn).tendsto.comp h4).eventually ((D.A.discQ i).open_source.mem_nhds (hq p hz))
      filter_upwards [h5, hop.prod_inr atTop, (hη.and C.eventually_disc_core).prod_inl (𝓝 p)] with x a1 a2 a3
      rw [HolAtlas.discRep_apply]
      by_cases hx : discCut x.2 = 0
      · rw [hx, zero_mul, zero_mul]
      · obtain ⟨a4, a5⟩ := a3.2 i x.2 hx
        obtain ⟨a6, a7⟩ := a3.1.core _ a4 a5
        have a1 : C.pull x.1 (D.A.discPt i x.2) ∈ (D.A.discQ i).source := a1
        rw [a7, logRead, (D.A.discQ i).left_inv (hq _ a2), (D.A.discQ i).left_inv a1]
        rw [vecCoord, ρ.log_proj a6]; rfl
    · simp only [logRead_diag, map_zero, mul_zero]

/-! ## 4. The necks -/

omit [CompactSpace Q] [T2Space Q] in
lemma continuousAt_pull {n : ℕ} {p : α.dom.S} (hp : p ∈ D.𝒟.dom (C.a n).toPlumbing) : ContinuousAt (C.pull n) p :=
  (C.continuous_map n).continuousAt.comp ((GluingRel.continuousOn_proj (G := D.𝒟.plumb (C.a n).toPlumbing)).continuousAt
    (SmallDiskStructure.isOpen_dom.mem_nhds hp))

omit [CompactSpace Q] [T2Space Q] in
/-- On the disc at a node which is not glued `η_n` is the inverse exponential. -/
lemma InverseSection.core_node {n : ℕ} {η : Section E α.dom} (h : C.InverseSection β ρ n η) {x : nodalPts α.dom}
    (h0 : (C.a n).toPlumbing.at' x = 0) {p : α.dom.S} (hp : p ∈ D.𝒟.cdisk x 1) :
    C.pull n p ∈ (D.A.neckQ x).source ∧
      rd (D.A.neckQ x) (α.u p) (η p) = D.A.neckQ x (C.pull n p) - D.A.neckQ x (α.u p) ∧ p ∈ D.𝒟.dom (C.a n).toPlumbing := by
  have h1 : ∀ y, (C.a n).toPlumbing.at' y ≠ 0 → p ∉ D.𝒟.cdisk y 1 := fun y hy hpy =>
    hy (by rwa [SmallDiskStructure.eq_of_mem hpy hp])
  have h2 : p ∈ D.𝒟.dom (C.a n).toPlumbing := fun y hy hpy =>
    h1 y hy ⟨hpy.1, hpy.2.trans ((C.a n).toPlumbing.norm_lt y).le⟩
  obtain ⟨h3, h4⟩ := h.core p h2 fun y hy hpy => absurd (SmallDiskStructure.disk_subset_cdisk _ _ hpy) (h1 y hy)
  have h5 := rd_log_chart ρ (by rw [D.neckQ_eq]; exact D.T.target_univ _ (sliceValues_nodal x)) (addsIn_neckQ x)
    (u_mem_source x hp) ((norm_neckQ_lt x hp).trans (by norm_num)) h3
  exact ⟨h5.1, by rw [h4]; exact h5.2, h2⟩

omit [CompactSpace Q] [T2Space Q] in
lemma neckPt_mem_cdisk (x : nodalPts α.dom) {q : ℝ × ℝ} (hq : 0 ≤ q.1) : D.A.neckPt x q ∈ D.𝒟.cdisk x 1 := by
  rw [neckPt_eq]; exact symm_mem_cdisk x (expPolar_mem_closedBall hq)

omit [CompactSpace Q] [T2Space Q] in
lemma neckPt_period (x : nodalPts α.dom) (s t : ℝ) : D.A.neckPt x (s, t + 1) = D.A.neckPt x (s, t) := by
  rw [neckPt_eq, neckPt_eq, expPolar_period]

omit [CompactSpace Q] [T2Space Q] in
lemma tendsto_neckPt (x : nodalPts α.dom) (t : ℝ) : Tendsto (fun s : ℝ => D.A.neckPt x (s, t)) atTop (𝓝 x.1) := by
  have h8 : Tendsto (fun s : ℝ => expPolar (s, t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_expPolar_eq]
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (show 0 < 2 * Real.pi by positivity))
    exact this.congr fun s => by simp only [comp_apply, id, neg_mul]
  have h9 := ((D.𝒟.chart x).continuousAt_symm (D.𝒟.target x (mem_closedBall_self zero_le_one))).tendsto.comp h8
  rw [chart_symm_zero] at h9
  exact h9.congr fun s => (neckPt_eq x _).symm

include hJ hU in
/-- **The neck representatives and the asymptotic constants of `η_n` tend to zero.** -/
theorem eventually_neck_lt (hβ : IsCutoff β) {η : ℕ → Section E α.dom} (hη : ∀ᶠ n in atTop, C.InverseSection β ρ n (η n))
    (x : nodalPts α.dom) (l : Fin (finrank ℝ E)) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |D.A.neckConst x l (η n)| < ε ∧
      ∀ u : H k hd, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] D.A.neckRep x l (η n) → ‖u‖ < ε := by
  classical
  obtain ⟨ν, hν, hν'⟩ := exists_between hd'
  obtain ⟨μ, hμ, hμ'⟩ := exists_between hν'
  have hν0 : 0 < ν := hd.trans_lt hν
  set ψ := D.A.neckQ x with hψ
  have hψm := D.A.neckQ_mem x
  have hN := C.neckMaps hU x
  have hF := mapsTo_source (D := D) x
  set gl : ℕ → Prop := fun n => (C.a n).toPlumbing.at' x ≠ 0 with hgl
  set R : ℕ → ℝ := fun n => HolAtlas.lenAt (C.a n).1 x with hR
  set ϑ : ℕ → ℝ := fun n => glTwist ((C.a n).1 (nodeOf x)) with hϑ
  set W : ℕ → ℝ × ℝ → E := fun n p => ψ (C.pull n (D.A.neckPt x p)) with hW
  set M : ℕ → E := fun n => rd ψ (α.u x.1) (η n x.1) with hM
  have hrange : ∀ n, NeckMaps.range (fun n => (C.a n).toPlumbing.at' x) n = neckRange gl R n := fun n => by
    ext s
    refine and_congr_right fun _ => ⟨fun h h0 => ?_, fun h h0 => ?_⟩
    · have := h h0; rwa [C.radLog_at h0] at this
    · simp only; rw [C.radLog_at h0]; exact h h0
  have hUr : ∀ y : nodalPts α.dom, NeckReading μ (D.A.neckU y) (0 : E) := fun y => by
    have h1 := (C.neckMaps hU y).reading (D.A.neckQ_mem y) (mapsTo_source y) hμ'.le
    simp only [chart_symm_zero, neckQ_center] at h1
    have h2 : (fun p => D.A.neckQ y (α.u ((D.𝒟.chart y).symm (expPolar p)))) = D.A.neckU y := by
      funext p; rw [HolAtlas.neckU, neckPt_eq]
    rwa [h2] at h1
  have hWe : ∀ n, W n = fun p => ψ (C.pull n ((D.𝒟.chart x).symm (expPolar p))) := fun n => by
    funext p; simp only [hW, neckPt_eq]
  have hUe : ∀ p, D.A.neckU x p = ψ (α.u ((D.𝒟.chart x).symm (expPolar p))) := fun p => by
    rw [HolAtlas.neckU, neckPt_eq]
  have hnode : ∀ᶠ n in atTop, ¬ gl n → ∀ q : ℝ × ℝ, 0 ≤ q.1 → D.A.nv (η n) x q = W n q - D.A.neckU x q := by
    filter_upwards [hη] with n h1 h0 q hq
    exact (h1.core_node C (not_not.1 h0) (neckPt_mem_cdisk x hq)).2.1
  obtain ⟨hM0, hsm⟩ := neckSmall_unglue (gl := gl) (R := R) (ϑ := ϑ) (W := W) (M := M) hβ hν0 hμ
    (fun K => C.eventually_lt_lenAt x K) (hUr x) (hUr (partner x))
    (by
      filter_upwards [hN.eventually_source hψm hF hJ] with n h1 p hp
      rw [hWe]; exact (h1 p (by rw [hrange]; exact hp)).2)
    (fun n s t => by simp only [hW, neckPt_period])
    (fun k ε hε => by
      filter_upwards [hN.small hψm hF hJ hν0.le hν' k ε hε] with n h1 p hp
      have h2 := h1 p (by rw [hrange]; exact hp)
      simp only [hWe, hUe]; exact h2)
    (by
      filter_upwards [hη] with n h1 h0
      obtain ⟨M', h2, h3, -⟩ := h1.neck x h0
      exact h3.trans h2)
    (by
      filter_upwards [hη] with n h1 h0 t
      have h2 := h1.core_node C (not_not.1 h0) (SmallDiskStructure.self_mem_cdisk x zero_le_one)
      change Tendsto _ _ (𝓝 (rd ψ (α.u x.1) (η n x.1)))
      rw [h2.2.1]
      exact ((((D.A.neckQ x).continuousAt h2.1).comp (C.continuousAt_pull h2.2.2)).tendsto.comp (tendsto_neckPt x t)).sub
        ((((D.A.neckQ x).continuousAt (u_mem_source x (SmallDiskStructure.self_mem_cdisk x zero_le_one))).comp
          α.continuous.continuousAt).tendsto.comp (tendsto_neckPt x t)))
    (by
      have hz : (expPolar ((0 : ℝ), (0 : ℝ))) ∈ closedBall (0 : ℂ) 1 := expPolar_mem_closedBall le_rfl
      have hp : D.A.neckPt x (0, 0) ∉ nodalPts α.dom := by
        have hA : AttachDisk D.𝒟 x.1 (D.𝒟.chart x) := attachDisk_nodal x
        rw [neckPt_eq]
        exact hA.notMem_nodalPts (mem_unit_disc _ (mem_closedBall_zero_iff.1 hz))
          (hA.symm_ne (mem_closedBall_zero_iff.1 hz) (expPolar_ne_zero_all _))
      have h1 : Tendsto (fun n => C.pull n (D.A.neckPt x (0, 0))) atTop (𝓝 (α.u (D.A.neckPt x (0, 0)))) :=
        (C.conv _ hp).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
      have h2 := (((D.A.neckQ x).continuousAt (u_mem_source x (neckPt_mem_cdisk x (q := (0, 0)) le_rfl))).tendsto.comp h1).sub_const
        (D.A.neckU x (0, 0))
      have e : ψ (α.u (D.A.neckPt x (0, 0))) - D.A.neckU x (0, 0) = 0 := sub_self _
      rwa [e] at h2)
  have hglob : ∀ᶠ n in atTop, D.A.neckRep x l (η n) = fun p => crdL l (Real.smoothTransition p.1 •
      (if gl n then unglueVal β (R n) (M n) (fun p => W n p - glueVal β (R n) (ϑ n) (D.A.neckU x) (D.A.neckU (partner x)) p) p - M n
        else W n p - D.A.neckU x p - M n)) := by
    filter_upwards [hη, hnode] with n h1 h2
    funext p
    have e1 : D.A.neckRep x l (η n) p = crdL l (Real.smoothTransition p.1 • (D.A.nv (η n) x p - M n)) := by
      rw [map_smul, map_sub]; rfl
    rw [e1]
    rcases le_or_gt p.1 0 with hp | hp
    · rw [Real.smoothTransition.zero_of_nonpos hp, zero_smul, zero_smul]
    by_cases h0 : gl n
    · obtain ⟨M', a1, a2, a3, a4⟩ := h1.neck x h0
      have a5 : M n = M' := a2
      rw [if_pos h0]
      rcases le_total p.1 (R n / 2 + 1) with hp' | hp'
      · rw [a3 p hp.le hp', a5]
      · rw [a4 p hp', a5, unglueVal, Neck.βa_zero hβ hp', Neck.F3_zero]; simp
    · rw [if_neg h0, h2 h0 p hp.le]
  have hf := (hsm.clm (crdL l)).congr (g' := fun n => D.A.neckRep x l (η n))
    (hglob.mono fun n h p _ => by
      rw [h]
      refine .of_forall fun q => ?_
      by_cases hg : gl n
      · simp only [if_pos hg]
      · simp only [if_neg hg])
  have hzero : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∉ neckRange gl R n → D.A.neckRep x l (η n) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hglob] with n h1 p hp
    rw [h1]
    by_cases hp0 : 0 ≤ p.1
    · have h2 : gl n ∧ R n / 2 + 1 < p.1 := by
        by_contra h
        exact hp ⟨hp0, fun h' => not_lt.1 fun h'' => h ⟨h', h''⟩⟩
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h2.2)] with q hq
      rw [if_pos h2.1, unglueVal, Neck.βa_zero hβ hq.le, Neck.F3_zero]; simp
    · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (not_le.1 hp0))] with q hq
      rw [Real.smoothTransition.zero_of_nonpos hq.le, zero_smul, map_zero]
  have hsmooth : ∀ᶠ n in atTop, ContDiff ℝ ∞ (D.A.neckRep x l (η n)) := by
    filter_upwards [hf.smooth, hzero] with n h1 h2
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p.1 ∈ neckRange gl R n
    · exact h1 p hp
    · exact contDiffAt_const.congr_of_eventuallyEq (h2 p hp)
  have hlt := hf.norm_lt (neckRange_subset gl R) hd hν hsmooth (hsmooth.mono fun n h => SmPer.hasWeakDeriv ⟨h, fun s t => 
      congrArg (fun z => Real.smoothTransition s * (crd l (rd (D.A.neckQ x) (α.u z) (η n z)) - D.A.neckConst x l (η n)))
        (neckPt_period x s t)⟩) (hzero.mono fun n h p hp k => by
      rw [((h p hp).iteratedFDeriv ℝ k).self_of_nhds]
      exact congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (n := k)) p) k hε
  have hc : Tendsto (fun n => |D.A.neckConst x l (η n)|) atTop (𝓝 0) := by
    have := ((crdL l).continuous.tendsto 0).comp hM0
    rw [map_zero] at this
    have h3 := this.abs
    rw [abs_zero] at h3
    exact h3
  filter_upwards [hc.eventually (gt_mem_nhds hε), hlt] with n h1 h2 using ⟨h1, h2⟩

/-! ## 5. The convergence `η_n → 0` -/

include hJ hU in
/-- **`η_n → 0` in `H^{3,δ₀}_c(S, u^*TQ)`.** -/
theorem eventually_sec_lt (hβ : IsCutoff β) {η : ℕ → Section E α.dom} (hη : ∀ᶠ n in atTop, C.InverseSection β ρ n (η n))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ v : D.centre.sections 0, D.centre.sec v = η n → ‖v‖ < ε := by
  have h1 := eventually_all.2 fun i => eventually_all.2 fun l => C.eventually_disc_lt hη i l D.centre.pos.le 3 hε
  have h2 := eventually_all.2 fun x => eventually_all.2 fun l => C.eventually_neck_lt hJ hU hβ hη x l D.centre.pos.le
    (D.centre.lt 0) 3 hε
  filter_upwards [h1, h2] with n h1 h2 v hv
  have h3 := D.centre.isRep_sec v
  rw [hv] at h3
  change ‖v.1‖ < ε
  exact HolAtlas.norm_blocks_lt hε (fun i l => h1 i l _ (h3.1 i l)) fun x l =>
    ⟨by rw [(h3.2 x l).1]; exact (h2 x l).1, (h2 x l).2 _ (h3.2 x l).2⟩

/-! ## 6. The parameters `q_n` -/

omit [CompactSpace Q] [T2Space Q] in
/-- An isomorphism of the domain `S_a` which carries `⊕_a exp_u(η)` to `w` is an isomorphism of `α_q` onto `γ`. -/
lemma nonempty_iso {o : NodeOrder α.dom} {hβ : IsCutoff β} (hT : SmallDiskStructure.TorusConstituents α.dom)
    (p : D.params o hβ) {b : D.family.Param} (hb : b ∈ D.family.O) (h : D.surfPar p.1 = b) {γ : StableMap om m 3 (δ 0)}
    (Φ : (D.𝒟.glueC (D.gluePar hb).toPlumbing (D.family.𝔡.j b.2) (D.agreesOn_par hb)).Iso γ.dom)
    (hΦ : ∀ ζ : D.𝒟.Glued (D.gluePar hb).toPlumbing, D.L.ex ⟨D.𝒟.gluedMap (D.gluePar hb).toPlumbing β D.A.neckQ α.u ζ,
      D.𝒟.glueSection (E := E) D.A β (D.gluePar hb) (D.secOf p.1) ζ⟩ = γ.u (Φ.φ ζ)) :
    Nonempty (StableMap.Iso (GoodData.fam hT p) γ) := by
  subst h
  exact ⟨⟨Φ, fun ζ => ((GoodData.fam_u_eq hT p ζ).trans (hΦ ζ)).symm⟩⟩

/-- The sections `η_n` satisfy the constraints at the points of `Σ`. -/
lemma eventually_tangent {η : ℕ → Section E α.dom} (hη : ∀ᶠ n in atTop, C.InverseSection β ρ n (η n)) :
    ∀ᶠ n in atTop, ∀ z ∈ D.stabSet, (η n z : E) ∈ D.T.tangent (α.u z) (α.u z) := by
  have h1 : ∀ᶠ n in atTop, ∀ z ∈ D.stabSet, C.pull n z ∈ D.T.slice (α.u z) :=
    (D.stab.finite.eventually_all).2 fun z hz => C.slice z hz
  filter_upwards [hη, h1, C.eventually_core (T := D.stabSet) fun y hy x hyx =>
    disjoint_left.1 (D.deep.pts x) hy hyx] with n h2 h3 h4 z hz
  have hw := TargetCharts.value_mem hz
  obtain ⟨h5, h6⟩ := h2.core z (h4 z hz).1 (h4 z hz).2
  have h7 := rd_log_chart ρ (D.T.target_univ _ hw) (fun v => D.ex_eq _ hw v) (D.T.mem_source _ hw)
    (by rw [D.T.center _ hw, norm_zero]; norm_num) h5
  rw [← h6, D.T.center _ hw, sub_zero] at h7
  change rd (D.T.chart (α.u z)) (α.u z) (η n z) ∈ D.T.subspace (α.u z)
  rw [h7.2]
  exact (h3 z hz).2

include C hJ hU in
/-- **Convergence in the coordinates of the family is convergence of the parameters.**  For all large `n` the stable map `α_n`
is isomorphic to the member `α_{q_n}` of the good family, and `q_n = (a_n, v_n, η_n) → 0`. -/
theorem exists_params (o : NodeOrder α.dom) (hβ : IsCutoff β) (hT : SmallDiskStructure.TorusConstituents α.dom) :
    ∃ q : ℕ → D.params o hβ, (∀ᶠ n in atTop, Nonempty (StableMap.Iso (GoodData.fam hT (q n)) (αs n))) ∧
      Tendsto (fun n => (q n).1) atTop (𝓝 0) := by
  classical
  obtain ⟨ε₀, hε₀, h⟩ := exists_expRadius D.L D.g
  obtain ⟨ρ, -⟩ := h ε₀ hε₀ le_rfl
  set η : ℕ → Section E α.dom := fun n => if h : ∃ η, C.InverseSection β ρ n η then h.choose else 0 with hηd
  have hη : ∀ᶠ n in atTop, C.InverseSection β ρ n (η n) := by
    filter_upwards [C.eventually_exists_inverseSection (ρ := ρ) hJ hU hβ] with n h
    simp only [hηd, dif_pos h]; exact h.choose_spec
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 D.isOpen_U 0 D.zero_mem_U
  have key : ∀ᶠ n in atTop, ∃ p : D.params o hβ, D.surfPar p.1 = C.b n ∧ D.secOf p.1 = η n := by
    filter_upwards [hη, C.eventually_tangent hη, C.eventually_sec_lt hJ hU hβ hη hr, C.eventually_smallFor] with n h1 h2 h3 h4
    obtain ⟨v, hv⟩ := D.centre.exists_sec_eq h1.matching h1.cls
    obtain ⟨p, h5, h6, h7⟩ := D.exists_mem_params o hβ (C.mem n) h4 (hrU (mem_ball_zero_iff.2 (h3 v hv)))
      (by rw [hv]; exact h2) (by rw [hv]; exact h1.proj)
    exact ⟨⟨p, h5⟩, h6, h7.trans hv⟩
  set q : ℕ → D.params o hβ := fun n => if h : ∃ p : D.params o hβ, D.surfPar p.1 = C.b n ∧ D.secOf p.1 = η n then h.choose
    else ⟨0, D.zero_mem_params o hβ⟩ with hqd
  have hq : ∀ᶠ n in atTop, D.surfPar (q n).1 = C.b n ∧ D.secOf (q n).1 = η n := by
    filter_upwards [key] with n h
    simp only [hqd, dif_pos h]; exact h.choose_spec
  refine ⟨q, ?_, ?_⟩
  · filter_upwards [hη, hq] with n h1 h2
    exact nonempty_iso hT (q n) (C.mem n) h2.1 (C.iso n) fun ζ => by rw [h2.2]; exact h1.ex ζ
  · have h1 : Tendsto (fun n => D.surfPar (q n).1) atTop (𝓝 0) := C.lim.congr' (hq.mono fun n h => h.1.symm)
    have h2 : Tendsto (fun n => (q n).1.2.2) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [C.eventually_sec_lt hJ hU hβ hη hε, hq] with n h3 h4
      rw [dist_zero_right]
      exact h3 (D.incE (q n).1.2.2) h4.2
    exact ((continuous_fst.tendsto _).comp h1).prodMk_nhds (((continuous_snd.tendsto _).comp h1).prodMk_nhds h2)

end FamilyConvergence

end GWMemoir.General
