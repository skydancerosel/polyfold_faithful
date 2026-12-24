import GWMemoir.General.CRSectionLifted
import GWMemoir.General.NearbySections

/-!
# Maps near a glued map are glued from sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (3.1), Theorem 3.13, and Proposition 4.9.

Let `S_a` be a glued surface, `⊕_a u` the glued map, and `w : S_a → Q` a map of class `(3, δ)` which is uniformly close to
`⊕_a u`.  Then `w = ⊕_a exp_u(η)` for a section `η` along `u` of class `(3, δ)` with `π_a η = η`.

* `rd_log_chart`: over the balls of radius `4` in the charts `ψ_x` the inverse of the exponential map is the difference in
  the chart.
* **`exists_glued_section`**: the section `η`, with its values `exp_{u(p)}^{-1}(w(p))` off the middle parts of the necks and
  its readings `unglueVal` on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)
open GWMemoir.General.HolAtlas (rd rdInv rd_rdInv rdInv_rd rd_injective)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The exponential map is the addition in the chart `ψ`** over the ball of radius `4`. -/
def AddsIn (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E) : Prop :=
  ∀ v : TangentBundle 𝓘(ℝ, E) Q, v.proj ∈ ψ.source → ‖ψ v.proj‖ < 4 → L.ex v = chartAdd ψ v

/-- **There its inverse is the difference in the chart.** -/
theorem rd_log_chart {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ.target = univ) (hL : AddsIn L ψ) {q q' : Q} (hq : q ∈ ψ.source) (hq4 : ‖ψ q‖ < 4)
    (h : (q, q') ∈ ρ.pair.target) : q' ∈ ψ.source ∧ rd ψ q ((ρ.log (q, q')).2 : E) = ψ q' - ψ q := by
  have hp : (ρ.log (q, q')).proj = q := ρ.log_proj h
  have h1 := hL (ρ.log (q, q')) (by rw [hp]; exact hq) (by rw [hp]; exact hq4)
  rw [ρ.ex_log h, chartAdd, vecCoord, hp] at h1
  have h2 : ∀ y : E, y ∈ ψ.target := fun y => by rw [hψ]; trivial
  have h3 : q' = ψ.symm (ψ q + rd ψ q ((ρ.log (q, q')).2 : E)) := h1
  refine ⟨h3 ▸ ψ.map_target (h2 _), ?_⟩
  have h4 : ψ q' = ψ q + rd ψ q ((ρ.log (q, q')).2 : E) :=
    (congrArg ψ h3).trans (ψ.right_inv (h2 _))
  rw [h4]; abel

namespace SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {k : ℕ} {δ : ℝ}
  {𝒟 : SmallDiskStructure X} {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {κ : AlmostComplexStructure E2 X.S} {x : nodalPts X} {p : X.S} {σ : ℝ} {T : Set X.S}
  {L : LocalAddition E Q} {g : RiemMetric E Q}
  (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)

include h hβ

/-- `⊕_a u` on the part `0 ≤ s < R` of a neck. -/
lemma chart_gluedMap_neckMap (h0 : a.toPlumbing.at' x ≠ 0) {q : ℝ × ℝ} (h1 : 0 ≤ q.1) (h2 : q.1 < HolAtlas.lenAt a.1 x) :
    𝒟.neckMap a.toPlumbing x (expPolar q) = 𝒟.proj a.toPlumbing (A.neckPt x q) ∧
    𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing (A.neckPt x q)) ∈ (A.neckQ x).source ∧
    A.neckQ x (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing (A.neckPt x q))) =
      glueVal β (HolAtlas.lenAt a.1 x) (glTwist (a.1 (nodeOf x))) (A.neckU x) (A.neckU (partner x)) q := by
  have h0' := at_ne_zero_iff.1 h0
  have h4 := HolAtlas.four_lt_lenAt a.2 h0'
  rcases h1.eq_or_lt with hq | hq
  · obtain ⟨h3, -, h5⟩ := neckMap_zero (β := β) h hβ h0' q.2
    have e : q = (0, q.2) := Prod.ext hq.symm rfl
    rw [e]
    refine ⟨h3, by rw [h5]; exact A.neck_image x _ (A.neckPt_mem le_rfl), ?_⟩
    rw [h5, glueVal, Neck.βa_one hβ (by simp only; linarith), one_smul, sub_self, zero_smul, add_zero]; rfl
  · obtain ⟨h5, h6, h7⟩ := neckPt_mem_neck h h0 hq h2
    refine ⟨?_, gluedMap_mem_source h hβ h0 h6 h5, chart_gluedMap_neckPt h hβ h0 hq h2⟩
    have h3 : ‖a.toPlumbing.at' x‖ < ‖expPolar q‖ := by
      rw [at_eq_expPolar h0]; exact norm_expPolar_lt_iff.2 h2
    rw [neckMap_of_lt h3, h.neckPt_eq]

/-- The values of `⊕_a u` in the chart are small on the necks. -/
lemma norm_chart_gluedMap_lt (hu1 : ∀ x, ∀ p ∈ 𝒟.cdisk x 1, ‖A.neckQ x (u p)‖ < 4) {q : ℝ × ℝ}
    (h1 : 0 ≤ q.1) (h2 : q.1 ≤ HolAtlas.lenAt a.1 x) :
    ‖glueVal β (HolAtlas.lenAt a.1 x) (glTwist (a.1 (nodeOf x))) (A.neckU x) (A.neckU (partner x)) q‖ < 4 := by
  have h3 : ∀ (y : nodalPts X) (q : ℝ × ℝ), 0 ≤ q.1 → ‖A.neckU y q‖ < 4 := fun y q hq => by
    refine hu1 y _ ?_
    rw [← h.deep_zero]
    exact HolAtlas.mem_deep_zero.2 (by
      have := A.mem_neck_target (x := y) hq
      refine ⟨(A.neck y).map_target this, ?_⟩
      rw [HolAtlas.neckPt, (A.neck y).right_inv this, norm_expPolar]
      exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
  have h4 := h3 x q h1
  have h5 := h3 (partner x) (HolAtlas.lenAt a.1 x - q.1, glTwist (a.1 (nodeOf x)) - q.2) (sub_nonneg.2 h2)
  have h6 := convex_ball (0 : E) 4 (mem_ball_zero_iff.2 h4) (mem_ball_zero_iff.2 h5) (hβ.mem _).1
    (sub_nonneg.2 (hβ.mem _).2) (add_sub_cancel (β (q.1 - HolAtlas.lenAt a.1 x / 2)) 1)
  exact mem_ball_zero_iff.1 h6

/-- **A map near `⊕_a u` is `⊕_a exp_u(η)`** for a section `η` of class `(k, δ)` with `π_a η = η`. -/
theorem exists_glued_section (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hu : MapClass (E := E) k δ u)
    (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hD : A.DeepNecks σ T) (hs : HolAtlas.SmallFor σ a.1)
    (hκ : 𝒟.AgreesOn κ) (ρ : ExpRadius L g) (hL : ∀ x, AddsIn L (A.neckQ x))
    (hu1 : ∀ x, ∀ p ∈ 𝒟.cdisk x 1, ‖A.neckQ x (u p)‖ < 4) {w : 𝒟.Glued a.toPlumbing → Q}
    (hw : MapClass (X := 𝒟.glue a κ hκ) (E := E) k δ w)
    (hwn : ∀ x y, s(x, y) ∈ (𝒟.glue a κ hκ).nodes → w x = w y)
    (hc : ∀ ζ, (𝒟.gluedMap a.toPlumbing β A.neckQ u ζ, w ζ) ∈ ρ.pair.target) :
    ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧ HolAtlas.projSec A β a.1 η = η ∧ SecClass k δ u η ∧
      (∀ ζ, L.ex ⟨𝒟.gluedMap a.toPlumbing β A.neckQ u ζ, 𝒟.glueSection (E := E) A β a η ζ⟩ = w ζ) ∧
      (∀ p ∈ 𝒟.dom a.toPlumbing, (∀ x, a.toPlumbing.at' x ≠ 0 → p ∈ 𝒟.disk x 1 →
        (logE (𝒟.chart x p)).1 ≤ HolAtlas.lenAt a.1 x / 2 - 1) →
          (η p : E) = (ρ.log (u p, w (𝒟.proj a.toPlumbing p))).2) ∧
      ∀ x, a.toPlumbing.at' x ≠ 0 → ∃ M : E,
        M = (∫ t in Ioc (0 : ℝ) 1, (A.neckQ x (w (𝒟.proj a.toPlumbing (A.neckPt x (HolAtlas.lenAt a.1 x / 2, t)))) -
          glueVal β (HolAtlas.lenAt a.1 x) (glTwist (a.1 (nodeOf x))) (A.neckU x) (A.neckU (partner x))
            (HolAtlas.lenAt a.1 x / 2, t))) ∧
        rd (A.neckQ x) (u x.1) (η x.1) = M ∧
        (∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ HolAtlas.lenAt a.1 x / 2 + 1 → A.nv η x q = unglueVal β (HolAtlas.lenAt a.1 x) M
          (fun q => A.neckQ x (w (𝒟.proj a.toPlumbing (A.neckPt x q))) -
            glueVal β (HolAtlas.lenAt a.1 x) (glTwist (a.1 (nodeOf x))) (A.neckU x) (A.neckU (partner x)) q) q) ∧
        ∀ q : ℝ × ℝ, HolAtlas.lenAt a.1 x / 2 + 1 ≤ q.1 → A.nv η x q = M := by
  have huc := hu.continuous
  set U := 𝒟.gluedMap a.toPlumbing β A.neckQ u with hU
  have hUc : MapClass (X := 𝒟.glue a κ hκ) (E := E) k δ U :=
    mapClass_gluedMap hκ hβ h.glueCharts (longNecks_toPlumbing a) hk hu
  set Z : Section E (𝒟.glue a κ hκ) := logSec ρ U w with hZ
  have hZ1 : SecClass k δ U Z := secClass_logSec hk hUc hw hc
  have hZ2 : IsContSection U Z := hZ1.isContSection hk hUc.continuous
  have hZ3 : IsMatchingSection (𝒟.glue a κ hκ) Z :=
    isMatching_logSec (gluedMap_matching hκ hβ h.glueCharts hun) hwn
  set ζ := 𝒟.readSec A β a Z with hζ
  have hζg : A.IsGluedSection a.1 ζ := isGluedSection_readSec h hβ hκ huc hZ2 hZ3
  set η : Section E X := A.unglueSec β a.1 ζ with hη
  have hA := h.disjointNecks
  have hs1 : ∀ n, ‖a.1 n‖ < 1 / 2 := fun n => (hs n).1
  have h1 : IsContSection u η := HolAtlas.isContSection_unglueSec hA hs1 hβ hζg huc
  have h2 : IsMatchingSection X η := HolAtlas.isMatchingSection_unglueSec hA hs1 hζg hun
  have h3 : HolAtlas.projSec A β a.1 η = η := HolAtlas.projSec_unglueSec hA hβ hζg hD hs huc
  have h4 : 𝒟.glueSection (E := E) A β a η = Z := by
    rw [glueSection, hη, HolAtlas.totalGlue_unglueSec hA hs1 hβ hζg]
    exact descSec_readSec h hβ hκ huc hZ2 hZ3
  have h5 : SecClass k δ u η :=
    (secClass_glueSection_iff h hβ hD hs hκ hk hδ hu ⟨h1, h2, h3⟩).1 (by rw [h4]; exact hZ1)
  have h6 : ∀ ζ, L.ex ⟨U ζ, Z ζ⟩ = w ζ := fun ζ => congrFun (expMap_logSec (X := 𝒟.glue a κ hκ) (ρ := ρ) hc) ζ
  -- the reading of `Z` on the necks
  have key : ∀ x, a.toPlumbing.at' x ≠ 0 → ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 < HolAtlas.lenAt a.1 x → ζ.2 x q =
      A.neckQ x (w (𝒟.proj a.toPlumbing (A.neckPt x q))) -
        glueVal β (HolAtlas.lenAt a.1 x) (glTwist (a.1 (nodeOf x))) (A.neckU x) (A.neckU (partner x)) q := by
    intro x h0 q hq hq'
    obtain ⟨a1, a2, a3⟩ := chart_gluedMap_neckMap h hβ h0 hq hq'
    rw [hζ, readSec_neck (at_ne_zero_iff.1 h0) ⟨hq, hq'.le⟩, a1, ← a3]
    exact (rd_log_chart ρ (h.onto x) (hL x) a2 (by rw [a3]; exact norm_chart_gluedMap_lt h hβ hu1 hq hq'.le) (hc _)).2
  have hnv : ∀ x, a.toPlumbing.at' x ≠ 0 → ∀ q : ℝ × ℝ, 0 ≤ q.1 → A.nv η x q = HolAtlas.unglueNeck β a.1 ζ x q :=
    fun x h0 q hq => HolAtlas.nv_unglueSec hA hs1 hβ hζg (at_ne_zero_iff.1 h0) hq
  refine ⟨η, h1, h2, h3, h5, fun ζ => by rw [h4]; exact h6 ζ, fun p hp hn => ?_, fun x h0 => ?_⟩
  · -- off the middle parts of the necks
    have e1 : U (𝒟.proj a.toPlumbing p) = u p := gluedMap_near h hβ hp hn
    by_cases hx : ∃ x, a.toPlumbing.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
    · obtain ⟨x, h0, hx⟩ := hx
      have h0' := at_ne_zero_iff.1 h0
      have hr := relAt_of_mem_dom hp h0 hx
      have hR := HolAtlas.four_lt_lenAt a.2 h0'
      set q := logE (𝒟.chart x p) with hq
      have hqp : A.neckPt x q = p := by rw [h.neckPt_eq, hq, expPolar_logE hr.chart_ne_zero, pt_chart hx.1]
      have hq0 : 0 < q.1 := hr.logE_pos
      have hq1 : q.1 ≤ HolAtlas.lenAt a.1 x / 2 - 1 := hn x h0 hx
      have e2 := hnv x h0 q hq0.le
      have hup : u p ∈ (A.neckQ x).source := A.neck_image x p (by rw [h.neck]; exact hx.1)
      rw [HolAtlas.nv, hqp, HolAtlas.unglueNeck, unglueVal, Neck.βa_one hβ hq1,
        show F3 1 = 1 by simp [F3], sub_self, zero_smul, zero_add, one_smul, stripExt_of_mem ⟨hq0.le, by linarith⟩,
        hζ, readSec_neck h0' ⟨hq0.le, by linarith⟩, (chart_gluedMap_neckMap h hβ h0 hq0.le (by linarith)).1, hqp] at e2
      change rd (A.neckQ x) (u p) (η p) = rd (A.neckQ x) (U (𝒟.proj a.toPlumbing p))
        ((ρ.log (U (𝒟.proj a.toPlumbing p), w (𝒟.proj a.toPlumbing p))).2 : E) at e2
      rw [e1] at e2
      exact rd_injective (A.neckQ_mem x) hup e2
    · push Not at hx
      have hcore : p ∈ A.glueCore a.1 := (HolAtlas.mem_glueCore_iff_disk h).2 hx
      rw [hη, HolAtlas.unglueSec_core ζ hcore, hζ, readSec_core hcore]
      change ((ρ.log (U (𝒟.proj a.toPlumbing p), w (𝒟.proj a.toPlumbing p))).2 : E) = _
      rw [e1]
  · have h0' := at_ne_zero_iff.1 h0
    have hR := HolAtlas.four_lt_lenAt a.2 h0'
    refine ⟨HolAtlas.glueMean a.1 ζ x, ?_, ?_, fun q hq hq' => ?_, fun q hq => ?_⟩
    · rw [HolAtlas.glueMean]
      exact integral_congr_ae (.of_forall fun t => key x h0 _ (by simp only; linarith) (by simp only; linarith))
    · have h7 := HolAtlas.rd_unglueSec hA hs1 hβ hζg h0' (A.self_mem_deep x 0)
      rwa [HolAtlas.unglueCap, if_pos rfl] at h7
    · rw [hnv x h0 q hq, HolAtlas.unglueNeck, unglueVal, unglueVal, stripExt_of_mem ⟨hq, by linarith⟩,
        key x h0 q hq (by linarith)]
    · rw [hnv x h0 q (by linarith), HolAtlas.unglueNeck, unglueVal, Neck.βa_zero hβ hq, show F3 0 = 0 by simp [F3],
        zero_smul, sub_zero, one_smul, add_zero]

end SmallDiskStructure

end GWMemoir.General
