import GWMemoir.P1Kw22

/-!
# The centres of the memoir's bundle charts for a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, for the target
`(S², J)`, with `ψ : (S², jStd) → (S², J)` biholomorphic.

* **`P1jcUnif.cen`**: a centre `ψ ∘ u` with one node, with its local addition, the frame `dψ ∘ Θ`
  and the chart `χ` at the nodal value, gives the centre `u` with the pulled back data;
* **`p1kwS_J`**, **`p1kwN_J`**: so for all data in terms of `J` the total family contains the charts
  whose images are the memoir's bundle charts for these data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)

lemma P1jcUnif.pc_source (χ : OpenPartialHomeomorph S2 E2) (q : S2) :
    q ∈ (U.pc χ).source ↔ U.ψ q ∈ χ.source := by
  rw [P1jcUnif.pc, OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage]
  rfl

lemma P1jcUnif.pc_target (χ : OpenPartialHomeomorph S2 E2) (w : E2) :
    w ∈ (U.pc χ).target ↔ w ∈ χ.target := by
  rw [P1jcUnif.pc, OpenPartialHomeomorph.trans_target]
  simp

lemma P1jcUnif.pc_atlas {χ : OpenPartialHomeomorph S2 E2}
    (h : χ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) : U.pc χ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas h).comp U.smooth.contMDiffOn
      fun q hq => (U.pc_source χ q).1 hq
  · exact U.smooth_symm.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas h).mono
      fun w hw => (U.pc_target χ w).1 hw)

/-- **The centre `ψ ∘ u` gives the centre `u`** with the pulled back data. -/
theorem P1jcUnif.cen {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2}
    (h : P1kjCen L (fun z => U.ψ (u z)) (fun z => (p1jcD U.ψ (u z)).comp (Θ z)) χ) :
    P1kjCen (U.pullL L) u Θ (U.pc χ) := by
  have hu : ∀ {v : S2 → S2}, ContMDiff 𝐈 𝐈 ∞ (fun y => U.ψ (v y)) → ContMDiff 𝐈 𝐈 ∞ v :=
    fun {v} k => (U.smooth_symm.comp k).congr fun y => (U.ψ.symm_apply_apply (v y)).symm
  have hf : ∀ {v b : S2 → S2} {A : S2 → E2 →L[ℝ] E2}, ContMDiff 𝐈 𝐈 ∞ (fun y => U.ψ (v y)) →
      ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞
        (fun y => p1wiHat (b y) (U.ψ (v y)) ((p1jcD U.ψ (v y)).comp (A y))) →
      ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (v y) (A y) := by
    intro v b A k1 k2
    refine (((p1kw_hatD_smooth U.ψ.symm).comp k1).clm_comp k2).congr fun y => ?_
    refine Eq.trans ?_ (p1wiHat_comp (b y) (U.ψ (v y)) (U.ψ.symm (U.ψ (v y))) _ _)
    rw [U.ψ.symm_apply_apply]
    refine congrArg (p1wiHat (b y) (v y)) (ContinuousLinearMap.ext fun w => ?_)
    exact (U.D_symm (v y) (A y w)).symm
  obtain ⟨r, hr, ha⟩ := h.affine
  exact {
    u_main := hu h.u_main
    u_ghost := hu h.u_ghost
    node := U.ψ.injective h.node
    frame_main := hf (b := fun y => y) h.u_main h.frame_main
    frame_ghost := hf (b := fun _ => pt 2) h.u_ghost h.frame_ghost
    frame_inj := fun z v w k => h.frame_inj z (congrArg (p1jcD U.ψ (u z)) k)
    atlas := U.pc_atlas h.atlas
    chart := ⟨(U.pc_source χ _).2 h.chart.1, h.chart.2⟩
    affine := ⟨r, hr, fun p hp h1 V hV => by
      have e := U.pc_dp χ p V
      have k := ha (U.ψ p) ((U.pc_source χ p).1 hp) h1 (p1jcD U.ψ p V)
        (by
          rw [norm_tangentSpace_vectorSpace] at hV ⊢
          have k : ‖p1kwDp (U.pc χ) p V‖ < r := hV
          rw [e] at k; exact k)
      rw [← U.pullL_ex L] at k
      exact ⟨(U.pc_source χ _).2 k.1, k.2.trans (congrArg (χ (U.ψ p) + ·) e.symm)⟩⟩
    near_main := h.near_main.mono fun y k v => (U.pc_dp χ _ _).trans (k v)
    near_ghost := h.near_ghost.mono fun y k v => (U.pc_dp χ _ _).trans (k v) }

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **The bundle charts at the smooth maps on `S²` for data in terms of `J`**: for every local
addition `L`, every trivialisation `Γ` along it which is complex linear for `J`, every centre
`ψ ∘ u` and every small radius the family contains a memoir's bundle chart for the pulled back data. -/
theorem p1kwS_J {L : LocalAddition E2 S2} (T : P1kwTrJ J L) (u : P1hsSm) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∃ j : P1kwIdx B Q, P1kwChartS Q (T.pull U) u r (p1kwFam j) :=
  ⟨_, p1kwεS_pos (B := B) (Q := Q) (T.pull U) u, fun _ hr hle => ⟨_, p1kwFam_S _ u hr hle⟩⟩

/-- **The bundle charts at the smooth maps with one node for data in terms of `J`**: the local
addition, the frame, the chart `χ` at the nodal value, the trivialisation `Γ`, complex linear for
`J`, and the centre `ψ ∘ u`, where `u` is normalized. -/
theorem p1kwN_J (hQ : P1kdEx Q) (X : P1kwGJ J) {L : LocalAddition E2 S2}
    {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCen L (fun z => U.ψ (u z)) (fun z => (p1jcD U.ψ (u z)).comp (Θ z)) χ)
    (hcu : Continuous u) (lab : Fin 3) {w : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodN (B.CN.δ 0) w) :
    ∃ (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r)
      (y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0)
      (S : ℝ), D.lab = lab ∧ ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε → s ≤ 1 / 2 ∧
        ∃ j : P1kwIdx B Q, P1kwChartN Q h hc (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S r s
          (p1kwFam j) := by
  obtain ⟨⟨D, h, hc, hq, hR, X', L', u', Θ', ψ', hC', y₀, S, hN⟩, h1, h2, h3, h4, h5, h6⟩ :=
    p1kwNIdx_exists hQ (X.pull U) (U.cen hC) hcu lab hu
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h2 h3 h4 h5 h6
  let j : P1kwNIdx B Q := ⟨D, h, hc, hq, hR, _, _, _, _, _, hC', y₀, S, hN⟩
  exact ⟨D, h, hc, y₀, S, h1, p1kwεN j, p1kwεN_pos j, fun r s hr hs hr' hs' =>
    ⟨hs'.trans (min_le_right _ _), _, p1kwFam_N j hr hs hr' hs'⟩⟩

end GWMemoir
