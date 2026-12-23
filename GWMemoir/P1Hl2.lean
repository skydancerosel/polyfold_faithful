import GWMemoir.P1Hl1
import GWMemoir.P1Hs17

/-!
# The condition of the closure theorem for the smooth charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84), for the
charts `Ψ_u(η) = (sphere3, ex(u, η))`, `‖η‖ < R` (`GWMemoir.P1Hs1`), at every smooth map `u` of the
class `[ℙ¹]` and for every `R`.

* `p1hl_wk_ball`: bounded sequences near `o` have weak limits near `o`;
* `p1hl_hs_conv`: `ex(u, η_n) → ex(u, η)` continuously for `η_n ⇀ η` weakly;
* `p1hl_hs_lim`: the object at `η` is the limit of the objects at `η_n`;
* **`p1hl_hs`**: the smooth charts satisfy `P1hlChart`.

The weight has to satisfy `0 < δ₀` (compactness of `H^{3,δ₀} → H^{2,0}`), as for all charts of the
memoir.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {l : Ultrafilter ℕ}

/-! ## 1. Weak limits in small balls -/

/-- **A sequence in a ball has a weak limit in the closed ball.** -/
lemma p1hl_wk_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : P1pqWL l E)
    {v : ℕ → E}
    {o : E} {ρ : ℝ} (h : ∀ n, ‖v n - o‖ ≤ ρ) : ∃ w, ‖w - o‖ ≤ ρ ∧ P1pqWk l v w := by
  have hb : ∀ n, ‖v n‖ ≤ ρ + ‖o‖ := fun n => by
    have h1 := norm_add_le (v n - o) o
    rw [sub_add_cancel] at h1
    linarith [h n]
  obtain ⟨w, hw⟩ := hE v _ hb
  refine ⟨w, p1pq_weak_norm (l := l) h fun f => ?_, hw⟩
  simp only [map_sub]
  exact (hw f).sub tendsto_const_nhds

/-- A sequence in a ball is bounded. -/
lemma p1hl_ball_bd {E : Type*} [NormedAddCommGroup E] {v : ℕ → E} {o : E} {ρ : ℝ}
    (h : ∀ n, ‖v n - o‖ ≤ ρ) (n : ℕ) : ‖v n‖ ≤ ρ + ‖o‖ := by
  have h1 := norm_add_le (v n - o) o
  rw [sub_add_cancel] at h1
  linarith [h n]

/-! ## 2. The smooth charts -/

section Smooth

variable (K : P1hsCen)

/-- Weak limits in `H^{3,δ₀}(S², u*TS²)`. -/
theorem p1hl_WL_hs (l : Ultrafilter ℕ) : P1pqWL l (K.C.W 0) :=
  p1pq_WL_sub (p1pq_WL_blocks (l := l) K.C.A K.C.δ K.C.h0 K.C.hmono)
    ((blocks K.C.A K.C.δ K.C.h0 K.C.hmono).levelSub (sectionSpace K.C.A K.C.δ K.C.h0 K.C.hmono) 0)
    ((blocks K.C.A K.C.δ K.C.h0 K.C.hmono).isClosed_levelSub
      (isClosed_sectionSpace K.C.A K.C.δ K.C.h0 K.C.hmono) 0)

variable {K} (hδ : 0 < K.C.δ 0)

include hδ in
/-- **`ex(u, η_n) → ex(u, η)` continuously** for `η_n ⇀ η`. -/
theorem p1hl_hs_conv {v : ℕ → K.C.W 0} {w : K.C.W 0} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R)
    (hv : P1pqWk l v w) : P1pqU l (fun n => p1hsU K.C (v n)) (p1hsU K.C w) := by
  intro y z hy
  let T : K.C.W 0 →L[ℝ] (blocks K.C.A K.C.δ K.C.h0 K.C.hmono) 0 :=
    ((blocks K.C.A K.C.δ K.C.h0 K.C.hmono).levelSub
      (sectionSpace K.C.A K.C.δ K.C.h0 K.C.hmono) 0).subtypeL
  have hT : ∀ x, IsRep (A := K.C.A) (δ := K.C.δ) (h0 := K.C.h0) (hmono := K.C.hmono)
      (p1g20Sec K.C x) (T x) := fun x => (p1g20Sec_spec K.C x).2
  have hTw : ∀ f : (blocks K.C.A K.C.δ K.C.h0 K.C.hmono) 0 →L[ℝ] ℝ,
      Tendsto (fun n => f (T (v n))) l (𝓝 (f (T w))) := p1pq_wk_comp hv T
  have hRT : ∀ n, ‖T (v n)‖ ≤ R := fun n => hR n
  clear_value T
  have h1 := p1pq_section_unif (X := sphere3) K.C.hu.continuous K.C.hmono hδ
    (fun n => (p1g20Sec_spec K.C (v n)).1) (fun n => hT (v n)) (p1g20Sec_spec K.C w).1 (hT w)
    hRT hTw hy
  exact (contMDiff_ncM_ex.continuous.tendsto _).comp h1

/-- The object at `η` as a marked sphere. -/
lemma p1hl_hs_read (d : ℝ) (x : K.C.W 0) : P1pqRead (p1hsStable K d x) (p1hsU K.C x) pt :=
  ⟨pt_injective, rfl, HEq.rfl⟩

include hδ in
/-- **The object at the weak limit is the limit of the objects.** -/
theorem p1hl_hs_lim (d : ℝ) {v : ℕ → K.C.W 0} {w : K.C.W 0} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R)
    (hv : P1pqWk l v w) : P1hlLim l (fun n => p1hsStable K d (v n)) (p1hsStable K d w) :=
  P1hlLim.of (fun n => p1hl_hs_read d (v n)) (Or.inl ⟨p1pqT0OfU (fun _ => p1pqIdAut)
    (V := fun n => p1hsU K.C (v n)) (v := p1hsU K.C w) (fun _ _ => rfl) (p1hl_hs_conv hδ hR hv)
    (p1hsU_continuous K.C w) pt (fun _ => tendsto_const_nhds) pt_injective, p1hl_hs_read d w⟩)

include hδ in
/-- **The smooth charts satisfy the condition of the closure theorem**, for every radius. -/
theorem p1hl_hs (R d : ℝ) : P1hlChart (p1hsMap K R d) := fun q => by
  have hOM : Topology.IsOpenEmbedding fun b : p1ggcO K.C.W R => b.down.1 :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding
  constructor
  · refine ⟨{x | ‖x.down.1 - q.down.1‖ < 1}, isOpen_lt
      (hOM.continuous.sub continuous_const).norm continuous_const, by simp, fun l p hp _ hpq => ?_⟩
    exact p1hl_hs_lim hδ d (p1hl_ball_bd fun n => (hp n).le)
      (p1pq_wk_of_tendsto ((hOM.continuous.tendsto q).comp hpq))
  · intro N hN
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hOM.isOpenMap.image_mem_nhds hN)
    refine ⟨{x | ‖x.down.1 - q.down.1‖ < ε / 2}, isOpen_lt
      (hOM.continuous.sub continuous_const).norm continuous_const, by simpa using hε,
      fun l p hp _ => ?_⟩
    obtain ⟨w, hw, hv⟩ := p1hl_wk_ball (p1hl_WL_hs K l) fun n => (hp n).le
    obtain ⟨q', hq', e⟩ := hball (mem_ball_iff_norm.2 (hw.trans_lt (half_lt_self hε)))
    refine ⟨q', hq', ?_⟩
    change q'.down.1 = w at e
    rw [← e] at hv
    exact p1hl_hs_lim hδ d (p1hl_ball_bd fun n => (hp n).le) hv
  · exact subset_closure rfl

end Smooth

end GWMemoir
