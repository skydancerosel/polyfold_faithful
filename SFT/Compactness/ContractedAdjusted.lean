import SFT.Compactness.Contraction
import GWMemoir.General.BubbleTreeCentres

/-!
# `Contracted` for another presentation with the same limit surface

* `isUnstableComponent_congr`: whether a component is unstable does not depend on the point.
* **`Contracted.of_adjusted`**: the property `Contracted` is kept if the presentation is changed by diffeomorphisms of the limit surface which converge to the identity and preserve the components, and the parameters vanish at the same nodes.
-/

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] {ν : ∀ n, Measure (Y n).S}

/-- Whether a component is unstable does not depend on the point of the component. -/
theorem isUnstableComponent_congr {X : NodalSurface M} {x y : X.S} (h : connectedComponent x = connectedComponent y) (hx : X.IsUnstableComponent x) : X.IsUnstableComponent y := by
  unfold NodalSurface.IsUnstableComponent at hx ⊢
  rwa [h] at hx

/-- **`Contracted` for a changed presentation.** -/
theorem Contracted.of_adjusted {D : GluedSeq Y} (h : Contracted D ν) {N : ℕ} {P : GluedPresentation D.X fun n => Y (n + N)} {f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) D.X.S D.X.S ∞}
    (htoY : ∀ n, ∀ q ∈ P.𝒟.dom (P.c n), P.toY n q = D.toY (n + N) (f n q)) (hpar : ∀ n x, (P.c n).at' x = 0 ↔ (D.c (n + N)).at' x = 0)
    (hconv : ∀ q, SmoothConvAt E2 E2 atTop (fun n => f n) (fun q => q) q) (hcomp : ∀ n q, f n q ∈ connectedComponent q) : Contracted P.toGluedSeq fun n => ν (n + N) := by
  -- the points without area are the same
  have hnull : ∀ p ∉ nodalPts D.X, NullAt P.toGluedSeq (fun n => ν (n + N)) p → NullAt D ν p := fun p hp h0 => by
    have h1 : Tendsto (fun z : ℕ × D.X.S => (f z.1).symm z.2) (atTop ×ˢ 𝓝 p) (𝓝 p) := (smoothConvAt_symm_id hconv p).tendsto
    have h2 : Tendsto (fun z : ℕ × D.X.S => (z.1, (f z.1).symm z.2)) (atTop ×ˢ 𝓝 p) (atTop ×ˢ 𝓝 p) := tendsto_fst.prodMk h1
    refine NullAt.of_shift (N := N) (hN := strictMono_shift N) (NullAt.of_transfer (D' := D.comp (strictMono_shift N)) h0 (F := fun z => (f z.1).symm z.2) h1 ?_)
    filter_upwards [h2.eventually (P.eventually_mem_dom hp)] with z hz
    exact (htoY z.1 _ hz).trans (congrArg (D.toY (z.1 + N)) ((f z.1).apply_symm_apply z.2))
  have hred : ∀ x₀, (∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt P.toGluedSeq (fun n => ν (n + N)) p) → ∀ p ∈ connectedComponent x₀, p ∉ D.X.special → NullAt D ν p := fun x₀ hx p hp hps =>
    hnull p (fun h1 => hps (Or.inr h1)) (hx p hp hps)
  refine ⟨fun x => (h.dichotomy x).imp (fun h1 n => (hpar n x).2 (h1 _)) fun h1 n h2 => h1 _ ((hpar n x).1 h2), fun x₀ hu h0 x hx n => (hpar n x).2 (h.unresolved x₀ hu (hred x₀ h0) x hx _), fun x₀ hu h0 n => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.component x₀ hu (hred x₀ h0) (n + N)
  obtain ⟨hd, him⟩ := image_component (P := P) (n := n) (x₀ := x₀) fun x hx => (hpar n x).2 (h.unresolved x₀ hu (hred x₀ h0) x hx _)
  have h5 : connectedComponent (P.toY n x₀) = connectedComponent (D.toY (n + N) x₀) := by
    refine (connectedComponent_eq ?_).symm
    rw [htoY n x₀ (hd x₀ mem_connectedComponent), ← h1]
    exact ⟨_, hcomp n x₀, rfl⟩
  refine ⟨him, isUnstableComponent_congr h5.symm h2, ?_, ?_⟩
  · exact (congrArg (ν (n + N)) h5).trans h3
  · exact (congrArg (fun Z : Set (Y (n + N)).S => ((Y (n + N)).special ∩ Z).ncard) h5).trans h4

end SFT.Compactness
