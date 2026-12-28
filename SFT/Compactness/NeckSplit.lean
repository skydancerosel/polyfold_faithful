import SFT.Compactness.NeckForm

/-!
# The parts of a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  When a trivial cylinder is inserted in a neck, the neck is divided in two shorter necks.  The proofs are ours.

* `DecaysBoth.point`, `decaysBoth_of_point`: the form of a map on a neck, stated at each point.
* **`DecaysBoth.sub`**: a map which has the form of a model on a neck has it on each shorter neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {N : ℕ}

/-- The map is smooth at `p`, with three derivatives at most `b`. -/
def SmallAt (f : ℝ × ℝ → SFT.Tgt N) (b : ℝ) (p : ℝ × ℝ) : Prop := ContDiffAt ℝ ∞ f p ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j f p‖ ≤ b

theorem SmallAt.mono {f : ℝ × ℝ → SFT.Tgt N} {b b' : ℝ} {p : ℝ × ℝ} (h : SmallAt f b p) (hb : b ≤ b') : SmallAt f b' p := ⟨h.1, fun j hj => (h.2 j hj).trans hb⟩

theorem SmallAt.shift {f : ℝ × ℝ → SFT.Tgt N} {b : ℝ} {p v : ℝ × ℝ} (h : SmallAt f b (p + v)) : SmallAt (fun z => f (z + v)) b p := by
  refine ⟨ContDiffAt.comp (g := f) p h.1 (contDiffAt_id.add contDiffAt_const), fun j hj => ?_⟩
  rw [iteratedFDeriv_comp_add_right]; exact h.2 j hj

theorem SmallAt.neg {f : ℝ × ℝ → SFT.Tgt N} {b : ℝ} {p : ℝ × ℝ} (h : SmallAt f b (-p)) : SmallAt (fun z => f (-z)) b p := by
  refine ⟨ContDiffAt.comp (g := f) p h.1 contDiffAt_id.neg, fun j hj => ?_⟩
  have h1 := (LinearIsometryEquiv.neg ℝ (E := ℝ × ℝ)).norm_iteratedFDeriv_comp_right (𝕜 := ℝ) f p j
  exact h1.le.trans (h.2 j hj)

theorem SmallAt.reflect {f : ℝ × ℝ → SFT.Tgt N} {b : ℝ} {p v : ℝ × ℝ} (h : SmallAt f b (v - p)) : SmallAt (fun z => f (v - z)) b p := by
  have h1 : SmallAt (fun z => f (z + v)) b (-p) := SmallAt.shift (by rwa [neg_add_eq_sub])
  have h2 := h1.neg
  simpa only [neg_add_eq_sub] using h2

variable {S C μ R : ℝ} {fin : Prop} {F G : ℝ × ℝ → SFT.Tgt N}

/-- **The form of the map at a point of the neck** whose distance from both ends is at least `d`. -/
theorem DecaysBoth.point (h : DecaysBoth S C μ fin R F G) (hC : 0 ≤ C) (hμ : 0 ≤ μ) {p : ℝ × ℝ} (h1 : S < p.1) (h2 : fin → p.1 < R - S) {d : ℝ} (hd : d ≤ p.1) (hd' : fin → d ≤ R - p.1) :
    SmallAt (fun z => F z - G z) (C * Real.exp (-(μ * d))) p ∧ F (p.1, p.2 + 1) - G (p.1, p.2 + 1) = F p - G p := by
  have hexp : ∀ e, d ≤ e → C * Real.exp (-(μ * e)) ≤ C * Real.exp (-(μ * d)) := fun e he => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left he hμ))) hC
  by_cases h3 : fin → p.1 < R / 2 + 2
  · refine ⟨⟨(h.left.smooth p ⟨h1, h3⟩).contDiffAt ((isOpen_decay S fin R).mem_nhds ⟨h1, h3⟩), fun j hj => (h.left.bound j hj p h1 h3).trans (hexp _ hd)⟩, h.left.periodic p.1 p.2 h1 h3⟩
  · push_neg at h3
    obtain ⟨hf, h3⟩ := h3
    have h4 := h.right hf 0
    have h5 : S < R - p.1 := by linarith [h2 hf]
    have h6 : fin → R - p.1 < R / 2 + 2 := fun _ => by linarith
    have h7 : SmallAt (fun z : ℝ × ℝ => F (R - z.1, 0 - z.2) - G (R - z.1, 0 - z.2)) (C * Real.exp (-(μ * d))) ((R, 0) - p) :=
      ⟨(h4.smooth ((R, 0) - p) ⟨h5, h6⟩).contDiffAt ((isOpen_decay S fin R).mem_nhds ⟨h5, h6⟩), fun j hj => (h4.bound j hj ((R, 0) - p) h5 h6).trans (hexp _ (hd' hf))⟩
    refine ⟨?_, ?_⟩
    · have h8 := h7.reflect
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel, Prod.mk.eta] using h8
    · have h8 := h4.periodic (R - p.1) (-p.2 - 1) h5 h6
      simp only [sub_sub_cancel] at h8
      rw [show (0 : ℝ) - (-p.2 - 1 + 1) = p.2 by ring, show (0 : ℝ) - (-p.2 - 1) = p.2 + 1 by ring] at h8
      exact h8.symm

/-- **The form of the map on the neck from the form at each point.** -/
theorem decaysBoth_of_point (h : ∀ p : ℝ × ℝ, S < p.1 → (fin → p.1 < R - S) → ∀ d ≤ p.1, (fin → d ≤ R - p.1) → SmallAt (fun z => F z - G z) (C * Real.exp (-(μ * d))) p ∧ F (p.1, p.2 + 1) - G (p.1, p.2 + 1) = F p - G p)
    (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hS : fin → 2 * S + 4 ≤ R) : DecaysBoth S (C * Real.exp (4 * μ)) μ fin R F G := by
  have hexp : ∀ e : ℝ, C * Real.exp (-(μ * (e - 4))) = C * Real.exp (4 * μ) * Real.exp (-(μ * e)) := fun e => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ p : ℝ × ℝ, S < p.1 → (fin → p.1 < R / 2 + 2) → SmallAt (fun z => F z - G z) (C * Real.exp (4 * μ) * Real.exp (-(μ * p.1))) p ∧ F (p.1, p.2 + 1) - G (p.1, p.2 + 1) = F p - G p := fun p h1 h2 => by
    rw [← hexp]
    exact h p h1 (fun hf => by linarith [h2 hf, hS hf]) _ (by linarith) fun hf => by linarith [h2 hf]
  refine ⟨⟨fun p hp => (key p hp.1 hp.2).1.1.contDiffWithinAt, fun s t h1 h2 => (key (s, t) h1 h2).2, fun j hj p h1 h2 => (key p h1 h2).1.2 j hj⟩, fun hf ϑ => ?_⟩
  have key' : ∀ p : ℝ × ℝ, S < p.1 → (fin → p.1 < R / 2 + 2) → SmallAt (fun z : ℝ × ℝ => F (R - z.1, ϑ - z.2) - G (R - z.1, ϑ - z.2)) (C * Real.exp (4 * μ) * Real.exp (-(μ * p.1))) p := fun p h1 h2 => by
    rw [← hexp]
    exact SmallAt.reflect (f := fun z => F z - G z) (v := (R, ϑ)) (h ((R, ϑ) - p) (by change S < R - p.1; linarith [h2 hf, hS hf]) (fun _ => by change R - p.1 < R - S; linarith) (p.1 - 4) (by change p.1 - 4 ≤ R - p.1; linarith [h2 hf]) fun _ => by change p.1 - 4 ≤ R - (R - p.1); linarith).1
  refine ⟨fun p hp => (key' p hp.1 hp.2).1.contDiffWithinAt, fun s t h1 h2 => ?_, fun j hj p h1 h2 => (key' p h1 h2).2 j hj⟩
  have h3 := (h (R - s, ϑ - (t + 1)) (by change S < R - s; linarith [h2 hf, hS hf]) (fun _ => by change R - s < R - S; linarith) (s - 4) (by change s - 4 ≤ R - s; linarith [h2 hf]) fun _ => by change s - 4 ≤ R - (R - s); linarith).2
  dsimp only at h3 ⊢
  rw [show ϑ - (t + 1) + 1 = ϑ - t by ring] at h3
  exact h3.symm

/-- **A shorter neck**: the part `A ≤ s ≤ A + R'` of a neck, or of a half cylinder, with the same rate.  If `fin'` does not hold, the part is a half cylinder. -/
theorem DecaysBoth.sub (h : DecaysBoth S C μ fin R F G) (hC : 0 ≤ C) (hμ : 0 ≤ μ) {A R' : ℝ} {fin' : Prop} (hA : 0 ≤ A) (hf : fin → fin' ∧ A + R' ≤ R) (hS : fin' → 2 * S + 4 ≤ R') :
    DecaysBoth S (C * Real.exp (4 * μ)) μ fin' R' (fun p => F (p + (A, 0))) fun p => G (p + (A, 0)) := by
  refine decaysBoth_of_point (fun p h1 h2 d hd hd' => ?_) hC hμ hS
  have h3 := h.point hC hμ (p := p + (A, 0)) (by change S < p.1 + A; linarith) (fun hfin => by change p.1 + A < R - S; linarith [h2 (hf hfin).1, (hf hfin).2]) (d := d) (by change d ≤ p.1 + A; linarith)
    fun hfin => by change d ≤ R - (p.1 + A); linarith [hd' (hf hfin).1, (hf hfin).2]
  refine ⟨SmallAt.shift (f := fun z => F z - G z) h3.1, ?_⟩
  have h4 : ((p.1, p.2 + 1) + (A, 0) : ℝ × ℝ) = ((p + (A, 0)).1, (p + (A, 0)).2 + 1) := Prod.ext rfl (by change p.2 + 1 + 0 = p.2 + 0 + 1; ring)
  rw [h4]; exact h3.2

/-- Maps which are equal on the neck have the same form. -/
theorem DecaysBoth.congr_point (h : DecaysBoth S C μ fin R F G) (hS : fin → 2 * S + 4 ≤ R) {F' : ℝ × ℝ → SFT.Tgt N} (hF : ∀ p : ℝ × ℝ, S < p.1 → (fin → p.1 < R - S) → F' p = F p) : DecaysBoth S C μ fin R F' G := by
  refine ⟨h.left.congr' fun p h1 h2 => ?_, fun hf ϑ => (h.right hf ϑ).congr' fun p h1 h2 => ?_⟩
  · rw [hF p h1 fun hf => by linarith [h2 hf, hS hf]]
  · rw [hF _ (by change S < R - p.1; linarith [h2 hf, hS hf]) fun _ => by change R - p.1 < R - S; linarith]

end SFT.Compactness
