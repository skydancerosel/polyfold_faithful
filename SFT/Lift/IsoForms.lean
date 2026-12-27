import SFT.Building.BuildingForms
import SFT.Building.MapSpaceExample

/-!
# Isomorphisms of buildings are determined by their action on the forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 14.

* `EndSystem.smul_mem_along`: the forms of class `(ℓ + m, w_m)` can be multiplied by smooth functions which vanish near the punctures and the nodal points;
* `Building.IsLevel.exists_form_ne_zero_zero`: for two different points of the domain, the first not a puncture or a nodal point, there is a form which is not zero at the first point and zero at the second;
* **`Building.Iso.eq_of_act`**: two isomorphisms `α → β` with the same action on the forms along `α` are equal.

So the bundle over the buildings sees every automorphism, also those which act trivially on the objects near `α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Multiplication by a smooth function which vanishes near the points of `W`.** -/
theorem EndSystem.smul_mem_along {X : NodedSurface} {W : EndSystem X} {J : Q → ℝ × E →L[ℝ] ℝ × E} {u : X.S → Q} {ℓ m : ℕ} {e : X.S → E2 →L[ℝ] ℝ × E}
    (he : e ∈ W.along J u ℓ m) {χ : X.S → ℝ} (h1 : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ z) (h0 : ∀ x ∈ W.pts, ∀ᶠ w in 𝓝 x, χ w = 0) :
    (fun z => χ z • e z) ∈ W.along J u ℓ m := by
  refine ⟨⟨fun y hy v => ?_, fun y hy => by rw [he.1.zero y hy, smul_zero]⟩, fun c f hf => ⟨fun x hx φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, he.1.anti y hy, map_smul, smul_neg]
  · obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (h0 x hx)
    have h3 := EndClass.const (F := ℝ) (k := ℓ + m) (W.w_pos m x).le 0
    rw [EndClass] at h3
    refine h3.congr (s₁ := s) fun p hp => ?_
    have h7 : χ (X.polar φ p) = 0 := (hs p hp).2
    simp only [h7, zero_smul, ContinuousLinearMap.zero_apply, map_zero, sub_zero]
  · refine NodedSurface.hloc_congr (NodedSurface.hloc_smul ((he.2 c f hf).2 y hy φ x hφ hs v) (Eventually.of_forall h1)) (Eventually.of_forall fun z => ?_)
    exact ((dTest c f (u z)).map_smul (χ z) _).symm

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {d : WeightSequence J} [HasProperEmbedding E Q]

namespace Building

variable {α β : Building H 3 (d.δ 0).δ}

/-- **Forms separate points.** -/
theorem IsLevel.exists_form_ne_zero_zero {m₀ m : ℕ} (h : α.IsLevel d m₀) (hm : m ≤ m₀ + 1) {y y' : α.dom.S} (h1 : y ∉ α.data.punct) (h2 : y ∉ α.dom.nodalPts) (hne : y' ≠ y) :
    ∃ e ∈ α.mu d m, e y ≠ 0 ∧ e y' = 0 := by
  obtain ⟨e, he, hey⟩ := h.exists_form_ne_zero hm h1 h2
  have hy : y ∉ (α.ends d).pts := fun h' => (mem_pts_ends.1 h').elim h1 h2
  have hc : IsClosed (insert y' (α.ends d).pts) := ((α.ends d).finite_pts.insert y').isClosed
  obtain ⟨χ, h3, h4, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E2) hc (isClosed_singleton (x := y))
    (Set.disjoint_singleton_right.2 fun h' => h'.elim (fun h' => hne h'.symm) hy)
  have h5 : ∀ z ∈ insert y' (α.ends d).pts, ∀ᶠ w in 𝓝 z, χ w = 0 := fun z hz => (eventually_nhdsSet_iff_forall.1 h3) z hz
  refine ⟨fun z => χ z • e z, EndSystem.smul_mem_along he (fun z => χ.contMDiff.contMDiffAt) fun x hx => h5 x (Or.inr hx), ?_, ?_⟩
  · have h6 : χ y = 1 := ((eventually_nhdsSet_iff_forall.1 h4) y rfl).self_of_nhds
    simpa only [h6, one_smul] using hey
  · simp only [(h5 y' (Or.inl rfl)).self_of_nhds, zero_smul]

variable [T2Space Q]

/-- **Two isomorphisms with the same action on the forms are equal.** -/
theorem Iso.eq_of_act {f g : α.Iso β} (h : ∀ e : α.mu d 0, f.act 0 e = g.act 0 e) : f = g := by
  have key : ∀ x, x ∉ α.data.punct → x ∉ α.dom.nodalPts → f.φ.φ x = g.φ.φ x := fun x h1 h2 => by
    by_contra hne
    have hne' : g.φ.symm.φ (f.φ.φ x) ≠ x := fun h' => hne (by rw [← NodedSurface.Iso.φ_symm_apply g.φ (f.φ.φ x), h'])
    obtain ⟨e, he, h3, h4⟩ := (isLevel_zero (d := d) (α := α)).exists_form_ne_zero_zero (m := 0) (Nat.zero_le _) h1 h2 hne'
    refine h3 (ContinuousLinearMap.ext fun v => ?_)
    have h5 := congrArg (fun e : β.mu d 0 => e.1 (f.φ.φ x) (f.φ.D x v)) (h ⟨e, he⟩)
    refine (Iso.act_apply_φ f ⟨e, he⟩ x v).symm.trans (h5.trans ((Iso.act_apply g ⟨e, he⟩ _ _).trans ?_))
    exact congrArg (fun T : E2 →L[ℝ] ℝ × E => T (g.φ.symm.D (f.φ.φ x) (f.φ.D x v))) h4
  have hfin : (α.data.punct ∪ α.dom.nodalPts).Finite := (α.ends d).finite_pts.subset fun x hx => mem_pts_ends.2 hx
  have := α.dom.neBot_nhdsNE
  have hd : Dense (univ \ (α.data.punct ∪ α.dom.nodalPts)) := dense_univ.diff_finite hfin
  have hall : (fun x => f.φ.φ x) = fun x => g.φ.φ x := Continuous.ext_on hd f.φ.φ.continuous g.φ.φ.continuous fun x hx => key x (fun h' => hx.2 (Or.inl h')) fun h' => hx.2 (Or.inr h')
  exact Building.Iso.ext (NodedSurface.Iso.ext fun x => congrFun hall x)

/-- **The isomorphisms of `α` act effectively on the forms along `α`.** -/
theorem Iso.eq_refl_of_act {f : α.Iso α} (h : ∀ e : α.mu d 0, f.act 0 e = e) : f = Iso.refl α := Iso.eq_of_act fun e => (h e).trans (Iso.act_refl e).symm

end Building

end SFT
