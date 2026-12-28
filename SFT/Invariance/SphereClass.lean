import SFT.Invariance.IndexForms
import SFT.Invariance.MarkedData

/-!
# Multisections which vanish on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14 and §18.3.

* `sphereZeroSet δ`: the classes of the pairs of a building and a form where the building has no marked sphere, or the form is `0` on the marked sphere.
* **`sphereClass R`**: the end-blind multisections for which, near the given point, the vectors with positive weight belong to `sphereZeroSet δ`.
* **`sphereClass_isOver_iff`**: the condition for a functor `Λ` of the pairs (building, form) over an open set of buildings.
* `hasCutoffs_sphereClass`: the class has cut-off functions, those of `ebClass R`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace SFT

open NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Forms which vanish on the marked sphere -/

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ}

theorem sphereZero_iff {e : α.Forms} : SphereZero e ↔ ∀ x ∈ α.data.sphereMark, ∀ y ∈ connectedComponent x, e.down.1 y = 0 :=
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => ⟨fun h => ContinuousLinearMap.ext h, fun h v => congrArg (fun L : E2 →L[ℝ] _ => L v) h⟩

theorem sphereZero_zero : SphereZero (0 : α.Forms) := sphereZero_iff.2 fun _ _ _ _ => rfl

theorem SphereZero.add {e e' : α.Forms} (h : SphereZero e) (h' : SphereZero e') : SphereZero (e + e') := sphereZero_iff.2 fun x hx y hy => by
  change e.down.1 y + e'.down.1 y = 0
  rw [sphereZero_iff.1 h x hx y hy, sphereZero_iff.1 h' x hx y hy, add_zero]

theorem SphereZero.smul {e : α.Forms} (r : ℝ) (h : SphereZero e) : SphereZero (r • e) := sphereZero_iff.2 fun x hx y hy => by
  change r • e.down.1 y = 0
  rw [sphereZero_iff.1 h x hx y hy, smul_zero]

/-- The condition is invariant under isomorphisms. -/
theorem SphereZero.iso (f : Iso α β) {e : α.Forms} (h : SphereZero e) : SphereZero (f.actCLE e) := sphereZero_iff.2 fun x hx y hy => by
  rw [← f.sphereMark] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := f.φ.surjective y
  have h1 : y ∈ connectedComponent x := by
    have h2 := (f.φ.φ.symm.continuous.image_connectedComponent_subset (f.φ.φ x)) (mem_image_of_mem _ hy)
    have e1 : f.φ.φ.symm (f.φ.φ y) = y := f.φ.φ.symm_apply_apply y
    have e2 : f.φ.φ.symm (f.φ.φ x) = x := f.φ.φ.symm_apply_apply x
    rw [e2] at h2
    exact e1 ▸ h2
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← f.φ.D_apply_symm y v]
  refine (f.act_apply_φ e.down y _).trans ?_
  rw [sphereZero_iff.1 h x hx y h1]; rfl

end Building

variable (δ) in
/-- **The classes `[α, e]` with no condition if `α` has no marked sphere, and with `e = 0` on the marked sphere otherwise.** -/
def sphereZeroSet : Set (FormSpace δ) := {z | ∀ (α : Building H 3 (δ.δ 0).δ) (e : α.Forms), formClass α e = z → α.IsMarked → SphereZero e}

theorem formClass_mem_sphereZeroSet {α : Building H 3 (δ.δ 0).δ} {e : α.Forms} : formClass α e ∈ sphereZeroSet δ ↔ (α.IsMarked → SphereZero e) := by
  refine ⟨fun h => h α e rfl, fun h β e' he hβ => ?_⟩
  obtain ⟨f, hf⟩ := Building.exists_iso_of_π_pair (e := e.down) (e' := e'.down) he.symm
  have h1 := (h (hβ.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt)).iso f
  have h2 : f.actCLE e = e' := ULift.ext _ _ hf
  exact h2 ▸ h1

/-! ## 2. The vectors over an object -/

section Vectors

variable (R : CRRep δ)

/-- The vectors of `W` whose class belongs to `sphereZeroSet δ`. -/
def sphereVec : Set R.S.A.W := {w | R.S.Γ (R.S.A.E.toEpGroupoid.π w) ∈ sphereZeroSet δ}

variable {R}

theorem mem_sphereVec_iff {x y : R.S.A.Obj} {T : ChartTriv R x} (hy : y ∈ T.V) (w : R.S.A.P ⁻¹' {y}) : w.1 ∈ sphereVec R ↔ ((T.bld y).IsMarked → SphereZero (Forms.up _ (T.form y w))) := by
  rw [sphereVec, mem_ofPred_eq, (ChartTriv.π_form hy w).trans (π_pair_eq_formClass _ _)]
  exact formClass_mem_sphereZeroSet

variable (R) in
/-- **The vectors over `y` form a linear subspace.** -/
def sphereFib (y : R.S.A.Obj) : Submodule ℝ (R.S.A.P ⁻¹' {y}) where
  carrier := {w | w.1 ∈ sphereVec R}
  add_mem' {w w'} h h' := by
    obtain ⟨T⟩ := ChartTriv.nonempty R y
    refine (mem_sphereVec_iff T.mem _).2 fun hm => ?_
    rw [map_add]
    exact SphereZero.add ((mem_sphereVec_iff T.mem w).1 h hm) ((mem_sphereVec_iff T.mem w').1 h' hm)
  zero_mem' := by
    obtain ⟨T⟩ := ChartTriv.nonempty R y
    refine (mem_sphereVec_iff T.mem _).2 fun hm => ?_
    rw [map_zero]
    exact sphereZero_zero
  smul_mem' r w h := by
    obtain ⟨T⟩ := ChartTriv.nonempty R y
    refine (mem_sphereVec_iff T.mem _).2 fun hm => ?_
    rw [map_smul]
    exact SphereZero.smul r ((mem_sphereVec_iff T.mem w).1 h hm)

theorem mem_sphereFib {y : R.S.A.Obj} {w : R.S.A.P ⁻¹' {y}} : w ∈ sphereFib R y ↔ w.1 ∈ sphereVec R := Iff.rfl

/-- `W` is invariant under the morphisms. -/
theorem μ_mem_sphereVec {q : {q : R.S.A.Mor × R.S.A.W // R.S.A.P q.2 = R.S.A.X.src q.1}} : R.S.A.E.μ q ∈ sphereVec R ↔ q.1.2 ∈ sphereVec R := by
  exact iff_of_eq (congrArg (fun z => R.S.Γ z ∈ sphereZeroSet δ) (EpStrongBundle.π_μ R.S.A.E q))

end Vectors

/-! ## 3. The class -/

variable (R : CRRep δ)

/-- **`Λ` does not perturb on the marked sphere near `x`.** -/
def SphereNear (Λ : R.S.A.W → ℚ≥0) (x : R.S.A.Obj) : Prop := ∀ᶠ y in 𝓝 x, ∀ w : R.S.A.P ⁻¹' {y}, 0 < Λ w → w ∈ sphereFib R y

/-- **The end-blind multisections without perturbation on the marked sphere.** There is no condition near the buildings without a marked sphere. -/
def sphereClass : MultisectionGermClass R.S.A where
  mem Λ x := (ebClass R).mem Λ x ∧ SphereNear R Λ x
  fn := (ebClass R).fn
  congr Λ Λ' x h he := by
    refine ⟨(ebClass R).congr h.1 he, ?_⟩
    obtain ⟨O, hO, hx, he⟩ := he
    filter_upwards [h.2, hO.mem_nhds hx] with y h1 h2 w hw
    exact h1 w (by rwa [he w.1 (by rw [show R.S.A.P w.1 = y from w.2]; exact h2)] at hw)
  hasRepNear _ _ h := (ebClass R).hasRepNear h.1
  zero x := ⟨(ebClass R).zero x, Eventually.of_forall fun y w hw => by
    have h1 : w.1 = Polyfold.fiberZero R.S.A.P (R.S.A.P w.1) := by
      by_contra h
      rw [zeroMultisection, if_neg h] at hw
      exact lt_irrefl _ hw
    obtain ⟨w, rfl⟩ := w
    have h2 : (⟨w, rfl⟩ : R.S.A.P ⁻¹' {R.S.A.P w}) = 0 := Subtype.ext h1
    rw [h2]
    exact Submodule.zero_mem _⟩
  add Λ Λ' x h h' := ⟨(ebClass R).add h.1 h'.1, by
    filter_upwards [h.2, h'.2] with y h1 h2 w hw
    obtain ⟨u, v, hu, hv, huv⟩ := exists_of_multisectionAdd_pos_at (show R.S.A.P w.1 = y from w.2) hw
    rw [← show u + v = w from Subtype.ext huv]
    exact Submodule.add_mem _ (h1 u hu) (h2 v hv)⟩
  smul β Λ x hβ h := ⟨(ebClass R).smul hβ h.1, by
    obtain ⟨O, k, s, σ, hO, hxO, hr⟩ := (ebClass R).hasRepNear h.1
    filter_upwards [h.2, hO.mem_nhds hxO] with y h1 hy w hw
    have h2 : 0 < multisectionSmul (β y) Λ w := by
      have h3 := hw
      unfold multisectionSmulFun at h3
      rwa [show R.S.A.P w.1 = y from w.2] at h3
    obtain ⟨u, hu, rfl⟩ := exists_of_multisectionSmul_pos (HasRepNear.exists_pos ⟨O, k, s, σ, hO, hy, hr⟩) h2
    exact Submodule.smul_mem _ _ (h1 u hu)⟩

variable {R}

theorem ebClass_of_sphereClass {Λ : R.S.A.W → ℚ≥0} {x : R.S.A.Obj} (h : (sphereClass R).mem Λ x) : (ebClass R).mem Λ x := h.1

/-- **The class for the functors of the pairs (building, form)**: over an open set of buildings, `Λ` is of the class if and only if it is end-blind and the forms of positive weight are `0` on the marked sphere. -/
theorem sphereClass_isOver_iff {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) {Λ : FormSpace δ → ℚ≥0} : (sphereClass R).IsOver (R.over 𝒰) (pullΛ R Λ) ↔
    (ebClass R).IsOver (R.over 𝒰) (pullΛ R Λ) ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → α.IsMarked → ∀ e : α.Forms, 0 < Λ (formClass α e) → SphereZero e := by
  constructor
  · refine fun h => ⟨⟨h.1, fun x hx => (h.2 x hx).1⟩, fun α hα hm e he => ?_⟩
    obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
    obtain ⟨T⟩ := ChartTriv.nonempty R x
    obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
    obtain ⟨w, hw⟩ := T.form_surjective T.mem (f.symm.actCLE e).down
    have h1 : 0 < pullΛ R Λ w := by
      rw [pullΛ_form T.mem, hw]
      exact (congrArg Λ (formClass_iso f.symm e)).symm ▸ he
    have h2 := (mem_sphereVec_iff T.mem w).1 ((h.2 x (by change R.g x ∈ 𝒰; rw [hx]; exact hα)).2.self_of_nhds w h1) (hm.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt)
    rw [hw] at h2
    have h3 : SphereZero (f.symm.symm.actCLE (f.symm.actCLE e)) := SphereZero.iso f.symm.symm h2
    rwa [actCLE_symm] at h3
  · rintro ⟨h, h'⟩
    refine ⟨h.1, fun x hx => ⟨h.2 x hx, ?_⟩⟩
    filter_upwards [(R.isOpen_over h𝒰).mem_nhds hx] with y hy w hw
    obtain ⟨T⟩ := ChartTriv.nonempty R y
    refine (mem_sphereVec_iff T.mem w).2 fun hm => h' _ (by rw [buildingClass_bld T T.mem]; exact hy) hm _ ?_
    rwa [pullΛ_form T.mem] at hw

variable (R) in
/-- **The class has cut-off functions**, those of the end-blind multisections. -/
theorem hasCutoffs_sphereClass : (sphereClass R).HasCutoffs := hasCutoffs_ebClass R

end SFT
