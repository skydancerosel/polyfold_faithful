import SFT.Building.FormTransfer
import SFT.Building.IndexAddPart

/-!
# Holomorphic open embeddings of closed surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4. A building is taken apart into floors and components, and two buildings are put
on top of each other. In both cases one closed surface is an open and closed subset of another one.

* **`NodedSurface.IsEmb ι`**: `ι : Y → X` is a holomorphic open embedding; its image is open and closed. Nodal pairs play no role here.
* `IsEmb.exists_pull`, `IsEmb.exists_push`: holomorphic coordinates at `y` and at `ι y` correspond.
* **`IsEmb.hloc_iff`**, **`IsEmb.isHlocNear_iff`**, **`IsEmb.isClassNear_iff`**, **`IsEmb.hasEnd_iff`**, **`IsEmb.isDirLimit_iff`**, `IsEmb.isAngle_iff`: the classes of `u ∘ ι` at `y` are those of `u` at
  `ι y`.
* `IsEmb.preimage_component`, `IsEmb.componentHomeo`: the components of `y` and `ι y`.
* `isEmb_pval`: an open and closed part. `isEmb_iso`: an isomorphism. `IsEmb.comp`: compositions. **`IsEmb.factor`**: an embedding whose image lies in the image of another one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

namespace NodedSurface

variable {X Y Z : NodedSurface}

/-- **A holomorphic open embedding `ι : Y → X`.** The nodal pairs are not mentioned. -/
structure IsEmb (ι : Y.S → X.S) : Prop where
  emb : IsOpenEmbedding ι
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ι
  inv : ∀ y, ∃ g : X.S → Y.S, (∀ z, g (ι z) = z) ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (ι y)
  holo : ∀ y v, tm Y X ι y (Y.j.J y v) = X.j.J (ι y) (tm Y X ι y v)

namespace IsEmb

variable {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι)
include h

theorem injective : Injective ι := h.emb.injective

theorem continuous : Continuous ι := h.emb.continuous

theorem isClopen_range : IsClopen (range ι) := ⟨(isCompact_range h.continuous).isClosed, h.emb.isOpen_range⟩

theorem mdiff (y : Y.S) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι y := (h.smooth y).mdifferentiableAt (by simp)

/-! ## 1. The differential -/

theorem exists_tm_inv (y : Y.S) : ∃ G : E2 →L[ℝ] E2, (∀ v, G (tm Y X ι y v) = v) ∧ ∀ v, tm Y X ι y (G v) = v := by
  obtain ⟨g, h1, h2⟩ := h.inv y
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ι y) := h2.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι (g (ι y)) := by rw [h1]; exact h.mdiff y
  refine ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ι y), fun v => ?_, fun v => ?_⟩
  · have h5 := mfderiv_comp y h3 (h.mdiff y)
    rw [show g ∘ ι = id from funext h1, mfderiv_id] at h5
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h5).symm
  · have h5 := mfderiv_comp (ι y) h4 h3
    have h6 : ι ∘ g =ᶠ[𝓝 (ι y)] id := by
      filter_upwards [h.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with z hz
      obtain ⟨z, rfl⟩ := hz
      exact congrArg ι (h1 z)
    rw [h6.mfderiv_eq, mfderiv_id, h1] at h5
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h5).symm

theorem tm_injective (y : Y.S) : Injective (tm Y X ι y) :=
  let ⟨_, h1, _⟩ := h.exists_tm_inv y
  LeftInverse.injective h1

theorem tm_surjective (y : Y.S) : Surjective (tm Y X ι y) :=
  let ⟨_, _, h1⟩ := h.exists_tm_inv y
  RightInverse.surjective h1

theorem tm_rot (y : Y.S) (θ : ℝ) (v : E2) : tm Y X ι y (Y.rot y θ v) = X.rot (ι y) θ (tm Y X ι y v) := by
  rw [rot, rot, map_add, map_smul, map_smul, h.holo]

/-! ## 2. Coordinates -/

/-- Coordinates `φ`, `φ'` with `φ = φ' ∘ ι`. -/
theorem dφ_eq {φ : OpenPartialHomeomorph Y.S ℂ} {φ' : OpenPartialHomeomorph X.S ℂ} (he : ∀ z, φ z = φ' (ι z)) {z : Y.S}
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ' (ι z)) (v : E2) : Y.dφ φ z v = X.dφ φ' (ι z) (tm Y X ι z v) := by
  have h1 := mfderiv_comp z hd (h.mdiff z)
  rw [show φ' ∘ ι = φ from (funext he).symm] at h1
  exact congrArg (fun L : E2 →L[ℝ] ℂ => L v) h1

/-- **A holomorphic coordinate at `ι y` pulled back to `y`.** -/
theorem exists_pull {y : Y.S} {φ' : OpenPartialHomeomorph X.S ℂ} (hφ' : X.IsHolChart φ' (ι y)) :
    ∃ φ : OpenPartialHomeomorph Y.S ℂ, Y.IsHolChart φ y ∧ (∀ z, φ z = φ' (ι z)) ∧ (∀ z, z ∈ φ.source ↔ ι z ∈ φ'.source) ∧
      ∀ w ∈ φ'.target, φ'.symm w ∈ range ι → w ∈ φ.target ∧ ι (φ.symm w) = φ'.symm w := by
  have : Nonempty Y.S := ⟨y⟩
  set e := h.emb.toOpenPartialHomeomorph with he
  have he1 : ∀ z, e z = ι z := fun _ => rfl
  have hval : ∀ z, (e ≫ₕ φ') z = φ' (ι z) := fun z => rfl
  have hsrc : ∀ z, z ∈ (e ≫ₕ φ').source ↔ ι z ∈ φ'.source := fun z => by
    rw [OpenPartialHomeomorph.trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source]
    simp [he1]
  refine ⟨e ≫ₕ φ', ⟨(hsrc y).2 hφ'.1, hφ'.2.1, fun z hz => ?_⟩, hval, hsrc, fun w hw hr => ?_⟩
  · obtain ⟨h1, h2⟩ := hφ'.2.2 _ ((hsrc z).1 hz)
    refine ⟨h1.comp z (h.mdiff z), fun v => ?_⟩
    have h3 := h.dφ_eq hval h1
    refine (h3 _).trans ?_
    rw [h.holo]
    exact (h2 _).trans (congrArg (Complex.I * ·) (h3 v).symm)
  · obtain ⟨z, hz⟩ := hr
    have h1 : z ∈ (e ≫ₕ φ').source := (hsrc z).2 (hz ▸ φ'.map_target hw)
    have h2 : (e ≫ₕ φ') z = w := by rw [hval, hz, φ'.right_inv hw]
    refine ⟨h2 ▸ (e ≫ₕ φ').map_source h1, ?_⟩
    rw [← h2, (e ≫ₕ φ').left_inv h1, h2, hz]

/-- **A holomorphic coordinate at `y` pushed forward to `ι y`.** -/
theorem exists_push {y : Y.S} {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : Y.IsHolChart φ y) :
    ∃ φ' : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ' (ι y) ∧ (∀ z, φ z = φ' (ι z)) ∧ φ'.target = φ.target ∧
      ∀ w, φ'.symm w = ι (φ.symm w) := by
  have : Nonempty Y.S := ⟨y⟩
  set e := h.emb.toOpenPartialHomeomorph with he
  have he1 : ∀ z, e z = ι z := fun _ => rfl
  have he2 : ∀ z, e.symm (ι z) = z := fun z => e.left_inv (by rw [he, IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
  have hval : ∀ z, φ z = (e.symm ≫ₕ φ) (ι z) := fun z => (congrArg φ (he2 z)).symm
  have hsrc : ∀ x, x ∈ (e.symm ≫ₕ φ).source ↔ ∃ z ∈ φ.source, ι z = x := fun x => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, by rwa [mem_preimage, he2] at hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, rfl⟩, by rwa [mem_preimage, he2]⟩
  refine ⟨e.symm ≫ₕ φ, ⟨(hsrc _).2 ⟨y, hφ.1, rfl⟩, (hval y).symm.trans hφ.2.1, fun x hx => ?_⟩, hval, ?_, fun w => rfl⟩
  · obtain ⟨z, hz, rfl⟩ := (hsrc x).1 hx
    obtain ⟨h1, h2⟩ := hφ.2.2 z hz
    obtain ⟨g, hg, hg1⟩ := h.inv z
    have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (e.symm ≫ₕ φ) (ι z) := by
      have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (g (ι z)) := by rw [hg]; exact h1
      refine (h4.comp (ι z) (hg1.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
      filter_upwards [h.emb.isOpen_range.mem_nhds ⟨z, rfl⟩] with x hx
      obtain ⟨x, rfl⟩ := hx
      rw [← hval, comp_apply, hg]
    refine ⟨h3, fun v => ?_⟩
    obtain ⟨v, rfl⟩ := h.tm_surjective z v
    have h5 := h.dφ_eq hval h3
    rw [← h.holo]
    exact (h5 _).symm.trans ((h2 v).trans (congrArg (Complex.I * ·) (h5 v)))
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]

/-- In polar coordinates at `ι y` all points lie in the image of `ι`, because the discs are connected. -/
theorem polar_mem {y : Y.S} {φ' : OpenPartialHomeomorph X.S ℂ} {s₀ : ℝ} (hφ' : X.IsPolar φ' s₀ (ι y)) {p : ℝ × ℝ} (hp : s₀ ≤ p.1) :
    X.polar φ' p ∈ range ι := by
  let f : ℝ → ℂ := fun r => (r : ℂ) * expPolar p
  have h0 : f 0 = 0 := by simp [f]
  have ht : ∀ r ∈ Icc (0 : ℝ) 1, f r ∈ φ'.target := fun r hr => by
    rcases hr.1.eq_or_lt with h1 | h1
    · rw [← h1, h0, ← hφ'.1.2.1]; exact φ'.map_source hφ'.1.1
    · have h2 : f r = expPolar (p.1 - Real.log r / (2 * Real.pi), p.2) := by
        have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        have e1 : (r : ℂ) = Complex.exp (Real.log r) := by rw [← Complex.ofReal_exp, Real.exp_log h1]
        change (r : ℂ) * expPolar p = _
        rw [e1, expPolar, expPolar, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp
        ring
      rw [h2]
      refine hφ'.2 _ ?_
      have h3 : Real.log r / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hr.1 hr.2) (by positivity)
      change s₀ ≤ p.1 - _
      linarith
  have hc : ContinuousOn (fun r => φ'.symm (f r)) (Icc 0 1) := fun r hr =>
    ((φ'.continuousAt_symm (ht r hr)).comp (f := f) (by fun_prop)).continuousWithinAt
  have h1 := (isPreconnected_Icc.image _ hc).subset_isClopen h.isClopen_range ⟨ι y, ⟨0, ⟨le_rfl, zero_le_one⟩, by
    simp only [h0]; rw [← hφ'.1.2.1, φ'.left_inv hφ'.1.1]⟩, ⟨y, rfl⟩⟩
  have h2 := h1 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  simpa [f, polar] using h2

theorem exists_pull_polar {y : Y.S} {φ' : OpenPartialHomeomorph X.S ℂ} {s₀ : ℝ} (hφ' : X.IsPolar φ' s₀ (ι y)) :
    ∃ φ : OpenPartialHomeomorph Y.S ℂ, Y.IsPolar φ s₀ y ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ι (Y.polar φ p) = X.polar φ' p := by
  obtain ⟨φ, h1, -, -, h2⟩ := h.exists_pull hφ'.1
  exact ⟨φ, ⟨h1, fun p hp => (h2 _ (hφ'.2 p hp) (h.polar_mem hφ' hp)).1⟩, fun p hp => (h2 _ (hφ'.2 p hp) (h.polar_mem hφ' hp)).2⟩

theorem exists_push_polar {y : Y.S} {φ : OpenPartialHomeomorph Y.S ℂ} {s₀ : ℝ} (hφ : Y.IsPolar φ s₀ y) :
    ∃ φ' : OpenPartialHomeomorph X.S ℂ, X.IsPolar φ' s₀ (ι y) ∧ ∀ p : ℝ × ℝ, ι (Y.polar φ p) = X.polar φ' p := by
  obtain ⟨φ', h1, -, h2, h3⟩ := h.exists_push hφ.1
  exact ⟨φ', ⟨h1, fun p hp => h2 ▸ hφ.2 p hp⟩, fun p => (h3 _).symm⟩

/-! ## 3. The classes of maps -/

section Classes

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type} [TopologicalSpace R] [ChartedSpace F R] {k : ℕ} {δ : ℝ} {y : Y.S}

/-- **The class `H^k_loc`.** -/
theorem hloc_iff {f : X.S → F} : SobInvHloc k (fun z => f (ι z)) y ↔ SobInvHloc k f (ι y) := by
  obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
  obtain ⟨φ', h1, h2, h3, h4⟩ := h.exists_push hφ
  rw [NodedSurface.hloc_iff_chart h1 h1.1, NodedSurface.hloc_iff_chart hφ hφ.1, h2 y]
  exact iff_of_eq (congrArg (fun G => SobInvAt _ k G _) (funext fun w => (congrArg f (h4 w)).symm))

theorem eventually_iff {p : X.S → Prop} : (∀ᶠ z in 𝓝 (ι y), p z) ↔ ∀ᶠ z in 𝓝 y, p (ι z) := by
  rw [← h.emb.map_nhds_eq]; exact eventually_map

theorem continuousAt_iff {R : Type} [TopologicalSpace R] {u : X.S → R} : ContinuousAt (fun z => u (ι z)) y ↔ ContinuousAt u (ι y) := h.emb.continuousAt_iff

/-- **The class `H^k_loc` of maps.** -/
theorem isHlocNear_iff {u : X.S → R} (hu : ∀ᶠ z in 𝓝 (ι y), ContinuousAt u z) :
    Y.IsHlocNear (F := F) k (fun z => u (ι z)) y ↔ X.IsHlocNear (F := F) k u (ι y) := by
  have hu' : ∀ᶠ z in 𝓝 y, ContinuousAt (fun z => u (ι z)) z := (h.eventually_iff.1 hu).mono fun z hz => h.continuousAt_iff.2 hz
  rw [NodedSurface.isHlocNear_iff hu, NodedSurface.isHlocNear_iff hu']
  exact h.hloc_iff (f := fun z => extChartAt 𝓘(ℝ, F) (u (ι y)) (u z))

omit h in
private theorem memH_polar_congr {s₀ : ℝ} {f g : ℝ × ℝ → ℝ} (he : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → f p = g p)
    (hf : MemH k δ fun p => Real.smoothTransition (p.1 - s₀) * f p) : MemH k δ fun p => Real.smoothTransition (p.1 - s₀) * g p := by
  have h0 : (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₀) * f p) = fun p => Real.smoothTransition (p.1 - s₀) * g p := by
    funext p
    rcases le_total s₀ p.1 with h1 | h1
    · rw [he p h1]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  rwa [h0] at hf

/-- **The class `H^{k,δ}` at a point.** -/
theorem isClassNear_iff {u : X.S → R} : Y.IsClassNear (F := F) k δ (fun z => u (ι z)) y ↔ X.IsClassNear (F := F) k δ u (ι y) := by
  constructor
  · rintro ⟨φ, s₀, h1, h2, h3⟩
    obtain ⟨φ', h4, h5⟩ := h.exists_push_polar h1
    refine ⟨φ', s₀, h4, fun p hp => h5 p ▸ h2 p hp, fun ℓ => memH_polar_congr (fun p _ => ?_) (h3 ℓ)⟩
    simp only [h5 p]
  · rintro ⟨φ', s₀, h1, h2, h3⟩
    obtain ⟨φ, h4, h5⟩ := h.exists_pull_polar h1
    refine ⟨φ, s₀, h4, fun p hp => ?_, fun ℓ => memH_polar_congr (fun p hp => ?_) (h3 ℓ)⟩
    · simp only [h5 p hp]; exact h2 p hp
    · simp only [h5 p hp]

/-- **The condition at a puncture.** -/
theorem hasEnd_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {ε : ℝ} {P : PeriodicOrbit E Q}
    {a : X.S → ℝ} {u : X.S → Q} : Y.HasEnd k δ ε P (fun z => a (ι z)) (fun z => u (ι z)) y ↔ X.HasEnd k δ ε P a u (ι y) := by
  constructor
  · rintro ⟨φ, s₀, h1, c, γ, hγ, h2, h3⟩
    obtain ⟨φ', h4, h5⟩ := h.exists_push_polar h1
    refine ⟨φ', s₀, h4, c, γ, hγ, memH_polar_congr (fun p _ => ?_) h2, fun f hf => memH_polar_congr (fun p _ => ?_) (h3 f hf)⟩
    · simp only [h5 p]
    · simp only [h5 p]
  · rintro ⟨φ', s₀, h1, c, γ, hγ, h2, h3⟩
    obtain ⟨φ, h4, h5⟩ := h.exists_pull_polar h1
    refine ⟨φ, s₀, h4, c, γ, hγ, memH_polar_congr (fun p hp => ?_) h2, fun f hf => memH_polar_congr (fun p hp => ?_) (h3 f hf)⟩
    · simp only [h5 p hp]
    · simp only [h5 p hp]

/-- **Limits along rays.** -/
theorem isDirLimit_iff {R : Type} [TopologicalSpace R] {u : X.S → R} {v : E2} {q : R} :
    Y.IsDirLimit (fun z => u (ι z)) y v q ↔ X.IsDirLimit u (ι y) (tm Y X ι y v) q := by
  constructor
  · rintro ⟨φ, h1, ⟨r, hr, h2⟩, h3⟩
    obtain ⟨φ', h4, h5, h6, h7⟩ := h.exists_push h1
    refine ⟨φ', h4, ⟨r, hr, (h.dφ_eq h5 (h4.2.2 _ h4.1).1 v).symm.trans h2⟩, ?_⟩
    refine h3.congr fun s => ?_
    exact congrArg u (h7 _).symm
  · rintro ⟨φ', h1, ⟨r, hr, h2⟩, h3⟩
    obtain ⟨φ, h4, h5, h6, h7⟩ := h.exists_pull h1
    refine ⟨φ, h4, ⟨r, hr, (h.dφ_eq h5 (h1.2.2 _ h1.1).1 v).trans h2⟩, ?_⟩
    obtain ⟨s, hs⟩ := h1.exists_polar_mem (mem_nhdsWithin_of_mem_nhds (h.emb.isOpen_range.mem_nhds ⟨y, rfl⟩))
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop s] with r hr
    exact congrArg u (h7 _ (hs (r, 0) hr).1 (hs (r, 0) hr).2).2.symm

end Classes

/-! ## 4. Angles -/

theorem preimage_angleClass (y y' : Y.S) (v w : E2) :
    Prod.map (tm Y X ι y) (tm Y X ι y') ⁻¹' X.angleClass (ι y) (ι y') (tm Y X ι y v) (tm Y X ι y' w) = Y.angleClass y y' v w := by
  ext z
  constructor
  · rintro ⟨r, r', hr, hr', θ, h1⟩
    rw [← h.tm_rot, ← h.tm_rot, ← map_smul, ← map_smul] at h1
    exact ⟨r, r', hr, hr', θ, Prod.ext (h.tm_injective y (congrArg Prod.fst h1)) (h.tm_injective y' (congrArg Prod.snd h1))⟩
  · rintro ⟨r, r', hr, hr', θ, rfl⟩
    exact ⟨r, r', hr, hr', θ, by simp only [Prod.map_apply, map_smul, h.tm_rot]⟩

theorem map_surjective (y y' : Y.S) : Surjective (Prod.map (tm Y X ι y) (tm Y X ι y')) := (h.tm_surjective y).prodMap (h.tm_surjective y')

theorem isAngle_iff {y y' : Y.S} {A : Set (E2 × E2)} : Y.IsAngle y y' (Prod.map (tm Y X ι y) (tm Y X ι y') ⁻¹' A) ↔ X.IsAngle (ι y) (ι y') A := by
  have h0 : ∀ y v, tm Y X ι y v = 0 ↔ v = 0 := fun y v => map_eq_zero_iff _ (h.tm_injective y)
  constructor
  · rintro ⟨v, w, hv, hw, h1⟩
    refine ⟨tm Y X ι y v, tm Y X ι y' w, fun h => hv ((h0 _ _).1 h), fun h => hw ((h0 _ _).1 h), ?_⟩
    rw [← h.preimage_angleClass] at h1
    exact (h.map_surjective y y').preimage_injective h1
  · rintro ⟨v, w, hv, hw, rfl⟩
    obtain ⟨v, rfl⟩ := h.tm_surjective y v
    obtain ⟨w, rfl⟩ := h.tm_surjective y' w
    exact ⟨v, w, fun h => hv ((h0 _ _).2 h), fun h => hw ((h0 _ _).2 h), h.preimage_angleClass y y' v w⟩

/-! ## 5. Components -/

theorem preimage_component (y : Y.S) : ι ⁻¹' connectedComponent (ι y) = connectedComponent y := by
  refine Subset.antisymm ?_ fun z hz => h.continuous.image_connectedComponent_subset y ⟨z, hz, rfl⟩
  have h1 : connectedComponent (ι y) ⊆ range ι := h.isClopen_range.connectedComponent_subset ⟨y, rfl⟩
  exact (isPreconnected_connectedComponent.preimage_of_isOpenMap h.injective h.emb.isOpenMap h1).subset_connectedComponent mem_connectedComponent

theorem image_component (y : Y.S) : ι '' connectedComponent y = connectedComponent (ι y) := by
  rw [← h.preimage_component, image_preimage_eq_iff]
  exact h.isClopen_range.connectedComponent_subset ⟨y, rfl⟩

/-- `ι` restricted to a set `A` which is the preimage of a set `B` in its image. -/
def setHomeo {A : Set Y.S} {B : Set X.S} (hB : ι '' A = B) : A ≃ₜ B :=
  (h.emb.isEmbedding.homeomorphImage A).trans (Homeomorph.setCongr hB)

omit h in
theorem setHomeo_apply (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {A : Set Y.S} {B : Set X.S} (hB : ι '' A = B) (z : A) : (h.setHomeo hB z : X.S) = ι z := rfl

/-- The components of `y` and of `ι y`. -/
def componentHomeo (y : Y.S) : connectedComponent y ≃ₜ connectedComponent (ι y) := h.setHomeo (h.image_component y)

end IsEmb

/-! ## 6. Constructions -/

theorem isEmb_pval (U : Opens X.S) (hU : IsClosed (U : Set X.S)) : IsEmb (Y := X.part U hU) (X := X) (pval hU) where
  emb := isOpenEmbedding_pval
  smooth := contMDiff_pval
  inv y := by
    classical
    refine ⟨fun x => if hx : x ∈ U then (⟨x, hx⟩ : U) else y, fun z => dif_pos (show U from z).2, ?_⟩
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun z : U => (if hx : z.1 ∈ U then (⟨z.1, hx⟩ : U) else y)) (show U from y) := by
      refine contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      exact dif_pos z.2
    exact contMDiffAt_subtype_iff.1 h1
  holo y v := by
    have h1 : tm (X.part U hU) X (pval hU) y = ContinuousLinearMap.id ℝ E2 := mfderiv_opens_val (U := U) y
    rw [h1]; rfl

theorem isEmb_iso (e : Y.Iso X) : IsEmb (X := X) (Y := Y) e.φ where
  emb := e.φ.toHomeomorph.isOpenEmbedding
  smooth := e.φ.contMDiff
  inv _ := ⟨e.φ.symm, e.φ.symm_apply_apply, e.φ.symm.contMDiff _⟩
  holo y v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (e.holo y)

namespace IsEmb

variable {ι : Y.S → X.S} {κ : Z.S → X.S}

theorem tm_comp (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {κ : Z.S → Y.S} (h' : NodedSurface.IsEmb (X := Y) (Y := Z) κ) (z : Z.S) (v : E2) :
    tm Z X (fun z => ι (κ z)) z v = tm Y X ι (κ z) (tm Z Y κ z v) :=
  congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_comp z (h.mdiff _) (h'.mdiff z))

theorem comp (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {κ : Z.S → Y.S} (h' : NodedSurface.IsEmb (X := Y) (Y := Z) κ) :
    NodedSurface.IsEmb (X := X) (Y := Z) fun z => ι (κ z) where
  emb := h.emb.comp h'.emb
  smooth := h.smooth.comp h'.smooth
  inv z := by
    obtain ⟨g, h1, h2⟩ := h.inv (κ z)
    obtain ⟨g', h3, h4⟩ := h'.inv z
    refine ⟨fun x => g' (g x), fun z => (congrArg g' (h1 _)).trans (h3 z), ContMDiffAt.comp (g := g') _ ?_ h2⟩
    rw [h1]; exact h4
  holo z v := by rw [h.tm_comp h', h.tm_comp h', h'.holo, h.holo]

/-- **An embedding whose image lies in the image of another one factors.** -/
theorem factor (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (h' : NodedSurface.IsEmb (X := X) (Y := Z) κ) {σ : Z.S → Y.S} (hσ : ∀ z, ι (σ z) = κ z) :
    NodedSurface.IsEmb (X := Y) (Y := Z) σ := by
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ σ := fun z => by
    obtain ⟨g, h1, h2⟩ := h.inv (σ z)
    have h3 : σ = fun z => g (κ z) := funext fun z => by rw [← hσ, h1]
    rw [h3]
    refine ContMDiffAt.comp (g := g) _ ?_ (h'.smooth z)
    rw [← hσ]; exact h2
  have he : IsOpenEmbedding σ := (IsOpenEmbedding.of_comp_iff σ h.emb).1 (by rw [show ι ∘ σ = κ from funext hσ]; exact h'.emb)
  refine ⟨he, hs, fun z => ?_, fun z v => h.tm_injective (σ z) ?_⟩
  · obtain ⟨g, h1, h2⟩ := h'.inv z
    refine ⟨fun y => g (ι y), fun z => (congrArg g (hσ z)).trans (h1 z), ContMDiffAt.comp (g := g) _ ?_ (h.smooth _)⟩
    rw [hσ]; exact h2
  · have h5 : ∀ v, tm Z X κ z v = tm Y X ι (σ z) (tm Z Y σ z v) := fun v => by
      have := mfderiv_comp z (h.mdiff (σ z)) ((hs z).mdifferentiableAt (by simp))
      rw [show ι ∘ σ = κ from funext hσ] at this
      exact congrArg (fun L : E2 →L[ℝ] E2 => L v) this
    rw [← h5, h'.holo, h.holo, ← h5, hσ]

end IsEmb

/-- **A bijective embedding which respects the nodal pairs is an isomorphism.** -/
def IsEmb.iso {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (hs : Surjective ι) (hn : ∀ y y', s(ι y, ι y') ∈ X.nodes ↔ s(y, y') ∈ Y.nodes) : Y.Iso X where
  φ :=
    { toEquiv := Equiv.ofBijective ι ⟨h.injective, hs⟩
      contMDiff_toFun := h.smooth
      contMDiff_invFun := fun x => by
        obtain ⟨y, rfl⟩ := hs x
        obtain ⟨g, h1, h2⟩ := h.inv y
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        obtain ⟨z, rfl⟩ := hs x
        rw [h1]
        exact (Equiv.ofBijective ι ⟨h.injective, hs⟩).symm_apply_apply z }
  holo y := ContinuousLinearMap.ext fun v => h.holo y v
  nodes := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Sym2.inductionOn with
      | _ a b => exact (hn a b).2 hq
    · intro hp
      induction p using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨a, rfl⟩ := hs a
        obtain ⟨b, rfl⟩ := hs b
        exact ⟨s(a, b), (hn a b).1 hp, rfl⟩

@[simp] theorem IsEmb.iso_φ {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (hs : Surjective ι) (hn : ∀ y y', s(ι y, ι y') ∈ X.nodes ↔ s(y, y') ∈ Y.nodes) (y : Y.S) :
    (h.iso hs hn).φ y = ι y := rfl

end NodedSurface

end SFT
