import GWMemoir.General.ClosedForms
import GWMemoir.General.SurfaceIntegral
import GWMemoir.General.SymplecticPoints
import GWMemoir.P1Zf2

/-!
# The homology class of a stable map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 (the sets `Z_{A,g,m}`: the map `u` represents `A ∈ H₂(Q)`), §1.3, Theorem 1.11 and
§1.4, Theorem 1.12.

The class of `u : S → Q` is read in `H₂(Q; ℝ)`, as the linear functional `[u](θ) = ∫_S u*θ` on the
closed `2`-forms, which vanishes on the exact ones, so on `H²(Q; ℝ)`.  The domain is an arbitrary
noded surface and the target an arbitrary manifold.

**Integral classes.**  A real class determines the numbers `ω(A)` and `c₁(A)`, hence the index of
Theorem 1.11, but not the torsion part of a class in `H₂(Q; ℤ)`.  The part of `Z_{g,m}` with a given
real class is therefore the union of the parts `Z_{A,g,m}` over the integral classes `A` with this
image in `H₂(Q; ℝ)`; for compact `Q` these are finitely many.

## Main definitions and results

* `PunctAdm X P u`: `u` is continuous, `C¹` off the finite set `P`, and decays with a positive power
  at the points of `P` in the charts; **`StableMap.punctAdm`**: a stable map of class `(k, δ)`,
  `k ≥ 3`, `0 < δ ≤ 2π`, is of this kind with `P = |D|`.
* `PunctAdm.exists_reading`: near a point such a map is read by a map `S → E` to which Stokes'
  theorem with punctures applies.
* `pullTwo X θ u`: the field `u*θ`; **`PunctAdm.surfIntegrable`**: its densities are integrable.
* **`PunctAdm.stokes`**: `∫_S u*(dλ) = 0`.
* **`PunctAdm.homologyClass`**, **`StableMap.homologyClass`**: the class in the dual of `H²(Q; ℝ)`.
* **`PunctAdm.homologyClass_symplectic`**: its value at `[ω]` is the sum of the areas `∫_C u*ω` of the
  domain components; `StableMap.homologyClass_symplectic_nonneg`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ}

/-! ## 1. Power decay: `C¹` maps and pairs -/

section Decay

variable {F G G' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- A `C¹` map decays. -/
lemma areaPDecayAt_of_contDiffAt {f : F → G} {y₀ : F} (hf : ContDiffAt ℝ 1 f y₀) :
    AreaPDecayAt f y₀ := by
  have hid : AreaPDecayAt (fun y : F => y) y₀ :=
    ⟨1, one_pos, le_rfl, 1, 1, zero_le_one, one_pos, fun y _ _ =>
      ⟨differentiableAt_id, by simp, by
        simp only [sub_self, Real.rpow_zero, mul_one, fderiv_id']
        exact ContinuousLinearMap.norm_id_le⟩⟩
  exact p1zf_decay_postcomp hid continuousAt_id hf

/-- A pair of decaying maps decays. -/
lemma areaPDecayAt_prodMk {f : F → G} {g : F → G'} {y₀ : F} (hf : AreaPDecayAt f y₀)
    (hg : AreaPDecayAt g y₀) : AreaPDecayAt (fun y => (f y, g y)) y₀ := by
  obtain ⟨γ, h0, h1, C, r, hC, hr, hf⟩ := hf
  obtain ⟨γ', h0', h1', C', r', hC', hr', hg⟩ := hg
  refine ⟨min γ γ', lt_min h0 h0', (min_le_left _ _).trans h1, max C C', min 1 (min r r'),
    le_max_of_le_left hC, lt_min one_pos (lt_min hr hr'), fun y hy hyr => ?_⟩
  have hy1 : ‖y - y₀‖ ≤ 1 := (hyr.trans_le (min_le_left _ _)).le
  have hy0 : 0 < ‖y - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  obtain ⟨a1, a2, a3⟩ := hf y hy (hyr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨b1, b2, b3⟩ := hg y hy (hyr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hC0 : 0 ≤ max C C' := le_max_of_le_left hC
  have key : ∀ {a b c : ℝ}, 0 ≤ c → c ≤ max C C' → b ≤ a →
      c * ‖y - y₀‖ ^ a ≤ max C C' * ‖y - y₀‖ ^ b := fun hc hcC hab =>
    mul_le_mul hcC (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hab) (Real.rpow_nonneg hy0.le _) hC0
  refine ⟨a1.prodMk b1, ?_, ?_⟩
  · refine max_le (a2.trans (key hC (le_max_left _ _) (min_le_left _ _)))
      (b2.trans (key hC' (le_max_right _ _) (min_le_right _ _)))
  · rw [(a1.hasFDerivAt.prodMk b1.hasFDerivAt).fderiv]
    rw [ContinuousLinearMap.opNorm_prod]
    refine max_le ?_ ?_
    · exact a3.trans (key hC (le_max_left _ _) (sub_le_sub_right (min_le_left _ _) 1))
    · exact b3.trans (key hC' (le_max_right _ _) (sub_le_sub_right (min_le_right _ _) 1))

end Decay

/-! ## 2. Admissible maps into a manifold -/

variable (E) in
/-- **Admissible maps into `Q`**: continuous, `C¹` off the finite set `P`, and of power decay at the
points `p ∈ P`, in the chart of `S` at `p` and the chart of `Q` at `u(p)`. -/
structure PunctAdm (X : NodalSurface m) (P : Finset X.S) (u : X.S → Q) : Prop where
  continuous : Continuous u
  contMDiffAt : ∀ y ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y
  decay : ∀ p ∈ P, AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) (u p) (u z)) ∘ X.areaPt p)
    (extChartAt 𝓘(ℝ, E2) p p)

variable {X : NodalSurface m} {P : Finset X.S} {u : X.S → Q}

lemma tendsto_areaPt (p : X.S) : Tendsto (X.areaPt p) (𝓝 (extChartAt 𝓘(ℝ, E2) p p)) (𝓝 p) := by
  have := NodalSurface.continuousAt_areaPt (X := X) (NodalSurface.center_mem_target p)
  rwa [ContinuousAt, NodalSurface.areaPt_center] at this

/-- A map which is continuous and `C¹` at a point is of power decay there, in every chart of `Q`. -/
lemma decay_of_contMDiffAt {p : X.S} (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u p) {q : Q}
    (hq : u p ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q (u z)) ∘ X.areaPt p)
      (extChartAt 𝓘(ℝ, E2) p p) := by
  refine areaPDecayAt_of_contDiffAt
    (NodalSurface.contDiffAt_comp_areaPt (NodalSurface.center_mem_target p) ?_)
  rw [NodalSurface.areaPt_center]
  exact (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ hq)).comp p hu

/-- Power decay at a point of continuity does not depend on the chart of `Q`. -/
theorem decay_change {p : X.S} (huc : ContinuousAt u p) {q₀ q : Q}
    (hq₀ : u p ∈ (extChartAt 𝓘(ℝ, E) q₀).source) (hq : u p ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (h : AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q₀ (u z)) ∘ X.areaPt p)
      (extChartAt 𝓘(ℝ, E2) p p)) :
    AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q (u z)) ∘ X.areaPt p)
      (extChartAt 𝓘(ℝ, E2) p p) := by
  set f : E2 → E := (fun z => extChartAt 𝓘(ℝ, E) q₀ (u z)) ∘ X.areaPt p with hf
  have hf0 : f (extChartAt 𝓘(ℝ, E2) p p) = extChartAt 𝓘(ℝ, E) q₀ (u p) := by
    simp only [hf, comp_apply, NodalSurface.areaPt_center]
  have hfc : ContinuousAt f (extChartAt 𝓘(ℝ, E2) p p) := by
    refine ContinuousAt.comp (g := fun z => extChartAt 𝓘(ℝ, E) q₀ (u z)) ?_
      (NodalSurface.continuousAt_areaPt (NodalSurface.center_mem_target p))
    rw [NodalSurface.areaPt_center]
    exact (continuousAt_extChartAt' (I := 𝓘(ℝ, E)) hq₀).comp huc
  set τ : E → E := fun v => extChartAt 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q₀).symm v) with hτ
  have hτs : ContDiffAt ℝ 1 τ (f (extChartAt 𝓘(ℝ, E2) p p)) := by
    rw [hf0]
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp _ ?_
      ((contMDiffOn_extChartAt_symm (n := ∞) q₀).contMDiffAt
        ((isOpen_extChartAt_target q₀).mem_nhds
          ((extChartAt 𝓘(ℝ, E) q₀).map_source hq₀)))).of_le (by simp))
    rw [(extChartAt 𝓘(ℝ, E) q₀).left_inv hq₀]
    exact contMDiffAt_extChartAt' ((extChartAt_source 𝓘(ℝ, E) q) ▸ hq)
  refine (p1zf_decay_postcomp h hfc hτs).congr ?_
  filter_upwards [(huc.tendsto.comp (tendsto_areaPt p)).eventually
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q₀).mem_nhds hq₀)] with y hy
  exact congrArg (extChartAt 𝓘(ℝ, E) q) ((extChartAt 𝓘(ℝ, E) q₀).left_inv hy)

/-- The decay at a puncture holds in every chart of `Q` around the value. -/
theorem PunctAdm.decay_chart (hu : PunctAdm E X P u) {p : X.S} (hp : p ∈ P) {q : Q}
    (hq : u p ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) q (u z)) ∘ X.areaPt p)
      (extChartAt 𝓘(ℝ, E2) p p) :=
  decay_change hu.continuous.continuousAt (mem_extChartAt_source (u p)) hq (hu.decay p hp)

/-- More points may be regarded as punctures. -/
lemma PunctAdm.mono (hu : PunctAdm E X P u) {P' : Finset X.S} (h : P ⊆ P') : PunctAdm E X P' u := by
  refine ⟨hu.continuous, fun y hy => hu.contMDiffAt y fun hyP => hy (h hyP), fun p _ => ?_⟩
  by_cases hp : p ∈ P
  · exact hu.decay p hp
  · exact decay_of_contMDiffAt (hu.contMDiffAt p hp) (mem_extChartAt_source (u p))

/-- A `C¹` map is admissible. -/
lemma punctAdm_of_contMDiff (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u) (P : Finset X.S) :
    PunctAdm E X P u :=
  PunctAdm.mono (P := ∅) ⟨hu.continuous, fun y _ => hu y, fun p hp => by simp at hp⟩
    (Finset.empty_subset P)

/-- Admissibility from local agreement with admissible maps. -/
lemma PunctAdm.of_locally
    (h : ∀ y, ∃ w : X.S → Q, PunctAdm E X P w ∧ u =ᶠ[𝓝 y] w) : PunctAdm E X P u := by
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y hy => ?_, fun p hp => ?_⟩
  · obtain ⟨w, hw, he⟩ := h y
    exact hw.continuous.continuousAt.congr he.symm
  · obtain ⟨w, hw, he⟩ := h y
    exact (hw.contMDiffAt y hy).congr_of_eventuallyEq he
  · obtain ⟨w, hw, he⟩ := h p
    refine (hw.decay p hp).congr ?_
    rw [← he.self_of_nhds]
    filter_upwards [(tendsto_areaPt p).eventually he] with y hy
    simp only [comp_apply, hy]

/-! ### Stable maps are admissible -/

/-- **The decay of order `δ/2π` at a point where `u` is of class `(k, δ)`**, `k ≥ 3`,
`0 < δ ≤ 2π`, if `u` is `C¹` near the point off a finite set. -/
theorem decay_of_isClassNear {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (huc : Continuous u) {x : X.S} (hcl : X.IsClassNear (E := E) k δ u x) {N : Set X.S}
    (hN : N.Finite) (hC1 : ∀ y ∉ N, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) :
    AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E) (u x) (u z)) ∘ X.areaPt x)
      (extChartAt 𝓘(ℝ, E2) x x) := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := hcl
  have hφs := p1zf_holChart_smooth hφ
  set q₀ := u x with hq₀
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  set S : Set ℂ := φ.target ∩ φ.symm ⁻¹' (u ⁻¹' (extChartAt 𝓘(ℝ, E) q₀).source) with hS
  have hSo : IsOpen S := φ.symm.isOpen_inter_preimage
    ((isOpen_extChartAt_source q₀).preimage huc)
  have h0S : (0 : ℂ) ∈ S := ⟨h0t, by
    rw [mem_preimage, mem_preimage, hs0]; exact mem_extChartAt_source _⟩
  set f : ℂ → E := fun w => extChartAt 𝓘(ℝ, E) q₀ (u (φ.symm w)) with hf
  have hfS : ContinuousOn f S := (continuousOn_extChartAt q₀).comp
    (huc.comp_continuousOn (φ.continuousOn_symm.mono inter_subset_left)) fun w hw => hw.2
  -- a punctured disc without other points of `N`
  have hfinN : (N \ {x}).Finite := hN.subset sdiff_subset
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ S ∧ φ.symm w ∉ N \ {x} := by
    refine (hSo.eventually_mem h0S).and ((φ.continuousAt_symm h0t).preimage_mem_nhds
      (hfinN.isClosed.isOpen_compl.mem_nhds ?_))
    rw [hs0]
    exact fun h => h.2 rfl
  obtain ⟨r₁, hr₁, hrS⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hC1' : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 f w := by
    intro w hw0 hwr
    obtain ⟨hwS, hwN⟩ := hrS w (by rwa [mem_ball_zero_iff])
    have hnn : φ.symm w ∉ N := fun h => hwN ⟨h, fun h' => hw0 (by
      have h'' : φ.symm w = x := h'
      rw [← φ.right_inv hwS.1, h'', hφ.2.1])⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (fun w => u (φ.symm w)) w :=
      (hC1 _ hnn).comp w ((hφs.smooth_symm w hwS.1).of_le (by simp))
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E) q₀)
      (f := fun w => u (φ.symm w)) w
      (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q₀) ▸ hwS.2)) h1)
  have hdec : AreaPDecayAt f 0 :=
    areaQ_decayAt_of_polar_local hSo hfS h0S (fun p hp => ⟨(hs p hp).1, (hs p hp).2⟩) hr₁
      (fun w hw => (hrS w hw).1) hC1' hδ hδ' fun ℓ => by
        have e : areaPPolar f s₀ ℓ = fun p => Real.smoothTransition (p.1 - s₀) *
            ℓ (extChartAt 𝓘(ℝ, E) q₀ (u (X.polar φ p)) - extChartAt 𝓘(ℝ, E) q₀ q₀) := by
          funext p
          simp only [areaPPolar, hf, hs0]
          rfl
        rw [e]
        exact fun a b hab => hH ℓ a b (hab.trans hk)
  -- the coordinates of the surface
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set τ : E2 → ℂ := fun y => φ (ψ.symm y) with hτ
  set σ : ℂ → E2 := fun w => ψ (φ.symm w) with hσ
  have hψx : ψ.symm (ψ x) = x := extChartAt_to_inv x
  have hsymm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ.symm (ψ x) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (extChartAt_target_mem_nhds x)
  have hτs : ContDiffAt ℝ 1 τ (ψ x) := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (ψ x) ?_ hsymm).of_le (by simp))
    rw [hψx]; exact hφs.smooth x hφ.1
  have hσs : ContDiffAt ℝ 1 σ 0 := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (0 : ℂ) ?_
      (hφs.smooth_symm 0 h0t)).of_le (by simp))
    rw [hs0]; exact contMDiffAt_extChartAt
  have hτ0 : τ (ψ x) = 0 := by simp only [hτ, hψx]; exact hφ.2.1
  have hsrc : ∀ᶠ y in 𝓝 (ψ x), ψ.symm y ∈ φ.source :=
    hsymm.continuousAt.preimage_mem_nhds (by rw [hψx]; exact φ.open_source.mem_nhds hφ.1)
  have hστ : ∀ᶠ y in 𝓝 (ψ x), σ (τ y) = y := by
    filter_upwards [hsrc, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy hyt
    simp only [hσ, hτ, φ.left_inv hy]
    exact ψ.right_inv hyt
  refine (hdec.comp hτs hσs hτ0 hστ).congr ?_
  filter_upwards [hsrc] with y hy
  simp only [comp_apply, hf, hτ, φ.left_inv hy]
  rfl

/-- The finite set of the nodal points `|D|`. -/
def nodalFinset (X : NodalSurface m) : Finset X.S := X.finite_nodalPts.toFinset

lemma mem_nodalFinset {x : X.S} : x ∈ nodalFinset X ↔ x ∈ X.nodalPts :=
  X.finite_nodalPts.mem_toFinset

/-- **A map with the regularity of a stable map is admissible**: class `(k, δ)` at the nodal points
and `H^k_loc` elsewhere, `k ≥ 3`, `0 < δ ≤ 2π`. -/
theorem punctAdm_of_regular {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (huc : Continuous u) (hn : ∀ p ∈ X.nodes, ∀ x ∈ p, X.IsClassNear (E := E) k δ u x)
    (hr : ∀ x, (∀ p ∈ X.nodes, x ∉ p) → X.IsHlocNear (E := E) k u x) :
    PunctAdm E X (nodalFinset X) u := by
  have hC1 : ∀ y ∉ X.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y := fun y hy =>
    contMDiffAt_of_isHlocNear X hk huc (hr y fun p hp hyp => hy ⟨p, hp, hyp⟩)
  refine ⟨huc, fun y hy => hC1 y fun h => hy (mem_nodalFinset.2 h), fun p hp => ?_⟩
  obtain ⟨e, he, hpe⟩ := mem_nodalFinset.1 hp
  exact decay_of_isClassNear hk hδ hδ' huc (hn e he p hpe) X.finite_nodalPts hC1

theorem StableMap.punctAdm {om : SymplecticForm E Q} {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (α : StableMap om m k δ) :
    PunctAdm E α.dom (nodalFinset α.dom) α.u :=
  punctAdm_of_regular hk hδ hδ' α.continuous α.nodal α.regular

/-! ## 3. The pull-back of a `2`-form -/

variable (X) in
/-- The pull-back `u*θ = θ(u)(du ·, du ·)`. -/
def pullTwo (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) (u : X.S → Q) (y : X.S) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (θ (u y)).bilinearComp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)

variable (X) in
/-- The pull-back `u*λ` of a `1`-form. -/
def pullOne (lam : Q → E →L[ℝ] ℝ) (u : X.S → Q) (y : X.S) : E2 →L[ℝ] ℝ :=
  (lam (u y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)

lemma pullTwo_apply (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) (u : X.S → Q) (y : X.S) (a b : E2) :
    pullTwo X θ u y a b = θ (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) a)
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) b) := rfl

lemma pullTwo_congr (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) {u v : X.S → Q} {y : X.S} (h : u =ᶠ[𝓝 y] v) :
    pullTwo X θ u y = pullTwo X θ v y := by
  simp only [pullTwo, h.mfderiv_eq, h.eq_of_nhds]

lemma pullTwo_self (θ : closedTwoForms E Q) (u : X.S → Q) (y : X.S) (a : E2) :
    pullTwo X θ.1 u y a a = 0 := closedTwoForms.self_eq_zero θ _ _

/-- The differential of `u` read in a chart of `Q`. -/
lemma mfderiv_eq_chart (q : Q) {u : X.S → Q} {y : X.S} (hu : ContinuousAt u y)
    (hs : u y ∈ (extChartAt 𝓘(ℝ, E) q).source) (a : E2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) a =
      tangentCoordChange 𝓘(ℝ, E) q (u y) (u y)
        (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y a) := by
  set V : X.S → E := fun z => extChartAt 𝓘(ℝ, E) q (u z) with hV
  have hVt : V y ∈ (extChartAt 𝓘(ℝ, E) q).target := (extChartAt 𝓘(ℝ, E) q).map_source hs
  have hloc : u =ᶠ[𝓝 y] fun z => (extChartAt 𝓘(ℝ, E) q).symm (V z) := by
    filter_upwards [hu.preimage_mem_nhds ((isOpen_extChartAt_source q).mem_nhds hs)] with z hz
    exact ((extChartAt 𝓘(ℝ, E) q).left_inv hz).symm
  have huy : (extChartAt 𝓘(ℝ, E) q).symm (V y) = u y := (extChartAt 𝓘(ℝ, E) q).left_inv hs
  have hsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (V y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hVt)).mdifferentiableAt (by simp)
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) V y
  · have hcomp : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => (extChartAt 𝓘(ℝ, E) q).symm (V z)) y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (V y)).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V y) :=
      mfderiv_comp (I' := 𝓘(ℝ, E)) y hsd hd
    have h1 := hloc.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E))
    rw [hcomp, nodeQH_mfderiv_symm q hVt] at h1
    have h2 := congrArg (fun T : E2 →L[ℝ] E => T a) h1
    refine h2.trans ?_
    change tangentCoordChange 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) q).symm (V y))
      ((extChartAt 𝓘(ℝ, E) q).symm (V y)) _ = _
    rw [huy]
    rfl
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y := fun h => hd
      ((mdifferentiableAt_extChartAt ((extChartAt_source 𝓘(ℝ, E) q) ▸ hs)).comp y h)
    have e1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hd'
    have e2 : X.areaMD V y = 0 := mfderiv_zero_of_not_mdifferentiableAt hd
    rw [e1, e2]; exact (map_zero _).symm

/-- **`u*θ` in a chart of `Q`**: `u*θ = (φ_q ∘ u)*θ_q`. -/
lemma pullTwo_chart (θ : Q → E →L[ℝ] E →L[ℝ] ℝ) (q : Q) {u : X.S → Q} {y : X.S}
    (hu : ContinuousAt u y) (hs : u y ∈ (extChartAt 𝓘(ℝ, E) q).source) (a b : E2) :
    pullTwo X θ u y a b = inChart θ q (extChartAt 𝓘(ℝ, E) q (u y))
      (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y a)
      (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y b) := by
  rw [pullTwo_apply, mfderiv_eq_chart q hu hs, mfderiv_eq_chart q hu hs, inChart_apply,
    (extChartAt 𝓘(ℝ, E) q).left_inv hs]

/-- `u*λ` in a chart of `Q`. -/
lemma pullOne_chart (lam : Q → E →L[ℝ] ℝ) (q : Q) {u : X.S → Q} {y : X.S}
    (hu : ContinuousAt u y) (hs : u y ∈ (extChartAt 𝓘(ℝ, E) q).source) (a : E2) :
    pullOne X lam u y a = formChart lam q (extChartAt 𝓘(ℝ, E) q (u y))
      (X.areaMD (fun z => extChartAt 𝓘(ℝ, E) q (u z)) y a) := by
  have h := mfderiv_eq_chart q hu hs a
  simp only [pullOne, formChart, ContinuousLinearMap.comp_apply]
  rw [(extChartAt 𝓘(ℝ, E) q).left_inv hs]
  exact congrArg (lam (u y)) h

/-! ## 4. Readings to which Stokes' theorem applies -/

/-- **Local readings.**  Let `q` be a point of `Q` and `u(x)` in the open set `W` inside the chart at
`q`.  Then there is an open `O ∋ x` and a map `G : S → E`, continuous, `C¹` off `P` and of power decay
at `P`, which near every point of `O` is `φ_q ∘ u`, and `u(O) ⊆ W`. -/
theorem PunctAdm.exists_reading (hu : PunctAdm E X P u) (x : X.S) (q : Q) {W : Set Q} (hW : IsOpen W)
    (hxW : u x ∈ W) (hWs : W ⊆ (extChartAt 𝓘(ℝ, E) q).source) :
    ∃ (O : Set X.S) (G : X.S → E), IsOpen O ∧ x ∈ O ∧ X.AreaPAdm P G ∧ ∀ y ∈ O,
      u y ∈ W ∧ G =ᶠ[𝓝 y] fun z => extChartAt 𝓘(ℝ, E) q (u z) := by
  classical
  set U : Set X.S := u ⁻¹' W ∩ ((P.erase x : Finset X.S) : Set X.S)ᶜ with hU
  have hUo : IsOpen U := (hW.preimage hu.continuous).inter
    (Finset.finite_toSet _).isClosed.isOpen_compl
  have hxU : x ∈ U := ⟨hxW, by simp⟩
  obtain ⟨θ, hθ, hθ1, hθU, -⟩ := p1na_exists_cutoff X (isClosed_singleton (x := x)) hUo
    (singleton_subset_iff.2 hxU)
  have hus : ∀ y ∈ U, u y ∈ (extChartAt 𝓘(ℝ, E) q).source := fun y hy => hWs hy.1
  have hadm : X.AreaPAdm P (p1naCut X q (0 : E) θ u) := by
    refine p1naCut_adm hθ hUo hθU hu.continuous.continuousOn hus
      (fun y _ hyP => hu.contMDiffAt y hyP) fun p hp => ?_
    by_cases hpx : p = x
    · subst hpx
      exact Or.inr ⟨hθ1 p rfl, hu.decay_chart hp (hWs hxW)⟩
    · exact Or.inl fun h => (hθU h).2 (by simp [hpx, hp])
  refine ⟨U ∩ {y | ∀ᶠ z in 𝓝 y, θ z = 1}, p1naCut X q (0 : E) θ u,
    hUo.inter isOpen_setOf_eventually_nhds, ⟨hxU, hθ1 x rfl⟩, hadm, fun y hy => ⟨hy.1.1, ?_⟩⟩
  exact p1naCut_eventuallyEq hy.2

/-- A ball of radius `1` in the chart at `q`, shrunk: an open neighbourhood `W` of `q` inside the
source of the chart whose image lies in `B(φ_q(q), R₁)`, `R₁ < R`, `B(φ_q(q), R)` inside the
target. -/
lemma exists_chart_ball (q : Q) : ∃ (R R₁ : ℝ) (W : Set Q), 0 ≤ R₁ ∧ R₁ < R ∧
    ball (extChartAt 𝓘(ℝ, E) q q) R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧ IsOpen W ∧ q ∈ W ∧
    W ⊆ (extChartAt 𝓘(ℝ, E) q).source ∧
    ∀ p ∈ W, ‖extChartAt 𝓘(ℝ, E) q p - extChartAt 𝓘(ℝ, E) q q‖ < R₁ := by
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) q)
  refine ⟨R, R / 2, (extChartAt 𝓘(ℝ, E) q).source ∩
    extChartAt 𝓘(ℝ, E) q ⁻¹' ball (extChartAt 𝓘(ℝ, E) q q) (R / 2), by positivity, by linarith, hRt,
    (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball,
    ⟨mem_extChartAt_source q, mem_ball_self (by positivity)⟩, inter_subset_left, fun p hp => ?_⟩
  rw [← dist_eq_norm]; exact hp.2

/-- **Local form of `u*θ`**: near `x` it is the pull-back of a form on `E` with a primitive. -/
theorem PunctAdm.exists_local_pull (hu : PunctAdm E X P u) (θ : closedTwoForms E Q) (x : X.S) :
    ∃ (O : Set X.S) (A : AreaPrim E) (G : X.S → E), IsOpen O ∧ x ∈ O ∧ X.AreaPAdm P G ∧
      ∀ y ∈ O, pullTwo X θ.1 u y = X.areaHPull A G y := by
  obtain ⟨R, R₁, W, h0, h1, hR, hWo, hxW, hWs, hWb⟩ := exists_chart_ball (E := E) (u x)
  obtain ⟨A, hA⟩ := exists_local_primitive θ hR h0 h1
  obtain ⟨O, G, hO, hxO, hG, hOG⟩ := hu.exists_reading x (u x) hWo hxW hWs
  refine ⟨O, A, G, hO, hxO, hG, fun y hy => ?_⟩
  obtain ⟨hyW, he⟩ := hOG y hy
  ext a b
  rw [pullTwo_chart θ.1 (u x) hu.continuous.continuousAt (hWs hyW)]
  simp only [NodalSurface.areaHPull, NodalSurface.areaMD]
  rw [he.mfderiv_eq, he.self_of_nhds, hA _ (hWb _ hyW)]
  rfl

/-! ## 5. Integrability -/

lemma surfIntegrable_areaHPull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ F] (A : AreaPrim F) {G : X.S → F} (hG : X.AreaPAdm P G) :
    SurfIntegrable X (X.areaHPull A G) :=
  fun i ρ hρ hs => (NodalSurface.areaP_stokes A P hG).1 i ρ hρ hs

/-- **The densities of `u*θ` are integrable** for an admissible map and a closed form. -/
theorem PunctAdm.surfIntegrable (hu : PunctAdm E X P u) (θ : closedTwoForms E Q) :
    SurfIntegrable X (pullTwo X θ.1 u) := by
  choose O A G hO hxO hG hOG using hu.exists_local_pull θ
  obtain ⟨χ, s, h1, h2, h3⟩ := exists_partition X hO hxO
  have e : pullTwo X θ.1 u = fun y => ∑ k ∈ s, χ k y • X.areaHPull (A k) (G k) y := by
    funext y
    conv_lhs => rw [← one_smul ℝ (pullTwo X θ.1 u y), ← h3 y, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hy : y ∈ tsupport (χ k)
    · rw [hOG k y (h2 k hy)]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  rw [e]
  exact SurfIntegrable.finsetSum s fun k _ => (surfIntegrable_areaHPull (A k) (hG k)).smul_fun (h1 k)

/-! ## 6. Stokes' theorem for `∫ u*(dλ)` -/

/-- The primitive `t λ_p` on `ℝ × E`, with differential `dt ∧ λ + t dλ`. -/
def scaledPrim (A : AreaPrim E) : AreaPrim (ℝ × E) where
  lam p := p.1 • (A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)
  lam' p := (ContinuousLinearMap.fst ℝ ℝ E).smulRight
      ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) +
    p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip (ContinuousLinearMap.snd ℝ ℝ E)).comp
      ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))
  om p := ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
      ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) +
    p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip (ContinuousLinearMap.snd ℝ ℝ E)).comp
      ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) -
    ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
      ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) +
    p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip (ContinuousLinearMap.snd ℝ ℝ E)).comp
      ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))).flip
  hasDeriv p := by
    have h1 : HasFDerivAt (fun p : ℝ × E => (A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))
        (((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip (ContinuousLinearMap.snd ℝ ℝ E)).comp
          ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) p :=
      ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ E)).hasFDerivAt.comp p ((A.hasDeriv p.2).comp p hasFDerivAt_snd)
    exact (hasFDerivAt_fst.smul h1).congr_fderiv (add_comm _ _)
  cont_lam' := by
    have hl := A.continuous_lam
    have hl' := A.cont_lam'
    fun_prop
  cont_om := by
    have hl := A.continuous_lam
    have hl' := A.cont_lam'
    have hc : Continuous fun p : ℝ × E => (ContinuousLinearMap.fst ℝ ℝ E).smulRight
        ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) +
      p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip (ContinuousLinearMap.snd ℝ ℝ E)).comp
        ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) := by fun_prop
    exact hc.sub ((ContinuousLinearMap.flipₗᵢ ℝ (ℝ × E) (ℝ × E) ℝ).continuous.comp hc)
  d_lam p a b := by simp

lemma scaledPrim_om (A : AreaPrim E) (t : ℝ) (p : E) (r s : ℝ) (a b : E) :
    (scaledPrim A).om (t, p) (r, a) (s, b) = r * A.lam p b - s * A.lam p a + t * A.om p a b := by
  rw [← A.d_lam p a b, ← (scaledPrim A).d_lam]
  simp [scaledPrim]
  ring

/-- **Local form of `d(χ u*λ)`**: for `θ = dλ` near `x`. -/
theorem PunctAdm.exists_local_exact (hu : PunctAdm E X P u) {lam : Q → E →L[ℝ] ℝ}
    {θ : Q → E →L[ℝ] E →L[ℝ] ℝ} (hl : IsPrimitive lam θ) (x : X.S) :
    ∃ (O : Set X.S) (A : AreaPrim E) (G : X.S → E), IsOpen O ∧ x ∈ O ∧ X.AreaPAdm P G ∧
      ∀ y ∈ O, ∀ a b, pullTwo X θ u y a b = A.om (G y) (X.areaMD G y a) (X.areaMD G y b) ∧
        pullOne X lam u y a = A.lam (G y) (X.areaMD G y a) := by
  obtain ⟨R, R₁, W, h0, h1, hR, hWo, hxW, hWs, hWb⟩ := exists_chart_ball (E := E) (u x)
  obtain ⟨A, hA⟩ := exists_local_primitive_of_exact hl hR h0 h1
  obtain ⟨O, G, hO, hxO, hG, hOG⟩ := hu.exists_reading x (u x) hWo hxW hWs
  refine ⟨O, A, G, hO, hxO, hG, fun y hy a b => ?_⟩
  obtain ⟨hyW, he⟩ := hOG y hy
  obtain ⟨hA1, hA2⟩ := hA _ (hWb _ hyW)
  rw [pullTwo_chart θ (u x) hu.continuous.continuousAt (hWs hyW),
    pullOne_chart lam (u x) hu.continuous.continuousAt (hWs hyW)]
  simp only [NodalSurface.areaMD]
  rw [he.mfderiv_eq, he.self_of_nhds, hA1, hA2]
  exact ⟨rfl, rfl⟩

lemma areaPAdm_prodMk {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) {G : X.S → E}
    (hG : X.AreaPAdm P G) : X.AreaPAdm P fun y => (χ y, G y) := by
  refine ⟨hχ.continuous.prodMk hG.1, fun y hy => ?_, fun p hp => ?_⟩
  · exact ((hχ y).of_le (by simp)).prodMk_space (hG.2.1 y hy)
  · refine areaPDecayAt_prodMk (areaPDecayAt_of_contDiffAt (NodalSurface.contDiffAt_comp_areaPt
      (NodalSurface.center_mem_target p) ?_)) (hG.2.2 p hp)
    exact (hχ _).of_le (by simp)

lemma areaMD_prodMk {χ : X.S → ℝ} {G : X.S → E} {y : X.S}
    (hχ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) χ y) (hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) G y)
    (a : E2) : X.areaMD (fun y => (χ y, G y)) y a = (X.areaMD χ y a, X.areaMD G y a) := by
  have h : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E) (fun y => (χ y, G y)) y
      ((X.areaMD χ y).prod (X.areaMD G y)) :=
    ⟨hχ.hasMFDerivAt.1.prodMk hG.hasMFDerivAt.1, hχ.hasMFDerivAt.2.prodMk hG.hasMFDerivAt.2⟩
  have h2 : X.areaMD (fun y => (χ y, G y)) y = (X.areaMD χ y).prod (X.areaMD G y) := h.mfderiv
  rw [h2]; rfl

/-- **Stokes' theorem with punctures on `Q`**: `∫_S u*θ = 0` if `θ = dλ` on `Q`, for every
admissible map; the points of `P` contribute nothing because of the decay. -/
theorem PunctAdm.stokes (hu : PunctAdm E X P u) {lam : Q → E →L[ℝ] ℝ}
    {θ : Q → E →L[ℝ] E →L[ℝ] ℝ} (hl : IsPrimitive lam θ) : X.surfaceIntegral (pullTwo X θ u) = 0 := by
  classical
  choose O A G hO hxO hG hOG using hu.exists_local_exact hl
  obtain ⟨χ, s, h1, h2, h3⟩ := exists_partition X hO hxO
  set V : X.S → X.S → ℝ × E := fun k y => (χ k y, G k y) with hV
  have hVadm : ∀ k, X.AreaPAdm P (V k) := fun k => areaPAdm_prodMk (h1 k) (hG k)
  have hχd : ∀ k, MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (χ k) := fun k =>
    (h1 k).mdifferentiable (by simp)
  -- off the punctures the fields are `dχ_k ∧ u*λ + χ_k u*θ`
  have key : ∀ y ∉ P, ∀ k a b, X.areaHPull (scaledPrim (A k)) (V k) y a b =
      X.areaMD (χ k) y a * pullOne X lam u y b - X.areaMD (χ k) y b * pullOne X lam u y a +
        χ k y * pullTwo X θ u y a b := by
    intro y hyP k a b
    have hGd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (G k) y :=
      ((hG k).2.1 y hyP).mdifferentiableAt one_ne_zero
    simp only [NodalSurface.areaHPull, ContinuousLinearMap.bilinearComp_apply]
    rw [areaMD_prodMk (hχd k y) hGd, areaMD_prodMk (hχd k y) hGd, scaledPrim_om]
    by_cases hy : y ∈ tsupport (χ k)
    · rw [(hOG k y (h2 k hy) a b).1, (hOG k y (h2 k hy) a b).2, (hOG k y (h2 k hy) b a).2]
    · rw [NodalSurface.areaMD_eq_zero_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
      simp
  have hd0 : ∀ y a, ∑ k ∈ s, X.areaMD (χ k) y a = 0 := fun y a => by
    have h := NodalSurface.sum_areaMD_eq_zero s χ (fun k _ => hχd k) h3 y
    rw [← ContinuousLinearMap.sum_apply, h]; rfl
  have hsum : ∀ y ∉ P, pullTwo X θ u y =
      ∑ k ∈ s, X.areaHPull (scaledPrim (A k)) (V k) y := by
    intro y hyP
    ext a b
    simp only [ContinuousLinearMap.sum_apply, key y hyP, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hd0, h3]
    ring
  -- the finite set `P` does not contribute
  have hnull : ∀ σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ, (∀ y ∉ P, σ y = τ y) →
      X.surfaceIntegral σ = X.surfaceIntegral τ := by
    intro σ τ h
    obtain ⟨ρ, t, -, -, hs⟩ := p1na_surfaceIntegral_eq_sum X
    rw [hs, hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens]
    refine setIntegral_congr_ae (isOpen_extChartAt_target i).measurableSet ?_
    have hfin : ((fun z => extChartAt 𝓘(ℝ, E2) i z) '' (P : Set X.S)).Finite :=
      P.finite_toSet.image _
    filter_upwards [compl_mem_ae_iff.2 (hfin.measure_zero volume)] with y hy hyt
    have hyP : X.areaPt i y ∉ P := fun h' => hy ⟨_, h', NodalSurface.extChartAt_areaPt hyt⟩
    simp only [NodalSurface.areaDens, h _ hyP]
  rw [hnull _ _ hsum, surfaceIntegral_finsetSum s fun k _ =>
    surfIntegrable_areaHPull (scaledPrim (A k)) (hVadm k)]
  exact Finset.sum_eq_zero fun k _ => (NodalSurface.areaP_stokes (scaledPrim (A k)) P (hVadm k)).2

/-! ## 7. The class -/

lemma pullTwo_add (θ τ : closedTwoForms E Q) (u : X.S → Q) :
    pullTwo X (θ + τ).1 u = fun y => pullTwo X θ.1 u y + pullTwo X τ.1 u y := by
  funext y; ext a b; rfl

lemma pullTwo_smul (c : ℝ) (θ : closedTwoForms E Q) (u : X.S → Q) :
    pullTwo X (c • θ).1 u = fun y => c • pullTwo X θ.1 u y := by
  funext y; ext a b; rfl

/-- The functional `θ ↦ ∫_S u*θ` on the closed `2`-forms. -/
def PunctAdm.functional (hu : PunctAdm E X P u) : closedTwoForms E Q →ₗ[ℝ] ℝ where
  toFun θ := X.surfaceIntegral (pullTwo X θ.1 u)
  map_add' θ τ := by
    rw [pullTwo_add, surfaceIntegral_add (hu.surfIntegrable θ) (hu.surfIntegrable τ)]
  map_smul' c θ := by rw [pullTwo_smul, surfaceIntegral_smul]; rfl

/-- **The class of an admissible map** in `H₂(Q; ℝ)`, the dual of `H²(Q; ℝ)`:
`[u](θ) = ∫_S u*θ`. -/
def PunctAdm.homologyClass (hu : PunctAdm E X P u) : Module.Dual ℝ (DeRhamH2 E Q) :=
  (exactTwoForms E Q).liftQ hu.functional fun _ ⟨_, hl⟩ => LinearMap.mem_ker.2 (hu.stokes hl)

/-- **`[u](θ) = ∫_S u*θ`.** -/
theorem PunctAdm.homologyClass_apply (hu : PunctAdm E X P u) (θ : closedTwoForms E Q) :
    hu.homologyClass (deRhamClass θ) = X.surfaceIntegral (pullTwo X θ.1 u) := rfl

/-- Classes are determined by the integrals of closed forms. -/
theorem homologyClass_ext {A B : Module.Dual ℝ (DeRhamH2 E Q)}
    (h : ∀ θ : closedTwoForms E Q, A (deRhamClass θ) = B (deRhamClass θ)) : A = B := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨θ, rfl⟩ := Submodule.mkQ_surjective _ c
  exact h θ

/-- The value of the class at `[ω]` is the integral of `u*ω`. -/
theorem PunctAdm.homologyClass_toClosed (hu : PunctAdm E X P u) (om : SymplecticForm E Q) :
    hu.homologyClass (deRhamClass om.toClosed) = X.surfaceIntegral (p1naPull X om u) := rfl

instance finite_components (X : NodalSurface m) : Finite (ConnectedComponents X.S) := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  infer_instance

/-- The area of `u` on a domain component, indexed by the components. -/
def componentArea (X : NodalSurface m) (om : SymplecticForm E Q) (u : X.S → Q)
    (C : ConnectedComponents X.S) : ℝ := X.area om u C.out

/-- **The value of the class at `[ω]` is the sum of the areas of the domain components**:
`ω(A) = ∑_C ∫_C u*ω`. -/
theorem PunctAdm.homologyClass_symplectic (hu : PunctAdm E X P u) (om : SymplecticForm E Q) :
    hu.homologyClass (deRhamClass om.toClosed) = ∑ᶠ C, componentArea X om u C := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  rw [finsum_eq_sum_of_fintype, hu.homologyClass_toClosed]
  have hint : SurfIntegrable X (p1naPull X om u) := hu.surfIntegrable om.toClosed
  have hcomp : ∀ C : ConnectedComponents X.S, ∀ y,
      y ∈ connectedComponent (C.out : X.S) ↔ ConnectedComponents.mk y = C := fun C y => by
    rw [← ConnectedComponents.coe_eq_coe']
    have : ConnectedComponents.mk (C.out : X.S) = C := Quotient.out_eq C
    constructor
    · intro h; rw [h]; exact this
    · intro h; rw [h]; exact this.symm
  have hind : ∀ C : ConnectedComponents X.S,
      (connectedComponent (C.out : X.S)).indicator (p1naPull X om u) =
        fun y => (connectedComponent (C.out : X.S)).indicator (fun _ => (1 : ℝ)) y •
          p1naPull X om u y := fun C => by
    funext y
    by_cases hy : y ∈ connectedComponent (C.out : X.S)
    · rw [indicator_of_mem hy, indicator_of_mem hy, one_smul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_smul]
  have hsm : ∀ C : ConnectedComponents X.S, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞
      ((connectedComponent (C.out : X.S)).indicator fun _ => (1 : ℝ)) := fun C y => by
    by_cases hy : y ∈ connectedComponent (C.out : X.S)
    · refine contMDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_connectedComponent.mem_nhds hy] with z hz
      rw [indicator_of_mem hz]
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hy] with z hz
      rw [indicator_of_notMem hz]
  have harea : ∀ C : ConnectedComponents X.S, componentArea X om u C = X.surfaceIntegral
      fun y => (connectedComponent (C.out : X.S)).indicator (fun _ => (1 : ℝ)) y •
        p1naPull X om u y := fun C => by
    rw [componentArea, p1na_area_eq, hind]
  simp only [harea]
  rw [← surfaceIntegral_finsetSum Finset.univ fun C _ => hint.smul_fun (hsm C)]
  congr 1
  funext y
  rw [← Finset.sum_smul, Finset.sum_eq_single (ConnectedComponents.mk y)]
  · rw [indicator_of_mem ((hcomp _ y).2 rfl), one_smul]
  · intro C _ hC
    exact indicator_of_notMem (fun h => hC ((hcomp C y).1 h).symm) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Stable maps -/

section Stable

variable {om : SymplecticForm E Q} {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ)
  (hδ' : δ ≤ 2 * Real.pi)

/-- **The homology class of a stable map**, `[u] ∈ H₂(Q; ℝ) = H²(Q; ℝ)*`, `[u](θ) = ∫_S u*θ`; for
`u` of class `(k, δ)`, `k ≥ 3`, `0 < δ ≤ 2π` (the memoir has `k = 3`, `δ₀ ∈ (0, 2π)`).  Real classes do
not see the torsion of `H₂(Q; ℤ)`. -/
def StableMap.homologyClass (α : StableMap om m k δ) : Module.Dual ℝ (DeRhamH2 E Q) :=
  (StableMap.punctAdm hk hδ hδ' α).homologyClass

theorem StableMap.homologyClass_apply (α : StableMap om m k δ) (θ : closedTwoForms E Q) :
    StableMap.homologyClass hk hδ hδ' α (deRhamClass θ) =
      α.dom.surfaceIntegral (pullTwo α.dom θ.1 α.u) := rfl

/-- **`ω(A)` is the sum of the areas of the domain components.** -/
theorem StableMap.homologyClass_symplectic (α : StableMap om m k δ) :
    StableMap.homologyClass hk hδ hδ' α (deRhamClass om.toClosed) =
      ∑ᶠ C, componentArea α.dom om α.u C :=
  (StableMap.punctAdm hk hδ hδ' α).homologyClass_symplectic om

/-- `ω(A) ≥ 0` for the class of a stable map. -/
theorem StableMap.homologyClass_symplectic_nonneg (α : StableMap om m k δ) :
    0 ≤ StableMap.homologyClass hk hδ hδ' α (deRhamClass om.toClosed) := by
  rw [StableMap.homologyClass_symplectic]
  exact finsum_nonneg fun C => α.area_nonneg _

/-- **Stable maps of the class `A`**: the condition which cuts `Z_{A,g,m}` out of `Z_{g,m}`, for a
real class `A`. -/
def StableMap.Represents (A : Module.Dual ℝ (DeRhamH2 E Q)) (α : StableMap om m k δ) : Prop :=
  StableMap.homologyClass hk hδ hδ' α = A

end Stable

end GWMemoir.General
