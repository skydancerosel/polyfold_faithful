import SFT.Building.IndexGlueEndWind

/-!
# A surface and the surface glued from it

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.4 and 8.3 (the glued domains); preparation for the first Chern number of a glued building.

* **`GlueGeom X X' P P'`**: the data of a gluing `X' ` of `X` which are used here. `P`, `P'` are the finite sets of the punctures and nodal points. The glued points `N ⊆ P` come in pairs `{z, τ z}`
  with disjoint discs `{s ≥ S₀}`; the projection `pr` is defined and smooth on the part `s ≤ m_z` of the discs, and the circles `s = m_z`, `s' = m_z` of a pair are identified by `t' = θ - t`.
* `GlueGeom.prT`: the projection, which is made constant in `s` for `s ≥ m_z` in the discs of the glued points. **`GlueGeom.smooth_prT`**: it is a smooth map `S ∖ P → S' ∖ P'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Glue

/-! ## 1. The change of the coordinate `s` -/

/-- `σ_m(s) = s` for `s ≤ m - 1` and `= m` for `s ≥ m`. -/
def plat (m s : ℝ) : ℝ := s + Real.smoothTransition (s - m + 1) * (m - s)

lemma plat_of_le {m s : ℝ} (h : s ≤ m - 1) : plat m s = s := by rw [plat, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

lemma plat_of_ge {m s : ℝ} (h : m ≤ s) : plat m s = m := by rw [plat, Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma plat_le (m s : ℝ) : plat m s ≤ m := by
  rcases le_total m s with h | h
  · rw [plat_of_ge h]
  · have h1 := Real.smoothTransition.le_one (s - m + 1)
    rw [plat]; nlinarith

lemma le_plat {m s a : ℝ} (hs : a ≤ s) (hm : a ≤ m) : a ≤ plat m s := by
  rcases le_total m s with h | h
  · rw [plat_of_ge h]; exact hm
  · have h1 := Real.smoothTransition.nonneg (s - m + 1)
    rw [plat]; nlinarith

lemma contDiff_plat (m : ℝ) : ContDiff ℝ ∞ (plat m) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const)).mul (contDiff_const.sub contDiff_id))

/-! ## 2. The gluing -/

/-- **A surface `X'` glued from `X`**, with the data which are used for the comparison of bundles. -/
structure GlueGeom (X X' : NodedSurface) (P : Set X.S) (P' : Set X'.S) where
  /-- the projection -/
  pr : X.S → X'.S
  /-- the glued points -/
  N : Finset X.S
  sub : ↑N ⊆ P
  /-- coordinates at the points of `P` -/
  φ : X.S → OpenPartialHomeomorph X.S ℂ
  hol : ∀ z ∈ P, X.IsHolChart (φ z) z
  S₀ : ℝ
  /-- half of the length of the neck -/
  m : X.S → ℝ
  hm : ∀ z ∈ N, S₀ + 2 ≤ m z
  target : ∀ z ∈ N, ∀ p : ℝ × ℝ, S₀ ≤ p.1 → expPolar p ∈ (φ z).target
  sep : ∀ z ∈ N, ∀ w ∈ P, ∀ p : ℝ × ℝ, S₀ ≤ p.1 → X.polar (φ z) p ≠ w
  disj : ∀ z ∈ N, ∀ w ∈ N, z ≠ w → ∀ p q : ℝ × ℝ, S₀ ≤ p.1 → S₀ ≤ q.1 → X.polar (φ z) p ≠ X.polar (φ w) q
  smooth_core : ∀ y ∉ P, (∀ z ∈ N, ∀ p : ℝ × ℝ, S₀ ≤ p.1 → X.polar (φ z) p ≠ y) → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ pr y ∧ pr y ∉ P'
  smooth_neck : ∀ z ∈ N, ∀ p : ℝ × ℝ, S₀ ≤ p.1 → p.1 ≤ m z → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ pr (X.polar (φ z) p) ∧ pr (X.polar (φ z) p) ∉ P'
  /-- the partner -/
  τ : X.S → X.S
  /-- the twist -/
  θ : X.S → ℝ
  τ_mem : ∀ z ∈ N, τ z ∈ N
  τ_τ : ∀ z ∈ N, τ (τ z) = z
  τ_ne : ∀ z ∈ N, τ z ≠ z
  m_τ : ∀ z ∈ N, m (τ z) = m z
  neck : ∀ z ∈ N, ∀ t : ℝ, pr (X.polar (φ z) (m z, t)) = pr (X.polar (φ (τ z)) (m z, θ z - t))

namespace GlueGeom

variable {X X' : NodedSurface} {P : Set X.S} {P' : Set X'.S} (𝒩 : GlueGeom X X' P P')

/-- The punctured disc at a glued point. -/
def disc (z : X.S) : Set X.S := {y | ∃ p : ℝ × ℝ, 𝒩.S₀ ≤ p.1 ∧ X.polar (𝒩.φ z) p = y}

open Classical in
/-- **The projection, constant in `s` for `s ≥ m_z`.** -/
def prT (y : X.S) : X'.S := if h : ∃ z ∈ 𝒩.N, y ∈ 𝒩.disc z then
  𝒩.pr (X.polar (𝒩.φ h.choose) (plat (𝒩.m h.choose) (cyl (𝒩.φ h.choose y)).1, (cyl (𝒩.φ h.choose y)).2)) else 𝒩.pr y

variable {𝒩} {z : X.S}

lemma per_pr (s t : ℝ) : 𝒩.pr (X.polar (𝒩.φ z) (s, t + 1)) = 𝒩.pr (X.polar (𝒩.φ z) (s, t)) := congrArg _ (X.polar_add_one _ s t)

theorem prT_polar (hz : z ∈ 𝒩.N) {p : ℝ × ℝ} (hp : 𝒩.S₀ ≤ p.1) : 𝒩.prT (X.polar (𝒩.φ z) p) = 𝒩.pr (X.polar (𝒩.φ z) (plat (𝒩.m z) p.1, p.2)) := by
  have h : ∃ w ∈ 𝒩.N, X.polar (𝒩.φ z) p ∈ 𝒩.disc w := ⟨z, hz, p, hp, rfl⟩
  have hw : h.choose = z := by
    by_contra hne
    obtain ⟨h1, q, hq, h2⟩ := h.choose_spec
    exact 𝒩.disj _ h1 z hz hne q p hq hp h2
  rw [prT, dif_pos h, hw, show 𝒩.φ z (X.polar (𝒩.φ z) p) = expPolar p from (𝒩.φ z).right_inv (𝒩.target z hz p hp)]
  exact per_cyl (G := fun q : ℝ × ℝ => 𝒩.pr (X.polar (𝒩.φ z) (plat (𝒩.m z) q.1, q.2))) (fun s t => per_pr _ _) p

/-- For `s ≥ m_z` it does not depend on `s`. -/
theorem prT_deep (hz : z ∈ 𝒩.N) {p : ℝ × ℝ} (hp : 𝒩.m z ≤ p.1) : 𝒩.prT (X.polar (𝒩.φ z) p) = 𝒩.pr (X.polar (𝒩.φ z) (𝒩.m z, p.2)) := by
  rw [prT_polar hz (by have := 𝒩.hm z hz; linarith), plat_of_ge hp]

theorem prT_off {y : X.S} (h : ∀ z ∈ 𝒩.N, y ∉ 𝒩.disc z) : 𝒩.prT y = 𝒩.pr y := dif_neg fun ⟨z, hz, h'⟩ => h z hz h'

/-- The closed disc at a glued point. -/
lemma isClosed_disc (hz : z ∈ 𝒩.N) : IsClosed (insert z (𝒩.disc z)) := by
  have hh := 𝒩.hol z (𝒩.sub hz)
  have hz0 : (𝒩.φ z).symm 0 = z := by rw [← hh.2.1]; exact (𝒩.φ z).left_inv hh.1
  have h0 : (0 : ℂ) ∈ (𝒩.φ z).target := by have := (𝒩.φ z).map_source hh.1; rwa [hh.2.1] at this
  have hb : ∀ c ∈ closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * 𝒩.S₀)), c ≠ 0 → ∃ p : ℝ × ℝ, 𝒩.S₀ ≤ p.1 ∧ expPolar p = c := fun c hc h => by
    refine ⟨cyl c, ?_, expPolar_cyl h⟩
    rw [mem_closedBall_zero_iff, Global.norm_cyl h, Real.exp_le_exp] at hc
    nlinarith [Real.pi_pos]
  have h1 : insert z (𝒩.disc z) = (𝒩.φ z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 𝒩.S₀)) := by
    ext y
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨0, mem_closedBall_self (Real.exp_pos _).le, hz0⟩
      · refine ⟨expPolar p, ?_, rfl⟩
        rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_exp]
        nlinarith [Real.pi_pos]
    · rintro ⟨c, hc, rfl⟩
      by_cases h : c = 0
      · rw [h, hz0]; exact mem_insert _ _
      · obtain ⟨p, hp, rfl⟩ := hb c hc h
        exact Or.inr ⟨p, hp, rfl⟩
  rw [h1]
  refine ((isCompact_closedBall _ _).image_of_continuousOn ((𝒩.φ z).continuousOn_symm.mono fun c hc => ?_)).isClosed
  by_cases h : c = 0
  · rw [h]; exact h0
  · obtain ⟨p, hp, rfl⟩ := hb c hc h
    exact 𝒩.target z hz p hp

lemma eventually_notMem_disc (hz : z ∈ 𝒩.N) {y : X.S} (hy : y ∉ P) (h : y ∉ 𝒩.disc z) : ∀ᶠ w in 𝓝 y, w ∉ 𝒩.disc z := by
  filter_upwards [(isClosed_disc hz).isOpen_compl.mem_nhds fun h' => h'.elim (fun h'' => hy (h'' ▸ 𝒩.sub hz)) h] with w hw h'
  exact hw (Or.inr h')

/-- **It is a smooth map `S ∖ P → S' ∖ P'`.** -/
theorem smooth_prT {y : X.S} (hy : y ∉ P) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ 𝒩.prT y ∧ 𝒩.prT y ∉ P' := by
  by_cases h : ∃ z ∈ 𝒩.N, y ∈ 𝒩.disc z
  · obtain ⟨z, hz, p, hp, rfl⟩ := h
    have hh := 𝒩.hol z (𝒩.sub hz)
    have hm := 𝒩.hm z hz
    have ht := 𝒩.target z hz p hp
    have hφy : 𝒩.φ z (X.polar (𝒩.φ z) p) = expPolar p := (𝒩.φ z).right_inv ht
    have hq0 : 𝒩.S₀ ≤ plat (𝒩.m z) p.1 := le_plat hp (by linarith)
    obtain ⟨h1, h2⟩ := 𝒩.smooth_neck z hz (plat (𝒩.m z) p.1, p.2) hq0 (plat_le _ _)
    refine ⟨?_, by rw [prT_polar hz hp]; exact h2⟩
    let E : ℝ × ℝ → ℂ := fun q => expPolar (plat (𝒩.m z) q.1, q.2)
    have hE : ContDiff ℝ ∞ E := by
      have h3 : ContDiff ℝ ∞ expPolar := GWMemoir.contDiff_expPolar
      exact h3.comp (((contDiff_plat _).comp contDiff_fst).prodMk contDiff_snd)
    have hEp : ∀ s t, E (s, t + 1) = E (s, t) := fun s t => GWMemoir.expPolar_add_one _ _
    have hEy : E (cyl (𝒩.φ z (X.polar (𝒩.φ z) p))) = expPolar (plat (𝒩.m z) p.1, p.2) := by rw [hφy]; exact per_cyl hEp p
    have c1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun w => E (cyl (𝒩.φ z w))) (X.polar (𝒩.φ z) p) :=
      contMDiffAt_cyl (hh.smooth _ ((𝒩.φ z).map_target ht)) (fun h => expPolar_ne_zero p (hφy.symm.trans h)) hE.contMDiff hEp
    have ht' := 𝒩.target z hz (plat (𝒩.m z) p.1, p.2) hq0
    have c2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun w => (𝒩.φ z).symm (E (cyl (𝒩.φ z w)))) (X.polar (𝒩.φ z) p) :=
      ContMDiffAt.comp (g := (𝒩.φ z).symm) _ (by rw [hEy]; exact hh.smooth_symm _ ht') c1
    have c3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun w => 𝒩.pr ((𝒩.φ z).symm (E (cyl (𝒩.φ z w))))) (X.polar (𝒩.φ z) p) :=
      ContMDiffAt.comp (g := 𝒩.pr) _ (by rw [hEy]; exact h1) c2
    refine c3.congr_of_eventuallyEq ?_
    have e1 : ∀ᶠ w in 𝓝 (X.polar (𝒩.φ z) p), w ∈ (𝒩.φ z).source ∧ 𝒩.φ z w ≠ 0 := by
      have hs := (𝒩.φ z).map_target ht
      refine ((𝒩.φ z).open_source.eventually_mem hs).and (((𝒩.φ z).continuousAt hs).eventually_ne ?_)
      exact fun h => expPolar_ne_zero p (hφy.symm.trans h)
    have e2 : ∀ᶠ w in 𝓝 (X.polar (𝒩.φ z) p), ∀ x ∈ 𝒩.N, x ≠ z → w ∉ 𝒩.disc x := by
      refine (Filter.eventually_all_finset 𝒩.N).2 fun x hx => ?_
      by_cases hxz : x = z
      · exact Eventually.of_forall fun _ h => absurd hxz h
      · filter_upwards [eventually_notMem_disc hx hy fun ⟨q, hq, h⟩ => 𝒩.disj x hx z hz hxz q p hq hp h] with w hw _ using hw
    filter_upwards [e1, e2] with w hw hw'
    have hwp : X.polar (𝒩.φ z) (cyl (𝒩.φ z w)) = w := by
      change (𝒩.φ z).symm (expPolar (cyl (𝒩.φ z w))) = w
      rw [expPolar_cyl hw.2, (𝒩.φ z).left_inv hw.1]
    rcases le_or_gt 𝒩.S₀ (cyl (𝒩.φ z w)).1 with hs | hs
    · have h3 := prT_polar hz hs
      rw [hwp] at h3
      exact h3
    · have h3 : 𝒩.prT w = 𝒩.pr w := prT_off fun x hx => by
        by_cases hxz : x = z
        · rw [hxz]
          rintro ⟨q, hq, rfl⟩
          rw [show 𝒩.φ z (X.polar (𝒩.φ z) q) = expPolar q from (𝒩.φ z).right_inv (𝒩.target z hz q hq), cyl_expPolar_fst] at hs
          exact absurd hq (not_le.2 hs)
        · exact hw' x hx hxz
      rw [h3]
      change _ = 𝒩.pr (X.polar (𝒩.φ z) (plat (𝒩.m z) (cyl (𝒩.φ z w)).1, (cyl (𝒩.φ z w)).2))
      rw [plat_of_le (by linarith)]
      exact congrArg 𝒩.pr hwp.symm
  · have h' : ∀ z ∈ 𝒩.N, y ∉ 𝒩.disc z := fun z hz h1 => h ⟨z, hz, h1⟩
    obtain ⟨h1, h2⟩ := 𝒩.smooth_core y hy fun z hz p hp h3 => h' z hz ⟨p, hp, h3⟩
    refine ⟨h1.congr_of_eventuallyEq ?_, by rw [prT_off h']; exact h2⟩
    have e2 : ∀ᶠ w in 𝓝 y, ∀ x ∈ 𝒩.N, w ∉ 𝒩.disc x := (Filter.eventually_all_finset 𝒩.N).2 fun x hx => eventually_notMem_disc hx hy (h' x hx)
    filter_upwards [e2] with w hw using prT_off hw

/-- Near a point of `P` which is not glued it is the projection. -/
theorem prT_near {x : X.S} (hx : x ∈ P) (hN : x ∉ 𝒩.N) : 𝒩.prT =ᶠ[𝓝 x] 𝒩.pr := by
  have e2 : ∀ᶠ w in 𝓝 x, ∀ z ∈ 𝒩.N, w ∉ 𝒩.disc z := (Filter.eventually_all_finset 𝒩.N).2 fun z hz => by
    filter_upwards [(isClosed_disc hz).isOpen_compl.mem_nhds fun h' => h'.elim (fun h'' => hN (h'' ▸ hz)) fun ⟨p, hp, h⟩ => 𝒩.sep z hz x hx p hp h] with w hw h'
    exact hw (Or.inr h')
  filter_upwards [e2] with w hw using prT_off hw

end GlueGeom

end SFT.Glue
