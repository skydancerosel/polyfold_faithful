import SFT.Filler.SectionReading
import SFT.Building.NeckTrivialization

/-!
# Forms with given readings at a pair

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

The filled section is the Cauchy–Riemann section at the retracted parameter plus one summand for every pair, the filler of the neck. This file gives the operator which makes a form along `ũ₀` out of an element of the pair space.

* `exists_insE`: an sc-operator from the pair space to the forms of `mapBundle`, with the values `Dκ_j(u₀)⁻¹ x` near the two points of the pair `j`, and `0` where `x` is `0` and off the discs of `j`.
* `wedL_values`: an element `wedL w` of the image of the filler is zero for `s ≤ R/2 - 1`.
* `ReadsPair.add`, `readsPair_zero_of_off`: the readings of a sum.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)
open SFT.Orbit (vecE)

noncomputable section

namespace SFT.Filler

/-! ## 1. The values of the filler -/

section Wed

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The elements with `⊕̂_a = 0` are zero for `s ≤ R/2 - 1`**, on both half-cylinders. -/
theorem wedL_values (hk : 2 ≤ ℓ + m) {R ϑ : ℝ} (w : Cyl ℓ δ h0 hmono (Option ι) m) {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hg : IsRep hk (wedL hβ m R ϑ w) g) (b : Bool) {y : ℝ × ℝ} (hy : 0 < y.1)
    (hy' : y.1 ≤ R / 2 - 1) : g b y = 0 := by
  rw [wedL_eq_pr] at hg
  rw [hg.eq_on (isRep_repF hk _ _) b hy]
  cases b
  · refine (congrArg (vecE ι) (funext fun o => ?_)).trans (map_zero (vecE ι))
    rw [evC_shH, evC_mulHL]
    have e : (-y - (-R, -ϑ) : ℝ × ℝ).1 = R - y.1 := by simp only [Prod.fst_sub, Prod.fst_neg]; ring
    rw [e, βa, hβ.zero_of_ge (by linarith), F3_zero, zero_mul]; rfl
  · refine (congrArg (vecE ι) (funext fun o => ?_)).trans (map_zero (vecE ι))
    rw [evC_mulHL, βa, hβ.one_of_le _ (by linarith), F4_one, zero_mul]; rfl

end Wed

/-! ## 2. The insertion operator -/

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- The point with the coordinates `z` on the half-cylinder `b` of the pair `j`. -/
abbrev pairPol (X : ChartData δ) (j : Pr X.B) (b : Bool) (z : ℝ × ℝ) : (NodedSurface.sigma X.Y).S := (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z

lemma pairPt_mem_pts (X : ChartData δ) (q : Pr X.B × Bool) : pairPt q ∈ (endSystem δ X.hB).pts := (mem_pts_iff X.hB).2 (pairPt_mem q)

/-- On the discs of the pair `j`, for `s > s₀ + 1`, the values of `u₀` are in the domain of the chart `κ_j`. -/
lemma FibreChange.pairPol_mem_K (Fc : FibreChange C) (j : Pr X.B) (b : Bool) {z : ℝ × ℝ} (hz : Fc.s₀ + 1 ≤ z.1) : X.B.u (pairPol X j b z) ∈ C.Λ.K j := by
  have h1 := Fc.one_le
  have h2 := pairPt_mem_pts X (j, b)
  refine Fc.mem_K _ ((X.𝓕.𝔅.isDisk X.hB h2).polar_notMem (by linarith)) j ?_
  have h3 := congrFun (Fc.cut.disc _ h2 z (by linarith)) j
  rw [h3, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have h4 : pairInd X (pairPt (j, b)) j = 1 := if_pos ⟨b, rfl⟩
  rw [h4]; exact one_ne_zero

lemma pairSide_add (j : Pr X.B) (b : Bool) (η η' : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (z : ℝ × ℝ) : pairSide C j b (η + η') z = pairSide C j b η z + pairSide C j b η' z := by
  rw [pairSide, map_add, _root_.add_apply, map_add, smul_add]; rfl

lemma pairSide_eq_zero {j : Pr X.B} {b : Bool} {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {z : ℝ × ℝ} (h0 : evM 𝒜 h (pairPol X j b z) η = 0) : pairSide C j b η z = 0 := by
  rw [pairSide, h0, _root_.zero_apply, map_zero, smul_zero]

variable (C) in
/-- **The insertion at the pair `j`**: an element `x` of the pair space, with the functions `g`, gives the form with `±η(∂_s) = Dκ_j(u₀)⁻¹ g` for `s ≥ s₀ + 2`; it is `0` at the points off the discs of `j` and at those where `g = 0`. -/
theorem exists_insE (Fc : FibreChange C) (j : Pr X.B) {δ' : ℕ → ℝ} (h0 : 0 ≤ δ' 0) (hmono : StrictMono δ') (hw : ∀ b m, (endSystem δ X.hB).w m (pairPt (j, b)) = δ' m) :
    ∃ T : ScOperator (pairSc 2 δ' h0 hmono (Option (Fin (finrank ℝ E)))) ((mapBundle 𝒜 h).sp 2 le_rfl), ∀ (hk : 2 ≤ 2 + 0) x g, IsRep hk x g →
      (∀ b z, Fc.s₀ + 2 ≤ z.1 → pairSide C j b (T 0 x) z = g (!b) z) ∧
        ∀ y ∉ (endSystem δ X.hB).pts, (∀ b z, 0 < z.1 → y = pairPol X j b z → g (!b) z = 0) → evM 𝒜 h y (T 0 x) = 0 := by
  have h1 := Fc.one_le
  have hp := fun b => pairPt_mem_pts X (j, b)
  let 𝓔 : PairEnds (endSystem δ X.hB) δ' :=
    { x := fun b => pairPt (j, !b)
      φ := fun b => X.𝓕.𝔅.chart (pairPt (j, !b))
      mem := fun b => hp _
      disk := fun b => X.𝓕.𝔅.isDisk X.hB (hp _)
      disj := disc_disjoint X.𝓕.𝔅 X.hB (q := (j, false)) (q' := (j, true)) (by simp)
      wt := fun b m => hw _ m }
  have hr : IsRamp (cutAt (Fc.s₀ + 1)) (Fc.s₀ + 1 + 1) := isRamp_cutAt (by linarith)
  let L' : Bool → (NodedSurface.sigma X.Y).S → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] ℝ × (Fin X.N → ℝ) := fun _ y => SFT.idProd (C.Λ.Θ' j (emC X.L (X.B.u y)))
  have hL' : ∀ b, (endSystem δ X.hB).IsCoeff (L' b) := fun _ =>
    h.coeff 𝒜 (M := fun w => SFT.idProd (C.Λ.Θ' j w)) (contDiff_iff_contDiffAt.2 fun w => contDiffAt_idProd (C.Λ.smooth_Θ' j).contDiffAt)
  have hs : ∀ s, cutAt (Fc.s₀ + 1) s ≠ 0 → Fc.s₀ + 1 ≤ s := fun s hs => not_lt.1 fun hc => hs (cutAt_zero hc.le)
  have hP : ∀ b (p : ℝ × ℝ), 0 < p.1 → cutAt (Fc.s₀ + 1) p.1 ≠ 0 → ∀ u, (mapBundle 𝒜 h).P ((NodedSurface.sigma X.Y).polar (𝓔.φ b) p) (L' b ((NodedSurface.sigma X.Y).polar (𝓔.φ b) p) u) =
      L' b ((NodedSurface.sigma X.Y).polar (𝓔.φ b) p) u := fun b p _ hc u => by
    obtain ⟨v, hv, -⟩ := C.Λ.Θ'_ex j _ (Fc.pairPol_mem_K j (!b) (hs _ hc)) u.2
    change 𝒜.aP (emC X.L (X.B.u (pairPol X j (!b) p))) (SFT.idProd (C.Λ.Θ' j (emC X.L (X.B.u (pairPol X j (!b) p)))) u) = SFT.idProd (C.Λ.Θ' j (emC X.L (X.B.u (pairPol X j (!b) p)))) u
    rw [idProd_apply, hv]
    exact 𝒜.aP_tv u.1 v
  obtain ⟨T, hT⟩ := exists_formEta (B := mapBundle 𝒜 h) 𝓔 (le_refl 2) h0 hmono hr hL' hP (fun s hs => cutAt_zero (by linarith))
  refine ⟨T, fun hk x g hg => ⟨fun b z hz => ?_, fun y hy hz => ?_⟩⟩
  · have h2 := (hT 0 hk x g hg).1 (!b) z (by linarith)
    have e : (!(!b)) = b := Bool.not_not b
    change evM 𝒜 h (pairPol X j (!(!b)) z) (T 0 x) ((NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart (pairPt (j, !(!b)))) (pairPol X j (!(!b)) z)) = (sgn (!b) * cutAt (Fc.s₀ + 1) z.1) •
      SFT.idProd (C.Λ.Θ' j (emC X.L (X.B.u (pairPol X j (!(!b)) z)))) (g (!b) z) at h2
    rw [e, cutAt_one (by linarith), mul_one] at h2
    obtain ⟨v, hv, hv'⟩ := C.Λ.Θ'_ex j _ (Fc.pairPol_mem_K j b (z := z) (by linarith)) (g (!b) z).2
    have h3 : SFT.idProd (C.Λ.Θ j (emC X.L (X.B.u (pairPol X j b z)))) (SFT.idProd (C.Λ.Θ' j (emC X.L (X.B.u (pairPol X j b z)))) (g (!b) z)) = g (!b) z := by
      rw [idProd_apply, idProd_apply]
      refine Prod.ext rfl ?_
      change C.Λ.Θ j _ (C.Λ.Θ' j _ _) = _
      rw [hv, C.Λ.Θ_tan j _ (Fc.pairPol_mem_K j b (by linarith)), hv']
    change sideSgn (!b) • SFT.idProd (C.Λ.Θ j (emC X.L (X.B.u (pairPol X j b z)))) (evM 𝒜 h (pairPol X j b z) (T 0 x) ((NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart (pairPt (j, b))) (pairPol X j b z))) = _
    rw [h2, map_smul, h3, smul_smul]
    cases b <;> simp [sideSgn, sgn]
  · rcases 𝓔.cases_pt y with h2 | ⟨b, z, hz0, rfl⟩
    · exact (hT 0 hk x g hg).2 y hy h2
    · have h2 := (hT 0 hk x g hg).1 b z hz0
      have h3 := hz (!b) z hz0 rfl
      rw [Bool.not_not] at h3
      rw [h3, map_zero, smul_zero] at h2
      have h4 := form_ext_ds (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) (T 0 x)).1 (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) (m := 0) 0).1 (𝓔.disk b) hz0.le
        (h2.trans (by rw [map_zero]; rfl))
      exact h4.trans (map_zero _)

/-! ## 3. The readings of a sum -/

variable {j : Pr X.B} {s₂ : ℝ} {η η' : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {δ' : ℕ → ℝ} {h0 : 0 ≤ δ' 0} {hmono : StrictMono δ'} {x x' : (pairSc 2 δ' h0 hmono (Option (Fin (finrank ℝ E)))) 0}

theorem ReadsPair.add (hs : 0 < s₂) (h1 : ReadsPair C j s₂ η x) (h2 : ReadsPair C j s₂ η' x') : ReadsPair C j s₂ (η + η') (x + x') := fun hk g hg b s t hst => by
  obtain ⟨f, hf⟩ := exists_isRep_one hk x
  obtain ⟨f', hf'⟩ := exists_isRep_one hk x'
  have h3 := (hf.lin hf' 1)
  rw [one_smul] at h3
  rw [pairSide_add, h1 hk f hf b s t hst, h2 hk f' hf' b s t hst, hg.eq_on h3 (!b) (show 0 < (s, t).1 by exact hs.trans_le hst), one_smul]

/-- A form which is `0` on the discs of the pair does not change the reading. -/
theorem ReadsPair.add_off (h1 : ReadsPair C j s₂ η x) (h2 : ∀ b z, s₂ ≤ z.1 → evM 𝒜 h (pairPol X j b z) η' = 0) : ReadsPair C j s₂ (η + η') x := fun hk g hg b s t hst => by
  rw [pairSide_add, pairSide_eq_zero (h2 b (s, t) hst), add_zero]; exact h1 hk g hg b s t hst

end SFT.Filler
