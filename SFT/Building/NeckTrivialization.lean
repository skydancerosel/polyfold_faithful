import SFT.Building.PairReading
import SFT.Building.MapBundle

/-!
# The sections and forms of a bundle in the coordinates of a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

`B` is a complex bundle over a surface with cylindrical ends, `cr A` a Cauchy–Riemann operator on its sections, and `x_+`, `x_-` are the two ends of a neck. Near the ends there are maps
`L_b(y) : F → ℝ × ℝ^ι`, `L'_b(y) : ℝ × ℝ^ι → F` with `L_b L'_b = 1`, `L'_b L_b = P`. For the bundle of a map into `ℝ × Q` they are the derivatives of a chart of `Q`.

* `trivCoef`: `L_b` and `L'_b`, multiplied with cut-off functions on the discs.
* **`exists_secRho`**, **`exists_formRho`**, **`exists_secEta`**, **`exists_formEta`**: the restrictions `h ↦ κ L_b h`, `ξ ↦ ± κ L_b ξ(∂_s)` to the ends and the extensions `f ↦ κ L'_b f`, with values in the
  pairs of maps of the filler. The sign at the second end is that of the vector field `∂_{s'}`, `s' = -s`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Orbit (vecE)
open SFT.Filler (IsRep IsMulOp sgn)

noncomputable section

namespace SFT

/-! ## 1. The spaces of sections if all points with weights are in `Γ` -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {h : X.S → F}

/-- If all points of `W` are in `Γ`, all maps vanish there. -/
theorem free_of_maps (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (hh : h ∈ W.maps F ℓ hℓ m) : h ∈ W.free.maps F ℓ hℓ m := by
  have h0 : ∀ x ∈ W.pts, h x = 0 := fun x hx => (mem_maps.1 hh).2.1 x (hΓ x hx)
  refine mem_free.2 ⟨h0, fun x hx => ?_, fun x hx => hloc_of_mem hh hx⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have h1 := end_of_mem hh hx hφ
  rw [EndClass, h0 x hx] at h1
  exact ⟨φ, hφ, by simpa only [sub_zero] using h1⟩

/-- Maps which vanish at the points of `W` are maps for `W`. -/
theorem maps_of_free (hh : h ∈ W.free.maps F ℓ hℓ m) : h ∈ W.maps F ℓ hℓ m := by
  have h0 := (mem_free.1 hh).1
  refine mem_maps.2 ⟨(mem_maps.1 hh).1, fun x hx => h0 x (Or.inl hx), fun x y hxy => by rw [h0 x (W.mem_pts_left hxy), h0 y (W.mem_pts_right hxy)], fun x hx => ?_, fun x hx => (mem_free.1 hh).2.2 x hx⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  refine ⟨φ, hφ, ?_⟩
  rw [EndClass, h0 x hx]; simpa only [sub_zero] using free_end hh hx hφ

theorem IsCoeff.sum {V κ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset κ) {C : κ → X.S → V} (hC : ∀ i ∈ s, W.IsCoeff (C i)) :
    W.IsCoeff fun y => ∑ i ∈ s, C i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCoeff.const (W := W) (0 : V)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hC i (Finset.mem_insert_self _ _)).add (ih fun j hj => hC j (Finset.mem_insert_of_mem hj))

namespace EndBundle

variable {B : W.EndBundle F} (hB : B.IsMatched)

/-- Multiplication of the sections with a coefficient. -/
theorem exists_mulSec (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) {C : X.S → F →L[ℝ] G} (hC : W.IsCoeff C) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (sec hB ℓ hℓ) (W.free.sp G ℓ hℓ), ∀ m v y, W.free.ev G hℓ m y (T m v) = C y (sev hB hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opTo (E := sec hB ℓ hℓ) (W := W.free) (hℓ := hℓ) (fun y => C y ∘L sev hB hℓ 0 y) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, sev_base]; exact hC.mul_mem (free_of_maps hΓ (sev_mem hB v).1)
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, sev_base]⟩

/-- Multiplication with a coefficient whose values are in the bundle. -/
theorem exists_intoSec {C : X.S → G →L[ℝ] F} (hC : W.IsCoeff C) (hP : ∀ y ∉ W.pts, ∀ u, B.P y (C y u) = C y u) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (W.free.sp G ℓ hℓ) (sec hB ℓ hℓ), ∀ m v y, sev hB hℓ m y (T m v) = C y (W.free.ev G hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opToSec hB (hℓ := hℓ) (fun y => C y ∘L W.free.ev G hℓ 0 y) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, ev_toBase]
    exact ⟨maps_of_free (hC.mul_mem (ev_mem v)), fun y hy => hP y hy _⟩
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, ev_toBase]⟩

end EndBundle

end EndSystem

/-! ## 2. Coefficients on the two discs -/

namespace PairEnds

variable {X : NodedSurface} {W : EndSystem X} {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℝ → ℝ} {a : ℝ}

/-- `∑_b k(s) C_b`, where `k(s)` is the function on the disc `b`. -/
def cutCoef (k : ℝ → ℝ) (C : Bool → X.S → V) (y : X.S) : V := ∑ b, rampFn (𝓔.φ b) k y • C b y

lemma rampFn_polar_ne {b b' : Bool} (hr : IsRamp k a) (h : b ≠ b') {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ∀ᶠ y in 𝓝 (X.polar (𝓔.φ b) p), rampFn (𝓔.φ b') k y = 0 :=
  eventually_rampFn_zero hr (𝓔.disk b') (𝓔.mem b') (Set.disjoint_left.1 (𝓔.disjoint_disc h) (EndSystem.IsDisk.polar_disc _ hp))

lemma cutCoef_polar (hr : IsRamp k a) (C : Bool → X.S → V) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : 𝓔.cutCoef k C (X.polar (𝓔.φ b) p) = k p.1 • C b (X.polar (𝓔.φ b) p) := by
  rw [cutCoef, Finset.sum_eq_single b (fun b' _ hb => by rw [(𝓔.rampFn_polar_ne hr hb.symm hp).self_of_nhds, zero_smul]) (fun h => absurd (Finset.mem_univ _) h),
    rampFn_polar (𝓔.disk b) hp]

/-- The points which are not in the interior of the discs. -/
def Off (y : X.S) : Prop := ∀ b (p : ℝ × ℝ), 0 < p.1 → y ≠ X.polar (𝓔.φ b) p

/-- A point off the points of `W` has polar coordinates `s > 0` at one of the ends, or it is not in the interior of the discs. -/
lemma cases_pt (y : X.S) : 𝓔.Off y ∨ ∃ b, ∃ p : ℝ × ℝ, 0 < p.1 ∧ y = X.polar (𝓔.φ b) p := by
  by_cases h : 𝓔.Off y
  · exact Or.inl h
  · simp only [Off, not_forall] at h
    obtain ⟨b, p, hp, h⟩ := h
    exact Or.inr ⟨b, p, hp, not_not.1 h⟩

lemma rampFn_of_off (hr : IsRamp k a) {y : X.S} (hy : 𝓔.Off y) (hW : y ∉ W.pts) (b : Bool) : rampFn (𝓔.φ b) k y = 0 := by
  by_cases h1 : y ∈ (𝓔.φ b).symm '' closedBall 0 1
  · obtain ⟨p, hp, rfl⟩ := (𝓔.disk b).exists_polar h1 fun h => hW (h ▸ 𝓔.mem b)
    rcases hp.lt_or_eq with h2 | h2
    · exact absurd rfl (hy b p h2)
    · rw [rampFn_polar (𝓔.disk b) hp, ← h2, hr.zero 0 le_rfl]
  · exact rampFn_off hr (𝓔.disk b) (𝓔.mem b) h1

lemma cutCoef_off (hr : IsRamp k a) (C : Bool → X.S → V) {y : X.S} (hy : 𝓔.Off y) (hW : y ∉ W.pts) : 𝓔.cutCoef k C y = 0 :=
  Finset.sum_eq_zero fun b _ => by rw [𝓔.rampFn_of_off hr hy hW, zero_smul]

theorem isCoeff_cutCoef [FiniteDimensional ℝ V] (hr : IsRamp k a) {C : Bool → X.S → V} (hC : ∀ b, W.IsCoeff (C b)) : W.IsCoeff (𝓔.cutCoef k C) :=
  EndSystem.IsCoeff.sum _ fun b _ => (EndSystem.IsCoeff.of_smooth (contMDiff_rampFn hr (𝓔.disk b) (𝓔.mem b))).bilin (ContinuousLinearMap.lsmul ℝ ℝ) (hC b)

end PairEnds

/-! ## 3. Restriction and extension in a trivialization -/

section Ops

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} (hB : B.IsMatched)
  (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {ι : Type} [Fintype ι] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {k : ℝ → ℝ} {a : ℝ} (hr : IsRamp k a) {L : Bool → X.S → F →L[ℝ] Orbit.Tgt ι} (hL : ∀ b, W.IsCoeff (L b)) {L' : Bool → X.S → Orbit.Tgt ι →L[ℝ] F} (hL' : ∀ b, W.IsCoeff (L' b))

include hr hL hΓ in
/-- **The restriction of the sections** `h ↦ k(s) L_b h`. -/
theorem exists_secRho : ∃ ρ : ScOperator (EndSystem.EndBundle.sec hB ℓ hℓ) (pairSc ℓ δ h0 hmono (Option ι)), ∀ m (hk : 2 ≤ ℓ + m) v, ∃ f, IsRep hk (ρ m v) f ∧
    ∀ b (y : ℝ × ℝ), 0 < y.1 → f b y = k y.1 • L b (X.polar (𝓔.φ b) y) (EndSystem.EndBundle.sev hB hℓ m (X.polar (𝓔.φ b) y) v) := by
  obtain ⟨M, hM⟩ := EndSystem.EndBundle.exists_mulSec hB hΓ (𝓔.isCoeff_cutCoef hr hL) hℓ
  obtain ⟨R, hR⟩ := 𝓔.exists_rho (ι := ι) h0 hmono hℓ
  refine ⟨R.comp M, fun m hk v => ?_⟩
  obtain ⟨f, h1, h2⟩ := hR m hk (M m v)
  exact ⟨f, h1, fun b y hy => by rw [h2 b y hy]; beta_reduce; rw [hM, 𝓔.cutCoef_polar hr L b hy.le, _root_.smul_apply]⟩

include hr hL in
/-- **The restriction of the forms** `ξ ↦ ± k(s) L_b ξ(∂_s)`. -/
theorem exists_formRho : ∃ ρ : ScOperator (B.sp ℓ hℓ) (pairSc ℓ δ h0 hmono (Option ι)), ∀ m (hk : 2 ≤ ℓ + m) v, ∃ f, IsRep hk (ρ m v) f ∧
    ∀ b (y : ℝ × ℝ), 0 < y.1 → f b y = (sgn b * k y.1) • L b (X.polar (𝓔.φ b) y) (B.ev hℓ m (X.polar (𝓔.φ b) y) v (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) y))) := by
  classical
  have h1 : ∀ b, ∃ T : ScOperator (B.sp ℓ hℓ) (W.free.sp (Orbit.Tgt ι) ℓ hℓ), (∀ m v (p : ℝ × ℝ), 0 < p.1 → W.free.ev _ hℓ m (X.polar (𝓔.φ b) p) (T m v) =
      (sgn b * k p.1) • L b (X.polar (𝓔.φ b) p) (B.ev hℓ m (X.polar (𝓔.φ b) p) v (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p)))) ∧
        ∀ m v b' (p : ℝ × ℝ), b' ≠ b → 0 < p.1 → W.free.ev _ hℓ m (X.polar (𝓔.φ b') p) (T m v) = 0 := fun b => by
    obtain ⟨χ, hχ⟩ := (𝓔.disk b).exists_plateau
    obtain ⟨R, hR⟩ := (𝓔.disk b).exists_readOp B (𝓔.mem b) hχ hℓ
    have hC : W.IsCoeff fun y => rampFn (𝓔.φ b) k y • (sgn b • L b y) :=
      (EndSystem.IsCoeff.of_smooth (contMDiff_rampFn hr (𝓔.disk b) (𝓔.mem b))).bilin (ContinuousLinearMap.lsmul ℝ ℝ) ((hL b).clm (sgn b • ContinuousLinearMap.id ℝ _))
    obtain ⟨M, hM⟩ := hC.exists_op hℓ
    refine ⟨M.comp R, fun m v p hp => ?_, fun m v b' p hb hp => ?_⟩
    · change W.free.ev _ hℓ m _ (M m (R m v)) = _
      rw [hM, hR, hχ.polar (𝓔.disk b) hp.le, one_smul, rampFn_polar (𝓔.disk b) hp.le, _root_.smul_apply, _root_.smul_apply, smul_smul, mul_comm]
    · change W.free.ev _ hℓ m _ (M m (R m v)) = _
      rw [hM, (𝓔.rampFn_polar_ne hr hb hp.le).self_of_nhds, zero_smul, _root_.zero_apply]
  choose T hT hT' using h1
  obtain ⟨R, hR⟩ := 𝓔.exists_rho (ι := ι) h0 hmono hℓ
  refine ⟨R.comp (T true + T false), fun m hk v => ?_⟩
  obtain ⟨f, h1, h2⟩ := hR m hk ((T true + T false) m v)
  refine ⟨f, h1, fun b y hy => ?_⟩
  have e : W.free.ev _ hℓ m (X.polar (𝓔.φ b) y) ((T true + T false) m v) = W.free.ev _ hℓ m (X.polar (𝓔.φ b) y) (T true m v) + W.free.ev _ hℓ m (X.polar (𝓔.φ b) y) (T false m v) := map_add _ _ _
  rw [h2 b y hy]; beta_reduce; rw [e]
  cases b
  · rw [hT' true m v false y (by simp) hy, zero_add, hT false m v y hy]
  · rw [hT' false m v true y (by simp) hy, add_zero, hT true m v y hy]

variable (hP : ∀ b (p : ℝ × ℝ), 0 < p.1 → k p.1 ≠ 0 → ∀ u, B.P (X.polar (𝓔.φ b) p) (L' b (X.polar (𝓔.φ b) p) u) = L' b (X.polar (𝓔.φ b) p) u) (hk1 : ∀ s ≤ 1, k s = 0)

include hk1 in
lemma cut_mul_ramp (s : ℝ) : k s * cutAt 0 s = k s := by
  rcases le_total s 1 with h | h
  · rw [hk1 s h, zero_mul]
  · rw [cutAt_one (by linarith), mul_one]

include hr hL' hP hk1 in
/-- **The extension of a pair to a section**, `f ↦ k(s) L'_b f`. -/
theorem exists_secEta : ∃ η : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (EndSystem.EndBundle.sec hB ℓ hℓ), ∀ m (hk : 2 ≤ ℓ + m) x f, IsRep hk x f →
    (∀ b (y : ℝ × ℝ), 0 < y.1 → EndSystem.EndBundle.sev hB hℓ m (X.polar (𝓔.φ b) y) (η m x) = k y.1 • L' b (X.polar (𝓔.φ b) y) (f b y)) ∧
      ∀ y ∉ W.pts, 𝓔.Off y → EndSystem.EndBundle.sev hB hℓ m y (η m x) = 0 := by
  obtain ⟨H, hH⟩ := 𝓔.exists_eta (ι := ι) (isRamp_cutAt (le_refl 0)) h0 hmono hℓ
  obtain ⟨M, hM⟩ := EndSystem.EndBundle.exists_intoSec hB (𝓔.isCoeff_cutCoef hr hL') (fun y hy u => by
    rcases 𝓔.cases_pt y with h | ⟨b, p, hp, rfl⟩
    · rw [𝓔.cutCoef_off hr L' h hy, _root_.zero_apply, map_zero]
    · rw [𝓔.cutCoef_polar hr L' b hp.le, _root_.smul_apply, map_smul]
      by_cases h : k p.1 = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hP b p hp h]) hℓ
  refine ⟨M.comp H, fun m hk x f hf => ⟨fun b y hy => ?_, fun y hy hO => ?_⟩⟩
  · change EndSystem.EndBundle.sev hB hℓ m _ (M m (H m x)) = _
    rw [hM, 𝓔.cutCoef_polar hr L' b hy.le, (hH m hk x f hf).1 b y hy, _root_.smul_apply, map_smul, smul_smul, cut_mul_ramp hk1]
  · change EndSystem.EndBundle.sev hB hℓ m _ (M m (H m x)) = _
    rw [hM, (hH m hk x f hf).2 y hO, map_zero]

include hr hL' hP hk1 in
/-- **The extension of a pair to a form**, with the value `± k(s) L'_b f` on `∂_s`. -/
theorem exists_formEta : ∃ η : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (B.sp ℓ hℓ), ∀ m (hk : 2 ≤ ℓ + m) x f, IsRep hk x f →
    (∀ b (y : ℝ × ℝ), 0 < y.1 → B.ev hℓ m (X.polar (𝓔.φ b) y) (η m x) (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) y)) = (sgn b * k y.1) • L' b (X.polar (𝓔.φ b) y) (f b y)) ∧
      ∀ y ∉ W.pts, 𝓔.Off y → B.ev hℓ m y (η m x) = 0 := by
  classical
  obtain ⟨H, hH⟩ := 𝓔.exists_eta (ι := ι) (isRamp_cutAt (le_refl 0)) h0 hmono hℓ
  have h1 : ∀ b, ∃ T : ScOperator (W.free.sp (Orbit.Tgt ι) ℓ hℓ) (B.sp ℓ hℓ), (∀ m v (p : ℝ × ℝ), 0 < p.1 → B.ev hℓ m (X.polar (𝓔.φ b) p) (T m v) (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p)) =
      (sgn b * k p.1) • L' b (X.polar (𝓔.φ b) p) (W.free.ev _ hℓ m (X.polar (𝓔.φ b) p) v)) ∧ ∀ m v, ∀ y ∉ W.pts, rampFn (𝓔.φ b) k y = 0 → B.ev hℓ m y (T m v) = 0 := fun b => by
    obtain ⟨χ, hχ⟩ := (𝓔.disk b).exists_plateau
    obtain ⟨S, hS⟩ := (𝓔.disk b).exists_writeOp B (𝓔.mem b) hχ hℓ
    have hC : W.IsCoeff fun y => rampFn (𝓔.φ b) k y • (sgn b • L' b y) :=
      (EndSystem.IsCoeff.of_smooth (contMDiff_rampFn hr (𝓔.disk b) (𝓔.mem b))).bilin (ContinuousLinearMap.lsmul ℝ ℝ) ((hL' b).clm (sgn b • ContinuousLinearMap.id ℝ _))
    obtain ⟨M, hM⟩ := hC.exists_op hℓ
    refine ⟨S.comp M, fun m v p hp => ?_, fun m v y hy h0 => ?_⟩
    · change B.ev hℓ m _ (S m (M m v)) _ = _
      have h2 := (𝓔.disk b).polar_mem hp.le
      rw [hS m _ _ ((𝓔.disk b).polar_notMem hp.le), hχ.polar (𝓔.disk b) hp.le, one_smul, B.antiForm_ds (𝓔.disk b).hol h2 (by rw [(𝓔.disk b).apply_polar hp.le]; exact expPolar_ne_zero _), hM,
        rampFn_polar (𝓔.disk b) hp.le, _root_.smul_apply, _root_.smul_apply, smul_smul, map_smul, mul_comm]
      by_cases h : k p.1 = 0
      · rw [h, mul_zero, zero_smul, zero_smul]
      · rw [hP b p hp h]
    · change B.ev hℓ m _ (S m (M m v)) = _
      rw [hS m _ _ hy, hM, h0, zero_smul, _root_.zero_apply, map_zero, smul_zero]
  choose T hT hT' using h1
  have e : ∀ m x y, B.ev hℓ m y (((T true + T false).comp H) m x) = B.ev hℓ m y (T true m (H m x)) + B.ev hℓ m y (T false m (H m x)) := fun m x y => map_add _ _ _
  refine ⟨(T true + T false).comp H, fun m hk x f hf => ⟨fun b y hy => ?_, fun y hy hO => ?_⟩⟩
  · have key : ∀ b, (sgn b * k y.1) • L' b (X.polar (𝓔.φ b) y) (W.free.ev _ hℓ m (X.polar (𝓔.φ b) y) (H m x)) = (sgn b * k y.1) • L' b (X.polar (𝓔.φ b) y) (f b y) := fun b => by
      rw [(hH m hk x f hf).1 b y hy, map_smul, smul_smul, mul_assoc, cut_mul_ramp hk1]
    rw [e, _root_.add_apply]
    cases b
    · rw [hT' true m _ _ ((𝓔.disk false).polar_notMem hy.le) (𝓔.rampFn_polar_ne hr (by simp) hy.le).self_of_nhds, _root_.zero_apply, zero_add, hT false m _ y hy, key]
    · rw [hT' false m _ _ ((𝓔.disk true).polar_notMem hy.le) (𝓔.rampFn_polar_ne hr (by simp) hy.le).self_of_nhds, _root_.zero_apply, add_zero, hT true m _ y hy, key]
  · rw [e, hT' true m _ y hy (𝓔.rampFn_of_off hr hO hy _), hT' false m _ y hy (𝓔.rampFn_of_off hr hO hy _), add_zero]

end Ops

end SFT
