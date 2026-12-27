import SFT.Building.FilledCollarCore

/-!
# The estimate for the filled section on the second halves of the interface necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

On the second half of an interface neck the shears move the points: `(s, t) ↦ (s, t ± ϑ χ(-s))`. For `s > s₀` the values of the sheared sections and forms are `L'(z) L(z') x(z')`, where `z'` is the shifted point, so the value formula of the filled section
is again a smooth function of `(ϑ, z, x(z), Dx(z))`.

* `shM χ r ζ`: the shift in the coordinate `ζ = e^{-2π(s+it)}`; `shM_expPolar`, `contDiffAt_shM`.
* `secShear_val`, `formShear_val`: the values for `s > s₀`.
* **`coreLocalAt_filN_pair`**: the estimate near the points with `s ≥ s₀ + 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

/-! ## 1. The shift in the coordinate -/

/-- `s(ζ) = -log|ζ|/2π`. -/
def radC (ζ : ℂ) : ℝ := -Real.log ‖ζ‖ / (2 * Real.pi)

lemma radC_expPolar (p : ℝ × ℝ) : radC (expPolar p) = p.1 := by
  rw [radC, GWMemoir.norm_expPolar, Real.log_exp]
  have := Real.pi_pos
  field_simp

lemma contDiffAt_radC {ζ : ℂ} (h : ζ ≠ 0) : ContDiffAt ℝ ∞ radC ζ :=
  (((contDiffAt_norm ℝ h).log (norm_ne_zero_iff.2 h)).neg).div_const _

/-- **The shift** `(s, t) ↦ (s, t - r χ(-s))` in the coordinate `ζ = e^{-2π(s+it)}`. -/
def shM (χ : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : ℂ := ζ * Complex.exp ((2 * Real.pi * (r * χ (-radC ζ)) : ℝ) * Complex.I)

lemma shM_expPolar (χ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : shM χ r (expPolar p) = expPolar (_root_.SFT.shPt χ r false p) := by
  rw [shM, radC_expPolar, expPolar, expPolar, ← Complex.exp_add]
  congr 1
  simp only [_root_.SFT.shPt]
  push_cast
  ring

lemma shM_ne {χ : ℝ → ℝ} {r : ℝ} {ζ : ℂ} (h : ζ ≠ 0) : shM χ r ζ ≠ 0 := mul_ne_zero h (Complex.exp_ne_zero _)

lemma norm_shM (χ : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : ‖shM χ r ζ‖ = ‖ζ‖ := by
  rw [shM, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma shM_neg (χ : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : shM χ r (shM χ (-r) ζ) = ζ := by
  have h1 : radC (shM χ (-r) ζ) = radC ζ := by rw [radC, norm_shM]; rfl
  rw [shM, h1, shM, mul_assoc, ← Complex.exp_add]
  have : ((2 * Real.pi * (-r * χ (-radC ζ)) : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * (r * χ (-radC ζ)) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, mul_one]

lemma shM_zero (χ : ℝ → ℝ) (ζ : ℂ) : shM χ 0 ζ = ζ := by simp [shM]

lemma contDiffAt_shM {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : V → ℝ} {g : V → ℂ} {v : V} (hr : ContDiffAt ℝ ∞ r v) (hg : ContDiffAt ℝ ∞ g v) (h : g v ≠ 0) : ContDiffAt ℝ ∞ (fun v => shM χ (r v) (g v)) v := by
  have h1 : ContDiffAt ℝ ∞ (fun v => χ (-radC (g v))) v := hχ.contDiffAt.comp v ((contDiffAt_radC h).comp v hg).neg
  have h2 : ContDiffAt ℝ ∞ (fun v => ((2 * Real.pi * (r v * χ (-radC (g v))) : ℝ) : ℂ) * Complex.I) v :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_const.mul (hr.mul h1))).mul contDiffAt_const
  exact hg.mul h2.cexp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (x₀ : ∀ m, secF 𝒜 h m)
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-! ## 2. The values of the shears for `s > s₀` -/

variable (𝒯) in
/-- The trivialization of the second half of the interface neck `i`. -/
abbrev Tf (i : IfacePair X.B) := ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).T false

variable (X) in
/-- The coordinate on the second half. -/
abbrev phf (i : IfacePair X.B) : OpenPartialHomeomorph X.Srf.S ℂ := (pairEnds X (.inl i)).φ false

include hχ in
/-- **The value of the sheared section for `s > s₀`.** -/
theorem secShear_val (i : IfacePair X.B) (θ : Pr X.B → ℝ) (m : ℕ) (x : secF 𝒜 h m) {p : ℝ × ℝ} (hp : ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ < p.1) :
    sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) ((pairSystem (h := h) 𝒯).secShear M χ θ m x) =
      (Tf (h := h) 𝒯 i).L' (X.Srf.polar (phf X i) p) ((Tf (h := h) 𝒯 i).L (X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) (θ (.inl i)) false p))
        (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) (θ (.inl i)) false p)) x)) := by
  have h1 := ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).one_le
  have h2 := (pairSystem (h := h) 𝒯).sev_secShear M hχ θ x (.inl i) false (y := p) (by linarith)
  have h3 : (Tf (h := h) 𝒯 i).L' (X.Srf.polar (phf X i) p) ((Tf (h := h) 𝒯 i).L (X.Srf.polar (phf X i) p) (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) x)) = sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) x :=
    ((Tf (h := h) 𝒯 i).L'_L p ((((pairSystem (h := h) 𝒯).𝒯 (.inl i)).le_s₀ false).trans_lt hp) _).trans (EndBundle.sev_proj _ x _)
  refine h2.trans ?_
  rcases le_or_gt (((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ + 2) p.1 with h4 | h4
  · rw [((pairSystem (h := h) 𝒯).𝒯 (.inl i)).κ_one h4, mul_one, one_smul, map_sub]
    refine (congrArg (fun v => _ + (_ - v)) h3).trans ?_
    exact add_sub_cancel _ _
  · have h5 := _root_.SFT.shPt_of_zero (χ := χ (.inl i)) (θ (.inl i)) false (y := p) ((hχ (.inl i)).zero _ (by linarith))
    rw [h5, sub_self, map_zero, smul_zero, add_zero]
    exact h3.symm

include hχ in
/-- **The value of the sheared form for `s > s₀`**, on `∂_s`. -/
theorem formShear_val (i : IfacePair X.B) (θ : Pr X.B → ℝ) (m : ℕ) (w : ((mapBundle 𝒜 h.free).sp 2 le_rfl) m) {p : ℝ × ℝ} (hp : ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ < p.1) :
    (mapBundle 𝒜 h.free).ev le_rfl m (X.Srf.polar (phf X i) p) ((pairSystem (h := h) 𝒯).formShear M χ θ m w) (X.Srf.ds (phf X i) (X.Srf.polar (phf X i) p)) =
      (Tf (h := h) 𝒯 i).L' (X.Srf.polar (phf X i) p) ((Tf (h := h) 𝒯 i).L (X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) (θ (.inl i)) false p))
        ((mapBundle 𝒜 h.free).ev le_rfl m (X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) (θ (.inl i)) false p)) w (X.Srf.ds (phf X i) (X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) (θ (.inl i)) false p))))) := by
  have h1 := ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).one_le
  have h2 := (pairSystem (h := h) 𝒯).ev_formShear M hχ θ w (.inl i) false (y := p) (by linarith)
  have h3 : (Tf (h := h) 𝒯 i).L' (X.Srf.polar (phf X i) p) ((Tf (h := h) 𝒯 i).L (X.Srf.polar (phf X i) p) ((mapBundle 𝒜 h.free).ev le_rfl m (X.Srf.polar (phf X i) p) w (X.Srf.ds (phf X i) (X.Srf.polar (phf X i) p)))) =
      (mapBundle 𝒜 h.free).ev le_rfl m (X.Srf.polar (phf X i) p) w (X.Srf.ds (phf X i) (X.Srf.polar (phf X i) p)) :=
    ((Tf (h := h) 𝒯 i).L'_L p ((((pairSystem (h := h) 𝒯).𝒯 (.inl i)).le_s₀ false).trans_lt hp) _).trans (EndBundle.IsForm.proj ((mapBundle 𝒜 h.free).ev_mem_forms w).1 (((pairEnds X (.inl i)).disk false).polar_notMem (by linarith)) _)
  refine h2.trans ?_
  rcases le_or_gt (((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ + 2) p.1 with h4 | h4
  · rw [((pairSystem (h := h) 𝒯).𝒯 (.inl i)).κ_one h4, mul_one, one_smul, map_sub]
    refine (congrArg (fun v => _ + (_ - v)) h3).trans ?_
    exact add_sub_cancel _ _
  · have h5 := _root_.SFT.shPt_of_zero (χ := χ (.inl i)) (θ (.inl i)) false (y := p) ((hχ (.inl i)).zero _ (by linarith))
    rw [h5, sub_self, map_zero, smul_zero, add_zero]
    exact h3.symm

/-- On the necks, for `s ≥ 2`, the projection keeps the values. -/
lemma kMap_val (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (m : ℕ) (x : NPar X.B × secM 𝒜 h m) (i : IfacePair X.B) {p : ℝ × ℝ} (hp : 2 ≤ p.1) :
    sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) (kMap 𝒜 h Φ m x).2 = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) x.2 := by
  have h1 : (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (kMap 𝒜 h Φ m x)) = kerIncl X 𝒜 h 0 (Φ 0 ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m x))) :=
    ((kerIncl X 𝒜 h).toBase_comm m _).trans (congrArg _ (Φ.toBase_comm m _))
  have h2 : ∀ (y : NPar X.B × secM 𝒜 h m) (z : X.Srf.S), SecSp.val ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m y)) z = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z y.2 := fun y z => by
    have h4 : SecSp.sect ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m y)) = (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).toBase m y.2 := congrArg Prod.snd (ScBanach.prod_toBase _ _ m _)
    rw [SecSp.val, h4, sev_base]
  rw [← h2, h1, ← h2]
  exact hv _ (.inl i) true p hp

/-! ## 3. The data of the shift -/

variable (𝒯) in
/-- The coordinates of the points with `s > max(s₀, 2)`. -/
def dskP (i : IfacePair X.B) : Set ℂ := {ζ | ζ ≠ 0 ∧ ‖ζ‖ < Real.exp (-2 * Real.pi * max ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ 2)}

lemma isOpen_dskP (i : IfacePair X.B) : IsOpen (dskP (h := h) 𝒯 i) := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

lemma expPolar_mem_dskP {i : IfacePair X.B} {p : ℝ × ℝ} : expPolar p ∈ dskP (h := h) 𝒯 i ↔ ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ < p.1 ∧ 2 < p.1 := by
  have : ‖expPolar p‖ < Real.exp (-2 * Real.pi * max ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ 2) ↔ max ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ 2 < p.1 := by
    rw [GWMemoir.norm_expPolar, Real.exp_lt_exp]
    constructor <;> intro h1 <;> nlinarith [Real.pi_pos]
  exact ⟨fun h1 => max_lt_iff.1 (this.1 h1.2), fun h1 => ⟨expPolar_ne p, this.2 (max_lt_iff.2 h1)⟩⟩

lemma shM_mem_dskP {i : IfacePair X.B} {χ₀ : ℝ → ℝ} {r : ℝ} {ζ : ℂ} (hζ : ζ ∈ dskP (h := h) 𝒯 i) : shM χ₀ r ζ ∈ dskP (h := h) 𝒯 i := ⟨shM_ne hζ.1, by rw [norm_shM]; exact hζ.2⟩

lemma dskP_sub (i : IfacePair X.B) : dskP (h := h) 𝒯 i ⊆ (phf X i).target ∩ (phf X i).symm ⁻¹' (endSystem δ X.hB).ptsᶜ := fun ζ hζ => by
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hζ.1
  have h1 : 0 ≤ p.1 := by linarith [(expPolar_mem_dskP.1 hζ).2]
  have hd := (pairEnds X (.inl i)).disk false
  refine ⟨hd.expPolar_mem h1, ?_⟩
  have := hd.polar_notMem h1
  rw [EndSystem.free_pts] at this; exact this

/-- A map which is smooth off the points is smooth in the coordinate. -/
lemma contDiffAt_coord {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X.Srf.S → V} (hg : ∀ y ∉ (endSystem δ X.hB).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ g y) (i : IfacePair X.B) {ζ : ℂ} (hζ : ζ ∈ dskP (h := h) 𝒯 i) : ContDiffAt ℝ ∞ (fun ζ => g ((phf X i).symm ζ)) ζ := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (fun ζ => g ((phf X i).symm ζ)) ζ := (hg _ (dskP_sub i hζ).2).comp ζ (((pairEnds X (.inl i)).disk false).hol.smooth_symm ζ (dskP_sub i hζ).1)
  exact h1.contDiffAt

/-- `L'(z) L(z')` for `z' = ` the shifted point. -/
def LLs (i : IfacePair X.B) (χ₀ : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ) := ((Tf (h := h) 𝒯 i).L' ((phf X i).symm ζ)).comp ((Tf (h := h) 𝒯 i).L ((phf X i).symm (shM χ₀ r ζ)))

lemma contDiffAt_LLs {i : IfacePair X.B} {χ₀ : ℝ → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : V → ℝ} {g : V → ℂ} {v : V} (hr : ContDiffAt ℝ ∞ r v) (hg : ContDiffAt ℝ ∞ g v) (hv : g v ∈ dskP (h := h) 𝒯 i) :
    ContDiffAt ℝ ∞ (fun v => LLs (h := h) (𝒯 := 𝒯) i χ₀ (r v) (g v)) v := by
  have h1 := contDiffAt_coord (h := h) (𝒯 := 𝒯) (g := (Tf (h := h) 𝒯 i).L') (fun y hy => (Tf (h := h) 𝒯 i).coeff_L'.smooth y (by rw [EndSystem.free_pts]; exact hy)) i hv
  have h2 := contDiffAt_coord (h := h) (𝒯 := 𝒯) (g := (Tf (h := h) 𝒯 i).L) (fun y hy => (Tf (h := h) 𝒯 i).coeff_L.smooth y (by rw [EndSystem.free_pts]; exact hy)) i (shM_mem_dskP (χ₀ := χ₀) (r := r v) hv)
  exact (h1.comp v hg).clm_comp (ContDiffAt.comp (g := fun ζ => (Tf (h := h) 𝒯 i).L ((phf X i).symm ζ)) (f := fun v => shM χ₀ (r v) (g v)) v h2 (contDiffAt_shM hχ₀ hr hg hv.1))

variable {x₀} in
/-- **The data of the shift** on the second half of the neck `i`, in the parameters `(p, (ϑ, w))`. -/
def pairShift (hx : ∀ m, (sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (x₀ m) = x₀ 0) (m : ℕ) (i : IfacePair X.B) {χ₀ : ℝ → ℝ} (hχ₀ : ContDiff ℝ ∞ χ₀) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ dskP (h := h) 𝒯 i) :
    ShiftData (P × (ℝ × (mapBundle 𝒜 h).nodVal)) (ℝ × (Fin X.N → ℝ)) ζ₀ where
  ψ q := shM χ₀ (-q.1.2.1) q.2
  ψ' q := shM χ₀ q.1.2.1 q.2
  A q := LLs (h := h) (𝒯 := 𝒯) i χ₀ q.1.2.1 q.2
  a q := (mapBundle 𝒜 h).nodField q.1.2.2 ((phf X i).symm q.2) + (LLs (h := h) (𝒯 := 𝒯) i χ₀ q.1.2.1 q.2 (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm (shM χ₀ q.1.2.1 q.2)) (x₀ m)) -
    sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm q.2) (x₀ m))
  L q := LLs (h := h) (𝒯 := 𝒯) i χ₀ (-q.1.2.1) q.2
  N := univ ×ˢ dskP (h := h) 𝒯 i
  isOpen := isOpen_univ.prod (isOpen_dskP i)
  mem := ⟨mem_univ _, hζ₀⟩
  smooth_ψ q hq := (contDiffAt_shM hχ₀ (by fun_prop) contDiffAt_snd hq.2.1).contDiffWithinAt
  smooth_ψ' q hq := (contDiffAt_shM hχ₀ (by fun_prop) contDiffAt_snd hq.2.1).contDiffWithinAt
  smooth_A q hq := (contDiffAt_LLs hχ₀ (by fun_prop) contDiffAt_snd hq.2).contDiffWithinAt
  smooth_L q hq := (contDiffAt_LLs hχ₀ (by fun_prop) contDiffAt_snd hq.2).contDiffWithinAt
  smooth_a q hq := by
    have h1 : ∀ {ζ : ℂ}, ζ ∈ dskP (h := h) 𝒯 i → ContDiffAt ℝ ∞ (fun ζ => sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm ζ) (x₀ m)) ζ := fun hζ => contDiffAt_coord (h := h) (𝒯 := 𝒯) (g := fun z => sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m z (x₀ m)) (fun y hy => contMDiffAt_sev_all hx m (by rw [EndSystem.free_pts]; exact hy)) i hζ
    have h2 : ContDiffAt ℝ ∞ (fun q : (P × (ℝ × (mapBundle 𝒜 h).nodVal)) × ℂ => shM χ₀ q.1.2.1 q.2) q := contDiffAt_shM hχ₀ (by fun_prop) contDiffAt_snd hq.2.1
    have h3 := (contDiffOn_nodField (B := mapBundle 𝒜 h) ((pairEnds X (.inl i)).disk false).hol).contDiffAt (x := (q.1.2.2, q.2)) ((isOpen_univ.prod ((phf X i).symm.isOpen_inter_preimage (endSystem δ X.hB).finite_pts.isClosed.isOpen_compl)).mem_nhds ⟨mem_univ _, dskP_sub i hq.2⟩)
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.add ?_ (ContDiffAt.sub ((contDiffAt_LLs hχ₀ (by fun_prop) contDiffAt_snd hq.2).clm_apply ?_) ?_))
    · exact ContDiffAt.comp (g := fun q : (mapBundle 𝒜 h).nodVal × ℂ => (mapBundle 𝒜 h).nodField q.1 ((phf X i).symm q.2)) (f := fun q : (P × (ℝ × (mapBundle 𝒜 h).nodVal)) × ℂ => (q.1.2.2, q.2)) q h3 (by fun_prop)
    · exact ContDiffAt.comp (g := fun ζ => sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm ζ) (x₀ m)) (f := fun q : (P × (ℝ × (mapBundle 𝒜 h).nodVal)) × ℂ => shM χ₀ q.1.2.1 q.2) q (h1 (shM_mem_dskP hq.2)) h2
    · exact ContDiffAt.comp (g := fun ζ => sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm ζ) (x₀ m)) (f := fun q : (P × (ℝ × (mapBundle 𝒜 h).nodVal)) × ℂ => q.2) q (h1 hq.2) contDiffAt_snd
  ψ_zero := by change shM χ₀ (-0) ζ₀ = ζ₀; rw [neg_zero, shM_zero]
  a_zero := by
    change (mapBundle 𝒜 h).nodField 0 _ + (LLs (h := h) (𝒯 := 𝒯) i χ₀ 0 ζ₀ (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm (shM χ₀ 0 ζ₀)) (x₀ m)) - _) = 0
    rw [map_zero, Pi.zero_apply, zero_add, shM_zero, sub_eq_zero, LLs, shM_zero]
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hζ₀.1
    exact ((Tf (h := h) 𝒯 i).L'_L p ((((pairSystem (h := h) 𝒯).𝒯 (.inl i)).le_s₀ false).trans_lt (expPolar_mem_dskP.1 hζ₀).1) _).trans (EndBundle.sev_proj _ _ _)

/-! ## 4. The estimate -/

include hχ in
/-- **The section on the second half**, for `s > max(s₀, 2)`: `L'(z) L(z') x(z')`, and smooth terms. -/
lemma rdS_varN (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (m : ℕ) (i : IfacePair X.B) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) {ζ : ℂ} (hζ : ζ ∈ dskP (h := h) 𝒯 i) :
    rdS 𝒜 h Φ m (phf X i) (varN M χ x₀ m b x) ζ = LLs (h := h) (𝒯 := 𝒯) i (χ (.inl i)) (x.1.1 i).2 ζ (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm (shM (χ (.inl i)) (x.1.1 i).2 ζ)) x.2) +
      ((mapBundle 𝒜 h).nodField x.1.2.2.2 ((phf X i).symm ζ) + (LLs (h := h) (𝒯 := 𝒯) i (χ (.inl i)) (x.1.1 i).2 ζ (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm (shM (χ (.inl i)) (x.1.1 i).2 ζ)) (x₀ m)) -
        sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m ((phf X i).symm ζ) (x₀ m))) := by
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hζ.1
  obtain ⟨h1, h2⟩ := expPolar_mem_dskP.1 hζ
  refine (kMap_val hv m _ i h2.le).trans ?_
  have h3 : sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) (varN M χ x₀ m b x).2 = sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) (shF M χ x₀ m x.1 x.2) + (mapBundle 𝒜 h).nodField x.1.2.2.2 (X.Srf.polar (phf X i) p) :=
    splitNodes_sev _ _ _ _ _ _
  have h4 : sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) (shF M χ x₀ m x.1 x.2) =
      sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) ((pairSystem (h := h) 𝒯).secShear M χ (thB x.1) m (x.2 + x₀ m)) - sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (X.Srf.polar (phf X i) p) (x₀ m) := map_sub _ _ _
  have h5 := secShear_val M hχ i (thB x.1) m (x.2 + x₀ m) h1
  rw [h3, h4, h5]
  have h6 : (phf X i).symm (shM (χ (.inl i)) (x.1.1 i).2 (expPolar p)) = X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) (thB x.1 (.inl i)) false p) := congrArg (phf X i).symm (shM_expPolar _ _ p)
  rw [LLs, h6, map_add, map_add, map_add]
  have key : ∀ a b c d : ℝ × (Fin X.N → ℝ), a + b - c + d = a + (d + (b - c)) := fun a b c d => by abel
  exact key _ _ _ _

set_option maxHeartbeats 1000000 in
include hχ in
/-- **The estimate for the filled section on the second half of an interface neck**, at the points with `s > max(s₀, 2)`. -/
theorem coreLocalAt_filN_pair (hx : ∀ m, (sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (x₀ m) = x₀ 0) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0}
    (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (m : ℕ) (i : IfacePair X.B) {p₀ : ℝ × ℝ} (hp₀ : ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ < p₀.1) (hp₂ : 2 < p₀.1)
    (hva : ValueAt M x₀ Φ f m χ (phf X i) (X.Srf.polar (phf X i) p₀)) : CoreLocalAt (mapBundle 𝒜 h.free) le_rfl m (pv₀ X) (fun b (x : CV X 𝒜 h × secF 𝒜 h m) => filN M χ x₀ Φ f m b x) (X.Srf.polar (phf X i) p₀) := by
  obtain ⟨κ, hκ, Λ, G₀, O, V, hc, hc0, o1, o2, v1, v2, v3, hG, ε, hε, hv'⟩ := hva
  have hd := (pairEnds X (.inl i)).disk false
  have hp : 0 ≤ p₀.1 := by linarith
  have e0 : phf X i (X.Srf.polar (phf X i) p₀) = expPolar p₀ := (phf X i).right_inv (hd.expPolar_mem hp)
  have hζ₀ : phf X i (X.Srf.polar (phf X i) p₀) ∈ dskP (h := h) 𝒯 i := by rw [e0]; exact expPolar_mem_dskP.2 ⟨hp₀, hp₂⟩
  let S := pairShift hx m i (hχ (.inl i)).prof.smooth (PC X κ) hζ₀
  -- the variables
  let R₁ : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] (ℝ × (mapBundle 𝒜 h).nodVal) × secF 𝒜 h m :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))).prod (ContinuousLinearMap.snd ℝ _ _)
  have c1 : Contracts (fun (_ : ↥(pvQ X)) x => R₁ x) (fun _ => R₁) (pv₀ X) := fun η hη => ⟨1, one_pos, Eventually.of_forall fun _ k k' _ _ => by rw [← map_sub, sub_self, norm_zero]; positivity⟩
  let U₁ : (((NPar X.B × X.𝓕.DefPar) × (κ → ℝ)) × ((ℝ × (mapBundle 𝒜 h).nodVal) × secF 𝒜 h m)) →L[ℝ] (PC X κ × (ℝ × (mapBundle 𝒜 h).nodVal)) × secF 𝒜 h m :=
    ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hs := (contracts_prodMk (contracts_prodMk (contracts_linN m (ContinuousLinearMap.fst ℝ (NPar X.B × X.𝓕.DefPar) (secM 𝒜 h m))) hc) c1).comp U₁ (ContinuousLinearMap.id ℝ _)
  have hs0 : Tendsto (fun b : ↥(pvQ X) => U₁ (((linN 𝒜 h m b 0).1, Λ b 0), R₁ 0)) (𝓝 (pv₀ X)) (𝓝 0) := by
    have h1 := (continuous_fst.tendsto 0).comp (tendsto_linN (𝒜 := 𝒜) (h := h) (X := X) m)
    have h3 : Tendsto (fun _ : ↥(pvQ X) => R₁ 0) (𝓝 (pv₀ X)) (𝓝 0) := by rw [map_zero]; exact tendsto_const_nhds
    have h2 := (U₁.continuous.tendsto 0).comp ((h1.prodMk_nhds hc0).prodMk_nhds h3)
    rw [map_zero] at h2; exact h2
  refine CoreLocalAt.of_shift (hB := (mapBundle 𝒜 h).isMatched_free) (θ := fun b => (kPV b).1) (O := (fun p : PL X × (PC X κ × (ℝ × (mapBundle 𝒜 h).nodVal)) => (p.1, p.2.1)) ⁻¹' O) (V := V) (r := 1)
    (G₀ := fun q => G₀ ((q.1.1, q.1.2.1), q.2)) (s := fun b x => U₁ (((linN 𝒜 h m b x).1, Λ b x), R₁ x)) (U := univ) (continuous_subtype_val.comp continuous_kPV).continuousAt (hd.polar_notMem hp) hd.hol (hd.polar_mem hp) hζ₀.1 S (o1.preimage (by fun_prop)) o2 one_pos v1 v2
    (hG.comp (f := fun q : (PL X × (PC X κ × (ℝ × (mapBundle 𝒜 h).nodVal))) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) => ((q.1.1, q.1.2.1), q.2)) (by fun_prop) fun q hq => ⟨hq.1, hq.2⟩) hs hs0 isOpen_univ (mem_univ _) ⟨ε, hε, ?_⟩
  filter_upwards [hv'] with b b1 x hxε z _ _ hzs n1 n2 n3
  have n1' : phf X i z ∈ dskP (h := h) 𝒯 i := n1.2
  have n2' : shM (χ (.inl i)) (-(x.1.1 i).2) (phf X i z) ∈ dskP (h := h) 𝒯 i := n2.2
  refine ⟨shM_neg _ _ _, rdS 𝒜 h Φ m (phf X i) (varN M χ x₀ m b x), ?_, ?_⟩
  · filter_upwards [(isOpen_dskP i).mem_nhds n2'] with ζ' hζ'
    exact rdS_varN M hχ x₀ hv m i b x hζ'
  · obtain ⟨p, hpz, -⟩ := exists_expPolar_eq n1'.1
    have hz : z = X.Srf.polar (phf X i) p := ((phf X i).left_inv hzs).symm.trans (congrArg (phf X i).symm hpz.symm)
    have h1 := (expPolar_mem_dskP.1 (hpz.symm ▸ n1')).1
    have h2 := formShear_val M hχ i (-thB x.1) m (((mapBundle 𝒜 h).formsFree le_rfl m).symm (filM Φ f m (kPV b) (varN M χ x₀ m b x))) h1
    rw [ev_formsFree_symm] at h2
    have h3 := b1 x hxε (shM (χ (.inl i)) (-(x.1.1 i).2) (phf X i z)) n3
    have h4 : (phf X i).symm (shM (χ (.inl i)) (-(x.1.1 i).2) (phf X i z)) = X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) ((-thB x.1) (.inl i)) false p) := by rw [← hpz, shM_expPolar]; rfl
    rw [h4] at h3
    have h5 := h2.trans (congrArg (fun v => (Tf (h := h) 𝒯 i).L' (X.Srf.polar (phf X i) p) ((Tf (h := h) 𝒯 i).L (X.Srf.polar (phf X i) (_root_.SFT.shPt (χ (.inl i)) ((-thB x.1) (.inl i)) false p)) v)) h3)
    rw [← hz, ← h4] at h5
    refine h5.trans ?_
    change _ = LLs (h := h) (𝒯 := 𝒯) i (χ (.inl i)) (-(x.1.1 i).2) (phf X i z) _
    rw [LLs, (phf X i).left_inv hzs]
    rfl

end SFT.Filler
