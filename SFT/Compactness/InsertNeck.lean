import SFT.Compactness.CylinderSphere

/-!
# The forms of the maps in the two parts of a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  A sphere is put in at the depth `r_n` of a neck, or of a punctured disc, on which the maps have the form of a trivial cylinder.  The proofs are ours.

* `neckLen_*`: the lengths of necks; `neckModel_add`: the model at another depth.
* **`SpecialForm.of_shrink`**: the form at a special point in another presentation, with a shorter neck.
* **`SpecialForm.attach_zero`**, **`SpecialForm.attach_infty`**: the forms at the points `0` and `∞` of the sphere.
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

/-! ## 1. The lengths of necks -/

theorem two_pi_neckLen (c : ℂ) : 2 * Real.pi * neckLen c = -Real.log ‖c‖ := by
  rw [neckLen]; field_simp

theorem expPolar_neckLen {c : ℂ} (hc : c ≠ 0) : expPolar (neckLen c, 0) = ‖c‖ := by
  have h : expPolar (neckLen c, 0) = ((Real.exp (-(2 * Real.pi * neckLen c)) : ℝ) : ℂ) := by
    rw [expPolar, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [h, two_pi_neckLen, neg_neg, Real.exp_log (norm_pos_iff.2 hc)]

theorem lt_neckLen {c : ℂ} (hc : c ≠ 0) {s : ℝ} : s < neckLen c ↔ ‖c‖ < Real.exp (-2 * Real.pi * s) := by
  have h := two_pi_neckLen c
  have hπ := Real.pi_pos
  rw [← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hc)]
  constructor <;> intro h1 <;> nlinarith

theorem neckLen_anti {c c' : ℂ} (hc : c ≠ 0) (h : ‖c‖ ≤ ‖c'‖) : neckLen c' ≤ neckLen c := by
  have hπ := Real.pi_pos
  have h1 := Real.log_le_log (norm_pos_iff.2 hc) h
  rw [neckLen, neckLen]; gcongr

theorem eventually_lt_neckLen {c : ℕ → ℂ} (hc : Tendsto (fun n => ‖c n‖) atTop (𝓝 0)) (s : ℝ) : ∀ᶠ n in atTop, c n ≠ 0 → s < neckLen (c n) :=
  (hc.eventually (gt_mem_nhds (Real.exp_pos (-2 * Real.pi * s)))).mono fun _ h h0 => (lt_neckLen h0).2 h

/-- The points of the neck of parameter `c` in the coordinates `(s, t)`. -/
theorem norm_expPolar_neck {c : ℂ} {p : ℝ × ℝ} (h0 : 0 < p.1) (h : c ≠ 0 → p.1 < neckLen c) : ‖c‖ < ‖expPolar p‖ ∧ ‖expPolar p‖ < 1 := by
  have hπ := Real.pi_pos
  rw [GWMemoir.norm_expPolar]
  refine ⟨?_, (Real.exp_lt_exp.2 (by nlinarith)).trans_eq Real.exp_zero⟩
  by_cases hc : c = 0
  · rw [hc, norm_zero]; exact Real.exp_pos _
  · exact (lt_neckLen hc).1 (h hc)

theorem neckLen_mul {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) : neckLen (c * c') = neckLen c + neckLen c' := by
  rw [neckLen, neckLen, neckLen, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hc) (norm_ne_zero_iff.2 hc')]; ring

theorem neckLen_congr {c c' : ℂ} (h : ‖c‖ = ‖c'‖) : neckLen c = neckLen c' := by rw [neckLen, neckLen, h]

theorem neckLen_nonneg {c : ℂ} (h : ‖c‖ ≤ 1) : 0 ≤ neckLen c :=
  div_nonneg (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) h)) (by positivity)

theorem neckLen_inv (c : ℂ) : neckLen c⁻¹ = -neckLen c := by
  rw [neckLen, neckLen, norm_inv, Real.log_inv]; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N M : ℕ} {Φ : Q → RN N} {κ : EndKind H}

/-- **The model at another depth.** -/
theorem neckModel_add (κ : EndKind H) (c m : ℝ) (q : Q) (A : ℝ) (p : ℝ × ℝ) : neckModel Φ κ c m q (p + (A, 0)) = neckModel Φ κ (c + κ.slope * A) m q p := by
  rcases κ with _ | ⟨P, b⟩
  · refine Prod.ext ?_ rfl
    change c = c + 0 * A; ring
  · refine Prod.ext ?_ ?_
    · rw [neckModel_fst, neckModel_fst]; change _ * (p.1 + A) + c = _; ring
    · rw [neckModel_snd, neckModel_snd]; change loopR _ (_ * (p.2 + 0) + m) = _; rw [add_zero]

/-! ## 2. Another presentation with a shorter neck -/

variable {Y : ℕ → NodalSurface M} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q}

theorem decaysOn_mono_max {S C μ : ℝ} {fin : Prop} {R : ℝ} {F G : ℝ × ℝ → SFT.Tgt N} (h : DecaysBoth S C μ fin R F G) : DecaysBoth (max S 0) (max C 0) μ fin R F G := h.mono (le_max_left _ _) (le_max_left _ _)

theorem le_exp_const {C μ : ℝ} (hμ : 0 ≤ μ) : C ≤ max C 0 * Real.exp (4 * μ) :=
  (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (by linarith)))

/-- **The form at a special point in another presentation**, in which the neck at the point is a part of the old one. -/
theorem SpecialForm.of_shrink {D D' : GluedSeq Y} {x : D.X.S} {x' : D'.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {χ' : OpenPartialHomeomorph D'.X.S ℂ} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {σ' : ℕ → D'.X.S → ℝ} {a₁ : D'.X.S → ℝ} {u₁ : D'.X.S → Q}
    {S C μ : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q} (h : SpecialForm D Φ a u σ a₀ u₀ x χ (fun _ => χ.symm) κ S C μ c m q c₀ m₀ q₀) (hμ : 0 ≤ μ) {e : ℕ → ℂ} (he : ∀ n, parAt x' (D'.c n) = e n)
    (hr : ∀ n, parAt x (D.c n) ≠ 0 → e n ≠ 0 ∧ ‖parAt x (D.c n)‖ ≤ ‖e n‖) (ht : Tendsto (fun n => ‖e n‖) atTop (𝓝 0))
    (hY : ∀ n, ∀ w, ‖e n‖ < ‖w‖ → ‖w‖ < 1 → D'.toY n (χ'.symm w) = D.toY n (χ.symm w)) (ha : ∀ w, a₁ (χ'.symm w) = a₀ (χ.symm w)) (hu : ∀ w, u₁ (χ'.symm w) = u₀ (χ.symm w)) (hσ : ∀ n, σ' n x' = σ n x) :
    SpecialForm D' Φ a u σ' a₁ u₁ x' χ' (fun _ => χ'.symm) κ (max S 0) (max C 0 * Real.exp (4 * μ)) μ c m q c₀ m₀ q₀ := by
  have hS : 0 ≤ max S 0 := le_max_right _ _
  refine ⟨?_, ?_, ?_, h.angle, h.point⟩
  · filter_upwards [h.near, eventually_lt_neckLen ht (2 * max S 0 + 4)] with n h1 h2
    rw [he n]
    have h3 := (decaysOn_mono_max h1).sub (le_max_right _ _) hμ (A := 0) (R' := neckLen (e n)) (fin' := e n ≠ 0) le_rfl
      (fun hf => ⟨(hr n hf).1, by rw [zero_add]; exact neckLen_anti hf (hr n hf).2⟩) fun hf => (h2 hf).le
    have h4 : (fun p : ℝ × ℝ => neckModel Φ κ (c n) (m n) (q n) (p + (0, 0))) = neckModel Φ κ (c n) (m n) (q n) := funext fun p => by rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, add_zero]
    rw [h4] at h3
    refine h3.congr_point (fun hf => (h2 hf).le) fun p hp hp' => ?_
    obtain ⟨h5, h6⟩ := norm_expPolar_neck (c := e n) (hS.trans_lt hp) fun hf => by linarith [hp' hf]
    rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, add_zero, neckRead, neckRead, hY n _ h5 h6]
  · have h1 := h.lim.mono_const (le_max_left S 0) (le_exp_const hμ)
    refine h1.congr' fun p _ _ => ?_
    simp only [neckRead, ha, hu]
  · simpa only [hσ] using h.shift

/-! ## 3. The sphere -/

section Attach

variable [∀ n, MeasurableSpace (Y n).S] (D : GluedSeq Y) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ} (l : SphereScale) (hx : AttachDisk D.𝒟 x ψ) (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
  (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))

variable {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {S C μ : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q} {P : orbits H} {b : Bool}

/-- **The form at the point `0` of the sphere**, for the shift `τ_n = σ_n(x) ± T L(r_n)`, where `L(r_n)` is the depth of the sphere. -/
theorem SpecialForm.attach_zero (h : SpecialForm D Φ a u σ a₀ u₀ x ψ (fun _ => ψ.symm) (some (P, b)) S C μ c m q c₀ m₀ q₀) (hμ : 0 ≤ μ) {τ : ℕ → ℝ} (hτ : ∀ n, τ n = σ n x + EndKind.slope (some (P, b)) * neckLen (r n)) :
    SpecialForm (D.attach l hx hk r hr hr2 hc hr0 har) Φ a u (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ (cylA (some (P, b)) c₀) : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ (cylU P b m₀) : D.X.S ⊕ S2 → Q) (Sum.inr zeroS : D.X.S ⊕ S2)
      (chartInr (scl l zetaS)) (fun _ => (chartInr (scl l zetaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm) (some (P, b)) (max S 0) (max C 0 * Real.exp (4 * μ)) μ (fun n => c n + EndKind.slope (some (P, b)) * neckLen ((r n : ℂ) / l.1)) m q
      (c₀ + EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹)) m₀ q₀ := by
  have hS : 0 ≤ max S 0 := le_max_right _ _
  have hl := l.pos
  have hl0 : (l.1 : ℂ) ≠ 0 := l.ne_zero
  have hrc : ∀ n, (r n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hr n).ne'
  have hnr : ∀ n, ‖(r n : ℂ) / l.1‖ = r n / l.1 := fun n => by rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hr n), abs_of_pos hl]
  have hA1 : ∀ n, ‖(r n : ℂ) / l.1‖ ≤ 1 := fun n => by
    rw [hnr, div_le_one hl]; linarith [hr2 n, l.2]
  set e : ℕ → ℂ := fun n => parAt (X := (D.attach l hx hk r hr hr2 hc hr0 har).X) (Sum.inr zeroS : D.X.S ⊕ S2) ((D.attach l hx hk r hr hr2 hc hr0 har).c n) with he
  have hen : ∀ n, ‖e n‖ = l.1 * ‖parAt x (D.c n)‖ / r n := norm_parAt_attach_zero D l hx hk r hr hr2 hc hr0 har
  have he0 : ∀ n, e n ≠ 0 ↔ parAt x (D.c n) ≠ 0 := fun n => by
    rw [← norm_ne_zero_iff, hen, ← norm_ne_zero_iff (a := parAt x (D.c n))]
    simp [hl.ne', (hr n).ne']
  have het : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    simp only [hen, mul_div_assoc]
    simpa using har.const_mul l.1
  have hlen : ∀ n, parAt x (D.c n) ≠ 0 → neckLen ((r n : ℂ) / l.1) + neckLen (e n) = neckLen (parAt x (D.c n)) := fun n hn => by
    have h0 : (r n : ℂ) / l.1 ≠ 0 := div_ne_zero (hrc n) hl0
    rw [← neckLen_mul h0 ((he0 n).2 hn)]
    refine neckLen_congr ?_
    rw [norm_mul, hen, hnr]
    have := (hr n).ne'
    field_simp
  refine ⟨?_, ?_, ?_, h.angle, h.point⟩
  · filter_upwards [h.near, eventually_lt_neckLen het (2 * max S 0 + 4)] with n h1 h2
    change DecaysBoth _ _ _ (e n ≠ 0) (neckLen (e n)) _ _
    have h3 := (decaysOn_mono_max h1).sub (le_max_right _ _) hμ (A := neckLen ((r n : ℂ) / l.1)) (R' := neckLen (e n)) (fin' := e n ≠ 0) (neckLen_nonneg (hA1 n)) (fun hf => ⟨(he0 n).2 hf, (hlen n hf).le⟩) fun hf => (h2 hf).le
    have h4 : (fun p : ℝ × ℝ => neckModel Φ (some (P, b)) (c n) (m n) (q n) (p + (neckLen ((r n : ℂ) / l.1), 0))) = neckModel Φ (some (P, b)) (c n + EndKind.slope (some (P, b)) * neckLen ((r n : ℂ) / l.1)) (m n) (q n) := funext fun p => neckModel_add _ _ _ _ _ _
    rw [h4] at h3
    refine h3.congr_point (fun hf => (h2 hf).le) fun p hp hp' => ?_
    obtain ⟨h5, h6⟩ := norm_expPolar_neck (c := e n) (hS.trans_lt hp) fun hf => by linarith [hp' hf]
    have h7 := toY_attach_zero D l hx hk r hr hr2 hc hr0 har (n := n) (ρ := 1) one_pos le_rfl (w := expPolar p) ⟨by rw [div_one, ← hen n]; exact h5, h6⟩
    have h8 : expPolar (p + (neckLen ((r n : ℂ) / l.1), 0)) = r n * (expPolar p / l.1) := by
      rw [GWMemoir.General.expPolar_add, expPolar_neckLen (div_ne_zero (hrc n) hl0), hnr]; push_cast; ring
    rw [neckRead, neckRead, h7, h8]
  · have h1 : ∀ p : ℝ × ℝ, neckRead Φ (Sum.elim a₀ (cylA (some (P, b)) c₀) : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ (cylU P b m₀) : D.X.S ⊕ S2 → Q) (chartInr (scl l zetaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm p =
        neckModel Φ (some (P, b)) (c₀ + EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹)) m₀ q₀ p := fun p => by
      have h2 : (scl l zetaS).symm (expPolar p) = zetaS.symm (expPolar (p + (neckLen ((l.1 : ℂ)⁻¹), 0))) := by
        rw [scl_symm, GWMemoir.General.expPolar_add, expPolar_neckLen (inv_ne_zero hl0), norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]; push_cast; rfl
      rw [← neckModel_add, ← cylRead, ← h2]; rfl
    refine ((DecaysBoth.refl (S := max S 0) (μ := μ) (fin := False) (R := 0) (F := neckModel Φ (some (P, b)) (c₀ + EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹)) m₀ q₀)).left.mono_const le_rfl (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)).congr' fun p _ _ => ?_
    exact congrArg (fun z => z - neckModel Φ (some (P, b)) (c₀ + EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹)) m₀ q₀ p) (h1 p)
  · have h1 : ∀ n, neckLen ((r n : ℂ) / l.1) = neckLen (r n) + neckLen ((l.1 : ℂ)⁻¹) := fun n => by rw [div_eq_mul_inv, neckLen_mul (hrc n) (inv_ne_zero hl0)]
    refine (h.shift.add_const (EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹))).congr fun n => ?_
    change _ = _ - τ n
    rw [h1, hτ]; ring

/-- **The form at the point `∞` of the sphere**, in the coordinate `2 / ζ`. -/
theorem SpecialForm.attach_infty (h : SpecialForm D Φ a u σ a₀ u₀ x ψ (fun _ => ψ.symm) (some (P, b)) S C μ c m q c₀ m₀ q₀) (hμ : 0 ≤ μ) {τ : ℕ → ℝ} (hτ : ∀ n, τ n = σ n x + EndKind.slope (some (P, b)) * neckLen (r n)) :
    SpecialForm (D.attach l hx hk r hr hr2 hc hr0 har) Φ a u (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ (cylA (some (P, b)) c₀) : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ (cylU P b m₀) : D.X.S ⊕ S2 → Q) (Sum.inr inftyS : D.X.S ⊕ S2)
      (chartInr (scl twoScale etaS)) (fun _ => (chartInr (scl twoScale etaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm) (EndKind.flip (some (P, b))) (max S 0) (max C 0 * Real.exp (4 * μ)) μ (fun n => c n + EndKind.slope (some (P, b)) * neckLen (2 * r n)) m q
      (c₀ + EndKind.slope (some (P, b)) * neckLen 2) m₀ q₀ := by
  have hS : 0 ≤ max S 0 := le_max_right _ _
  have hrc : ∀ n, (r n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hr n).ne'
  have h2r : ∀ n, (2 * r n : ℂ) ≠ 0 := fun n => mul_ne_zero two_ne_zero (hrc n)
  have hnr : ∀ n, ‖(2 * r n : ℂ)‖ = 2 * r n := fun n => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]; norm_num
  have het : Tendsto (fun n => ‖(2 * r n : ℂ)‖) atTop (𝓝 0) := by
    simp only [hnr]; simpa using hr0.const_mul 2
  have hen : ∀ n, parAt (X := (D.attach l hx hk r hr hr2 hc hr0 har).X) (Sum.inr inftyS : D.X.S ⊕ S2) ((D.attach l hx hk r hr hr2 hc hr0 har).c n) = 2 * r n := fun n => parAt_infty (x := x) (l := l) (hr := hr n) (hr2 := hr2 n) (hc := hc n)
  have hle : ∀ n, ‖parAt x (D.c n)‖ ≤ ‖(2 * r n : ℂ)‖ := fun n => by
    rw [hnr]; nlinarith [hc n, l.2, norm_nonneg (parAt x (D.c n)), hr n]
  refine ⟨?_, ?_, ?_, h.angle, h.point⟩
  · filter_upwards [h.near, eventually_lt_neckLen het (2 * max S 0 + 4)] with n h1 h2
    rw [hen n]
    have h2' := h2 (h2r n)
    have h3 := (decaysOn_mono_max h1).sub (le_max_right _ _) hμ (A := 0) (R' := neckLen (2 * r n)) (fin' := (2 * r n : ℂ) ≠ 0) le_rfl (fun hf => ⟨h2r n, by rw [zero_add]; exact neckLen_anti hf (hle n)⟩) fun hf => h2'.le
    have h4 : (fun p : ℝ × ℝ => neckModel Φ (some (P, b)) (c n) (m n) (q n) (p + (0, 0))) = neckModel Φ (some (P, b)) (c n) (m n) (q n) := funext fun p => by rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, add_zero]
    rw [h4] at h3
    have h5 := h3.reflect (ϑ := 0) (h2r n) (F' := neckRead Φ (a n) (u n) fun z => (D.attach l hx hk r hr hr2 hc hr0 har).toY n ((chartInr (scl twoScale etaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm z)) (fun p hp hp' => ?_) h2'.le
    · rwa [mul_zero, add_zero] at h5
    · obtain ⟨h5, h6⟩ := norm_expPolar_neck (c := (2 * r n : ℂ)) (hS.trans_lt hp) fun hf => by linarith
      have h7 := toY_attach_infty D l hx hk r hr hr2 hc hr0 har (n := n) (ρ := 1) one_pos le_rfl (w := expPolar p) ⟨by rw [div_one, ← hnr n]; exact h5, h6⟩
      have h8 : expPolar ((neckLen (2 * r n) - p.1, 0 - p.2) + (0, 0)) = 2 * r n / expPolar p := by
        rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, add_zero, eq_div_iff (expPolar_ne_zero p), ← GWMemoir.General.expPolar_add]
        have h9 : ((neckLen (2 * r n) - p.1, 0 - p.2) + p : ℝ × ℝ) = (neckLen (2 * r n), 0) := Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
        rw [h9, expPolar_neckLen (h2r n), hnr]; push_cast; rfl
      simp only [neckRead]
      rw [h7, h8]
  · have h1 : ∀ p : ℝ × ℝ, neckRead Φ (Sum.elim a₀ (cylA (some (P, b)) c₀) : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ (cylU P b m₀) : D.X.S ⊕ S2 → Q) (chartInr (scl twoScale etaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm p =
        neckModel Φ (EndKind.flip (some (P, b))) (c₀ + EndKind.slope (some (P, b)) * neckLen 2) m₀ q₀ p := fun p => by
      have h2 : (scl twoScale etaS).symm (expPolar p) = zetaS.symm (expPolar (neckLen 2 - p.1, 0 - p.2)) := by
        have h9 : ((neckLen 2 - p.1, 0 - p.2) + p : ℝ × ℝ) = (neckLen 2, 0) := Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
        have h10 : expPolar (neckLen 2 - p.1, 0 - p.2) = 2 / expPolar p := by
          rw [eq_div_iff (expPolar_ne_zero p), ← GWMemoir.General.expPolar_add, h9, expPolar_neckLen two_ne_zero]; norm_num
        rw [scl_symm, etaS_symm_of_ne (div_ne_zero (expPolar_ne_zero p) twoScale.ne_zero), h10]
        congr 1; rw [inv_div]; norm_num [twoScale]
      have h3 := neckModel_reflect (Φ := Φ) (some (P, b)) c₀ m₀ q₀ (neckLen 2) 0 p
      rw [mul_zero, add_zero] at h3
      rw [← h3, ← cylRead, ← h2]; rfl
    refine ((DecaysBoth.refl (S := max S 0) (μ := μ) (fin := False) (R := 0) (F := neckModel Φ (EndKind.flip (some (P, b))) (c₀ + EndKind.slope (some (P, b)) * neckLen 2) m₀ q₀)).left.mono_const le_rfl (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)).congr' fun p _ _ => ?_
    exact congrArg (fun z => z - neckModel Φ (EndKind.flip (some (P, b))) (c₀ + EndKind.slope (some (P, b)) * neckLen 2) m₀ q₀ p) (h1 p)
  · refine (h.shift.add_const (EndKind.slope (some (P, b)) * neckLen 2)).congr fun n => ?_
    change _ = _ - τ n
    rw [neckLen_mul two_ne_zero (hrc n), hτ]; ring

end Attach

end SFT.Compactness
