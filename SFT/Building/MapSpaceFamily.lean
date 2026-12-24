import SFT.Building.EndLocalization
import SFT.Building.ExponentialTerms

/-!
# Smooth families of maps with exponential ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1. Let `f(p, y)` be smooth in the parameter
`p` and in `y ∈ S` off the points of `Γ`, and at each of these points let `f(p, σ(s, t)) = G(p, t, e^{-2π(s+it)})` with `G` smooth
and `G(p, t, 0) = 0`. **`EndSystem.exists_family_decay`**: then `p ↦ f_p` is an sc-smooth map into the space of maps `EndSystem.sp`;
all weights are smaller than `2π`. The theorem is used for the differences of two standard maps in different coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)
open SFT.Orbit (SobModel)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-- The cut-off `β(s - s₀)` in the coordinate `z = e^{-2π(s+it)}`. -/
def farCut (s₀ : ℝ) (z : ℂ) : ℝ := neckCut ((Real.exp (2 * Real.pi * s₀) : ℝ) • z)

lemma farCut_expPolar (s₀ : ℝ) (p : ℝ × ℝ) : farCut s₀ (expPolar p) = β (p.1 - s₀) := by
  have h : (Real.exp (2 * Real.pi * s₀) : ℝ) • expPolar p = expPolar (p.1 - s₀, p.2) := by
    rw [Complex.real_smul, Complex.ofReal_exp, expPolar, expPolar, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [farCut, h, neckCut_expPolar]

lemma farCut_zero (s₀ : ℝ) : farCut s₀ 0 = 1 := by
  rw [farCut, smul_zero, neckCut_eq_one (by rw [norm_zero]; exact (Real.exp_pos _).le)]

theorem EndSystem.isCut_farCut {X : NodedSurface} {W : EndSystem X} {x : X.S} (hx : x ∈ W.pts) {s₀ : ℝ} (hs : 0 ≤ s₀) :
    W.IsCut x (farCut s₀) where
  smooth := contDiff_neckCut.comp (contDiff_const_smul _)
  zero z hz := by
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq (norm_pos_iff.1 (one_pos.trans_le hz))
    rw [farCut_expPolar]
    rw [GWMemoir.norm_expPolar, Real.one_le_exp_iff] at hz
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [Real.pi_pos])
  near := by
    have h1 : Tendsto (fun z : ℂ => (Real.exp (2 * Real.pi * s₀) : ℝ) • z) (𝓝 0) (𝓝 0) := by
      have := (continuous_const_smul (Real.exp (2 * Real.pi * s₀) : ℝ) (T := ℂ)).tendsto 0
      rwa [smul_zero] at this
    filter_upwards [h1.eventually (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi)))] with z hz
    rw [farCut_zero]
    exact neckCut_eq_one (mem_closedBall_zero_iff.1 hz)
  avoid h := absurd hx h

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Exponentially decaying families on the half-cylinder** `[0, ∞) × S¹`: for `G(p, t, z)` smooth, `1`-periodic in `t` and zero
for `z = 0`, the functions `G(p, t, e^{-2π(s+it)})` are an sc-smooth family. -/
theorem exists_decayFamily {κ : Type} [Fintype κ] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hδ : ∀ m, δ m < 2 * Real.pi) {O : Set P} (hO : IsOpen O) {G : κ → P × ℝ × ℂ → ℝ}
    (hG : ∀ j, ContDiffOn ℝ ∞ (G j) (O ×ˢ univ)) (hper : ∀ j, ∀ p ∈ O, ∀ t z, G j (p, t + 1, z) = G j (p, t, z))
    (hz : ∀ j, ∀ p ∈ O, ∀ t, G j (p, t, 0) = 0) :
    ∃ T : P → (vecSc κ (Neck.scHalfPosOff ℓ δ h0 hmono)) 0,
      IsScSmooth (E := ScBanach.const P) (F := vecSc κ (Neck.scHalfPosOff ℓ δ h0 hmono)) O T ∧
      ∀ p ∈ O, ∀ j (s : Ici (0 : ℝ)) (t : ℝ),
        fnC (Ici 0) (SobModel.restr ℓ δ h0 hmono (Ioi 0) measurableSet_Ioi) (m := 0) hℓ (T p j) (s, (t : S1)) =
          G j (p, t, expPolar (s, t)) := by
  have hF : ∀ j, IsExpSymbol O univ (fun q : P × ℝ × ℂ × ℂ => G j (q.1, q.2.1, q.2.2.1)) := fun j =>
    { smooth := (hG j).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn fun q hq => ⟨hq.1, mem_univ _⟩
      periodic := fun p hp t q _ => hper j p hp t q.1
      zero := fun p hp t => hz j p hp t }
  obtain ⟨T, hT, -, hv⟩ := exists_expTerm_pos hℓ (h0 := h0) (hmono := hmono) hδ Neck.isCutoff_stdCutoff hO isOpen_univ
    (subset_univ _) hF
  have hd : IsScDomain (ScBanach.const P) O := isScDomain_const hO
  have h1 : IsScSmooth (E := ScBanach.const P) (F := ScBanach.const (P × ℂ)) O fun p => ((p, 0) : P × ℂ) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hd (contDiff_id.prodMk contDiff_const).contDiffOn
  have h2 : MapsTo (fun p : P => ((p, 0) : P × ℂ)) O (O ×ˢ ball 0 (1 / 4)) := fun p hp =>
    ⟨hp, mem_ball_self (by norm_num)⟩
  refine ⟨fun p => T (p, 0), IsScSmooth.comp hd (isScDomain_const (hO.prod isOpen_ball)) hT h1 h2, fun p hp j s t => ?_⟩
  refine (hv p hp 0 (mem_ball_self (by norm_num)) j s t).trans ?_
  rw [expTermPos, if_pos rfl]

namespace EndSystem

/-- **Smooth families of maps with exponential decay.** Let `f(p, y)`, `p ∈ O`, be smooth off the points of `W` and zero at
these points, and let `f(p, σ(s, t)) = G(p, t, e^{-2π(s+it)})` for large `s` in a disc at each of them, with `G` smooth and
`G(p, t, 0) = 0`. Then `f_p` is a map of every level, and `p ↦ f_p` is sc-smooth. -/
theorem exists_family_decay {X : NodedSurface} (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {O : Set P} (hO : IsOpen O) {f : P → X.S → F}
    (hf : ∀ p ∈ O, ∀ y ∉ W.pts, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) ∞ (fun q : P × X.S => f q.1 q.2) (p, y))
    (h0 : ∀ p ∈ O, ∀ y ∈ W.pts, f p y = 0)
    (hend : ∀ x ∈ W.pts, ∃ φ, W.IsDisk φ x ∧ ∃ G : P × ℝ × ℂ → F, ContDiffOn ℝ ∞ G (O ×ˢ univ) ∧
      (∀ p ∈ O, ∀ t z, G (p, t + 1, z) = G (p, t, z)) ∧ (∀ p ∈ O, ∀ t, G (p, t, 0) = 0) ∧
      ∃ s₀, ∀ p ∈ O, ∀ q : ℝ × ℝ, s₀ ≤ q.1 → f p (X.polar φ q) = G (p, q.2, expPolar q)) :
    ∃ T : P → (W.sp F ℓ hℓ) 0, IsScSmooth (E := ScBanach.const P) (F := W.sp F ℓ hℓ) O T ∧
      ∀ p ∈ O, ∀ y, W.ev F hℓ 0 y (T p) = f p y := by
  classical
  have : Fintype W.pts := W.finite_pts.fintype
  choose φ hφ G hG hper hz s₀ hs₀ using fun x : W.pts => hend x.1 x.2
  set ι := Fin (Module.finrank ℝ F)
  let e : F ≃L[ℝ] (ι → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let κ : W.pts → ℂ → ℝ := fun x => farCut (max (s₀ x) 0)
  have hκ : ∀ x : W.pts, W.IsCut x.1 (κ x) := fun x => isCut_farCut x.2 (le_max_right _ _)
  -- the part away from the points
  let χ : X.S → ℝ := fun y => 1 - ∑ x : W.pts, extFn (φ x) (κ x) (fun _ => 1) y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ :=
    contMDiff_const.sub (ContMDiff.sum fun x _ => (hφ x).contMDiff_extFn (hκ x))
  have hχ0 : ∀ y ∈ W.pts, ∀ᶠ z in 𝓝 y, χ z = 0 := fun y hy => by
    have h1 : ∀ᶠ z in 𝓝 y, ∀ x : W.pts, extFn (φ x) (κ x) (fun _ => 1) z = extFn (φ x) (κ x) (fun _ => 1) y :=
      Filter.eventually_all.2 fun x => (hφ x).eventually_extFn_const (hκ x) hy
    filter_upwards [h1] with z hz
    have h2 : ∑ x : W.pts, extFn (φ x) (κ x) (fun _ => 1) z = 1 := by
      rw [Finset.sum_congr rfl fun x _ => hz x, Finset.sum_eq_single ⟨y, hy⟩]
      · rw [extFn_mem (hφ ⟨y, hy⟩).hol.1, (hφ ⟨y, hy⟩).hol.2.1]
        exact (mul_one _).trans (farCut_zero _)
      · exact fun x _ hx => (hφ x).extFn_other (hκ x) hy (fun h => hx (Subtype.ext h.symm)) _
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [χ, h2, sub_self]
  obtain ⟨T₀, hT₀, hv₀⟩ := W.exists_family F hℓ hO (f := fun p y => χ y • f p y) (N := {z | χ z = 0})
    (fun q hq => by
      obtain ⟨p, y⟩ := q
      refine ContMDiffAt.contMDiffWithinAt ?_
      by_cases hy : y ∈ W.pts
      · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_snd.eventually (hχ0 y hy)] with q hq
        rw [hq, zero_smul]
      · exact ((hχ y).comp (p, y) contMDiffAt_snd).smul (hf p hq.1 y hy))
    (fun x hx => hχ0 x hx) fun p _ y (hy : χ y = 0) => by rw [hy, zero_smul]
  -- the parts at the points
  let w : W.pts → ℕ → ℝ := fun x m => W.w m x.1
  have hw0 : ∀ x, 0 ≤ w x 0 := fun x => W.w_nonneg 0 _
  have hwm : ∀ x, StrictMono (w x) := fun x => W.mono x.1
  let M : ∀ x : W.pts, SobModel (Ioi 0) (Neck.scHalfPosOff ℓ (w x) (hw0 x) (hwm x)) := fun x =>
    SobModel.restr ℓ (w x) (hw0 x) (hwm x) (Ioi 0) measurableSet_Ioi
  have hk : ∀ x m, 2 ≤ (M x).k m := fun x m => hℓ.trans (Nat.le_add_right ℓ m)
  choose η h1 h2 using fun x : W.pts => exists_extOp (hφ x) isSide_pos (hk x) e hℓ (hκ x) (fun m => le_rfl) fun m _ => le_rfl
  choose T hT hv using fun x : W.pts => exists_decayFamily (κ := ι) hℓ (hw0 x) (hwm x) (fun m => W.lt m x.1) hO
    (G := fun i q => e (G x q) i)
    (fun i => (contDiff_apply ℝ ℝ i).comp_contDiffOn (e.contDiff.comp_contDiffOn (hG x)))
    (fun i p hp t z => by simp only [hper x p hp]) fun i p hp t => by simp only [hz x p hp, map_zero, Pi.zero_apply]
  have hd : IsScDomain (ScBanach.const P) O := isScDomain_const hO
  refine ⟨fun p => T₀ p + ∑ x : W.pts, η x 0 (T x p), hT₀.add hd (IsScSmooth.finsetSum hd Finset.univ fun x _ =>
    IsScSmooth.comp hd (isScDomain_univ _) ((η x).isScSmooth (isScDomain_univ _)) (hT x) (mapsTo_univ _ _)), fun p hp y => ?_⟩
  have key : ∀ x : W.pts, W.ev F hℓ 0 y (η x 0 (T x p)) = extFn (φ x) (κ x) (fun _ => 1) y • f p y := fun x => by
    by_cases hy : y ∈ (φ x).source ∧ ‖φ x y‖ < 1 ∧ φ x y ≠ 0
    · obtain ⟨hys, hy1, hy0⟩ := hy
      obtain ⟨q, hq, -⟩ := exists_expPolar_eq hy0
      replace hq := hq.symm
      have hyq : y = X.polar (φ x) q := by rw [NodedSurface.polar, ← hq, (φ x).left_inv hys]
      have hq0 : 0 ≤ q.1 := by
        rw [hq, GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at hy1
        nlinarith [Real.pi_pos]
      refine e.injective (funext fun i => ?_)
      rw [extFn_mem hys, mul_one, hq, hyq]
      refine (h1 x 0 (T x p) q hq0 i).trans ?_
      have h3 := hv x p hp i ⟨1 * q.1, by rw [one_mul]; exact hq0⟩ (1 * q.2)
      refine (congrArg (κ x (expPolar q) * ·) h3).trans ?_
      simp only [one_mul, map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h4 : s₀ x ≤ q.1
      · rw [hs₀ x p hp q h4]
      · have h5 : κ x (expPolar q) = 0 := by
          refine (farCut_expPolar _ _).trans (Real.smoothTransition.zero_of_nonpos ?_)
          linarith [le_max_left (s₀ x) 0, not_le.1 h4]
        rw [h5, zero_mul, zero_mul]
    · have h3 : y ∈ (φ x).source → 1 ≤ ‖φ x y‖ ∨ φ x y = 0 := fun h4 => by
        by_contra h5
        push Not at h5
        exact hy ⟨h4, h5⟩
      rw [h2 x 0 _ y h3]
      by_cases h4 : y ∈ (φ x).source ∧ φ x y = 0
      · have h5 : y = x.1 := (φ x).injOn h4.1 (hφ x).hol.1 (h4.2.trans (hφ x).hol.2.1.symm)
        rw [h0 p hp y (h5 ▸ x.2), smul_zero]
      · rw [(hφ x).extFn_eq_zero (hκ x) _ fun h5 => (h3 h5).resolve_right fun h6 => h4 ⟨h5, h6⟩, zero_smul]
  rw [map_add, map_sum, hv₀ p hp, Finset.sum_congr rfl fun x _ => key x, ← Finset.sum_smul, ← add_smul]
  simp only [χ, sub_add_cancel, one_smul]

end EndSystem

end SFT
