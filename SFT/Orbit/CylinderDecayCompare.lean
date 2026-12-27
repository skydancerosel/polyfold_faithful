import SFT.Fredholm.EndCalculus
import GWMemoir.General.HolomorphicNormalForm

/-!
# The difference of two `J`-holomorphic maps which are close to each other

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179, §1.3 and Remark 4.10 (the
normal form of the equation in a frame adapted to `J`).

`J` is a smooth field of endomorphisms of `E` with `J² = -1` near a compact set `K₀`; `v, v'` are two solutions of `f_t = J(f) f_s` on a disc.

* **`exists_compare_bound`**: if `|Dv|, |Dv'| ≤ B` and `|v' - v| ≤ ε` with `ε` small, then all derivatives of `v' - v` at the centre are bounded by `C ε`;
  the constants depend on `J`, `K₀`, `B` and the order only, and `ε` need not be smaller for higher orders.

Proof: for `v' - v = ε Φ(v) y`, with the frame `Φ`, the pair of normal forms of `v` and `v'` together with `y` solves a semilinear equation `∂̄U = H(U)`
with a smooth `H` which does not contain `ε`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.CylDecay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The space of the triples `(v, w, 1)` for the two maps, and of `y`. -/
abbrev CmpSp (E : Type) := ((E × E × ℂ) × (E × E × ℂ)) × E

variable (Jc : E → E →L[ℝ] E) (y₀ : E) (D : E × E → E →L[ℝ] E →L[ℝ] E)

/-- The right side of the equation for `y`. -/
def cmpY (p : CmpSp E) : E :=
  (-(1 / 2) : ℝ) • Ring.inverse (frame Jc y₀ p.1.1.1) (
    fderiv ℝ (frame Jc y₀) p.1.1.1 (frame Jc y₀ p.1.1.1 p.1.1.2.1) p.2 +
    Jc p.1.1.1 (fderiv ℝ (frame Jc y₀) p.1.1.1 (frame Jc y₀ p.1.1.1 (Jc y₀ p.1.1.2.1)) p.2) +
    D (p.1.1.1, p.1.2.1 - p.1.1.1) (frame Jc y₀ p.1.1.1 p.2) (frame Jc y₀ p.1.2.1 (Jc y₀ p.1.2.2.1)))

/-- The right side of the equation. -/
def cmpH (p : CmpSp E) : CmpSp E := ((nfH Jc y₀ p.1.1, nfH Jc y₀ p.1.2), cmpY Jc y₀ D p)

/-- The complex structure. -/
def cmpJ (J₀ : E →L[ℝ] E) : CmpSp E →L[ℝ] CmpSp E := ((nfJ J₀).prodMap (nfJ J₀)).prodMap J₀

theorem cmpJ_sq {J₀ : E →L[ℝ] E} (h : ∀ v, J₀ (J₀ v) = -v) (p : CmpSp E) : cmpJ J₀ (cmpJ J₀ p) = -p :=
  Prod.ext (Prod.ext (nfJ_sq h _) (nfJ_sq h _)) (h _)

variable {Jc y₀ D} {Ω : Set E}

theorem contDiffOn_cmpH (hΩ : FrameDomain Jc y₀ Ω) (hD : ContDiff ℝ ∞ D) :
    ContDiffOn ℝ ∞ (cmpH Jc y₀ D) (((Ω ×ˢ univ) ×ˢ (Ω ×ˢ univ)) ×ˢ (univ : Set E)) := by
  set 𝒪 : Set (CmpSp E) := ((Ω ×ˢ univ) ×ˢ (Ω ×ˢ univ)) ×ˢ (univ : Set E) with h𝒪
  have p1 : ContDiffOn ℝ ∞ (fun p : CmpSp E => p.1.1) 𝒪 := (contDiff_fst.comp contDiff_fst).contDiffOn
  have p2 : ContDiffOn ℝ ∞ (fun p : CmpSp E => p.1.2) 𝒪 := (contDiff_snd.comp contDiff_fst).contDiffOn
  have m1 : MapsTo (fun p : CmpSp E => p.1.1) 𝒪 (Ω ×ˢ univ) := fun p hp => hp.1.1
  have m2 : MapsTo (fun p : CmpSp E => p.1.2) 𝒪 (Ω ×ˢ univ) := fun p hp => hp.1.2
  have q1 : ContDiffOn ℝ ∞ (fun p : CmpSp E => p.1.1.1) 𝒪 := contDiff_fst.comp_contDiffOn p1
  have q2 : ContDiffOn ℝ ∞ (fun p : CmpSp E => p.1.2.1) 𝒪 := contDiff_fst.comp_contDiffOn p2
  have n1 : MapsTo (fun p : CmpSp E => p.1.1.1) 𝒪 Ω := fun p hp => hp.1.1.1
  have n2 : MapsTo (fun p : CmpSp E => p.1.2.1) 𝒪 Ω := fun p hp => hp.1.2.1
  have w1 : ContDiffOn ℝ ∞ (fun p : CmpSp E => p.1.1.2.1) 𝒪 := (contDiff_fst.comp contDiff_snd).comp_contDiffOn p1
  have w2 : ContDiffOn ℝ ∞ (fun p : CmpSp E => p.1.2.2.1) 𝒪 := (contDiff_fst.comp contDiff_snd).comp_contDiffOn p2
  have y : ContDiffOn ℝ ∞ (fun p : CmpSp E => p.2) 𝒪 := contDiff_snd.contDiffOn
  have hF := contDiffOn_frame hΩ.smooth y₀
  have F1 := hF.comp q1 n1
  have F2 := hF.comp q2 n2
  have I1 := hΩ.contDiffOn_inverse.comp q1 n1
  have J1 := hΩ.smooth.comp q1 n1
  have dF := (hF.fderiv_of_isOpen hΩ.isOpen (m := ∞) (by simp)).comp q1 n1
  have hc : ContDiffOn ℝ ∞ (fun _ : CmpSp E => Jc y₀) 𝒪 := contDiffOn_const
  have D1 : ContDiffOn ℝ ∞ (fun p : CmpSp E => D (p.1.1.1, p.1.2.1 - p.1.1.1)) 𝒪 := hD.comp_contDiffOn (q1.prodMk (q2.sub q1))
  refine ((hΩ.contDiffOn_nfH.comp p1 m1).prodMk (hΩ.contDiffOn_nfH.comp p2 m2)).prodMk (I1.clm_apply (((
    (dF.clm_apply (F1.clm_apply w1)).clm_apply y).add (J1.clm_apply ((dF.clm_apply (F1.clm_apply (hc.clm_apply w1))).clm_apply y))).add
    ((D1.clm_apply (F1.clm_apply y)).clm_apply (F2.clm_apply (hc.clm_apply w2)))) |>.const_smul _)

/-- **The equation for the difference.** -/
theorem isDbarSolution_cmp (hΩ : FrameDomain Jc y₀ Ω) (hD : ∀ a h, Jc (a + h) - Jc a = D (a, h) h) {K : Set E} (hK : K ⊆ Ω) {O : Set ℂ} (hO : IsOpen O) {v v' : ℂ → E}
    (hv : IsLocalCurve Jc O v) (hv' : IsLocalCurve Jc O v') (m : MapsTo v O K) (m' : MapsTo v' O K) {B M ε : ℝ} (hε : 0 < ε)
    (hB : ∀ z ∈ O, ‖frameVec Jc y₀ v z‖ ≤ B) (hB' : ∀ z ∈ O, ‖frameVec Jc y₀ v' z‖ ≤ B)
    (hM : ∀ z ∈ O, ‖Ring.inverse (frame Jc y₀ (v z)) (v' z - v z)‖ ≤ M * ε) :
    IsDbarSolution (cmpJ (Jc y₀)) (cmpH Jc y₀ D)
      (((K ×ˢ (closedBall 0 B ×ˢ closedBall 0 1)) ×ˢ (K ×ˢ (closedBall 0 B ×ˢ closedBall 0 1))) ×ˢ closedBall 0 M) O
      fun z => (((v z, frameVec Jc y₀ v z, (1 : ℂ)), (v' z, frameVec Jc y₀ v' z, (1 : ℂ))), ε⁻¹ • Ring.inverse (frame Jc y₀ (v z)) (v' z - v z)) := by
  have s1 := hv.isDbarSolution_of_le hΩ hO hK m hB
  have s2 := hv'.isDbarSolution_of_le hΩ hO hK m' hB'
  have n1 : MapsTo v O Ω := fun z hz => hK (m hz)
  have n2 : MapsTo v' O Ω := fun z hz => hK (m' hz)
  have hy : ContDiffOn ℝ ∞ (fun z => ε⁻¹ • Ring.inverse (frame Jc y₀ (v z)) (v' z - v z)) O :=
    ((hΩ.contDiffOn_inverse.comp hv.smooth n1).clm_apply (hv'.smooth.sub hv.smooth)).const_smul _
  refine ⟨(s1.smooth.prodMk s2.smooth).prodMk hy, fun z hz => ⟨⟨s1.mem z hz, s2.mem z hz⟩, ?_⟩, fun z hz => ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε, mul_comm]
    exact hM z hz
  · have d1 := ((s1.smooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have d2 := ((s2.smooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have d3 := ((hy.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hd := ((d1.prodMk d2).prodMk d3).fderiv
    have e1 := s1.eq z hz
    have e2 := s2.eq z hz
    set Y : ℂ → E := fun z => ε⁻¹ • Ring.inverse (frame Jc y₀ (v z)) (v' z - v z) with hY
    have e3 : dbar (Jc y₀) Y z = cmpY Jc y₀ D (((v z, frameVec Jc y₀ v z, (1 : ℂ)), (v' z, frameVec Jc y₀ v' z, (1 : ℂ))), Y z) := by
      have hvz := ((hv.smooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hvz' := ((hv'.smooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hΦ : HasFDerivAt (frame Jc y₀) (fderiv ℝ (frame Jc y₀) (v z)) (v z) :=
        (((contDiffOn_frame hΩ.smooth y₀).contDiffAt (hΩ.isOpen.mem_nhds (n1 hz))).differentiableAt (by simp)).hasFDerivAt
      -- `v' - v = ε Φ(v) Y`
      have r1 : ∀ z ∈ O, v' z - v z = ε • frame Jc y₀ (v z) (Y z) := fun z hz => by
        rw [hY]; simp only [map_smul, hΩ.frame_inverse (n1 hz), smul_inv_smul₀ hε.ne']
      have r2 : HasFDerivAt (fun z => ε • frame Jc y₀ (v z) (Y z)) (fderiv ℝ v' z - fderiv ℝ v z) z :=
        (hvz'.sub hvz).congr_of_eventuallyEq (by filter_upwards [hO.mem_nhds hz] with x hx using (r1 x hx).symm)
      have r3 := ((hΦ.comp z hvz).clm_apply d3).const_smul ε
      have r4 : ∀ w, fderiv ℝ v' z w - fderiv ℝ v z w = ε • (frame Jc y₀ (v z) (fderiv ℝ Y z w) + fderiv ℝ (frame Jc y₀) (v z) (fderiv ℝ v z w) (Y z)) := fun w =>
        congrArg (fun T : ℂ →L[ℝ] E => T w) (r2.unique r3)
      have h1 := r4 1
      have h2 := r4 Complex.I
      have j1 := hv.holo z hz
      have j2 := hv'.holo z hz
      have k1 := IsLocalCurve.fderiv_one hΩ n1 hz
      have k2 := hv.fderiv_I hΩ n1 hz
      have k3 := hv'.fderiv_I hΩ n2 hz
      have q1 := hΩ.sq _ (n1 hz)
      have q2 := hΩ.sq _ (n2 hz)
      have fJ : ∀ w, Jc (v z) (frame Jc y₀ (v z) w) = frame Jc y₀ (v z) (Jc y₀ w) := fun w => (frame_J hΩ.sq₀ q1 w).symm
      have hh := hD (v z) (v' z - v z)
      rw [add_sub_cancel] at hh
      have h3 : Jc (v' z) (fderiv ℝ v' z Complex.I) - Jc (v z) (fderiv ℝ v' z Complex.I) =
          ε • D (v z, v' z - v z) (frame Jc y₀ (v z) (Y z)) (fderiv ℝ v' z Complex.I) := by
        rw [← sub_apply, hh]; nth_rewrite 2 [r1 z hz]; rw [map_smul]; rfl
      set v1 := fderiv ℝ v z 1
      set vI := fderiv ℝ v z Complex.I
      set u1 := fderiv ℝ v' z 1
      set uI := fderiv ℝ v' z Complex.I
      set Φ := frame Jc y₀ (v z)
      set Φ' := fderiv ℝ (frame Jc y₀) (v z)
      have h4 : ε • (Φ (fderiv ℝ Y z 1 + Jc y₀ (fderiv ℝ Y z Complex.I)) + (Φ' v1 (Y z) + Jc (v z) (Φ' vI (Y z)) +
          D (v z, v' z - v z) (Φ (Y z)) uI)) = 0 := by
        have a1 : Jc (v z) (uI - vI) = ε • (Φ (Jc y₀ (fderiv ℝ Y z Complex.I)) + Jc (v z) (Φ' vI (Y z))) := by
          rw [h2, map_smul, map_add, fJ]
        rw [map_sub] at a1
        have a2 : Jc (v z) vI = -v1 := by rw [j1, q1]
        have a3 : Jc (v' z) uI = -u1 := by rw [j2, q2]
        rw [a2] at a1
        rw [a3] at h3
        rw [map_add]
        have : ε • (Φ (fderiv ℝ Y z 1) + Φ (Jc y₀ (fderiv ℝ Y z Complex.I)) + (Φ' v1 (Y z) + Jc (v z) (Φ' vI (Y z)) + D (v z, v' z - v z) (Φ (Y z)) uI)) =
            ε • (Φ (fderiv ℝ Y z 1) + Φ' v1 (Y z)) + ε • (Φ (Jc y₀ (fderiv ℝ Y z Complex.I)) + Jc (v z) (Φ' vI (Y z))) + ε • D (v z, v' z - v z) (Φ (Y z)) uI := by module
        rw [this, ← h1, ← a1, ← h3]; abel
      have h5 := (smul_eq_zero.1 h4).resolve_left hε.ne'
      have h6 := congrArg (fun x : E => (Ring.inverse Φ : E →L[ℝ] E) x) h5
      rw [map_add, hΩ.inverse_frame (n1 hz), map_zero] at h6
      rw [dbar, eq_neg_of_add_eq_zero_left h6, cmpY]
      dsimp only
      rw [← k1, ← k2, ← k3, smul_neg, neg_smul]
    rw [dbar, hd]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact e1
    · exact e2
    · exact e3

/-! ## 2. The estimate -/

/-- The estimate near one point. -/
theorem exists_compare_local (hs : ContDiff ℝ ∞ Jc) {W : Set E} (hW : IsOpen W) (hsq : ∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) (hy : y₀ ∈ W) (B : ℝ)
    {R : ℝ} (hR : 0 < R) :
    ∃ ρ, 0 < ρ ∧ ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ (v v' : ℂ → E) (c : ℂ) (ε : ℝ), 0 < ε → ε ≤ ρ → IsLocalCurve Jc (ball c R) v → IsLocalCurve Jc (ball c R) v' →
      (∀ z ∈ ball c R, ‖fderiv ℝ v z‖ ≤ B) → (∀ z ∈ ball c R, ‖fderiv ℝ v' z‖ ≤ B) → v c ∈ ball y₀ ρ → (∀ z ∈ ball c R, ‖v' z - v z‖ ≤ ε) →
      ‖iteratedFDeriv ℝ k (fun z => v' z - v z) c‖ ≤ C * ε := by
  obtain ⟨R₀, hR₀, hsub, hΩ⟩ := exists_frameDomain hW hs.contDiffOn hsq hy
  obtain ⟨D, hDs, hD⟩ := SFT.Fredholm.exists_hadamard hs
  set K := closedBall y₀ (R₀ / 2) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ ball y₀ R₀ := closedBall_subset_ball (by linarith)
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact hKc (hΩ.contDiffOn_inverse.continuousOn.mono hKΩ)
  have hinv : ∀ y ∈ K, ∀ v, ‖Ring.inverse (frame Jc y₀ y) v‖ ≤ M * ‖v‖ := fun y hy v => (Ring.inverse (frame Jc y₀ y)).le_of_opNorm_le (hM y hy) v
  set r := min R (R₀ / (8 * (|B| + 1))) with hr
  have hr0 : 0 < r := lt_min hR (by positivity)
  have hrB : |B| * r ≤ R₀ / 8 := by
    have h1 : r * (8 * (|B| + 1)) ≤ R₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [abs_nonneg B]
  refine ⟨R₀ / 8, by positivity, fun k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_comp_bound k (cmpJ_sq hΩ.sq₀) (((hΩ.isOpen.prod isOpen_univ).prod (hΩ.isOpen.prod isOpen_univ)).prod isOpen_univ)
    (contDiffOn_cmpH hΩ hDs) (K := ((K ×ˢ (closedBall 0 (M * |B|) ×ˢ closedBall 0 1)) ×ˢ (K ×ˢ (closedBall 0 (M * |B|) ×ˢ closedBall 0 1))) ×ˢ closedBall 0 M)
    (((hKc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod (hKc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))).prod
      (isCompact_closedBall _ _)) (prod_mono (prod_mono (prod_mono hKΩ (subset_univ _)) (prod_mono hKΩ (subset_univ _))) (subset_univ _))
    (P := fun p : CmpSp E => frame Jc y₀ p.1.1.1 p.2)
    (((contDiffOn_frame hΩ.smooth y₀).comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn fun p hp => hp.1.1.1).clm_apply contDiff_snd.contDiffOn)
    (r' := r / 2) (r := r) (by linarith)
  refine ⟨C, hC0, fun v v' c ε hε hερ hv hv' hB hB' hvc hd => ?_⟩
  have hrR : ball c r ⊆ ball c R := ball_subset_ball (min_le_left _ _)
  have m1 : ∀ z ∈ ball c r, ‖v z - y₀‖ ≤ R₀ / 4 := fun z hz => by
    have h1 := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v) (C := |B|)
      (fun x hx => ((hv.smooth.contDiffAt (isOpen_ball.mem_nhds (hrR hx))).differentiableAt (by simp)))
      (fun x hx => (hB x (hrR hx)).trans (le_abs_self _)) (mem_ball_self hr0) hz
    have h2 : ‖z - c‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le
    have h3 : ‖v c - y₀‖ < R₀ / 8 := by rw [← dist_eq_norm]; exact mem_ball.1 hvc
    have h4 := norm_add_le (v z - v c) (v c - y₀)
    rw [sub_add_sub_cancel] at h4
    have := h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans hrB)
    linarith
  have m : MapsTo v (ball c r) K := fun z hz => by
    rw [hK, mem_closedBall, dist_eq_norm]; linarith [m1 z hz]
  have m' : MapsTo v' (ball c r) K := fun z hz => by
    rw [hK, mem_closedBall, dist_eq_norm]
    have h4 := norm_add_le (v' z - v z) (v z - y₀)
    rw [sub_add_sub_cancel] at h4
    linarith [m1 z hz, hd z (hrR hz)]
  have fb : ∀ f : ℂ → E, (∀ z ∈ ball c R, ‖fderiv ℝ f z‖ ≤ B) → MapsTo f (ball c r) K → ∀ z ∈ ball c r, ‖frameVec Jc y₀ f z‖ ≤ M * |B| := fun f h hm z hz => by
    refine (hinv _ (hm hz) _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    refine ((fderiv ℝ f z).le_opNorm 1).trans ?_
    rw [norm_one, mul_one]; exact (h z (hrR hz)).trans (le_abs_self _)
  have hsol := isDbarSolution_cmp hΩ hD hKΩ isOpen_ball (hv.mono hrR) (hv'.mono hrR) m m' hε (fb v hB m) (fb v' hB' m')
    (M := M) fun z hz => (hinv _ (m hz) _).trans (mul_le_mul_of_nonneg_left (hd z (hrR hz)) hM0)
  have h1 := hC c _ hsol c (mem_ball_self (by linarith))
  have h2 : (fun z => v' z - v z) =ᶠ[𝓝 c] fun z => ε • frame Jc y₀ (v z) (ε⁻¹ • Ring.inverse (frame Jc y₀ (v z)) (v' z - v z)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with z hz
    rw [map_smul, hΩ.frame_inverse (hKΩ (m hz)), smul_inv_smul₀ hε.ne']
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h2 k).eq_of_nhds]
  have h3 : ContDiffAt ℝ k (fun z => frame Jc y₀ (v z) (ε⁻¹ • Ring.inverse (frame Jc y₀ (v z)) (v' z - v z))) c := by
    have hs1 := hsol.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
    have hc : v c ∈ ball y₀ R₀ := hKΩ (m (mem_ball_self hr0))
    have h5 : ContDiffAt ℝ ∞ v c := contDiff_fst.contDiffAt.comp c (contDiff_fst.contDiffAt.comp c (contDiff_fst.contDiffAt.comp c hs1))
    exact ((((contDiffOn_frame hΩ.smooth y₀).contDiffAt (hΩ.isOpen.mem_nhds hc)).comp c h5).clm_apply (contDiff_snd.contDiffAt.comp c hs1)).of_le
      (by exact_mod_cast le_top)
  have h4 := iteratedFDeriv_const_smul_apply' (a := ε) h3
  rw [h4, norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hε.le

/-- **The difference of two solutions**: if `v(c)` lies in a compact set `K₀` near which `J² = -1`, the first derivatives are bounded by `B` and `|v' - v| ≤ ε`
with `ε` small, then the derivatives of `v' - v` at `c` are bounded by `C ε`. -/
theorem exists_compare_bound (hs : ContDiff ℝ ∞ Jc) {W K₀ : Set E} (hW : IsOpen W) (hsq : ∀ y ∈ W, ∀ v, Jc y (Jc y v) = -v) (hK : IsCompact K₀) (hKW : K₀ ⊆ W)
    (B : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ ρ, 0 < ρ ∧ ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ (v v' : ℂ → E) (c : ℂ) (ε : ℝ), 0 < ε → ε ≤ ρ → IsLocalCurve Jc (ball c R) v → IsLocalCurve Jc (ball c R) v' →
      (∀ z ∈ ball c R, ‖fderiv ℝ v z‖ ≤ B) → (∀ z ∈ ball c R, ‖fderiv ℝ v' z‖ ≤ B) → v c ∈ K₀ → (∀ z ∈ ball c R, ‖v' z - v z‖ ≤ ε) →
      ‖iteratedFDeriv ℝ k (fun z => v' z - v z) c‖ ≤ C * ε := by
  choose! ρ hρ C hC0 hC using fun (y : E) (hy : y ∈ K₀) => exists_compare_local hs hW hsq (hKW hy) B hR
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun y => ball y (ρ y)) fun y hy => ball_mem_nhds y (hρ y hy)
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, fun _ => ⟨0, le_rfl, fun v v' c ε _ _ _ _ _ _ hvc _ => absurd (ht hvc) (by simp)⟩⟩
  refine ⟨t.inf' hne ρ, (Finset.lt_inf'_iff hne).2 fun y hy => hρ y (htK y hy), fun k => ⟨∑ y ∈ t, C y k, Finset.sum_nonneg fun y hy => hC0 y (htK y hy) k,
    fun v v' c ε hε hερ hv hv' hB hB' hvc hd => ?_⟩⟩
  obtain ⟨y, hy, hyc⟩ := mem_iUnion₂.1 (ht hvc)
  refine (hC y (htK y hy) k v v' c ε hε (hερ.trans (Finset.inf'_le _ hy)) hv hv' hB hB' hyc hd).trans (mul_le_mul_of_nonneg_right ?_ hε.le)
  exact Finset.single_le_sum (f := fun y => C y k) (fun y hy => hC0 y (htK y hy) k) hy

end SFT.CylDecay
