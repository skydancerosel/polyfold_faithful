import SFT.Orientation.SurfaceEnds
import SFT.Orientation.SurfaceExample
import SFT.Building.IndexSpliceSurface
import SFT.Building.EndOrbit
import SFT.Orbit.StraightenSwap

/-!
# The ends of the floors of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, §11 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

The Cauchy–Riemann operator `D = ∂̄ + A` on the sections of a bundle over a surface with cylindrical ends, which vanish at the punctures, has in a frame at a puncture the form `∂_s + J ∂_t + S(t)` up to terms which decay. With the extensions `e`, `e'` of functions on the cylinder by a cut-off function, `D e - e' (∂_s + J ∂_t + S)` is compact.

* `reflN`: the reflection `u(s, t) ↦ u(-s, -t)` of tuples; **`reflN_dOp`**: it exchanges `∂_s + J ∂_t + S(t)` and `-(∂_s + J ∂_t + S~(t))`, `S~(t) = -S(-t)`. At a negative puncture the coordinate runs against the cylinder over the periodic orbit.
* `Frame.exists_oneEnd`: the maps of one end.
* **`exists_ends_pos`**, **`exists_ends_neg`**: any finite number of positive, or of negative, punctures satisfies `SurfaceEnds`, with the loops `S_n` of the cylinders over the periodic orbits.
* `SurfaceEnds.lift`: finitely many further parameters, as the asymptotic constants, change nothing.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef IsCoefMat IsSymm IsLoopSmooth dOp matJ matS isCoef_matS)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff reflH)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. The reflection of the cylinder -/

section Refl

variable {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

variable (n k hδ) in
/-- `u(s, t) ↦ u(-s, -t)`. -/
def reflN : (Fin n → H k hδ) →L[ℝ] (Fin n → H k hδ) := ContinuousLinearMap.pi fun i => reflH 0 0 ∘L ContinuousLinearMap.proj i

theorem reflN_apply (u : Fin n → H k hδ) (i : Fin n) : reflN n k hδ u i = reflH 0 0 (u i) := rfl

theorem reflN_reflN (u : Fin n → H k hδ) : reflN n k hδ (reflN n k hδ u) = u := funext fun i => GWMemoir.Neck.reflH_reflH 0 0 (u i)

theorem evC_reflH (hk : 2 ≤ k) (u : H k hδ) (p : ℝ × ℝ) : evC hk (reflH 0 0 u) p = evC hk u (-p) := by
  rw [evC, SFT.repC_reflH, evC]; rfl

theorem reflH_lowH (hk : 2 ≤ k) (u : H (k + 1) hδ) : reflH 0 0 (GWMemoir.NeckNeg.lowH k hδ u) = GWMemoir.NeckNeg.lowH k hδ (reflH 0 0 u) :=
  evC_injective hk (funext fun p => by rw [evC_reflH, Mdl.evC_lowH, Mdl.evC_lowH, evC_reflH])

theorem reflH_mulF (hk : 2 ≤ k) {f g : ℝ × ℝ → ℝ} (hf : IsCoef f) (hg : IsCoef g) (h : ∀ p, f (-p) = -g p) (u : H k hδ) :
    reflH 0 0 (SFT.Fredholm.mulF k hδ f hf u) = -SFT.Fredholm.mulF k hδ g hg (reflH 0 0 u) :=
  evC_injective hk (funext fun p => by
    rw [← neg_one_smul ℝ (SFT.Fredholm.mulF k hδ g hg (reflH 0 0 u)), Mdl.evC_smul, evC_reflH, Mdl.evC_mulF, Mdl.evC_mulF, evC_reflH, h]; ring)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- **The reflection exchanges `∂_s + J ∂_t + S(t)` and `-(∂_s + J ∂_t + S~(t))`**, `S~(t) = -S(-t)`. -/
theorem reflN_dOp (hk : 2 ≤ k) (hs : IsLoopSmooth S) (hs' : IsLoopSmooth (negLoop S)) (u : Fin n → H (k + 1) hδ) :
    reflN n k hδ (dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) u) = -dOp k hδ (matJ b J) (matS b (negLoop S)) (isCoef_matS hs') (reflN n (k + 1) hδ u) := funext fun i => by
  rw [reflN_apply, Pi.neg_apply, SFT.Fredholm.dOp_apply, SFT.Fredholm.dOp_apply, SFT.Fredholm.tOp_apply, SFT.Fredholm.tOp_apply, map_add, map_sum, reflN_apply, GWMemoir.Neck.dsH_reflH_neg, neg_add, neg_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_add, map_smul, reflN_apply, GWMemoir.Neck.dtH_reflH_neg, smul_neg, neg_add, neg_neg, ← reflH_lowH hk,
    reflH_mulF hk (isCoef_matS hs i l) (isCoef_matS hs' i l) fun p => ?_]
  change ⟪b i, S ((-p.2 : ℝ) : S¹) (b l)⟫ = -⟪b i, -S (-(p.2 : S¹)) (b l)⟫
  rw [inner_neg_right, neg_neg, AddCircle.coe_neg]

end Refl

/-! ## 2. Values -/

section Values

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- The value of `∂_s u + J ∂_t u + Z u` at a point depends only on `Z` at this point. -/
theorem val_dOp_congr (hk : 2 ≤ k) {M : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ} {Z Z' : Fin (finrank ℝ V) → Fin (finrank ℝ V) → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (hZ' : IsCoefMat Z') {p : ℝ × ℝ} (h : ∀ i l, Z i l p = Z' i l p) (u : Mdl.Sp V (k + 1) hδ) :
    Mdl.val hk (dOp k hδ M Z hZ u) p = Mdl.val hk (dOp k hδ M Z' hZ' u) p := by
  refine Mdl.ext_inner fun i => ?_
  rw [Mdl.inner_val, Mdl.inner_val, SFT.Fredholm.dOp_apply, SFT.Fredholm.dOp_apply, SFT.Fredholm.tOp_apply, SFT.Fredholm.tOp_apply]
  simp only [Mdl.evC_add, Mdl.evC_smul, Mdl.evC_sum, Mdl.evC_mulF, h]

theorem val_congr_iff (hk : 2 ≤ k) {u v : Mdl.Sp V k hδ} {p : ℝ × ℝ} (h : Mdl.val hk u p = Mdl.val hk v p) (i) : evC hk (u i) p = evC hk (v i) p := by
  rw [← Mdl.inner_val, ← Mdl.inner_val, h]

variable {n : ℕ}

/-- The cut-off function of the neck at a positive end sees only the values for large `s`. -/
theorem psiP_congr (hk : 2 ≤ k) {u v : Fin n → H k hδ} {L R : ℝ} (hR : L + 3 < R) (h : ∀ i (p : ℝ × ℝ), L < p.1 → evC hk (u i) p = evC hk (v i) p) : psiP n k hδ R u = psiP n k hδ R v := funext fun i => by
  have p1 : ∀ w : Fin n → H k hδ, psiP n k hδ R w i = SFT.Fredholm.mulF k hδ _ (SFT.Fredholm.isCoef_of_s (mult_shift_all mult_psi R)) (w i) := fun w => by
    refine Eq.trans ?_ ((shH_cut_shH mult_psi R (w i)).trans (mulF_eq_mulHL (mult_shift_all mult_psi R) (w i)).symm)
    change ((B n k hδ R).symm (psi₂ n k hδ (B n k hδ R (w, 0)))).1 i = _
    rw [B_symm_apply]; rfl
  rw [p1, p1]
  refine evC_injective hk (funext fun p => ?_)
  rw [Mdl.evC_mulF, Mdl.evC_mulF]
  by_cases hp : L < p.1
  · rw [h i p hp]
  · rw [psi_zero (p.1 - R) (by rw [abs_of_neg (by linarith)]; linarith), zero_mul, zero_mul]

/-- The same at a negative end. -/
theorem psiM_congr (hk : 2 ≤ k) {u v : Fin n → H k hδ} {L R : ℝ} (hR : L + 3 < R) (h : ∀ i (p : ℝ × ℝ), p.1 < -L → evC hk (u i) p = evC hk (v i) p) : psiM n k hδ R u = psiM n k hδ R v := funext fun i => by
  have p1 : ∀ w : Fin n → H k hδ, psiM n k hδ R w i = SFT.Fredholm.mulF k hδ _ (SFT.Fredholm.isCoef_of_s (mult_shift_all mult_psi (-R))) (w i) := fun w => by
    have := shH_cut_shH (k := k) (hδ := hδ) mult_psi (-R) (w i)
    rw [neg_neg] at this
    refine Eq.trans ?_ (this.trans (mulF_eq_mulHL (mult_shift_all mult_psi (-R)) (w i)).symm)
    change ((B n k hδ R).symm (psi₂ n k hδ (B n k hδ R (0, w)))).2 i = _
    rw [B_symm_apply]; rfl
  rw [p1, p1]
  refine evC_injective hk (funext fun p => ?_)
  rw [Mdl.evC_mulF, Mdl.evC_mulF]
  by_cases hp : p.1 < -L
  · rw [h i p hp]
  · rw [psi_zero (p.1 - -R) (by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith), zero_mul, zero_mul]

end Values

/-! ## 3. One end of a surface -/

section One

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}

/-- The operator `∂_s + J ∂_t + S(t)` of a frame, on the whole cylinder. -/
def _root_.SFT.EndSystem.EndBundle.Frame.cylOp (Φ : B.Frame V A) (ℓ m : ℕ) : Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le →L[ℝ] Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le :=
  dOp (ℓ + m) (W.w_pos m Φ.x).le (matJ (Mdl.bas V) Φ.J₀) (matS (Mdl.bas V) Φ.S) (isCoef_matS Φ.smooth_S)

variable (hB hℓ m) in
/-- **The maps of one end** at a puncture: the extension `e` of sections, the extension `e'` of forms and the restriction `r`. -/
theorem exists_oneEnd (hA : B.IsZeroOrder A) (Φ : B.Frame V A) (hΓ : Φ.x ∈ W.Γ) (hU : Φ.x ∈ Φ.U) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    ∃ (C : Φ.EndCut) (M : Φ.EndMaps C hB hℓ m), IsCompactOperator (D m ∘L M.eS - M.eF ∘L Φ.cylOp ℓ m) ∧
      ∃ L : ℝ, ∀ v (p : ℝ × ℝ), L < p.1 → Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (M.rS (M.eS v)) p = Mdl.val (show 2 ≤ ℓ + m + 1 by omega) v p := by
  obtain ⟨C⟩ := Φ.exists_endCut hU
  obtain ⟨M⟩ := Φ.nonempty_endMaps C hB hℓ m hΓ hU
  refine ⟨C, M, ?_, ?_⟩
  · have h1 := isCompactOperator_of_raises (Φ.raises_extend (m := m) hA C hD (eS := M.eS) (eF := M.eF) M.eS_apply M.eF_apply)
    have h2 : M.eF ∘L Φ.cylOp ℓ m = M.eF ∘L Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le := ContinuousLinearMap.ext fun u => B.ev_inj fun y => by
      have hk : 2 ≤ ℓ + m := by omega
      change B.ev hℓ m y (M.eF _) = B.ev hℓ m y (M.eF _)
      rw [M.eF_apply, M.eF_apply]
      refine congrArg _ ?_
      by_cases hs : y ∈ tsupport C.χ.χ
      · by_cases hy : y ∈ W.pts
        · rw [pushF, pushF, Φ.push_pt C.χ hk _ hy, Φ.push_pt C.χ hk _ hy]
        · obtain ⟨p, hpU, hp, hpy⟩ := Φ.exists_cyl (C.χ.supp hs) hy
          have h3 : Φ.push C.χ.χ hk (Φ.cylOp ℓ m u) y = Φ.push C.χ.χ hk (Mdl.capOp Φ.J₀ Φ.loop (ℓ + m) (W.w_pos m Φ.x).le u) y := by
            rw [push, push, ← hp, Mdl.pval_expPolar, Mdl.pval_expPolar]
            refine congrArg _ (congrArg _ (val_dOp_congr hk _ _ (fun i l => ?_) u))
            exact (SFT.Fredholm.SmLoop.canZ_right (Mdl.zeroLoop V) Φ.loop i l (by linarith [C.ge p ⟨hpU.1, hpy.symm ▸ hs⟩])).symm
          simp only [pushF, if_neg hy]
          exact congrArg _ h3
      · rw [Φ.pushF_off C.χ hk _ hs, Φ.pushF_off C.χ hk _ hs]
    rw [h2]; exact h1
  · obtain ⟨-, L, -, hL⟩ := C.isCoef_cc (Or.inl hΓ) hU
    refine ⟨L, fun v p hp => ?_⟩
    have hk : 2 ≤ ℓ + m + 1 := by omega
    have h1 := congrArg (fun w => Mdl.val hk w p) (M.secs_two v)
    have h2 : Mdl.val hk (M.rS (M.eS v) + M.kS (M.kS v)) p = Mdl.val hk (M.rS (M.eS v)) p + Mdl.val hk (M.kS (M.kS v)) p := map_add (Mdl.valL hk p) _ _
    beta_reduce at h1
    rwa [h2, M.kS_apply, hL p hp, zero_smul, add_zero] at h1

/-- At another puncture the extension vanishes for large `s`. -/
theorem rS_eS_ne {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {Φ : B.Frame V A} {Φ' : B.Frame V' A} (hx : Φ.x ≠ Φ'.x) (hΓ : Φ'.x ∈ W.Γ) {C : Φ.EndCut} {C' : Φ'.EndCut} (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps C' hB hℓ m) :
    ∃ L : ℝ, ∀ v (p : ℝ × ℝ), L < p.1 → Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (M'.rS (M.eS v)) p = 0 := by
  have h1 : Φ'.x ∉ tsupport C.χ.χ := fun h => hx (Φ.pt _ (C.χ.supp h) (Or.inl hΓ)).symm
  obtain ⟨s, hs⟩ := Φ'.exists_ge ((isClosed_tsupport C.χ.χ).isOpen_compl.mem_nhds h1)
  refine ⟨s, fun v p hp => ?_⟩
  obtain ⟨h2, h3, -⟩ := hs p hp.le
  rw [M'.rS_apply, Frame.rd, if_pos h2, M.eS_apply, Φ.push_off C.χ _ _ h3, map_zero, smul_zero]

end One

/-! ## 4. The punctures of a floor -/

section Many

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ}
variable {𝒩 : Type*} {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)]

theorem dOp_loop {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S S' : C(S¹, V →L[ℝ] V)} (h : S = S') (hs : IsLoopSmooth S) (hs' : IsLoopSmooth S') :
    dOp k hδ (matJ b J) (matS b S) (isCoef_matS hs) = dOp k hδ (matJ b J) (matS b S') (isCoef_matS hs') := by subst h; rfl

variable (hB hℓ m) in
/-- **The positive punctures of a floor.** At the puncture `n` the frame has the complex structure `J_n`, the loop `S_n` and the weight `δ_n`. -/
theorem exists_ends_pos (hA : B.IsZeroOrder A) (Φ : ∀ n, B.Frame (V n) A) (hΓ : ∀ n, (Φ n).x ∈ W.Γ) (hU : ∀ n, (Φ n).x ∈ (Φ n).U) (hx : Injective fun n => (Φ n).x) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) {J : ∀ n, ComplexStr (V n)} {S : ∀ n, C(S¹, V n →L[ℝ] V n)} {δ : 𝒩 → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hs : ∀ n, IsLoopSmooth (S n))
    (eJ : ∀ n, (Φ n).J₀ = J n) (eS : ∀ n, (Φ n).S = S n) (eδ : ∀ n, W.w m (Φ n).x = δ n) :
    ∃ (e : ∀ n, Mdl.Sp (V n) (ℓ + m + 1) (hδ n) →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (e' : ∀ n, Mdl.Sp (V n) (ℓ + m) (hδ n) →L[ℝ] (B.sp ℓ hℓ) m) (r : ∀ n, (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp (V n) (ℓ + m + 1) (hδ n)),
      SurfaceEnds (D m) (fun n => halfD (Mdl.bas (V n)) (J n) (ℓ + m) (hδ n) (hs n)) (fun n => psiP (finrank ℝ (V n)) (ℓ + m + 1) (hδ n)) e e' r := by
  obtain rfl : (fun n => (Φ n).J₀) = J := funext eJ
  obtain rfl : (fun n => (Φ n).S) = S := funext eS
  obtain rfl : (fun n => W.w m (Φ n).x) = δ := funext eδ
  have hk : 2 ≤ ℓ + m + 1 := by omega
  choose C M h1 L hL using fun n => exists_oneEnd m hB hℓ hA (Φ n) (hΓ n) (hU n) hD
  refine ⟨fun n => (M n).eS, fun n => (M n).eF, fun n => (M n).rS, fun n => ?_, fun n => ?_, fun n n' hn => ?_⟩
  · exact h1 n
  · filter_upwards [eventually_gt_atTop (L n + 3)] with R hR v
    exact psiP_congr hk hR fun i p hp => val_congr_iff hk (hL n v p hp) i
  · obtain ⟨L', hL'⟩ := rS_eS_ne (fun h => hn (hx h).symm) (hΓ n) (M n') (M n)
    filter_upwards [eventually_gt_atTop (L' + 3)] with R hR v
    refine (psiP_congr (v := 0) hk hR fun i p hp => val_congr_iff hk ((hL' v p hp).trans ?_) i).trans (map_zero _)
    exact (map_zero (Mdl.valL hk p)).symm

variable (hB hℓ m) in
/-- **The negative punctures of a floor.** The coordinate of the frame runs against the cylinder over the periodic orbit: if `S_n` is the loop of this cylinder, the frame has the loop `S~_n(t) = -S_n(-t)`. The extension of forms has the opposite sign. -/
theorem exists_ends_neg (hA : B.IsZeroOrder A) (Φ : ∀ n, B.Frame (V n) A) (hΓ : ∀ n, (Φ n).x ∈ W.Γ) (hU : ∀ n, (Φ n).x ∈ (Φ n).U) (hx : Injective fun n => (Φ n).x) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) {J : ∀ n, ComplexStr (V n)} {S : ∀ n, C(S¹, V n →L[ℝ] V n)} {δ : 𝒩 → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hs : ∀ n, IsLoopSmooth (S n))
    (eJ : ∀ n, (Φ n).J₀ = J n) (eS : ∀ n, (Φ n).S = negLoop (S n)) (eδ : ∀ n, W.w m (Φ n).x = δ n) :
    ∃ (e : ∀ n, Mdl.Sp (V n) (ℓ + m + 1) (hδ n) →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (e' : ∀ n, Mdl.Sp (V n) (ℓ + m) (hδ n) →L[ℝ] (B.sp ℓ hℓ) m) (r : ∀ n, (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] Mdl.Sp (V n) (ℓ + m + 1) (hδ n)),
      SurfaceEnds (D m) (fun n => halfD (Mdl.bas (V n)) (J n) (ℓ + m) (hδ n) (hs n)) (fun n => psiM (finrank ℝ (V n)) (ℓ + m + 1) (hδ n)) e e' r := by
  obtain rfl : (fun n => (Φ n).J₀) = J := funext eJ
  obtain rfl : (fun n => W.w m (Φ n).x) = δ := funext eδ
  have hk : 2 ≤ ℓ + m + 1 := by omega
  choose C M h1 L hL using fun n => exists_oneEnd m hB hℓ hA (Φ n) (hΓ n) (hU n) hD
  refine ⟨fun n => (M n).eS ∘L reflN _ _ (hδ n), fun n => -((M n).eF ∘L reflN _ _ (hδ n)), fun n => reflN _ _ (hδ n) ∘L (M n).rS, fun n => ?_, fun n => ?_, fun n n' hn => ?_⟩
  · have e1 : D m ∘L (M n).eS ∘L reflN _ _ (hδ n) - -((M n).eF ∘L reflN _ _ (hδ n)) ∘L halfD (Mdl.bas (V n)) (Φ n).J₀ (ℓ + m) (hδ n) (hs n) ∘L ContinuousLinearMap.inl ℝ (Mdl.Sp (V n) (ℓ + m + 1) (hδ n)) PUnit.{1} =
        (D m ∘L (M n).eS - (M n).eF ∘L (Φ n).cylOp ℓ m) ∘L reflN _ _ (hδ n) := ContinuousLinearMap.ext fun u => by
      change D m ((M n).eS (reflN _ _ (hδ n) u)) - -((M n).eF (reflN _ _ (hδ n) (dOp (ℓ + m) (hδ n) _ _ (isCoef_matS (hs n)) u))) = D m ((M n).eS (reflN _ _ (hδ n) u)) - (M n).eF ((Φ n).cylOp ℓ m (reflN _ _ (hδ n) u))
      rw [reflN_dOp (by omega) (hs n) (isLoopSmooth_negLoop (hs n)), map_neg, neg_neg, cylOp, dOp_loop (eS n) (Φ n).smooth_S (isLoopSmooth_negLoop (hs n))]
    exact e1 ▸ (h1 n).comp_clm _
  · filter_upwards [eventually_gt_atTop (L n + 3)] with R hR v
    refine psiM_congr hk hR fun i p hp => ?_
    change evC hk (reflH 0 0 ((M n).rS ((M n).eS (reflN _ _ (hδ n) v)) i)) p = _
    rw [evC_reflH, val_congr_iff hk (hL n _ (-p) (by change L n < -p.1; linarith)) i, ← evC_reflH, ← reflN_apply, reflN_reflN]
  · obtain ⟨L', hL'⟩ := rS_eS_ne (fun h => hn (hx h).symm) (hΓ n) (M n') (M n)
    filter_upwards [eventually_gt_atTop (L' + 3)] with R hR v
    refine (psiM_congr (v := 0) hk hR fun i p hp => ?_).trans (map_zero _)
    change evC hk (reflH 0 0 ((M n).rS ((M n').eS (reflN _ _ (hδ n') v)) i)) p = _
    rw [evC_reflH, val_congr_iff (v := 0) hk ((hL' _ (-p) (by change L' < -p.1; linarith)).trans (map_zero (Mdl.valL hk (-p))).symm) i]
    exact (map_zero (evL hk (-p))).trans (map_zero (evL hk p)).symm

end Many

/-! ## 5. Further parameters -/

section Lift

variable {𝒩 : Type*} {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
variable {E E₁ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n}

/-- **Further parameters**: an operator `T₁` on `E₁` which is `T` on the subspace `E`, `j` the inclusion and `q` a projection, has the same ends. For the operator of a floor `E₁` contains all asymptotic constants. -/
theorem SurfaceEnds.lift {T : E →L[ℝ] F} (h : SurfaceEnds T D ψ e e' r) {T₁ : E₁ →L[ℝ] F} {j : E →L[ℝ] E₁} {q : E₁ →L[ℝ] E} (hj : ∀ x, T₁ (j x) = T x) (hq : ∀ x, q (j x) = x) :
    SurfaceEnds T₁ D ψ (fun n => j ∘L e n) e' (fun n => r n ∘L q) where
  ext := fun n => by
    have e1 : T₁ ∘L j ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n) = T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n) := ContinuousLinearMap.ext fun x => congrArg (· - _) (hj (e n x))
    exact e1 ▸ h.ext n
  res_self := fun n => (h.res_self n).mono fun R hR x => by
    change ψ n R (r n (q (j (e n x)))) = _
    rw [hq, hR]
  res_ne := fun n n' hn => (h.res_ne n n' hn).mono fun R hR x => by
    change ψ n R (r n (q (j (e n' x)))) = _
    rw [hq, hR]

end Lift

end SFT.Orientation
