import SFT.Orientation.NeckMapRate

/-!
# The coefficient on the necks of a glued map is near the asymptotic one

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3.

* `NeckSurf.term_eq`: the term of order zero of the linearization at a map, on a neck.
* **`zn_rate`**: if the maps on a neck tend to an orbit cylinder (or to a point) and the two frames tend to the frame along the orbit, all with the factor `ρ`, then the coefficient `zn` of the linearized operator tends to the loop `S` of the asymptotic operator with the factor `ρ`.
* `frame_rate`: the frames at the two punctures, read on the neck, if they tend to their limits with all derivatives.
* **`eventually_small_coef`**: `zn - S`, cut off for `3 ≤ |s| ≤ 4`, is bounded by `c ρ^{-1}` in `C^k`, for every `c > 0` and every `k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Orbit

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndBundle NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {Jt : H.CompatibleJ} {κ : Type} [Fintype κ] [DecidableEq κ] {Ψ : Q → κ → ℝ} (𝒜 : Ambient Jt Ψ)
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap Jt.Jtilde a u}
  {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {J : ∀ i, ComplexStr (V i)}
  {Φ : Bool → ∀ i, (mapBundle 𝒜 h).Frame (V i) (mapTerm 𝒜 a u)}

section One

variable {X' : NodedSurface} {W' : EndSystem X'} {a' : X'.S → ℝ} {u' : X'.S → Q} {h' : W'.IsSmoothCylMap Jt.Jtilde a' u'} {R : 𝒩 → ℝ}
  {al : SurfLoc (mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (mapTerm 𝒜 a' u')} (N : NeckSurf al Φ J R) {i : 𝒩} {q : ℝ × ℝ}

/-- **The term of order zero on a neck**, in terms of the derivatives of the map. -/
theorem NeckSurf.term_eq (hq : |q.1| < 6) (c : ℝ × (κ → ℝ)) : ContinuousLinearMap.apply ℝ (ℝ × (κ → ℝ)) (N.vs i (N.pt i q)) ∘L mapTerm 𝒜 a' u' (N.pt i q) =
    𝒜.zB (Ψ (u' (N.pt i q))) (fderiv ℝ (fun p => ambMap Ψ a' u' (N.pt i p) - c) q (1, 0), fderiv ℝ (fun p => ambMap Ψ a' u' (N.pt i p) - c) q (0, 1)) := by
  have hy := N.free i _ (NeckSurf.pt_mem (N := N) (i := i) hq)
  have hd := (smooth_ambMap 𝒜 (h'.smooth _ hy).1 (h'.smooth _ hy).2).mdifferentiableAt (by simp)
  obtain ⟨e1, e2⟩ := NeckSurf.d_pt (N := N) (i := i) hq hd
  refine ContinuousLinearMap.ext fun w => ?_
  rw [fderiv_sub_const, e1, e2]
  exact mapTerm_apply 𝒜 _ _ _

end One

/-! ## 1. The limit of the coefficient -/

variable {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} (hρ : ∀ᶠ n in l, 1 ≤ ρ n) {c₀ : ℝ} (hc : Tendsto (fun n => (ρ n)⁻¹) l (𝓝 c₀))
  {X' : ι → NodedSurface} {W' : ∀ n, EndSystem (X' n)} {a' : ∀ n, (X' n).S → ℝ} {u' : ∀ n, (X' n).S → Q} {h' : ∀ n, (W' n).IsSmoothCylMap Jt.Jtilde (a' n) (u' n)} {R : ι → 𝒩 → ℝ}
  {al : ∀ n, SurfLoc (mapBundle 𝒜 h) (mapBundle 𝒜 (h' n)) (mapTerm 𝒜 a u) (mapTerm 𝒜 (a' n) (u' n))} (N : ∀ n, NeckSurf (al n) Φ J (R n)) (i : 𝒩)
  {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q₁ : ℝ → Q} (h1 : CylEndAt W Jt.Jtilde a u x φ A c q₁) {S : SmLoop (V i)} {G : ℝ → V i →L[ℝ] ℝ × (κ → ℝ)} {L : ℝ → ℝ × (κ → ℝ) →L[ℝ] V i}
  (Fr : LoopFrame 𝒜 (J i) S.1 (fun t => Ψ (q₁ t)) G L)
  (hΛ : ∀ n q, |q.1| < 6 → (N n).Λ i ((N n).pt i q) = cxAvg (𝒜.aP (Ψ (u' n ((N n).pt i q)))) (𝒜.aK (Ψ (u' n ((N n).pt i q)))) (J i).J (NeckGlue.midN Φ (R n) i q))

include hρ hc h1 Fr hΛ in
/-- **The coefficient on the neck** tends to the loop of the asymptotic operator. -/
theorem zn_rate {y : ℝ × ℝ} (hy : |y.1| < 6) (C : ι → ℝ) (hU : RateConv l ρ (fun n q => ambMap Ψ (a' n) (u' n) ((N n).pt i q) - (C n, 0)) (fun q => (A * q.1 + c, Ψ (q₁ q.2))) y)
    (hF : ∀ b, RateConv l ρ (fun n q => (Φ b i).Λ (nkPt Φ (R n) b i q)) (fun q => G q.2) y) : RateConv l ρ (fun n q => (N n).zn i q) (fun q => S.1 (q.2 : S¹)) y := by
  have ev : ∀ᶠ q : ℝ × ℝ in 𝓝 y, |q.1| < 6 := (continuous_abs.comp continuous_fst).continuousAt.eventually (gt_mem_nhds hy)
  have ev' : ∀ᶠ p : ι × (ℝ × ℝ) in l ×ˢ 𝓝 y, |p.2.1| < 6 := tendsto_snd.eventually ev
  have hu : RateConv l ρ (fun n q => Ψ (u' n ((N n).pt i q))) (fun q => Ψ (q₁ q.2)) y := (RateConv.clm hρ hc (ContinuousLinearMap.snd ℝ ℝ (κ → ℝ)) hU).congr (Eventually.of_forall fun p => by simp [ambMap]) (Eventually.of_forall fun q => rfl)
  have eP : ∀ t, 𝒜.aP (Ψ (q₁ t)) = G t ∘L L t := fun t => ContinuousLinearMap.ext fun w => (Fr.proj t w).symm
  have eK : ∀ t, 𝒜.aK (Ψ (q₁ t)) = G t ∘L ((J i).J ∘L L t) := fun t => ContinuousLinearMap.ext fun w => by
    rw [Ambient.aK, ContinuousLinearMap.comp_apply, eP]; exact Fr.complex t _
  have hP : RateConv l ρ (fun n q => 𝒜.aP (Ψ (u' n ((N n).pt i q)))) (fun q => G q.2 ∘L L q.2) y := (hu.smooth_comp 𝒜.contDiff_aP hρ hc).congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun q => (eP q.2).symm)
  have hK : RateConv l ρ (fun n q => 𝒜.aK (Ψ (u' n ((N n).pt i q)))) (fun q => G q.2 ∘L ((J i).J ∘L L q.2)) y := (hu.smooth_comp 𝒜.contDiff_aK hρ hc).congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun q => (eK q.2).symm)
  have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => NeckGlue.chiN q.1 := Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_fst).div_const 2)
  have hL : RateConv l ρ (fun n q => (N n).Λ i ((N n).pt i q)) (fun q => G q.2) y :=
    (cxAvg_rate hρ hc Fr.inv (J i).sq hP hK hχ (hF true) (hF false)).congr (ev'.mono fun p hp => hΛ p.1 p.2 hp) EventuallyEq.rfl
  have hL' : RateConv l ρ (fun n q => (N n).Λ' i ((N n).pt i q)) (fun q => L q.2) y := inv_rate hρ hc Fr.inv hP hL Fr.smooth_L
    (ev'.mono fun p hp v => (N p.1).inv i _ (NeckSurf.pt_mem hp) v) (ev'.mono fun p hp v => (N p.1).proj i _ (NeckSurf.pt_mem hp) v)
  have hg := h1.smooth_loop 𝒜
  -- the term of order zero
  have hA : RateConv l ρ (fun n q => ContinuousLinearMap.apply ℝ (ℝ × (κ → ℝ)) ((N n).vs i ((N n).pt i q)) ∘L mapTerm 𝒜 (a' n) (u' n) ((N n).pt i q)) (fun q => 𝒜.zB (Ψ (q₁ q.2)) ((A, 0), (0, deriv (fun t => Ψ (q₁ t)) q.2))) y := by
    refine ((hu.prodMk ((hU.fderiv_apply hρ hc (1, 0)).prodMk (hU.fderiv_apply hρ hc (0, 1)))).smooth_comp 𝒜.contDiff_zB hρ hc).congr (ev'.mono fun p hp => (N p.1).term_eq 𝒜 hp _) (Eventually.of_forall fun q => ?_)
    have hd : HasFDerivAt (fun q : ℝ × ℝ => ((A * q.1 + c, Ψ (q₁ q.2)) : ℝ × (κ → ℝ))) ((A • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun t => Ψ (q₁ t)) q.2)) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      ((hasFDerivAt_fst.const_mul A).add_const c).prodMk (((hg.differentiable (by simp)) q.2).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd)
    simp only [hd.fderiv]
    congr 2 <;> ext <;> simp
  exact coef_rate hρ hc Fr.inv hK hL Fr.smooth_G hA (S := fun t => S.1 (t : S¹)) (fun t v => Fr.eq_zB h1 t v) hL'

omit [Fintype κ] [DecidableEq κ] in
/-- **A frame read on the neck** tends to its limit with the factor `e^{δ'R}`; at the second puncture the coordinates are `(R - s, -t)`. -/
theorem frame_rate {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} (Θ : B.Frame V A) (hU : Θ.x ∈ Θ.U)
    {G : ℝ → V →L[ℝ] F} (hG : ContDiff ℝ ∞ G) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : δ' < δ) (hr : ∀ k, P1WiEnd k δ fun p => Θ.Λ (X.polar Θ.φ p) - G p.2) {r : ι → ℝ} (hR : Tendsto r l atTop) (b : Bool) (y : ℝ × ℝ) :
    RateConv l (fun n => Real.exp (δ' * r n)) (fun n q => Θ.Λ (X.polar Θ.φ (pos b (r n) q))) (fun q => G (bif b then q.2 else -q.2)) y := by
  obtain ⟨s, hs⟩ := Θ.hφ.exists_smooth_polar (h := Θ.Λ) (by
    filter_upwards [EndSystem.eventually_ne_notMem (W := W) Θ.x, nhdsWithin_le_nhds (Θ.isOpen.mem_nhds hU)] with z h1 h2 using Θ.smooth z h2 h1)
  have key := RateConv.of_end hR hδ hδ' (f := fun p => Θ.Λ (X.polar Θ.φ p)) (a := s) (fun p hp => (hs p (le_of_lt hp)).2.2.contDiffWithinAt) hG hr
  cases b
  · refine ((key (-y.1, -y.2)).comp_right (τ := fun q : ℝ × ℝ => (-q.1, -q.2)) (Eventually.of_forall fun _ => by fun_prop)).congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun q => rfl)
    change Θ.Λ (X.polar Θ.φ (r p.1 - p.2.1, -p.2.2)) = Θ.Λ (X.polar Θ.φ (-p.2.1 + r p.1, -p.2.2))
    rw [neg_add_eq_sub]
  · exact key y

/-! ## 2. The bound for the difference, with a cut-off -/

/-- `1` for `|s| ≤ 3`, `0` for `|s| ≥ 4`. -/
def cut34 (s : ℝ) : ℝ := stdCutoff (2 * s - 7) * stdCutoff (-(2 * s) - 7)

theorem cut34_one {s : ℝ} (h : |s| ≤ 3) : cut34 s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [cut34, isCutoff_stdCutoff.one_of_le _ (by linarith), isCutoff_stdCutoff.one_of_le _ (by linarith), mul_one]
theorem cut34_zero {s : ℝ} (h : 4 ≤ |s|) : cut34 s = 0 := by
  rcases le_abs.1 h with h1 | h1
  · rw [cut34, isCutoff_stdCutoff.zero_of_ge (by linarith), zero_mul]
  · rw [cut34, isCutoff_stdCutoff.zero_of_ge (s := -(2 * s) - 7) (by linarith), mul_zero]
theorem contDiff_cut34 : ContDiff ℝ ∞ cut34 :=
  (isCutoff_stdCutoff.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (isCutoff_stdCutoff.smooth.comp ((contDiff_const.mul contDiff_id).neg.sub contDiff_const))

include hρ hc h1 Fr hΛ in
/-- **`zn - S` is small in `C^k` on a long neck.** With `ρ_n = e^{δR_n}` the bound is `ε e^{-δR_n}`, for every `ε > 0`. -/
theorem eventually_small_coef (C : ι → ℝ) (hU : ∀ y : ℝ × ℝ, |y.1| < 6 → RateConv l ρ (fun n q => ambMap Ψ (a' n) (u' n) ((N n).pt i q) - (C n, 0)) (fun q => (A * q.1 + c, Ψ (q₁ q.2))) y)
    (hF : ∀ b (y : ℝ × ℝ), |y.1| < 6 → RateConv l ρ (fun n q => (Φ b i).Λ (nkPt Φ (R n) b i q)) (fun q => G q.2) y) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ D : ℝ × ℝ → V i →L[ℝ] V i, IsCoefMat (matG D) ∧ (∀ q : ℝ × ℝ, |q.1| ≤ 3 → D q = (N n).zn i q - S.1 (q.2 : S¹)) ∧ (∀ q : ℝ × ℝ, 4 < |q.1| → D q = 0) ∧ ∀ j m, CkLe k (ε * (ρ n)⁻¹) (matG D j m) := by
  let D : ι → ℝ × ℝ → V i →L[ℝ] V i := fun n p => cut34 p.1 • if |p.1| < 6 then (N n).zn i p - S.1 (p.2 : S¹) else 0
  have z : ∀ n (p : ℝ × ℝ), 4 < |p.1| → D n p = 0 := fun n p hp => by simp only [D]; rw [cut34_zero hp.le, zero_smul]
  have sS : ContDiff ℝ ∞ fun q : ℝ × ℝ => S.1 (q.2 : S¹) := ContDiff.comp (g := fun t : ℝ => S.1 (t : S¹)) S.2.2 contDiff_snd
  have ev : ∀ {y : ℝ × ℝ}, |y.1| < 6 → ∀ᶠ q : ℝ × ℝ in 𝓝 y, |q.1| < 6 := fun hy => (continuous_abs.comp continuous_fst).continuousAt.eventually (gt_mem_nhds hy)
  have s : ∀ n, ContDiff ℝ ∞ (D n) := fun n => contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : |p.1| < 6
    · refine ((contDiff_cut34.contDiffAt.comp p contDiffAt_fst).smul ((NeckSurf.smooth_zn (N := N n) (i := i) (isZeroOrder_mapTerm 𝒜 (h' n)) hp).sub sS.contDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [ev hp] with r hr
      simp only [D]; rw [if_pos hr]; rfl
    · refine (contDiffAt_const (c := (0 : V i →L[ℝ] V i))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds (show (4 : ℝ) < |p.1| by linarith [not_lt.1 hp])] with r hr using z n r hr
  have per : ∀ n s t, D n (s, t + 1) = D n (s, t) := fun n s t => by
    simp only [D, NeckSurf.zn_per, show ((t + 1 : ℝ) : S¹) = (t : S¹) by rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]]
  have t : ∀ n j m, IsTest (matG (D n) j m) := fun n j m => ⟨contDiff_const.inner ℝ ((s n).clm_apply contDiff_const), fun s t => by simp only [matG, per], 4, fun s t h => by rw [matG, z n _ h, _root_.zero_apply, inner_zero_right]⟩
  have r : ∀ j m (y : ℝ × ℝ), |y.1| ≤ 4 → RateConv l ρ (fun n => matG (D n) j m) (fun _ => 0) y := fun j m y hy => by
    have hy' : |y.1| < 6 := by linarith
    have r1 := zn_rate 𝒜 hρ hc N i h1 Fr hΛ hy' C (hU y hy') fun b => hF b y hy'
    have hq : ContDiff ℝ ∞ fun q : ℝ × ℝ => (cut34 q.1, S.1 (q.2 : S¹)) := (contDiff_cut34.comp contDiff_fst).prodMk sS
    have r2 := ((RateConv.const (l := l) (ρ := ρ) (y := y) (Eventually.of_forall fun _ => hq.contDiffAt)).prodMk r1).smooth_comp
      (φ := fun p : (ℝ × (V i →L[ℝ] V i)) × (V i →L[ℝ] V i) => inner ℝ (Mdl.bas (V i) j) ((p.1.1 • (p.2 - p.1.2)) (Mdl.bas (V i) m))) (contDiff_const.inner ℝ ((contDiff_fst.fst.smul (contDiff_snd.sub contDiff_fst.snd)).clm_apply contDiff_const)) hρ hc
    refine r2.congr ((tendsto_snd.eventually (ev hy')).mono fun p hp => ?_) (Eventually.of_forall fun q => by simp)
    simp only [matG, D]; rw [if_pos hp]
  have key : ∀ j m, ∀ᶠ n in l, CkLe k (ε * (ρ n)⁻¹) (matG (D n) j m) := fun j m => RateConv.eventually_ckLe hρ hc (a := 4) (Eventually.of_forall fun n => ⟨(t n j m).smooth, (t n j m).periodic⟩) (fun n p hp => by rw [matG, z n _ hp, _root_.zero_apply, inner_zero_right]) (r j m) k hε
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun m => key j m] with n hn
  exact ⟨D n, fun j m => isCoef_of_isTest (t n j m), fun q hq => by simp only [D]; rw [cut34_one hq, one_smul, if_pos (by linarith)], z n, hn⟩

end SFT.Orientation
