import SFT.Building.EndSpacesLocal
import SFT.Building.TransitionFrame

/-!
# The transition between two charts: the new map on the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248,
no. 1179, the proof of Theorem 3.13.

* `EndSystem.exists_cylOp`: for a chart `a` of the covering, the operator `h ↦ c(s) (h(σ_a(s, t)) - h(z_a))` into the functions on the cylinder with arbitrary weights, `c` with compact support.
* **`EndSystem.surfScAt_ev`**: `(u, y) ↦ u(y)` is sc-smooth near every point `y` which is not in `W`, for arbitrary weights.
* `surfScAt_mapOf`, **`surfScAt_preVec`**, **`surfScAt_repVal`**: the maps `(m, h) ↦ q_m + h`, the interpolation on the necks and the values of the glued maps `w_x`, up to the shift of the floor, at
  the points which are neither punctures nor nodal points.
* `MovedPoints.exists_rep`: smooth representatives of `φ_p⁻¹(y)` near `(p₀, y)`; **`MovedPoints.Heights.surfScAt_newVal`**: the new map `(-lev_j(p)) ∗ w_p(φ_p⁻¹(y))` is sc-smooth near `(p₀, y)`
  for every point `y` of `S'°` which is neither a puncture nor a nodal point, for arbitrary weights and all `p` near `p₀`, not only with `r ≥ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)
open SFT.Fredholm (theta raise theta_eq_one contDiff_theta val_raise)

noncomputable section

namespace SFT

private instance finrankCC : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-- A map with a differentiable left inverse near `y₀` has an injective differential. -/
lemma injective_mfderiv_of_leftInverse {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {S' : Type*} [TopologicalSpace S']
    [ChartedSpace A S'] {g : S → S'} {σ : S' → S} {y₀ : S} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, A) g y₀) (hσ : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, E2) σ (g y₀)) (h : ∀ᶠ y in 𝓝 y₀, σ (g y) = y) :
    Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, A) g y₀) := by
  have h1 := mfderiv_comp y₀ hσ hg
  have h2 : σ ∘ g =ᶠ[𝓝 y₀] id := h
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  have e : ∀ v : E2, v = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E2) σ (g y₀) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, A) g y₀ v) := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  intro v w hvw
  exact (e v).trans ((congrArg _ hvw).trans (e w).symm)

/-! ## 1. The elements of the sc-Banach space, away from the points of `W` -/

namespace EndSystem

variable {X : NodedSurface} (W : EndSystem X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w}

/-- The constant of the chart `a`: `u(x)` for the disc at `x`, `0` for the annuli. -/
def limV : W.cov.Idx → (W.sp F ℓ hℓ) 0 →L[ℝ] F
  | Sum.inl _ => 0
  | Sum.inr x => W.ev F hℓ 0 x.1

lemma ev_rep (a : W.cov.Idx) (u : (W.spR ℓ hℓ) 0) (p : ℝ × ℝ) : Cover.ev hℓ u.1 a p = W.cov.cut a p.1 * (evR hℓ 0 (W.cov.pol a p) u - Cover.lim a fun y => evR hℓ 0 y u) :=
  u.2.1.1 a p

lemma limV_eq (a : W.cov.Idx) (u : (W.sp F ℓ hℓ) 0) : W.limV hℓ a u = ∑ i, Cover.lim a (fun y => evR hℓ 0 y (u i)) • Module.finBasis ℝ F i := by
  rcases a with j | x
  · simp only [limV, Cover.lim, zero_smul, Finset.sum_const_zero]; rfl
  · exact ev_apply u x.1

/-- **A chart of the covering as an operator into the functions on the cylinder**, for arbitrary weights: `u ↦ θ_R(s) χ_a(s) L(u(σ_a(s, t)) - c_a)`. -/
theorem exists_cylOp (a : W.cov.Idx) (R : ℝ) (L : F →L[ℝ] ℝ) : ∃ T : ScOperator (W.sp F ℓ hℓ) (Neck.scCylOff ℓ w w0 wmono), ∀ u p,
    evC (k := ℓ + 0) hℓ (T 0 u) p = theta Neck.stdCutoff R p.1 * (W.cov.cut a p.1 * L (W.ev F hℓ 0 (W.cov.pol a p) u - W.limV hℓ a u)) := by
  have hχ := Neck.isCutoff_stdCutoff
  have e1 : ∀ (u : (W.sp F ℓ hℓ) 0) p, W.cov.cut a p.1 * L (W.ev F hℓ 0 (W.cov.pol a p) u - W.limV hℓ a u) = ∑ i, L (Module.finBasis ℝ F i) * Cover.ev hℓ (u i).1 a p := fun u p => by
    rw [limV_eq, ev_apply, ← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_rep, ← sub_smul, map_smul, smul_eq_mul]; ring
  have hcont : ∀ (p : ℝ × ℝ), ∃ C : (W.sp F ℓ hℓ) 0 →L[ℝ] ℝ, ∀ u, C u = theta Neck.stdCutoff R p.1 * (W.cov.cut a p.1 * L (W.ev F hℓ 0 (W.cov.pol a p) u - W.limV hℓ a u)) := fun p =>
    ⟨theta Neck.stdCutoff R p.1 • (W.cov.cut a p.1 • (L.comp (W.ev F hℓ 0 (W.cov.pol a p) - W.limV hℓ a))), fun u => rfl⟩
  choose C hC using hcont
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := W.sp F ℓ hℓ) (E' := Neck.scCylOff ℓ w w0 wmono)
    (Λ := fun p : ℝ × ℝ => evL (k := ℓ + 0) (hd := Neck.δ_nonneg w w0 wmono 0) hℓ p)
    (fun v hv => evC_injective hℓ (funext fun p => (hv p).trans (map_zero (evL (k := ℓ + 0) (hd := Neck.δ_nonneg w w0 wmono 0) hℓ p)).symm)) C fun m u => by
      have hk : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)
      let r : Fin (Module.finrank ℝ F) → H (ℓ + m) (Neck.δ_nonneg w w0 wmono m) := fun i =>
        raise hχ R (ℓ + m) (Neck.δ_nonneg _ (W.cov.wt_zero a) (W.cov.wt_mono a) m) (Neck.δ_nonneg w w0 wmono m) (Cover.blk (u i).1 a)
      have hr : ∀ i p, evC hk (r i) p = theta Neck.stdCutoff R p.1 * Cover.ev hℓ (u i).1 a p := fun i p => by
        refine congrFun (evC_eq hk _ (g := fun p => theta Neck.stdCutoff R p.1 * Cover.ev hℓ (u i).1 a p) (((contDiff_theta hχ R).continuous.comp continuous_fst).mul (continuous_evC hk _))
          (fun s t => by simp only [Cover.ev, evC_per]) ?_) p
        filter_upwards [val_raise hχ R (Neck.δ_nonneg _ (W.cov.wt_zero a) (W.cov.wt_mono a) m) (Neck.δ_nonneg w w0 wmono m) (Cover.blk (u i).1 a), evC_ae hk (Cover.blk (u i).1 a)] with q h1 h2
        exact h1.trans (congrArg _ h2)
      refine ⟨∑ i, L (Module.finBasis ℝ F i) • r i, fun p => ?_⟩
      have h2 : evC (k := ℓ + 0) hℓ ((Neck.scCylOff ℓ w w0 wmono).toBase m (∑ i, L (Module.finBasis ℝ F i) • r i)) = evC hk (∑ i, L (Module.finBasis ℝ F i) • r i) :=
        evC_congr_val _ _ (Neck.val_toBaseOff ℓ w w0 wmono m _)
      refine (congrFun h2 p).trans ?_
      have h3 : evL hk p (∑ i, L (Module.finBasis ℝ F i) • r i) = ∑ i, L (Module.finBasis ℝ F i) * (theta Neck.stdCutoff R p.1 * Cover.ev hℓ (u i).1 a p) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; exact congrArg _ (hr i p)
      refine h3.trans ?_
      rw [hC, e1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : Cover.ev hℓ ((W.sp F ℓ hℓ).toBase m u i).1 a p = Cover.ev hℓ (u i).1 a p := by
        have h5 : (W.sp F ℓ hℓ).toBase m u i = (W.spR ℓ hℓ).toBase m (u i) := congrFun (finPiScale_toBase (fun _ => (W.spR ℓ hℓ).toScScale) m u) i
        rw [h5]
        exact (congrArg (fun v => Cover.ev hℓ v a p) ((W.cov.blocks ℓ).ofSubspaceScale_coe_toBase (W.cov.isScSubspace_sub hℓ).isClosed m (u i))).trans (congrFun (Cover.ev_toBase hℓ (u i).1 a) p)
      rw [h4]; ring
  exact ⟨T, fun u p => (hT u p).trans (hC p u)⟩

/-- **The values are sc-smooth near every point which is not in `W`**, for arbitrary weights. -/
theorem surfScAt_ev (h3 : 2 ≤ 3) {Z : ScBanach} {O : Set (Z 0)} (hO : IsOpen O) {q : Z 0 → (W.sp F 3 h3) 0} (hq : IsScSmooth O q) {x₀ : Z 0} (hx₀ : x₀ ∈ O) {y₀ : X.S} (hy : y₀ ∉ W.pts) :
    SurfScAt (A := E2) (E := F) w w0 wmono (fun x y => W.ev F h3 0 y (q x)) x₀ y₀ := by
  have hd := isScDomain_open (X := Z) hO
  have hχ := Neck.isCutoff_stdCutoff
  obtain ⟨a, p₀, hc1, hp0, rfl⟩ := W.cov.exists_cut_one hy
  let R : ℝ := |p₀.1|
  let m : ℝ → ℝ := fun s => theta Neck.stdCutoff R s * W.cov.cut a s
  have hm1 : m p₀.1 = 1 := by simp only [m]; rw [theta_eq_one hχ R le_rfl, hc1, one_mul]
  have hms : ContDiff ℝ ∞ m := (contDiff_theta hχ R).mul (W.cov.contDiff_cut a)
  let G : Z 0 → ℝ × ℝ → F := fun x p => m p.1 • (W.ev F h3 0 (W.cov.pol a p) (q x) - W.limV h3 a (q x))
  choose T hT using fun L : F →L[ℝ] ℝ => W.exists_cylOp (w := w) (w0 := w0) (wmono := wmono) h3 a R L
  have hT' : ∀ L x p, evC (k := 3 + 0) h3 (T L 0 (q x)) p = L (G x p) := fun L x p => by
    rw [hT]; simp only [G, m, map_smul, smul_eq_mul]; ring
  have hG : IsScCyl w w0 wmono 3 O G := fun L => ⟨fun x => T L 0 (q x), IsScSmooth.comp hd (isScDomain_univ _) ((T L).isScSmooth (isScDomain_univ _)) hq (mapsTo_univ _ _), fun x _ => by
    filter_upwards [evC_ae (k := 3 + 0) h3 (T L 0 (q x))] with p hp
    exact hp.trans (hT' L x p)⟩
  have hGc : ∀ x, Continuous (G x) := fun x => by
    have e : G x = fun p => ∑ i, evC (k := 3 + 0) h3 (T (p1wiCo F i) 0 (q x)) p • Module.finBasis ℝ F i := funext fun p => by
      simp only [hT']; exact (p1wiCo_sum _).symm
    rw [e]
    exact continuous_finsetSum _ fun i _ => (continuous_evC h3 _).smul continuous_const
  have hGp : ∀ x s t, G x (s, t + 1) = G x (s, t) := fun x s t => by
    simp only [G, Cover.pol, NodedSurface.polar_add_one]
  have hz0 : expPolar p₀ ≠ 0 := expPolar_ne_zero _
  have k1 : ScAt w w0 wmono (fun x z => m (radius z) • (W.ev F h3 0 ((W.cov.ch a).symm z) (q x) - W.limV h3 a (q x))) x₀ (expPolar p₀) :=
    scAt_of_isScCyl hO hG (fun x _ => hGc x) (fun x _ => hGp x) hx₀ hz0 (Eventually.of_forall fun y p hp => by
      rw [← hp, radius_expPolar]; rfl)
  have hl : IsScSmooth (F := ScBanach.const F) O fun x => W.limV h3 a (q x) := by
    obtain ⟨S, hS⟩ := exists_scOp_const (W.limV (F := F) h3 a)
    exact (IsScSmooth.comp hd (isScDomain_univ _) (S.isScSmooth (isScDomain_univ _)) hq (mapsTo_univ _ _)).congr hd fun x _ => hS _
  have hmr : ∀ᶠ z in 𝓝 (expPolar p₀), ContDiffAt ℝ ∞ (fun z => m (radius z)) z ∧ m (radius z) ≠ 0 := by
    have h1 : ∀ᶠ z in 𝓝 (expPolar p₀), z ≠ 0 := isOpen_ne.mem_nhds hz0
    have h2 : ContinuousAt (fun z => m (radius z)) (expPolar p₀) := hms.continuous.continuousAt.comp (contDiffAt_radius hz0).continuousAt
    filter_upwards [h1, h2.eventually_ne (by rw [radius_expPolar, hm1]; exact one_ne_zero)] with z a b
    exact ⟨hms.contDiffAt.comp z (contDiffAt_radius a), b⟩
  have k2 : ScAt w w0 wmono (fun x z => W.ev F h3 0 ((W.cov.ch a).symm z) (q x)) x₀ (expPolar p₀) := by
    have h1 : Tendsto (fun y : (F × ℂ) × F => y.1.2) (𝓝 ((W.limV h3 a (q x₀), expPolar p₀), m (radius (expPolar p₀)) • (W.ev F h3 0 ((W.cov.ch a).symm (expPolar p₀)) (q x₀) - W.limV h3 a (q x₀))))
        (𝓝 (expPolar p₀)) := (continuous_snd.comp continuous_fst).continuousAt
    refine (k1.smooth hO hx₀ hl (Φ := fun y => (m (radius y.1.2))⁻¹ • y.2 + y.1.1) ?_).congr ?_
    · filter_upwards [h1.eventually hmr] with y hy
      have h4 : ContDiffAt ℝ ∞ (fun y : (F × ℂ) × F => m (radius y.1.2)) y :=
        ContDiffAt.comp (g := fun z => m (radius z)) (f := fun y : (F × ℂ) × F => y.1.2) y hy.1 (by fun_prop)
      exact ((h4.inv hy.2).smul contDiffAt_snd).add (by fun_prop)
    · filter_upwards [(continuousAt_snd (p := (x₀, expPolar p₀))).eventually hmr] with y hy
      rw [smul_smul, inv_mul_cancel₀ hy.2, one_smul, sub_add_cancel]
  have hsrc : W.cov.pol a p₀ ∈ (W.cov.ch a).source := (W.cov.ch a).map_target (W.cov.expPolar_mem hp0.le)
  have hval : W.cov.ch a (W.cov.pol a p₀) = expPolar p₀ := (W.cov.ch a).right_inv (W.cov.expPolar_mem hp0.le)
  have hch : ∀ᶠ y in 𝓝 (W.cov.pol a p₀), y ∈ (W.cov.ch a).source := (W.cov.ch a).open_source.mem_nhds hsrc
  have hsm : ∀ y ∈ (W.cov.ch a).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (W.cov.ch a) y := fun y hy => (W.cov.isHol a).smooth y hy
  have k3 := (surfScAt_iff_scAt.2 k2).comp (A₁ := E2) (y₁ := W.cov.pol a p₀) hO hx₀ hl (G := fun y : F × X.S => W.cov.ch a y.2) (Φ := fun y => y.2)
    (by
      filter_upwards [(continuousAt_snd (p := (W.limV h3 a (q x₀), W.cov.pol a p₀))).eventually hch] with y hy
      exact ContMDiffAt.comp y (hsm _ hy) contMDiffAt_snd) hval (injective_mfderiv_of_leftInverse (σ := (W.cov.ch a).symm) ((hsm _ hsrc).mdifferentiableAt (by simp))
      (((W.cov.isHol a).smooth_symm _ ((W.cov.ch a).map_source hsrc)).mdifferentiableAt (by simp)) (hch.mono fun y hy => (W.cov.ch a).left_inv hy)) (Eventually.of_forall fun y => contMDiffAt_snd)
  refine k3.congr ?_
  filter_upwards [(continuousAt_snd (p := (x₀, W.cov.pol a p₀))).eventually hch] with y hy
  exact congrArg (fun z => W.ev F h3 0 z (q y.1)) ((W.cov.ch a).left_inv hy)

end EndSystem

/-! ## 2. The maps `q_m + h` -/

lemma isScSmooth_univ_comp {Z G G' : ScBanach} {O : Set (Z 0)} (hO : IsScDomain Z O) {T : G 0 → G' 0} (hT : IsScSmooth univ T) {q : Z 0 → G 0} (hq : IsScSmooth O q) : IsScSmooth O fun x => T (q x) :=
  IsScSmooth.comp hO (isScDomain_univ _) hT hq (mapsTo_univ _ _)

section MapOf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {Z : ScBanach} {O : Set (Z 0)} (hO : IsOpen O) {x₀ : Z 0} (hx₀ : x₀ ∈ O)

include hO hx₀ in
/-- **The maps `q_m + h` are sc-smooth near every point which is neither a puncture nor a nodal point**, for arbitrary weights. -/
theorem surfScAt_mapOf (𝔅 : BuildingDisks B) (L : BaseLoops B N) {q : Z 0 → (ZSp δ hB N) 0} (hq : IsScSmooth O q) {y₀ : (NodedSurface.sigma Y).S} (hy : y₀ ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    SurfScAt (A := E2) (E := Tgt N) w w0 wmono (fun x y => mapOf δ 𝔅 L hB (q x) y) x₀ y₀ := by
  have hd := isScDomain_open (X := Z) hO
  let _ := hB.fintypeFree
  have h1 : IsScSmooth O fun x => ZSp.rest (q x) := isScSmooth_univ_comp hd ((ScBanach.sndOp (ScBanach.const (NPar B)) _).isScSmooth (isScDomain_univ _)) hq
  have h2 : IsScSmooth (F := ScBanach.const (NPar B)) O fun x => ZSp.par (q x) := isScSmooth_univ_comp hd
    ((ScBanach.fstOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth (isScDomain_univ _)) hq
  have h3 := (endSystem δ hB).surfScAt_ev (w := w) (w0 := w0) (wmono := wmono) (F := ℝ × RN N) (by norm_num) hO h1 hx₀ (y₀ := y₀) (fun h => hy ((mem_pts_iff hB).1 h))
  refine (h3.smooth hO hx₀ h2 (Φ := fun z : (NPar B × (NodedSurface.sigma Y).S) × (ℝ × RN N) => z.2 + stdMap 𝔅 L z.1.1 z.1.2) ?_).congr (Eventually.of_forall fun y => (mapOf_eq hB _ _).symm)
  have h4 : ∀ᶠ y in 𝓝 y₀, y ∉ B.punct := (hB.eventually_nhds fun h => hy (Or.inl h)).mono fun y h => h.1
  have h5 : Tendsto (fun z : (NPar B × (NodedSurface.sigma Y).S) × (ℝ × RN N) => z.1.2)
      (𝓝 ((ZSp.par (q x₀), y₀), (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y₀ (ZSp.rest (q x₀)))) (𝓝 y₀) := (continuous_snd.comp continuous_fst).continuousAt
  filter_upwards [h5.eventually h4] with z hz
  exact contMDiffAt_snd.add (ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (f := Prod.fst) z (contMDiffAt_stdMap hB hz) contMDiffAt_fst)

include hO hx₀ in
/-- **The maps `s_i ∗ ũ_i`**, shifted by a floor `b` which is glued to the floor of the point. -/
theorem surfScAt_shiftedMap (𝔅 : BuildingDisks B) (L : BaseLoops B N) {v : Z 0 → (GSp δ hB N) 0} (hv : IsScSmooth O v) {y₀ : (NodedSurface.sigma Y).S} (hy : y₀ ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts)
    {b : Fin (B.top + 1)} (hb : floorIndex (v x₀).1 b = floorIndex (v x₀).1 (B.floor y₀)) :
    SurfScAt (A := E2) (E := Tgt N) w w0 wmono (fun x y => tShift (-gluedShift (v x).1 b) (shiftedMap 𝔅 L (v x) y)) x₀ y₀ := by
  have hd := isScDomain_open (X := Z) hO
  have h1 : IsScSmooth O fun x => (v x).2.2 := isScSmooth_univ_comp hd (isScSmooth_gV (δ := δ) (hB := hB) (N := N)) hv
  have h2 : IsScSmooth (F := ScBanach.const (Fin B.top → ℝ)) O fun x => (v x).1 := isScSmooth_univ_comp hd (isScSmooth_gR (δ := δ) (hB := hB) (N := N)) hv
  have h3 := surfScAt_mapOf (w := w) (w0 := w0) (wmono := wmono) hO hx₀ 𝔅 L h1 hy
  have h4 : ∀ᶠ r in 𝓝 (v x₀).1, ContDiffAt ℝ ∞ (fun r : Fin B.top → ℝ => gluedShift r (flo hB y₀) - gluedShift r b) r :=
    (eventually_floorIndex_eq (j := flo hB y₀) hb).mono fun r h => contDiffAt_gluedShift_sub h
  refine (h3.smooth hO hx₀ h2 (Φ := fun z : ((Fin B.top → ℝ) × (NodedSurface.sigma Y).S) × Tgt N => (z.2.1 + (gluedShift z.1.1 (flo hB y₀) - gluedShift z.1.1 b), z.2.2)) ?_).congr ?_
  · have h5 : Tendsto (fun z : ((Fin B.top → ℝ) × (NodedSurface.sigma Y).S) × Tgt N => z.1.1) (𝓝 (((v x₀).1, y₀), mapOf δ 𝔅 L hB (v x₀).2.2 y₀)) (𝓝 (v x₀).1) :=
      (continuous_fst.comp continuous_fst).continuousAt
    filter_upwards [h5.eventually h4] with z hz
    have a1 : ContMDiffAt ((𝓘(ℝ, Fin B.top → ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, Tgt N)) 𝓘(ℝ, ℝ) ∞
        (fun z : ((Fin B.top → ℝ) × (NodedSurface.sigma Y).S) × Tgt N => gluedShift z.1.1 (flo hB y₀) - gluedShift z.1.1 b) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, Fin B.top → ℝ)) (g := fun r : Fin B.top → ℝ => gluedShift r (flo hB y₀) - gluedShift r b) (f := fun z : ((Fin B.top → ℝ) × (NodedSurface.sigma Y).S) × Tgt N => z.1.1) z
        (ContDiffAt.contMDiffAt (show ContDiffAt ℝ ∞ _ _ from hz)) (contMDiffAt_fst.comp z contMDiffAt_fst)
    have a2 : ContMDiffAt ((𝓘(ℝ, Fin B.top → ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, Tgt N)) 𝓘(ℝ, ℝ) ∞ (fun z : ((Fin B.top → ℝ) × (NodedSurface.sigma Y).S) × Tgt N => z.2.1) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, Tgt N)) z contDiff_fst.contMDiff.contMDiffAt contMDiffAt_snd
    have a3 : ContMDiffAt ((𝓘(ℝ, Fin B.top → ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, Tgt N)) 𝓘(ℝ, RN N) ∞ (fun z : ((Fin B.top → ℝ) × (NodedSurface.sigma Y).S) × Tgt N => z.2.2) z :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, Tgt N)) z contDiff_snd.contMDiff.contMDiffAt contMDiffAt_snd
    exact (a2.add a1).prodMk_space a3
  · filter_upwards [(continuousAt_snd (p := (x₀, y₀))).eventually (hB.eventually_nhds fun h => hy (Or.inl h))] with z a
    rw [shiftedMap_apply 𝔅 L _ a.1, show flo hB z.2 = flo hB y₀ from Fin.ext a.2]
    exact Prod.ext (by simp only [tShift]; ring) rfl

end MapOf

/-! ## 3. The interpolation on the necks -/

section PreVec

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {β : ℝ → ℝ}
  {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {Z : ScBanach} {O : Set (Z 0)} {x₀ : Z 0} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

open SmallDiskStructure in
/-- **The values of the interpolated maps** are sc-smooth near every point of `S°` which is not nodal, if the maps are sc-smooth near this point and near the point which is identified with it. -/
theorem surfScAt_preVec (hβ : IsCutoff β) (hO : IsOpen O) (hx₀ : x₀ ∈ O) {θ : Z 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) O θ) {C : P → (X.nodes → ℂ)} (hC : ContDiff ℝ ∞ C)
    {c : Z 0 → PlumbingPar X} (hc : ∀ z ∈ O, (c z).1 = C (θ z)) (hcL : LongNecks (c x₀)) {V : Z 0 → X.S → F} {p₀ : X.S} (hp : p₀ ∈ 𝒟.dom (c x₀)) (hn : p₀ ∉ nodalPts X)
    (h1 : SurfScAt (A := E2) (E := F) w w0 wmono V x₀ p₀) (h2 : ∀ x p', 𝒟.RelAt (c x₀) x p₀ p' → SurfScAt (A := E2) (E := F) w w0 wmono V x₀ p') :
    SurfScAt (A := E2) (E := F) w w0 wmono (fun z p => preVec 𝒟 (c z) β (V z) p) x₀ p₀ := by
  have hOx : ∀ᶠ z : Z 0 × X.S in 𝓝 (x₀, p₀), z.1 ∈ O := continuousAt_fst.eventually (hO.mem_nhds hx₀)
  by_cases hcase : ∀ x, (c x₀).at' x ≠ 0 → p₀ ∉ 𝒟.disk x 1
  · refine h1.congr ?_
    filter_upwards [eventually_radius_le_family hO hx₀ hθ hC hc hcL hcase hn] with z hz
    by_cases hx : ∃ x, (c z.1).at' x ≠ 0 ∧ z.2 ∈ 𝒟.disk x 1
    · obtain ⟨x, h0, hx⟩ := hx
      rw [preVec_of_mem h0 hx, weight_eq_one hβ (hz x h0 hx), sub_self, zero_smul, add_zero, one_smul]
    · exact (preVec_of_notMem fun x h0 hp => hx ⟨x, h0, hp⟩).symm
  push Not at hcase
  obtain ⟨x, h0x, hx⟩ := hcase
  have hlt := (mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0x
  have hR := relAt_trans h0x hx hlt
  have e0 : C (θ x₀) = (c x₀).1 := (hc x₀ hx₀).symm
  have hcθ : ContinuousAt (fun w : P × X.S => C w.1 (nodeOf x)) (θ x₀, p₀) := ((continuous_apply (nodeOf x)).comp (hC.continuous.comp continuous_fst)).continuousAt
  have hch : ContinuousAt (fun w : P × X.S => 𝒟.chart x w.2) (θ x₀, p₀) := ContinuousAt.comp (g := 𝒟.chart x) (contMDiffAt_chart hx.1).continuousAt continuousAt_snd
  have hnear : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), ∃ c' : PlumbingPar X, c'.1 = C w.1 ∧ 𝒟.RelAt c' x w.2 (𝒟.trans c' x w.2) := by
    have h1 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), ∀ e, ‖C w.1 e‖ < 1 := eventually_all.2 fun e => by
      have h2 : ContinuousAt (fun w : P × X.S => ‖C w.1 e‖) (θ x₀, p₀) := ((continuous_apply e).comp (hC.continuous.comp continuous_fst)).norm.continuousAt
      exact h2.eventually_lt continuousAt_const (by change ‖C (θ x₀) e‖ < 1; rw [e0]; exact (c x₀).2 e)
    have h2 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), C w.1 (nodeOf x) ≠ 0 := hcθ.eventually_ne (by change C (θ x₀) (nodeOf x) ≠ 0; rw [e0]; exact h0x)
    have h3 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), ‖C w.1 (nodeOf x)‖ < ‖𝒟.chart x w.2‖ :=
      hcθ.norm.eventually_lt hch.norm (by change ‖C (θ x₀) (nodeOf x)‖ < ‖𝒟.chart x p₀‖; rw [e0]; exact hlt)
    have h4 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), w.2 ∈ 𝒟.disk x 1 := continuousAt_snd.eventually ((isOpen_disk x 1).mem_nhds hx)
    filter_upwards [h1, h2, h3, h4] with w h1 h2 h3 h4
    exact ⟨⟨C w.1, h1⟩, rfl, relAt_trans (c := ⟨C w.1, h1⟩) h2 h4 h3⟩
  let G : P × X.S → X.S := fun w => 𝒟.pt (partner x) (C w.1 (nodeOf x) / 𝒟.chart x w.2)
  have hGt : ∀ z ∈ O, ∀ p, G (θ z, p) = 𝒟.trans (c z) x p := fun z hz p => by
    change 𝒟.pt (partner x) (C (θ z) (nodeOf x) / _) = _
    rw [← hc z hz]; rfl
  have hG : ∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G w := by
    filter_upwards [hnear] with w ⟨c', h1, h2⟩
    exact contMDiffAt_trans_family hC.contDiffAt h1 h2
  have hinvG : ∀ᶠ p in 𝓝 p₀, 𝒟.trans (c x₀) (partner x) (𝒟.trans (c x₀) x p) = p := by
    filter_upwards [eventually_relAt_trans hR] with p h1
    exact h1.symm.eq_trans.symm
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => G (θ x₀, p)) p₀) := by
    have e : (fun p => G (θ x₀, p)) = 𝒟.trans (c x₀) x := funext fun p => hGt x₀ hx₀ p
    rw [e]
    exact injective_mfderiv_of_leftInverse ((contMDiffAt_trans hR).mdifferentiableAt (by simp)) ((contMDiffAt_trans hR.symm).mdifferentiableAt (by simp)) hinvG
  have k1 : SurfScAt (A := E2) (E := F) w w0 wmono (fun z p => V z (G (θ z, p))) x₀ p₀ :=
    (h2 x (G (θ x₀, p₀)) (by rw [hGt x₀ hx₀]; exact hR)).comp hO hx₀ hθ hG rfl hinj (Φ := fun w : (P × X.S) × F => w.2) (Eventually.of_forall fun _ => contMDiffAt_snd)
  -- the interpolation
  let wt : P × X.S → ℝ := fun w => weight β (C w.1 (nodeOf x)) (𝒟.chart x w.2)
  have hwt : ∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ wt w := by
    filter_upwards [hnear] with w ⟨c', h1, h2⟩
    have a1 : C w.1 (nodeOf x) ≠ 0 := by rw [← h1]; exact h2.1
    have a2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun w : P × X.S => C w.1 (nodeOf x)) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (g := fun w => C w (nodeOf x)) w (contDiff_pi.1 hC _).contMDiff.contMDiffAt contMDiffAt_fst
    have a3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun w : P × X.S => 𝒟.chart x w.2) w := ContMDiffAt.comp w (contMDiffAt_chart h2.2.1.1) contMDiffAt_snd
    have a4 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => weight β q.1 q.2) (C w.1 (nodeOf x), 𝒟.chart x w.2) :=
      hβ.smooth.contDiffAt.comp (C w.1 (nodeOf x), 𝒟.chart x w.2) (((contDiffAt_radius h2.chart_ne_zero).comp (C w.1 (nodeOf x), 𝒟.chart x w.2) contDiffAt_snd).sub
        (((contDiffAt_radius a1).comp (C w.1 (nodeOf x), 𝒟.chart x w.2) contDiffAt_fst).div_const _))
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => weight β q.1 q.2) (f := fun w : P × X.S => (C w.1 (nodeOf x), 𝒟.chart x w.2)) w a4.contMDiffAt (a2.prodMk_space a3)
  have k2 := (h1.prodMk k1).smooth hO hx₀ hθ (Φ := fun w : (P × X.S) × (F × F) => wt w.1 • w.2.1 + (1 - wt w.1) • w.2.2) (by
    have h1 : Tendsto (fun w : (P × X.S) × (F × F) => w.1) (𝓝 ((θ x₀, p₀), (V x₀ p₀, V x₀ (G (θ x₀, p₀))))) (𝓝 (θ x₀, p₀)) := continuousAt_fst
    filter_upwards [h1.eventually hwt] with w hw
    have a0 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, F × F)) 𝓘(ℝ, ℝ) ∞ (fun w : (P × X.S) × (F × F) => wt w.1) w := ContMDiffAt.comp (g := wt) (f := Prod.fst) w hw contMDiffAt_fst
    have a1 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, F × F)) 𝓘(ℝ, F) ∞ (fun w : (P × X.S) × (F × F) => w.2.1) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, F × F)) w contDiff_fst.contMDiff.contMDiffAt contMDiffAt_snd
    have a2 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, F × F)) 𝓘(ℝ, F) ∞ (fun w : (P × X.S) × (F × F) => w.2.2) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, F × F)) w contDiff_snd.contMDiff.contMDiffAt contMDiffAt_snd
    exact (a0.smul a1).add ((contMDiffAt_const.sub a0).smul a2))
  refine k2.congr ?_
  have h0' : ∀ᶠ w : Z 0 × X.S in 𝓝 (x₀, p₀), (c w.1).at' x ≠ 0 := (continuousAt_fst (p := (x₀, p₀))).eventually ((continuousAt_plumbing hO hx₀ hθ hC hc x).eventually_ne h0x)
  have h1' : ∀ᶠ w : Z 0 × X.S in 𝓝 (x₀, p₀), w.2 ∈ 𝒟.disk x 1 := continuousAt_snd.eventually ((isOpen_disk x 1).mem_nhds hx)
  filter_upwards [hOx, h0', h1'] with w h1 h2 h3
  rw [preVec_of_mem h2 h3, ← hGt _ h1]
  have e : wt (θ w.1, w.2) = weight β ((c w.1).at' x) (𝒟.chart x w.2) := by
    change weight β (C (θ w.1) (nodeOf x)) _ = _
    rw [← hc _ h1]; rfl
  simp only [e]

end PreVec

/-! ## 4. The values of the glued maps -/

section RepVal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {Z : ScBanach} {O : Set (Z 0)} {x₀ : Z 0}

/-- Restriction of a family on the disjoint union to a piece. -/
lemma surfScAt_piece (hO : IsOpen O) (hx₀ : x₀ ∈ O) {F : Z 0 → (NodedSurface.sigma Y).S → Tgt N} {c : I} {q : (Y c).S} (hF : SurfScAt (A := E2) (E := Tgt N) w w0 wmono F x₀ ⟨c, q⟩) :
    SurfScAt (A := E2) (E := Tgt N) w w0 wmono (fun x q => F x ⟨c, q⟩) x₀ q := by
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) := contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c
  exact hF.comp (A₁ := E2) hO hx₀ (θ := fun _ => (0 : ℝ)) (isScSmooth_const_val (isScDomain_open hO) (0 : ℝ)) (G := fun y : ℝ × (Y c).S => (⟨c, y.2⟩ : (NodedSurface.sigma Y).S)) (Φ := fun y => y.2)
    (Eventually.of_forall fun y => ContMDiffAt.comp y h1.contMDiffAt contMDiffAt_snd) rfl
    (injective_mfderiv_of_leftInverse (σ := pieceRetr Y c) (h1.contMDiffAt.mdifferentiableAt (by simp)) ((contMDiff_pieceRetr c).contMDiffAt.mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => pieceRetr_mk c y)) (Eventually.of_forall fun _ => contMDiffAt_snd)

/-- The parameters of the necks are sc-smooth. -/
lemma isScSmooth_glPar_piece (hO : IsScDomain Z O) {v : Z 0 → (GSp δ hB N) 0} (hv : IsScSmooth O v) (hx : ∀ x ∈ O, GlueReg (v x)) (c : I) :
    IsScSmooth (F := ScBanach.const ((Y c).nodes → ℂ)) O fun x => (fun e => glPar (v x) (Sym2.map (Sigma.mk c) e.1) : (Y c).nodes → ℂ) := by
  have h1 : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const ((Y c).nodes → ℂ)) (glueOpen hB) fun x => (fun e => glPar x (Sym2.map (Sigma.mk c) e.1) : (Y c).nodes → ℂ) :=
    isScSmooth_of_contDiffOn (V := (Y c).nodes → ℂ) (isOpen_glueOpen hB) fun m => contDiffOn_pi.2 fun e x hx =>
      ((contDiffAt_glPar hB m hx _).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  exact IsScSmooth.comp hO (isScDomain_open (isOpen_glueOpen hB)) h1 hv fun x h => (hx x h).mem

/-- **The values of the glued maps** `w_x([y])` are sc-smooth, up to the shift of the floor, near the points which are neither punctures nor nodal points. -/
theorem surfScAt_repVal {𝔅 : BuildingDisks B} {L : BaseLoops B N} {β : ℝ → ℝ} (hβ : IsCutoff β) (hO : IsOpen O) (hx₀ : x₀ ∈ O) {v : Z 0 → (GSp δ hB N) 0} (hv : IsScSmooth O v)
    (hx : ∀ x ∈ O, GlueReg (v x)) {c : I} {q : (Y c).S} (hd : q ∈ (𝔅.𝒟 c).dom (gluePar (v x₀) c)) (hn : (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts)
    {b : Fin (B.top + 1)} (hb : floorIndex (v x₀).1 b = floorIndex (v x₀).1 (B.floor ⟨c, q⟩)) :
    SurfScAt (A := E2) (E := Tgt N) w w0 wmono (fun x q => tShift (-gluedShift (v x).1 b) (repVal 𝔅 L β (v x) ⟨c, q⟩)) x₀ q := by
  have hC : ContDiff ℝ ∞ fun a : (Y c).nodes → ℂ => (fun e => gluingConst (a e) : (Y c).nodes → ℂ) := contDiff_pi.2 fun e => contDiff_gluingConst.comp (contDiff_apply ℝ ℂ e)
  have key := surfScAt_preVec (w := w) (w0 := w0) (wmono := wmono) (𝒟 := 𝔅.𝒟 c) hβ hO hx₀ (isScSmooth_glPar_piece (isScDomain_open hO) hv hx c) hC (c := fun x => gluePar (v x) c)
    (fun x hxO => funext fun e => if_pos (((hx x hxO).lt _).trans (by norm_num))) ((hx x₀ hx₀).longNecks c) (V := fun x p => tShift (-gluedShift (v x).1 b) (shiftedMap 𝔅 L (v x) ⟨c, p⟩)) hd
    (fun h => hn (Or.inr (mem_nodalPts_sigma.2 h))) (surfScAt_piece hO hx₀ (surfScAt_shiftedMap hO hx₀ 𝔅 L hv hn hb)) fun y p' hr => by
      refine surfScAt_piece hO hx₀ (surfScAt_shiftedMap hO hx₀ 𝔅 L hv (disk_notMem_punct 𝔅 hr.2.2.1 hr.symm.chart_ne_zero) ?_)
      rw [hb, floor_disc 𝔅 hB (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.1), (hx x₀ hx₀).floorIndex_eq hr.1, floor_disc 𝔅 hB (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.2.1)]
  exact key.congr (Eventually.of_forall fun z => preVec_tShift _ _ _)

end RepVal

/-! ## 5. The new map -/

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP) {lam' : Fin (B'.top + 1) → ℝ}

/-- **The point `φ₀⁻¹(y)`**: a representative `q` of `φ_{p₀}⁻¹(y)` is a representative of `φ₀⁻¹(y)`. -/
theorem start_inv {c : I} {y : (Y' (D.e c)).S} {q : (Y c).S}
    (h : (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c) q =
      (D.g c).inv (D.tau K' (p₀, M.x p₀) c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p₀, M.x p₀) c))) y)) :
    S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c q) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y := by
  have hO := M.param p₀ M.mem_U
  obtain ⟨q', a1, a2⟩ := GluingRel.exists_rep (G := (𝓕'.S.G (D.e c)).𝒟.plumb (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c))) ((D.χ c).φ ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c) q))
  have a3 : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c q) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) q' := (D.eq c _).trans (congrArg (Sigma.mk (D.e c)) a2.symm)
  have a4 := M.start_apply hO c a1 a3
  have a5 := (PtGerm.inv_apply (D.g c) (M.germ p₀ M.mem_U _ (M.mem_V p₀ M.mem_U) c)).2 ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p₀, M.x p₀) c))) y)
  have a6 := (a4.symm.trans (congrArg ((D.g c).φ (D.tau K' (p₀, M.x p₀) c)) h)).trans a5
  have a7 : (D.g c).μ (D.tau K' (p₀, M.x p₀) c) = 𝓕'.parO p₀' (D.e c) := (M.par_apply p₀ c).symm.trans (congrFun (M.par_start hO) _)
  have key : ∀ o : (𝓕'.T.F (D.e c)).O, o = 𝓕'.parO p₀' (D.e c) → (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential o) q' = (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential o) y →
      𝓕'.T.pr (𝓕'.parO p₀') (D.e c) q' = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y := by
    rintro _ rfl h; exact congrArg (Sigma.mk (D.e c)) h
  exact a3.trans (key _ a7 a6)

/-- **Smooth representatives of `φ_p⁻¹(y)`** for `(p, y)` near `(p₀, y₀)`, `y₀` a point of `S'°` which is neither a puncture nor a nodal point. -/
theorem exists_rep {c : I} {y : (Y' (D.e c)).S} (hy : y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)))
    (hn : (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct ∪ (NodedSurface.sigma Y').nodalPts) :
    ∃ Φ : D.WSp c × (Y' (D.e c)).S → (Y c).S, (∀ᶠ z in 𝓝 (M.theta p₀ c, y), ContMDiffAt (𝓘(ℝ, D.WSp c).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ z) ∧
      Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => Φ (M.theta p₀ c, y)) y) ∧
      (⟨c, Φ (M.theta p₀ c, y)⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts ∧
      floorIndex p₀'.1.1 (B'.floor ⟨D.e c, y⟩) = floorIndex p₀.1.1 (B.floor ⟨c, Φ (M.theta p₀ c, y)⟩) ∧
      ∀ᶠ z : (𝓕.PSp N hB) 0 × (Y' (D.e c)).S in 𝓝 (p₀, y), Φ (M.theta z.1 c, z.2) ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO z.1) c) ∧
        (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO z.1) c) (Φ (M.theta z.1 c, z.2)) =
          (D.g c).inv (D.tau K' (z.1, M.x z.1) c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (z.1, M.x z.1) c))) z.2) := by
  have hO := M.param p₀ M.mem_U
  have a7 : (D.g c).μ (D.tau K' (p₀, M.x p₀) c) = 𝓕'.parO p₀' (D.e c) := (M.par_apply p₀ c).symm.trans (congrFun (M.par_start hO) _)
  have hy' : y ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p₀, M.x p₀) c))) := by rw [a7]; exact hy
  obtain ⟨Φ, h1, h2, h3⟩ := (M.smoothIsoAt_theta M.mem_U c).lifts' y hy' fun h => hn (Or.inr (mem_nodalPts_sigma.2 h))
  have h4 := h3.self_of_nhds
  have h5 := M.start_inv h4.2
  have h6 := M.germ p₀ M.mem_U _ (M.mem_V p₀ M.mem_U) c
  obtain ⟨χ, hχ⟩ := h6.iso
  have h7 : ∀ ζ, (D.g c).inv (D.tau K' (p₀, M.x p₀) c) ζ = χ.φ.symm ζ := fun ζ => by
    refine χ.φ.injective ((hχ _).trans (((PtGerm.inv_apply (D.g c) h6).2 ζ).trans (χ.φ.apply_symm_apply ζ).symm))
  have sl : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => Φ (M.theta p₀ c, y)) y :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, D.WSp c).prod 𝓘(ℝ, E2)) y (f := fun p : (Y' (D.e c)).S => (M.theta p₀ c, p)) h1.self_of_nhds (contMDiffAt_const.prodMk contMDiffAt_id)
  have ht : Tendsto (fun q : (Y' (D.e c)).S => (p₀, q)) (𝓝 y) (𝓝 (p₀, y)) := continuousAt_const.prodMk continuousAt_id
  refine ⟨Φ, h1, ?_, ?_, S.floor c _ h4.1 _ _ hy h5, h3⟩
  · exact SmallDiskStructure.injective_mfderiv_lift (𝒟 := (𝓕.S.G c).𝒟) (𝒟' := (𝓕'.S.G (D.e c)).𝒟) (g := fun ζ => χ.φ.symm ζ) hy' (χ.φ.symm.contMDiffAt.mdifferentiableAt (by simp))
      (χ.φ.symm.mfderivToContinuousLinearEquiv (by simp) _).injective (sl.mdifferentiableAt (by simp)) h4.1 ((ht.eventually h3).mono fun q hq => hq.2.trans (h7 _))
  · rintro (h | h)
    · exact hn (Or.inl ((S.punct c _ h4.1 _ _ hy h5).2 h))
    · exact h2 (mem_nodalPts_sigma.1 h)

variable {M} in
/-- **The new map is sc-smooth near every point of `S'°`** which is neither a puncture nor a nodal point, for arbitrary weights and in a full neighbourhood of `p₀`. -/
theorem Heights.surfScAt_newVal (T : M.Heights lam') (hβ : IsCutoff β) {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {c : I} {y : (Y' (D.e c)).S}
    (hy : y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c))) (hn : (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct ∪ (NodedSurface.sigma Y').nodalPts) :
    SurfScAt (A := E2) (E := Tgt N) (X := 𝓕.PSp N hB) w w0 wmono (fun p y => M.newVal lam' p c y) p₀ y := by
  have hO := M.param p₀ M.mem_U
  have hd := isScDomain_open (X := 𝓕.PSp N hB) T.isOpen_W
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := M.exists_rep hy hn
  have hv : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB N) T.W fun p => p.1 :=
    IsScSmooth.of_subset hd (subset_univ _) ((ScBanach.fstOp (GSp δ hB N) (ScBanach.const 𝓕.DefPar)).isScSmooth (isScDomain_univ _))
  have hθ : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (D.WSp c)) T.W fun p => M.theta p c :=
    IsScSmooth.of_subset hd T.sub (isScSmooth_of_contDiffOn M.isOpen_U fun m => M.contDiffOn_theta m c)
  have k1 := surfScAt_repVal (w := w) (w0 := w0) (wmono := wmono) (𝔅 := 𝓕.𝔅) (L := L) hβ T.isOpen_W T.mem_W hv (fun p hp => M.glue p (T.sub hp))
    ((mem_dom_iff_member (M.glue p₀ M.mem_U) hO).2 h5.self_of_nhds.1) h3 (b := flo hB ⟨c, Φ (M.theta p₀ c, y)⟩) rfl
  have k2 := surfScAt_newMap T.isOpen_W T.mem_W hθ (T.isScSmooth_sh (i := flo hB ⟨c, Φ (M.theta p₀ c, y)⟩) (j := flo hB' ⟨D.e c, y⟩) h4.symm) k1 h1 h2
  refine k2.congr ?_
  have t1 : Tendsto (fun z : (𝓕.PSp N hB) 0 × (Y' (D.e c)).S => (⟨D.e c, z.2⟩ : (NodedSurface.sigma Y').S)) (𝓝 (p₀, y)) (𝓝 ⟨D.e c, y⟩) :=
    (continuous_sigmaMk.comp continuous_snd).continuousAt
  filter_upwards [h5, t1.eventually (hB'.eventually_nhds fun h => hn (Or.inl h)), (continuousAt_fst (p := (p₀, y))).eventually (T.isOpen_W.mem_nhds T.mem_W)] with z a1 a2 a3
  have a4 : flo hB' ⟨D.e c, z.2⟩ = flo hB' ⟨D.e c, y⟩ := Fin.ext a2.2
  have a5 := M.oldVal_eq hβ (T.sub a3) a1.1 a1.2.symm
  rw [← a4]
  refine (M.newVal_eq lam' (a5.trans ?_)).symm
  exact Prod.ext (by simp only [tShift]; ring) rfl

end MovedPoints

end BuildingFamily

end SFT
