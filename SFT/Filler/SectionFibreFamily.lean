import SFT.Filler.SectionMap
import SFT.Building.GluedMapFamily

/-!
# The change of the fibre: families of maps with a base point and cut-offs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

* `exists_stepElt`: the function `β(ε s - s₀) - 1` on a half-cylinder as an element of all levels.
* `IsStepCut`: a function on the surface which is `0` for `s ≤ s₀` and has the values `β(s - s₀) c` on the discs; `exists_stepCut`.
* **`MapFamily.withBase`**: for a family `w_p`, a smooth parameter `p₀` and such a function `g`, the family `y ↦ (w_p(y), w_{p₀}(y), g(y))`.
* **`MapFamily.uniform`**: `w_p → w_{p₀}` uniformly on the surface, as `p → p₀`; `MapFamily.bounded_w`: the maps are bounded.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Orbit

local notation "β₀" => Real.smoothTransition
local notation "S1" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem

variable {X : NodedSurface} {W : EndSystem X}

/-! ## 1. The cut-off as an element of the scale -/

section Step

variable {ε : ℝ} {I J : Set ℝ} (hs : IsSide ε I J) {E : ScBanach} (M : SobModel I E) (hk : ∀ m, 2 ≤ M.k m) {s₀ : ℝ} (hs₀ : 1 ≤ s₀)

include hs hs₀ in
/-- **The function `β(ε s - s₀) - 1`** on the half-cylinder `ε s ≥ 0`, which has bounded support, is an element of all levels. -/
theorem exists_stepElt : ∃ e₀ : E 0, e₀ ∈ E.smooth ∧ ∀ (s : J) (t : ℝ), fnC J M (hk 0) e₀ (s, (t : S1)) = β₀ (ε * s - s₀) - 1 := by
  let φ : ℝ × ℝ → ℝ := fun x => β₀ (x.1 + 1) * (β₀ (x.1 - s₀) - 1)
  have hφ : IsTest φ :=
    { smooth := (Real.smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const)).mul ((Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).sub contDiff_const)
      periodic := fun _ _ => rfl
      bddSupp := ⟨s₀ + 1, fun s t h => by
        change β₀ (s + 1) * (β₀ (s - s₀) - 1) = 0
        rcases lt_or_ge s 0 with h1 | h1
        · rw [abs_of_neg h1] at h
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
        · rw [abs_of_nonneg h1] at h
          rw [Real.smoothTransition.one_of_one_le (x := s - s₀) (by linarith), sub_self, mul_zero]⟩ }
  have h1 : ∀ m, ∃ w : E m, ∀ (s : J) (t : ℝ), fnC J M (hk m) w (s, (t : S1)) = β₀ (ε * s - s₀) - 1 := fun m => by
    obtain ⟨w, hw⟩ := hs.exists_fnC hk (toH (M.k m) (M.δ_nonneg m) hφ)
    refine ⟨w, fun s t => (hw s t).trans ((repC_toH (hk m) hφ _ _).trans ?_)⟩
    change β₀ (ε * s + 1) * (β₀ (ε * s - s₀) - 1) = _
    rw [Real.smoothTransition.one_of_one_le (x := ε * s + 1) (by linarith [hs.nonneg s.2]), one_mul]
  choose w hw using h1
  refine ⟨w 0, E.mem_smooth_iff.2 fun m => ⟨w m, fnC_injective M hs.half hk 0 ?_⟩, hw 0⟩
  rw [fnC_toBase M hs.half (hk m) (hk 0)]
  refine funext fun p => ?_
  obtain ⟨s, θ⟩ := p
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (hw m s t).trans (hw 0 s t).symm

end Step

/-! ## 2. The family with a base point and cut-offs -/

/-- **A function on the surface which is `0` where no disc has `s > 1`, and is `β(s - s₀) c_x` on the disc at `x`.** -/
structure IsStepCut (W : EndSystem X) (φ : X.S → OpenPartialHomeomorph X.S ℂ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (s₀ : ℝ) (c : X.S → G) (g : X.S → G) : Prop where
  core : ∀ y ∉ W.pts, (∀ x ∈ W.pts, y ∈ (φ x).source → Real.exp (-2 * Real.pi) < ‖φ x y‖) → g y = 0
  disc : ∀ x ∈ W.pts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → g (X.polar (φ x) p) = β₀ (p.1 - s₀) • c x

/-- A point lies on a disc with `s ≥ 1`, or it is a point where the formula of the core applies. -/
theorem polar_or {φ : X.S → OpenPartialHomeomorph X.S ℂ} (hd : ∀ x ∈ W.pts, W.IsDisk (φ x) x) {y : X.S} (hy : y ∉ W.pts) :
    (∀ x ∈ W.pts, y ∈ (φ x).source → Real.exp (-2 * Real.pi) < ‖φ x y‖) ∨ ∃ x ∈ W.pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = X.polar (φ x) z := by
  by_cases hc : ∀ x ∈ W.pts, y ∈ (φ x).source → Real.exp (-2 * Real.pi) < ‖φ x y‖
  · exact Or.inl hc
  · push Not at hc
    obtain ⟨x, hx, hys, hle⟩ := hc
    have h0 : φ x y ≠ 0 := fun h0 => hy (by
      have h3 := (φ x).left_inv hys
      rw [h0, ← (hd x hx).hol.2.1, (φ x).left_inv (hd x hx).hol.1] at h3
      exact h3 ▸ hx)
    obtain ⟨z, hz, -⟩ := exists_expPolar_eq h0
    refine Or.inr ⟨x, hx, z, HolAtlas.le_of_norm_expPolar_le (T := 1) (by rw [hz]; simpa using hle), ?_⟩
    change y = (φ x).symm (expPolar z)
    rw [hz, (φ x).left_inv hys]

lemma polar_mem_image {φ : OpenPartialHomeomorph X.S ℂ} {z : ℝ × ℝ} (hz : 0 ≤ z.1) : X.polar φ z ∈ φ.symm '' closedBall 0 1 :=
  ⟨expPolar z, by rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos], rfl⟩

/-- **Such a function exists** for any values `c_x`. -/
theorem exists_stepCut {φ : X.S → OpenPartialHomeomorph X.S ℂ} (hd : ∀ x ∈ W.pts, W.IsDisk (φ x) x)
    (hdis : ∀ x ∈ W.pts, ∀ x' ∈ W.pts, x ≠ x' → Disjoint ((φ x).symm '' closedBall 0 1) ((φ x').symm '' closedBall 0 1)) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s₀ : ℝ} (hs₀ : 1 ≤ s₀) (c : X.S → G) : ∃ g : X.S → G, IsStepCut W φ s₀ c g := by
  classical
  let g : X.S → G := fun y => if h : ∃ x ∈ W.pts, ∃ z : ℝ × ℝ, 0 ≤ z.1 ∧ y = X.polar (φ x) z then β₀ (h.choose_spec.2.choose.1 - s₀) • c h.choose else 0
  have hg : ∀ x ∈ W.pts, ∀ z : ℝ × ℝ, 0 ≤ z.1 → g (X.polar (φ x) z) = β₀ (z.1 - s₀) • c x := fun x hx z hz => by
    have h : ∃ x' ∈ W.pts, ∃ z' : ℝ × ℝ, 0 ≤ z'.1 ∧ X.polar (φ x) z = X.polar (φ x') z' := ⟨x, hx, z, hz, rfl⟩
    have e : g (X.polar (φ x) z) = β₀ (h.choose_spec.2.choose.1 - s₀) • c h.choose := dif_pos h
    obtain ⟨h1, h2⟩ := h.choose_spec.2.choose_spec
    have hx' := h.choose_spec.1
    rw [e]
    generalize h.choose_spec.2.choose = z' at h1 h2
    generalize h.choose = x' at h2 hx'
    have hxx : x = x' := by
      by_contra hne
      exact disjoint_left.1 (hdis x hx x' hx' hne) (polar_mem_image hz) (h2 ▸ polar_mem_image h1)
    subst hxx
    have h3 : expPolar z = expPolar z' := by rw [← (hd x hx).apply_polar hz, ← (hd x hx).apply_polar h1, h2]
    have h4 := congrArg norm h3
    rw [GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, Real.exp_eq_exp] at h4
    rw [show z'.1 = z.1 by nlinarith [Real.pi_pos]]
  refine ⟨g, fun y hy h => ?_, hg⟩
  by_cases h' : ∃ x ∈ W.pts, ∃ z : ℝ × ℝ, 0 ≤ z.1 ∧ y = X.polar (φ x) z
  · obtain ⟨x, hx, z, hz, rfl⟩ := h'
    have h1 := h x hx ((hd x hx).polar_mem hz)
    rw [(hd x hx).apply_polar hz, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h1
    rw [hg x hx z hz, Real.smoothTransition.zero_of_nonpos (by nlinarith [Real.pi_pos]), zero_smul]
  · exact dif_neg h'

variable {Z : ScBanach} {U : Set (Z 0)} {V P G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace MapFamily

variable (𝓕 : W.MapFamily Z U V P) (hU : IsScDomain Z U) {p₀ : Z 0} (hp : p₀ ∈ U) (hp₀ : p₀ ∈ Z.smooth) {s₀ : ℝ} (hs₀ : 1 ≤ s₀) {c : X.S → G} {g : X.S → G} (hg : IsStepCut W 𝓕.φ s₀ c g)

include hU hp hp₀ in
/-- The value of an sc-smooth map at a smooth point is smooth. -/
theorem smooth_value {F : ScBanach} {f : Z 0 → F 0} (hf : IsScSmooth (E := Z) (F := F) U f) : f p₀ ∈ F.smooth :=
  F.mem_smooth_iff.2 fun m => by
    obtain ⟨y, hy⟩ := Z.mem_smooth_iff.1 hp₀ m
    exact hy ▸ hf.isSc1.isSc0.mem_range m y (show Z.toBase m y ∈ U by rw [hy]; exact hp)

include hg hU hp hp₀ hs₀ in
theorem ends_withBase {x : X.S} (hx : x ∈ W.pts) :
    IsEndRead U (𝓕.φ x) (fun p y => ((𝓕.w p y, 𝓕.w p₀ y, g y) : V × V × G)) fun p => (𝓕.par p, 𝓕.par p₀) := by
  obtain ⟨ι, _, crd, ε, I, J, hs, hI, E, M, hk, q, h, q1, q2, h1, h2⟩ := 𝓕.ends x hx
  have hc := hg.disc x hx
  generalize c x = c at hc
  have hk2 : ∀ m, 2 ≤ M.k m := fun m => le_trans (by omega) (hk m)
  obtain ⟨e₀, he, he'⟩ := exists_stepElt hs M hk2 hs₀
  let u : G ≃L[ℝ] (Fin (Module.finrank ℝ G) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let u₂ : (V × G) ≃L[ℝ] (ι ⊕ Fin (Module.finrank ℝ G) → ℝ) := (crd.prodCongr u).trans (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι _ fun _ => ℝ).symm
  let u₁ : (V × V × G) ≃L[ℝ] (ι ⊕ (ι ⊕ Fin (Module.finrank ℝ G)) → ℝ) := (crd.prodCongr u₂).trans (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι _ fun _ => ℝ).symm
  let h' : Z 0 → (vecSc (ι ⊕ (ι ⊕ Fin (Module.finrank ℝ G))) E) 0 := fun p => Sum.elim (h p) (Sum.elim (h p₀) fun k => u c k • e₀)
  have hh0 : h p₀ ∈ (vecSc ι E).smooth := smooth_value hU hp hp₀ h1
  refine ⟨_, inferInstance, u₁, ε, I, J, hs, hI, E, M, hk, fun z => (q (z.1.1, z.2), q (z.1.2, z.2), c), h', ?_, fun p t => ?_, ?_, fun p hpU s t => ?_⟩
  · exact (q1.comp (contDiff_fst.fst.prodMk contDiff_snd)).prodMk ((q1.comp (contDiff_fst.snd.prodMk contDiff_snd)).prodMk contDiff_const)
  · simp only [q2]
  · let S : ScOperator (vecSc ι E) (vecSc (ι ⊕ (ι ⊕ Fin (Module.finrank ℝ G))) E) := piOp (Sum.elim (fun i => projOp (fun _ => E) i) fun _ => ScOperator.zeroOp _ _)
    let k : (vecSc (ι ⊕ (ι ⊕ Fin (Module.finrank ℝ G))) E) 0 := Sum.elim (fun _ => 0) (Sum.elim (h p₀) fun k => u c k • e₀)
    have hk' : k ∈ (vecSc (ι ⊕ (ι ⊕ Fin (Module.finrank ℝ G))) E).smooth := mem_smooth_finPi fun i => by
      rcases i with i | i | j
      · exact E.smooth.zero_mem
      · refine E.mem_smooth_iff.2 fun m => ?_
        obtain ⟨y, hy⟩ := (vecSc ι E).mem_smooth_iff.1 hh0 m
        exact ⟨y i, (congrFun (finPiScale_toBase (fun _ => E.toScScale) m y) i).symm.trans (congrFun hy i)⟩
      · exact E.smooth.smul_mem _ he
    refine (IsScSmooth.add hU (IsScSmooth.comp hU (isScDomain_univ _) (S.isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)) (Filler.isScSmooth_const' hU hk')).congr hU fun p _ => ?_
    funext i
    rcases i with i | i | j
    · exact add_zero (h p i)
    · exact zero_add (h p₀ i)
    · exact zero_add (u c j • e₀)
  · have e1 : u₁.symm (fun i => fnC J M ((by omega : 2 ≤ 3 + 0).trans (hk 0)) (h' p i) (s, (t : S1))) =
        (crd.symm fun i => fnC J M (hk2 0) (h p i) (s, (t : S1)), crd.symm fun i => fnC J M (hk2 0) (h p₀ i) (s, (t : S1)),
          u.symm fun k => fnC J M (hk2 0) (u c k • e₀) (s, (t : S1))) := rfl
    have e2 : (u.symm fun k => fnC J M (hk2 0) (u c k • e₀) (s, (t : S1))) = (β₀ (ε * s - s₀) - 1) • c := by
      refine u.injective ?_
      rw [u.apply_symm_apply, map_smul]
      funext k
      have : fnC J M (hk2 0) (u c k • e₀) (s, (t : S1)) = u c k * fnC J M (hk2 0) e₀ (s, (t : S1)) := map_smul (fnL hk2 hs.half (s, (t : S1))) (u c k) e₀
      rw [this, he', Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e1, e2]
    refine Prod.ext (h2 p hpU s t) (Prod.ext (h2 p₀ hp s t) ?_)
    change g (X.polar (𝓕.φ x) (ε * s, ε * t)) = c + (β₀ (ε * s - s₀) - 1) • c
    rw [hc _ (hs.nonneg s.2), sub_smul, one_smul]; abel

/-- **The family `y ↦ (w_p(y), w_{p₀}(y), g(y))`.** -/
def withBase : W.MapFamily Z U (V × V × G) (P × P) where
  w p y := (𝓕.w p y, 𝓕.w p₀ y, g y)
  φ := 𝓕.φ
  disk := 𝓕.disk
  disj := 𝓕.disj
  par p := (𝓕.par p, 𝓕.par p₀)
  par_smooth := isScSmooth_pair_const hU 𝓕.par_smooth (Filler.isScSmooth_const' hU (smooth_value hU hp hp₀ 𝓕.par_smooth))
  core p := (W.exists_clmOp (Nat.le_succ 2) (ContinuousLinearMap.inl ℝ V (V × G))).choose 0 (𝓕.core p) +
    (W.exists_clmOp (Nat.le_succ 2) ((ContinuousLinearMap.inr ℝ V (V × G)).comp (ContinuousLinearMap.inl ℝ V G))).choose 0 (𝓕.core p₀)
  core_smooth := IsScSmooth.add hU (IsScSmooth.comp hU (isScDomain_univ _) ((ScOperator.isScSmooth _) (isScDomain_univ _)) 𝓕.core_smooth (mapsTo_univ _ _))
    (Filler.isScSmooth_const' hU (smooth_value (f := fun p => (W.exists_clmOp (Nat.le_succ 2) ((ContinuousLinearMap.inr ℝ V (V × G)).comp (ContinuousLinearMap.inl ℝ V G))).choose 0 (𝓕.core p)) hU hp hp₀ (IsScSmooth.comp hU (isScDomain_univ _) ((ScOperator.isScSmooth _) (isScDomain_univ _)) 𝓕.core_smooth (mapsTo_univ _ _))))
  core_eq p hpU y hy h := by
    rw [map_add, (W.exists_clmOp (Nat.le_succ 2) (ContinuousLinearMap.inl ℝ V (V × G))).choose_spec,
      (W.exists_clmOp (Nat.le_succ 2) ((ContinuousLinearMap.inr ℝ V (V × G)).comp (ContinuousLinearMap.inl ℝ V G))).choose_spec, hg.core y hy h, 𝓕.core_eq p hpU y hy h, 𝓕.core_eq p₀ hp y hy h]
    simp
  ends x hx := 𝓕.ends_withBase hU hp hp₀ hs₀ hg hx

theorem withBase_w (p : Z 0) (y : X.S) : (𝓕.withBase hU hp hp₀ hs₀ hg).w p y = (𝓕.w p y, 𝓕.w p₀ y, g y) := rfl

/-! ## 3. Uniform convergence -/

include hp in
/-- **`w_p → w_{p₀}` uniformly on the surface.** -/
theorem uniform {r : ℝ} (hr : 0 < r) : ∀ᶠ p in 𝓝[U] p₀, ∀ y ∉ W.pts, dist (𝓕.w p y) (𝓕.w p₀ y) < r := by
  have hc : ∀ {F : ScBanach} {f : Z 0 → F 0}, IsScSmooth (E := Z) (F := F) U f → Tendsto f (𝓝[U] p₀) (𝓝 (f p₀)) := fun hf => (hf.isSc1.isSc0.continuousOn_base p₀ hp).tendsto
  -- the core
  obtain ⟨C, hC⟩ := exists_bound (W := W) (F := V) 3 (Nat.le_succ 2) 0
  have a1 : ∀ᶠ p in 𝓝[U] p₀, C * ‖𝓕.core p - 𝓕.core p₀‖ < r := by
    have : Tendsto (fun p => C * ‖𝓕.core p - 𝓕.core p₀‖) (𝓝[U] p₀) (𝓝 (C * ‖𝓕.core p₀ - 𝓕.core p₀‖)) := ((hc 𝓕.core_smooth).sub_const _).norm.const_mul C
    rw [sub_self, norm_zero, mul_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  -- the discs
  have a2 : ∀ x ∈ W.pts, ∀ᶠ p in 𝓝[U] p₀, ∀ z : ℝ × ℝ, 0 ≤ z.1 → dist (𝓕.w p (X.polar (𝓕.φ x) z)) (𝓕.w p₀ (X.polar (𝓕.φ x) z)) < r := fun x hx => by
    obtain ⟨ι, _, crd, ε, I, J, hs, hI, E, M, hk, q, h, q1, q2, h1, h2⟩ := 𝓕.ends x hx
    obtain ⟨C', hC0, hC'⟩ := abs_fnC_le M hs.half (le_trans (by omega) (hk 0))
    let L : (ι → ℝ) →L[ℝ] V := crd.symm
    have b1 : ∀ᶠ p in 𝓝[U] p₀, ‖L‖ * (C' * ‖h p - h p₀‖) < r / 2 := by
      have : Tendsto (fun p => ‖L‖ * (C' * ‖h p - h p₀‖)) (𝓝[U] p₀) (𝓝 (‖L‖ * (C' * ‖h p₀ - h p₀‖))) := (((hc h1).sub_const _).norm.const_mul C').const_mul _
      rw [sub_self, norm_zero, mul_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds (half_pos hr))
    have b2 : ∀ᶠ p in 𝓝[U] p₀, ∀ t ∈ Icc (0 : ℝ) 1, dist (q (𝓕.par p, t)) (q (𝓕.par p₀, t)) < r / 2 := by
      have k1 : ∀ᶠ a in 𝓝 (𝓕.par p₀), ∀ t ∈ Icc (0 : ℝ) 1, dist (q (a, t)) (q (𝓕.par p₀, t)) < r / 2 := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
        have : Continuous fun z : P × ℝ => dist (q (z.1, z.2)) (q (𝓕.par p₀, z.2)) := (q1.continuous.comp (by fun_prop)).dist (q1.continuous.comp (by fun_prop))
        have h3 := this.tendsto (𝓕.par p₀, t)
        rw [dist_self] at h3
        exact h3.eventually (gt_mem_nhds (half_pos hr))
      exact (hc 𝓕.par_smooth).eventually k1
    filter_upwards [b1, b2, self_mem_nhdsWithin] with p c1 c2 hpU z hz
    have hz' : z = (ε * (ε * z.1), ε * (ε * z.2)) := by rw [← mul_assoc, ← mul_assoc, hs.sign.mul_self, one_mul, one_mul]
    have e := fun p' hp' => h2 p' hp' ⟨ε * z.1, (hs.mem _).2 hz⟩ (ε * z.2)
    rw [hz', e p hpU, e p₀ hp]
    refine lt_of_le_of_lt (dist_add_add_le _ _ _ _) ?_
    have d1 : dist (q (𝓕.par p, ε * z.2)) (q (𝓕.par p₀, ε * z.2)) < r / 2 := by
      have hper : ∀ a, Function.Periodic (fun t => q (a, t)) 1 := fun a t => q2 a t
      obtain ⟨t, ht, n, hn⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, ε * z.2 = t + n := ⟨Int.fract (ε * z.2), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⌊ε * z.2⌋, (Int.fract_add_floor _).symm⟩
      have k2 : ∀ a, q (a, ε * z.2) = q (a, t) := fun a => by rw [hn]; simpa using (hper a).int_mul n t
      rw [k2, k2]; exact c2 t ht
    have d2 : dist (L fun i => fnC J M (le_trans (by omega) (hk 0)) (h p i) (⟨ε * z.1, (hs.mem _).2 hz⟩, ((ε * z.2 : ℝ) : S1)))
        (L fun i => fnC J M (le_trans (by omega) (hk 0)) (h p₀ i) (⟨ε * z.1, (hs.mem _).2 hz⟩, ((ε * z.2 : ℝ) : S1))) < r / 2 := by
      rw [dist_eq_norm, ← map_sub]
      refine lt_of_le_of_lt ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) c1
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have k3 := map_sub (fnL (fun m => le_trans (by omega) (hk m)) hs.half (⟨ε * z.1, (hs.mem _).2 hz⟩, ((ε * z.2 : ℝ) : S1))) (h p i) (h p₀ i)
      refine le_trans (le_of_eq (congrArg norm k3.symm)) (le_trans (hC' (h p i - h p₀ i) (⟨ε * z.1, (hs.mem _).2 hz⟩, ((ε * z.2 : ℝ) : S1)) : _) (mul_le_mul_of_nonneg_left ?_ hC0))
      exact norm_le_pi_norm (h p - h p₀) i
    exact (add_lt_add d1 d2).trans_eq (add_halves r)
  filter_upwards [a1, (W.finite_pts.eventually_all).2 a2, self_mem_nhdsWithin] with p c1 c2 hpU y hy
  rcases polar_or 𝓕.disk hy with hd | ⟨x, hx, z, hz, rfl⟩
  · rw [𝓕.core_eq p hpU y hy hd, 𝓕.core_eq p₀ hp y hy hd, dist_eq_norm, ← map_sub]
    exact lt_of_le_of_lt (hC _ _) c1
  · exact c2 x hx z (by linarith)

include hp in
/-- **The maps of the family are bounded.** -/
theorem bounded_w : ∃ C : ℝ, ∀ y ∉ W.pts, ‖𝓕.w p₀ y‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound (W := W) (F := V) 3 (Nat.le_succ 2) 0
  have a2 : ∀ x : X.S, ∃ C : ℝ, x ∈ W.pts → ∀ z : ℝ × ℝ, 0 ≤ z.1 → ‖𝓕.w p₀ (X.polar (𝓕.φ x) z)‖ ≤ C := fun x => by
    by_cases hx : x ∈ W.pts
    swap
    · exact ⟨0, fun h => (hx h).elim⟩
    obtain ⟨ι, _, crd, ε, I, J, hs, hI, E, M, hk, q, h, q1, q2, h1, h2⟩ := 𝓕.ends x hx
    obtain ⟨C', hC0, hC'⟩ := abs_fnC_le M hs.half (le_trans (by omega) (hk 0))
    let L : (ι → ℝ) →L[ℝ] V := crd.symm
    have hqc : Continuous fun t => q (𝓕.par p₀, t) := q1.continuous.comp (by fun_prop)
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hqc.continuousOn
    refine ⟨C₂ + ‖L‖ * (C' * ‖h p₀‖), fun _ z hz => ?_⟩
    have hz' : z = (ε * (ε * z.1), ε * (ε * z.2)) := by rw [← mul_assoc, ← mul_assoc, hs.sign.mul_self, one_mul, one_mul]
    rw [hz', h2 p₀ hp ⟨ε * z.1, (hs.mem _).2 hz⟩ (ε * z.2)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hper : Function.Periodic (fun t => q (𝓕.par p₀, t)) 1 := fun t => q2 _ t
      have hn : ε * z.2 = Int.fract (ε * z.2) + (⌊ε * z.2⌋ : ℤ) := (Int.fract_add_floor _).symm
      have k2 : q (𝓕.par p₀, ε * z.2) = q (𝓕.par p₀, Int.fract (ε * z.2)) := (congrArg (fun t => q (𝓕.par p₀, t)) hn).trans (by simpa using hper.int_mul ⌊ε * z.2⌋ (Int.fract (ε * z.2)))
      rw [k2]; exact hC₂ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hC' _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (h p₀) i) hC0)
  choose C₁ hC₁ using a2
  refine ⟨C * ‖𝓕.core p₀‖ + ∑ x ∈ W.finite_pts.toFinset, |C₁ x|, fun y hy => ?_⟩
  have s0 : 0 ≤ ∑ x ∈ W.finite_pts.toFinset, |C₁ x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases polar_or 𝓕.disk hy with hd | ⟨x, hx, z, hz, rfl⟩
  · rw [𝓕.core_eq p₀ hp y hy hd]
    exact (hC _ _).trans (le_add_of_nonneg_right s0)
  · have h1 := Finset.single_le_sum (f := fun x => |C₁ x|) (fun _ _ => abs_nonneg _) (W.finite_pts.mem_toFinset.2 hx)
    have h2 : 0 ≤ C * ‖𝓕.core p₀‖ := (norm_nonneg _).trans (hC (𝓕.core p₀) (X.polar (𝓕.φ x) z))
    exact ((hC₁ x hx z (by linarith)).trans (le_abs_self _)).trans (h1.trans (le_add_of_nonneg_left h2))

end MapFamily

end SFT.EndSystem
