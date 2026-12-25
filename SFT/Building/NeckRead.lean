import SFT.Building.NeckPatch

/-!
# The operator of the surface and the operator of a neck differ by terms which gain one level

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 and 18; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

Notation of `NeckPatch.lean`: `D` is the operator of the surface, `L₀` the operator of the neck, `κ(s)` the cut-off function, `Z` the rest of the trivialization.

* **`NeckMaps.read`**: `ρ' D h - L₀ ρ h = ± (κ Z z - ½ κ' z)` for `z = L h`, so `ρ' D - L₀ ρ` gains one level.
* **`NeckMaps.ext`**: `D η f - η' L₀ f` is the form with the value `L' (½ κ' f + κ Z f)` on `∂_s`, so `D η - η' L₀` gains one level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Filler (IsRep IsMulOp sgn exists_isRep uniCyl_bool sgn_mul_sgn)
open SFT.Fredholm (Raises raises_of_forall)

noncomputable section

namespace SFT

/-- A pair of maps of class `(ℓ + m, δ_m)` is given by an element of level `m`. -/
theorem exists_rep {ι : Type} [Fintype ι] {ℓ m : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hk : 2 ≤ ℓ + m) {R : Bool → ℝ × ℝ → Orbit.Tgt ι}
    (hR : ∀ b, CylClass (ℓ + m) (δ m) (R b)) : ∃ x : (pairSc ℓ δ h0 hmono (Option ι)) m, IsRep hk x R := by
  obtain ⟨C, h⟩ := exists_isRep (h0 := h0) (hmono := hmono) hk (uniCyl_bool (F := fun _ : Unit => R) (hR false).uni (hR true).uni)
  obtain ⟨x, h1, -⟩ := h ()
  exact ⟨x, h1⟩

lemma ext_alg {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : V →L[ℝ] F) {ε κ₀ κ d : ℝ} (hε : ε * ε = 1) (a f z : V)
    (h : κ₀ = 1 ∨ κ = 0 ∧ d = 0) : (ε * κ₀) • L (ε • ((1 / 2 * d) • f + κ • z)) = L (κ • a + (1 / 2 * d) • f + κ • z) - (ε * κ) • L (ε • a) := by
  simp only [map_smul, map_add, smul_smul, smul_add]
  rcases h with rfl | ⟨rfl, rfl⟩
  · rw [mul_one, mul_right_comm ε κ ε, hε, one_mul]; simp only [← mul_assoc, hε, one_mul]; abel
  · simp

/-- The coordinate `s` of a point of the discs. -/
lemma PairEnds.polar_eq {X : NodedSurface} {W : EndSystem X} {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {b b' : Bool} {p q : ℝ × ℝ} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1)
    (h : X.polar (𝓔.φ b) p = X.polar (𝓔.φ b') q) : p.1 = q.1 := by
  have hbb : b = b' := by
    by_contra hne
    exact Set.disjoint_left.1 (𝓔.disjoint_disc hne) (EndSystem.IsDisk.polar_disc _ hp) (h ▸ EndSystem.IsDisk.polar_disc _ hq)
  subst hbb
  have h7 := congrArg (𝓔.φ b) h
  rw [(𝓔.disk b).apply_polar hp, (𝓔.disk b).apply_polar hq] at h7
  have h8 := congrArg norm h7
  rw [GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, Real.exp_eq_exp] at h8
  exact mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity) (by linarith)

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {ι : Type} [Fintype ι]
  {hB : B.IsMatched} {𝒯 : NeckTriv B A 𝓔 ι} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The two terms `± κ'(s) f / 2` and `κ(s) Z f`. -/
theorem NeckTriv.cylClass_rest (𝒯 : NeckTriv B A 𝓔 ι) (hℓ : 2 ≤ ℓ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {m : ℕ} (b : Bool) {f : ℝ × ℝ → Orbit.Tgt ι}
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 → SobInvAt saGL (ℓ + 1 + m) f p) (pf : ∀ s t, f (s, t + 1) = f (s, t)) (df : P1WiEnd (ℓ + 1 + m) (δ m) f) (r : ℝ) :
    CylClass (ℓ + (m + 1)) (δ (m + 1)) fun p => sgn b • ((r * deriv 𝒯.κ p.1) • f p + 𝒯.κ p.1 • (𝒯.T b).Z p (f p)) := by
  refine CylClass.const_smul _ ?_
  have h1 := 𝒯.one_le
  have h2 := 𝒯.le_s₀ b
  exact SFT.cylClass_rest (s₀ := 𝒯.s₀) (s₁ := 𝒯.s₀ + 1) (s₂ := 𝒯.s₀ + 2) (n := ℓ + 1 + m) (by linarith) (by omega) (by omega) (GWMemoir.Neck.δ_nonneg δ h0 hmono _)
    (fun p hp => (𝒯.T b).smooth_Z (𝓔.disk b) (h2.trans_lt hp)) (fun s t hs => (𝒯.T b).per_Z t (h2.trans_lt hs))
    (by have := (𝒯.T b).decay (ℓ + 1 + m) (m + 1); rwa [𝓔.wt b] at this) (fun p hp => hf p (by linarith)) (fun s t _ => pf s t) df
    (contDiff_const.mul (contDiff_infty_iff_deriv.1 𝒯.isRamp_κ.smooth).2) 𝒯.isRamp_κ.smooth (fun s hs => by rw [𝒯.dκ_zero hs, mul_zero]) (fun s hs => 𝒯.κ_zero hs)
    (fun s hs => by rw [𝒯.dκ_one hs, mul_zero]) (fun s hs => 𝒯.κ_one hs) (ContinuousLinearMap.id ℝ _)

namespace NeckMaps

variable (𝒩 : NeckMaps hB 𝒯 hℓ h0 hmono) {D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
  (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
  {L₀ : ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))} (hL : 𝒯.IsLocal L₀)

include hD hL in
/-- **`ρ' D - L₀ ρ` gains one level.** -/
theorem read (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (m : ℕ) : Raises (pairSc ℓ δ h0 hmono (Option ι)) m ((𝒩.ρ' m).comp (D m) - (L₀ m).comp (𝒩.ρ m)) := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hk2 : 2 ≤ ℓ + (m + 1) := by omega
  refine raises_of_forall fun v => ?_
  set h := fun y => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v with hh
  have hv := EndSystem.EndBundle.sev_mem hB v
  let z : Bool → ℝ × ℝ → Orbit.Tgt ι := fun b q => (𝒯.T b).L (X.polar (𝓔.φ b) q) (h (X.polar (𝓔.φ b) q))
  have hm : ∀ b, (fun y => (𝒯.T b).L y (h y)) ∈ W.free.maps (Orbit.Tgt ι) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m := fun b => (𝒯.T b).coeff_L.mul_mem (EndSystem.free_of_maps hΓ hv.1)
  have hzl : ∀ b (p : ℝ × ℝ), 0 < p.1 → SobInvAt saGL (ℓ + 1 + m) (z b) p := fun b p hp =>
    NodedSurface.polar_of_hloc (𝓔.disk b).hol ((𝓔.disk b).target (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))))
      (EndSystem.hloc_of_mem (hm b) (by rw [EndSystem.free_pts]; exact (𝓔.disk b).polar_notMem hp.le))
  have hze : ∀ b, P1WiEnd (ℓ + 1 + m) (δ m) (z b) := fun b => by
    have := EndSystem.free_end (hm b) (𝓔.mem b) (𝓔.disk b).hol; rwa [𝓔.wt b] at this
  have hzd : ∀ b (p : ℝ × ℝ), 0 < p.1 → DifferentiableAt ℝ (z b) p := fun b p hp => by
    have e : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds hp)
    exact (areaH_contDiffAt_of_sobInvAt saGL (by omega : 3 ≤ ℓ + 1 + m) (e.mono fun q hq => hzl b q hq) (fun w hw => (show SobInvAt saGL (ℓ + 1 + m) (z b) w from hw).1.continuousWithinAt)
      (hzl b p hp)).differentiableAt one_ne_zero
  obtain ⟨r, hr⟩ := exists_rep (h0 := h0) (hmono := hmono) hk2 fun b => 𝒯.cylClass_rest hℓ h0 hmono b (hzl b) (fun s t => by simp only [z, NodedSurface.polar_add_one]) (hze b) (-(1 / 2))
  refine ⟨r, ?_⟩
  obtain ⟨f, f1, f2⟩ := 𝒩.ρ_spec m hk1 v
  obtain ⟨g₁, g1, g2⟩ := 𝒩.ρ'_spec m hk (D m v)
  obtain ⟨g₂, g3⟩ := SFT.Filler.exists_isRep_one hk (L₀ m (𝒩.ρ m v))
  have e1 : ((𝒩.ρ' m).comp (D m) - (L₀ m).comp (𝒩.ρ m)) v = (-1 : ℝ) • L₀ m (𝒩.ρ m v) + 𝒩.ρ' m (D m v) := by
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]; module
  rw [e1]
  refine (hr.incl (hk := hk)).unique (g3.lin g1 (-1)) fun b y hy => ?_
  have hfz : f b =ᶠ[𝓝 y] fun q => 𝒯.κ q.1 • z b q := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hy)] with q hq using f2 b q hq
  obtain ⟨l1, l2⟩ := hL m hk1 hk _ _ _ f1 g3 b y hy
  rw [g2 b y hy]
  rcases lt_or_ge 𝒯.s₀ y.1 with hs | hs
  · have h3 := (𝒯.T b).read_eq (𝓔.disk b) (g := h) ((𝒯.le_s₀ b).trans_lt hs) (mdiff_sev hB hℓ _ m v ((𝓔.disk b).polar_notMem hy.le)) (z := z b) (hzd b y hy) (by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs)] with q hq
      rw [(𝒯.T b).L'_L q ((𝒯.le_s₀ b).trans_lt hq), hh]; exact (EndSystem.EndBundle.sev_proj hB v _).symm)
    rw [l2 hs, SFT.Filler.linAt_congr EventuallyEq.rfl hfz, linAt_cut _ _ 𝒯.isRamp_κ.smooth (hzd b y hy), hD, h3]
    module
  · have h3 : f b =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hfz, continuous_fst.continuousAt.eventually (𝒯.κ_near (s := y.1) (by linarith))] with q hq hq'
      rw [hq, hq', zero_smul]
    rw [l1 h3, 𝒯.κ_zero (by linarith), 𝒯.dκ_zero (by linarith)]; simp

/-- The set where the extensions do not vanish has the points `s ≥ s₀ + 1`. -/
theorem eventually_zero {m : ℕ} {x : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m} {y : X.S} (hy : y ∉ W.pts) (hn : ∀ b (p : ℝ × ℝ), 𝒯.s₀ < p.1 → y ≠ X.polar (𝓔.φ b) p) :
    ∀ᶠ z in 𝓝 y, EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (𝒩.η m x) = 0 := by
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  obtain ⟨f, hf⟩ := SFT.Filler.exists_isRep_one hk1 x
  obtain ⟨h1, h2⟩ := 𝒩.η_spec m hk1 x f hf
  set r := Real.exp (-(2 * Real.pi * (𝒯.s₀ + 1))) with hr
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, 𝒯.one_le])
  have key : ∀ b, IsClosed ((𝓔.φ b).symm '' closedBall 0 r) := fun b =>
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn ((𝓔.φ b).continuousOn_symm.mono ((closedBall_subset_closedBall hr1).trans (𝓔.disk b).target))).isClosed
  have hr2 : ∀ p : ℝ × ℝ, 𝒯.s₀ + 1 ≤ p.1 ↔ ‖expPolar p‖ ≤ r := fun p => by
    rw [GWMemoir.norm_expPolar, hr, Real.exp_le_exp]
    constructor <;> intro h <;> nlinarith [Real.pi_pos]
  have hyb : ∀ b, y ∉ (𝓔.φ b).symm '' closedBall 0 r := fun b hyb => by
    obtain ⟨p, hp, hyp⟩ := (𝓔.disk b).exists_polar (image_mono (closedBall_subset_closedBall hr1) hyb) fun h => hy (h ▸ 𝓔.mem b)
    refine hn b p ?_ hyp
    obtain ⟨w, hw, hwy⟩ := hyb
    have h3 : w = expPolar p := by
      have := congrArg (𝓔.φ b) (hwy.trans hyp)
      rwa [(𝓔.φ b).right_inv ((𝓔.disk b).target (closedBall_subset_closedBall hr1 hw)), (𝓔.disk b).apply_polar hp] at this
    have h4 := (hr2 p).2 (h3 ▸ mem_closedBall_zero_iff.1 hw)
    linarith
  filter_upwards [EndSystem.eventually_notMem hy, (key true).isOpen_compl.mem_nhds (hyb true), (key false).isOpen_compl.mem_nhds (hyb false)] with w hw h3 h4
  rcases 𝓔.cases_pt w with h5 | ⟨b, p, hp, rfl⟩
  · exact h2 w hw h5
  · have h6 : p.1 ≤ 𝒯.s₀ + 1 := by
      by_contra hcon
      have h7 : X.polar (𝓔.φ b) p ∈ (𝓔.φ b).symm '' closedBall 0 r := ⟨expPolar p, mem_closedBall_zero_iff.2 ((hr2 p).1 (not_le.1 hcon).le), rfl⟩
      cases b
      · exact h4 h7
      · exact h3 h7
    rw [h1 b p hp, 𝒯.κ_zero h6, zero_smul]

include hD hL in
/-- **`D η - η' L₀` gains one level.** -/
theorem ext (m : ℕ) : Raises (B.sp ℓ hℓ) m ((D m).comp (𝒩.η m) - (𝒩.η' m).comp (L₀ m)) := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hk2 : 2 ≤ ℓ + (m + 1) := by omega
  refine raises_of_forall fun k => ?_
  obtain ⟨f, hf⟩ := SFT.Filler.exists_isRep_one hk1 k
  obtain ⟨g, hg⟩ := SFT.Filler.exists_isRep_one hk (L₀ m k)
  have hc := hf.cls
  have hfd : ∀ b p, DifferentiableAt ℝ (f b) p := fun b p => ((hc b).contDiff_one (by omega)).differentiable one_ne_zero p
  obtain ⟨r, hr⟩ := exists_rep (h0 := h0) (hmono := hmono) hk2 fun b => 𝒯.cylClass_rest hℓ h0 hmono b (fun p _ => (hc b).loc p) (hc b).per (hc b).end_ (1 / 2)
  refine ⟨𝒩.η₀ (m + 1) r, EndSystem.EndBundle.ev_inj (B := B) fun y => ?_⟩
  obtain ⟨a1, a2⟩ := 𝒩.η_spec m hk1 k f hf
  obtain ⟨b1, b2⟩ := 𝒩.η'_spec m hk _ g hg
  obtain ⟨c1, c2⟩ := 𝒩.η₀_spec (m + 1) hk2 r _ hr
  by_cases hy : y ∈ W.pts
  · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
  have e1 : B.ev hℓ m y (((D m).comp (𝒩.η m) - (𝒩.η' m).comp (L₀ m)) k) = B.ev hℓ m y (D m (𝒩.η m k)) - B.ev hℓ m y (𝒩.η' m (L₀ m k)) := by
    rw [_root_.sub_apply, map_sub]; rfl
  rw [ev_incl_form, e1]
  -- the value of the operator where the section vanishes
  have z0 : (∀ᶠ z in 𝓝 y, EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (𝒩.η m k) = 0) → B.ev hℓ m y (D m (𝒩.η m k)) = 0 := fun h => by
    have h1 : X.d (fun z => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (𝒩.η m k)) y = 0 := by
      rw [NodedSurface.d, EventuallyEq.mfderiv_eq (show _ =ᶠ[𝓝 y] fun _ => (0 : F) from h)]; exact mfderiv_const
    rw [hD, EndSystem.EndBundle.cr_off _ _ hy, h.self_of_nhds, map_zero, add_zero]
    ext1 v
    rw [EndSystem.EndBundle.dbar_apply B _ hy, h1]; simp
  rcases 𝓔.cases_pt y with hO | ⟨b, p, hp, rfl⟩
  · rw [c2 y hy hO, b2 y hy hO, sub_zero, z0 (𝒩.eventually_zero hy fun b p hp => hO b p (by linarith [𝒯.one_le]))]
  -- forms are determined by the value on `∂_s`
  have hs1 := (𝓔.disk b).polar_mem hp.le
  have hs2 : 𝓔.φ b (X.polar (𝓔.φ b) p) ≠ 0 := by rw [(𝓔.disk b).apply_polar hp.le]; exact expPolar_ne_zero _
  have hds : ∀ {ξ ξ' : E2 →L[ℝ] F}, B.antiForm (𝓔.φ b) (X.polar (𝓔.φ b) p) (ξ (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p))) = ξ →
      B.antiForm (𝓔.φ b) (X.polar (𝓔.φ b) p) (ξ' (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p))) = ξ' → ξ (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p)) = ξ' (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p)) → ξ = ξ' :=
    fun h h' e => by rw [← h, e, h']
  have hform : ∀ {n : ℕ} (w : (B.sp ℓ hℓ) n), B.antiForm (𝓔.φ b) (X.polar (𝓔.φ b) p) (B.ev hℓ n (X.polar (𝓔.φ b) p) w (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p))) = B.ev hℓ n (X.polar (𝓔.φ b) p) w :=
    fun w => B.antiForm_eq (B.ev_mem_forms w).1 hy (𝓔.disk b).hol hs1 hs2
  refine hds (hform _) (by rw [_root_.sub_apply, map_sub, hform, hform]) ?_
  rw [_root_.sub_apply, c1 b p hp, b1 b p hp]
  rcases lt_or_ge 𝒯.s₀ p.1 with hs | hs
  · have hs' := (𝒯.le_s₀ b).trans_lt hs
    have h3 := (𝒯.T b).read_eq (𝓔.disk b) (g := fun z => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (𝒩.η m k)) hs' (mdiff_sev hB hℓ _ m _ hy)
      (z := fun q => 𝒯.κ q.1 • f b q) (((𝒯.isRamp_κ.smooth.comp contDiff_fst).contDiffAt.differentiableAt (by simp)).smul (hfd b p)) (by
        filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
        rw [a1 b q hq, map_smul])
    have h4 : B.ev hℓ m (X.polar (𝓔.φ b) p) (D m (𝒩.η m k)) (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p)) =
        (𝒯.T b).L' (X.polar (𝓔.φ b) p) ((𝒯.T b).L (X.polar (𝓔.φ b) p) (B.ev hℓ m (X.polar (𝓔.φ b) p) (D m (𝒩.η m k)) (X.ds (𝓔.φ b) (X.polar (𝓔.φ b) p)))) := by
      rw [(𝒯.T b).L'_L p hs', (B.ev_mem_forms _).1.proj hy]
    rw [h4, hD, h3, linAt_cut _ _ 𝒯.isRamp_κ.smooth (hfd b p), (hL m hk1 hk _ _ _ hf hg b p hp).2 hs, map_smul ((𝒯.T b).Z p)]
    refine ext_alg _ (sgn_mul_sgn b) _ _ _ ?_
    rcases le_or_gt p.1 (𝒯.s₀ + 1) with h6 | h6
    · exact Or.inr ⟨𝒯.κ_zero h6, 𝒯.dκ_zero h6⟩
    · exact Or.inl (𝒯.κ₀_one h6.le)
  · rw [z0 (𝒩.eventually_zero hy fun b' q hq hqe => ?_), 𝒯.κ₀_zero hs, 𝒯.κ_zero (by linarith)]
    · simp
    · linarith [𝓔.polar_eq hp.le (by linarith [𝒯.one_le]) hqe]

end NeckMaps

end SFT
