import SFT.Building.FilledCoreMean
import SFT.Building.FilledNecksVar
import SFT.Building.FilledCoreLocal

/-!
# The mean values of the reading of a section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `NearAt.lam_eq`: the coefficients `λ` depend on the values for large `|s|` only.
* **`contracts_lam`**: if `w` is a map into the pairs which is affine for large `|s|`, and the parameter `p(b, x) = g(b) + ℓ x` is such that `a(p) = 0` for `b = b₀`, then `(b, x) ↦ λ(p(b, x), w(x))` satisfies the contraction estimate with the derivative `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open SFT.Fredholm (Contracts)
open scoped Manifold
open Module
open SFT.Fredholm (Ambient)
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

section Abstract

variable {P ι κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ)
  {δ : ℕ → ℝ} (h0 : 0 < δ 0) {hmono : StrictMono δ}

lemma NeckData.lam_zero {p : P} (ha : N.a p = 0) (x : (pairSc 3 δ h0.le hmono (Option ι)) 0) (j : κ) : N.lam (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x j = 0 := by
  rw [N.lam_eq_lamAv, ha]
  have h1 := avX_zero (h0 := h0.le) (hmono := hmono) (hℓ := (by norm_num : 2 ≤ 3)) 0 ((N.yOp (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x).1 j)
  have h2 := avY_zero (h0 := h0.le) (hmono := hmono) (hℓ := (by norm_num : 2 ≤ 3)) 0 ((N.yOp (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x).2 j)
  refine (congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (fun a b : ℝ => a + b) h1 h2)).trans ?_
  change (1 / 2 : ℝ) • ((0 : ℝ) + 0) = 0
  simp

/-- **The coefficients `λ` depend on the values for `|s| > S` only**, for `S < R/2`. -/
lemma NearAt.lam_eq {S : ℝ} (hS : 0 ≤ S) {p : P} (hp : p ∈ N.D) (hR : N.a p ≠ 0 → S < glLength (N.a p) / 2) {x x' : (pairSc 3 δ h0.le hmono (Option ι)) 0} (h : NearAt S x x') (j : κ) :
    N.lam (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x j = N.lam (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x' j := by
  rcases eq_or_ne (N.a p) 0 with h1 | h1
  · rw [N.lam_zero h0 h1, N.lam_zero h0 h1]
  have ha : ‖N.a p‖ < 1 / 2 := (N.small p hp).trans (by norm_num)
  have h2 : NearAt S (N.yOp (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x) (N.yOp (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x') := NearAt.yOp N h0 hmono (by norm_num) h
  rw [N.lam_eq_lamAv, N.lam_eq_lamAv]
  generalize N.yOp (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x = y at h2 ⊢
  generalize N.yOp (ℓ := 3) (by norm_num) δ h0.le hmono p 0 x' = y' at h2 ⊢
  obtain ⟨u, v, rfl⟩ := exists_pr 0 y
  obtain ⟨u', v', rfl⟩ := exists_pr 0 y'
  have hk : 2 ≤ 3 + 0 := by norm_num
  obtain ⟨k1, k2⟩ := (nearAt_pr hk hS u v u' v').1 h2
  have hR' := hR h1
  have e1 : trH (by omega : 1 ≤ 3 + 0) (glLength (N.a p) / 2) (u j) = trH (by omega : 1 ≤ 3 + 0) (glLength (N.a p) / 2) (u' j) := by
    rw [SFT.trH_eq_integral (h0 := h0.le) (hmono := hmono) (by norm_num), SFT.trH_eq_integral (h0 := h0.le) (hmono := hmono) (by norm_num)]
    exact intervalIntegral.integral_congr fun t _ => k1 j (glLength (N.a p) / 2, t) hR'
  have e2 : trH (by omega : 1 ≤ 3 + 0) (-(glLength (N.a p) / 2)) (v j) = trH (by omega : 1 ≤ 3 + 0) (-(glLength (N.a p) / 2)) (v' j) := by
    rw [SFT.trH_eq_integral (h0 := h0.le) (hmono := hmono) (by norm_num), SFT.trH_eq_integral (h0 := h0.le) (hmono := hmono) (by norm_num)]
    exact intervalIntegral.integral_congr fun t _ => k2 j (-(glLength (N.a p) / 2), t) (by change -(glLength (N.a p) / 2) < -S; linarith)
  have f1 : ∀ u : Cyl 3 δ h0.le hmono κ 0, (show ℝ from avX 3 δ h0.le hmono (by norm_num) (N.a p) 0 (qPo 3 δ h0.le hmono 0 (u j))) = trH (by omega : 1 ≤ 3 + 0) (glLength (N.a p) / 2) (u j) := fun u => avX_mk h1 ha 0 (u j)
  have f2 : ∀ v : Cyl 3 δ h0.le hmono κ 0, (show ℝ from avY 3 δ h0.le hmono (by norm_num) (N.a p) 0 (qNo 3 δ h0.le hmono 0 (v j))) = trH (by omega : 1 ≤ 3 + 0) (-(glLength (N.a p) / 2)) (v j) := fun v => avY_mk h1 ha 0 (v j)
  exact congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) ((f1 u).trans (e1.trans (f1 u').symm)) ((f2 v).trans (e2.trans (f2 v').symm)))

/-- **The mean values of a map which is affine near the ends** have the contraction estimate with derivative `0`. -/
theorem contracts_lam {G V : Type*} [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] {b₀ : G} {g : G → P} (hg : ContinuousAt g b₀) (hD : g b₀ ∈ N.D) (T : V →L[ℝ] P) (ha : ∀ x, N.a (g b₀ + T x) = 0)
    {w : V → (pairSc 3 δ h0.le hmono (Option ι)) 0} (hw : ContinuousAt w 0) {S : ℝ} (hS : 0 ≤ S) (hw' : ∀ (x y : V) (c : ℝ), NearAt S (w (x + c • y) + c • w 0) (w x + c • w y)) (j : κ) :
    Contracts (fun b x => N.lam (ℓ := 3) (by norm_num) δ h0.le hmono (g b + T x) 0 (w x) j) (fun _ => 0) b₀ := by
  have ha0 : N.a (g b₀) = 0 := by simpa using ha 0
  set F : P × (pairSc 3 δ h0.le hmono (Option ι)) 0 → ℝ := fun q => N.lam (ℓ := 3) (by norm_num) δ h0.le hmono q.1 0 q.2 j with hF
  obtain ⟨L, hL⟩ := N.strict_lam (h0 := h0.le) (hmono := hmono) h0 hD ha0 (w 0) j
  -- the derivative is `0` in the directions of `T`
  have hLT : ∀ x, L (T x) = 0 := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => F (g b₀ + t • T x, w 0)) (L (T x)) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (g b₀ + t • T x, w 0)) (T x, 0) 0 := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T x)).const_add (g b₀)
      have h3 : HasFDerivAt F (L.comp (ContinuousLinearMap.fst ℝ P _)) (g b₀ + (0 : ℝ) • T x, w 0) := by rw [zero_smul, add_zero]; exact hL.hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    have h4 : (fun t : ℝ => F (g b₀ + t • T x, w 0)) = fun _ => 0 := funext fun t => N.lam_zero h0 (by rw [← map_smul]; exact ha _) _ _
    rw [h4] at h1
    exact h1.unique (hasDerivAt_const _ _)
  -- the length of the neck
  have hR : ∀ᶠ p in 𝓝 (g b₀), p ∈ N.D ∧ (N.a p ≠ 0 → S < glLength (N.a p) / 2) := by
    have h1 : Tendsto (fun a : ℂ => glLength a) (𝓝[≠] 0) atTop :=
      tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))))
    have h2 : Tendsto N.a (𝓝 (g b₀)) (𝓝 0) := ha0 ▸ (N.smooth_a.continuousOn.continuousAt (N.isOpen_D.mem_nhds hD)).tendsto
    filter_upwards [N.isOpen_D.mem_nhds hD, h2.eventually (eventually_nhdsWithin_iff.1 (h1.eventually_gt_atTop (2 * S)))] with p h3 h4
    exact ⟨h3, fun h5 => by linarith [h4 h5]⟩
  have hop : ∀ p x, |F (p, x)| ≤ ‖N.lamOp (ℓ := 3) (by norm_num) δ h0.le hmono j p 0‖ * ‖x‖ := fun p x => by
    exact (congrArg (fun r : ℝ => ‖r‖) (N.lamOp_apply (by norm_num) j p 0 x)).symm.trans_le (ContinuousLinearMap.le_opNorm (N.lamOp (ℓ := 3) (by norm_num) δ h0.le hmono j p 0) x)
  have hlin : ∀ p (x y : (pairSc 3 δ h0.le hmono (Option ι)) 0) (c : ℝ), F (p, x + c • y) = F (p, x) + c * F (p, y) := fun p x y c => by
    simp only [hF, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  intro ε hε
  obtain ⟨r₀, hr₀, hw0⟩ := Metric.continuousAt_iff.1 hw 1 one_pos
  have hT : 0 < ‖T‖ + 1 := by positivity
  have h1 := hL.isLittleO.def (show 0 < ε / 2 / (‖T‖ + 1) by positivity)
  rw [nhds_prod_eq] at h1
  obtain ⟨O, hO, h1⟩ := (Filter.eventually_prod_self_iff'.1 h1)
  obtain ⟨O₁, hO₁, O₂, hO₂, hO'⟩ := mem_nhds_prod_iff.1 hO
  have h2 : ∀ᶠ p in 𝓝 (g b₀), p ∈ O₁ ∧ (p ∈ N.D ∧ (N.a p ≠ 0 → S < glLength (N.a p) / 2)) ∧ ‖N.lamOp (ℓ := 3) (by norm_num) δ h0.le hmono j p 0‖ < ε * r₀ / 4 :=
    (show ∀ᶠ p in 𝓝 (g b₀), p ∈ O₁ from hO₁).and (hR.and ((N.tendsto_norm_lamOp (ℓ := 3) (by norm_num) h0 j hD ha0 0).eventually (gt_mem_nhds (by positivity))))
  have h3 : Tendsto (fun q : G × V => g q.1 + T q.2) (𝓝 (b₀, 0)) (𝓝 (g b₀)) := by
    have h4 : ContinuousAt (fun q : G × V => g q.1 + T q.2) (b₀, 0) := (hg.comp (f := fun q : G × V => q.1) continuousAt_fst).add (T.continuous.continuousAt.comp continuousAt_snd)
    simpa [ContinuousAt] using h4
  have h5 := h3.eventually h2
  rw [nhds_prod_eq, eventually_prod_iff] at h5
  obtain ⟨pa, hpa, pb, hpb, h5⟩ := h5
  obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff.1 (hpb.and (show ∀ᶠ x in 𝓝 (0 : V), w x ∈ O₂ from hw hO₂))
  refine ⟨r, hr, hpa.mono fun b hb x x' hx hx' => ?_⟩
  obtain ⟨p1, p2, p3⟩ := h5 hb (h6 (show dist x 0 < r by rwa [dist_zero_right])).1
  obtain ⟨p1', -, -⟩ := h5 hb (h6 (show dist x' 0 < r by rwa [dist_zero_right])).1
  have hx2 := (h6 (show dist x' 0 < r by rwa [dist_zero_right])).2
  change g b + T x ∈ O₁ at p1
  change g b + T x' ∈ O₁ at p1'
  set p := g b + T x with hp
  -- the linear part, for a fixed parameter
  have hΛ : ∀ y, |F (p, w y) - F (p, w 0)| ≤ ε / 2 * ‖y‖ := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hc : 0 < 2 * ‖y‖ / r₀ := by positivity
    set c := 2 * ‖y‖ / r₀ with hcd
    have e1 : c • (c⁻¹ • y) = y := smul_inv_smul₀ hc.ne' y
    have e2 : ‖c⁻¹ • y‖ < r₀ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, hcd]
      have : (2 * ‖y‖ / r₀)⁻¹ * ‖y‖ = r₀ / 2 := by field_simp
      rw [this]; linarith
    have e3 := NearAt.lam_eq N h0 hS p2.1 p2.2 (hw' 0 (c⁻¹ • y) c) j
    rw [zero_add, e1] at e3
    have e4 : F (p, w y) + c * F (p, w 0) = F (p, w 0) + c * F (p, w (c⁻¹ • y)) := by rw [← hlin, ← hlin]; exact e3
    have e5 : F (p, w y) - F (p, w 0) = c * F (p, w (c⁻¹ • y) - w 0) := by
      have := hlin p (w (c⁻¹ • y)) (w 0) (-1)
      rw [neg_one_smul, ← sub_eq_add_neg] at this
      rw [this]; linarith
    have e6 : ‖w (c⁻¹ • y) - w 0‖ ≤ 1 := by rw [← dist_eq_norm]; exact (hw0 (by rwa [dist_zero_right])).le
    rw [e5, abs_mul, abs_of_pos hc]
    calc c * |F (p, w (c⁻¹ • y) - w 0)| ≤ c * (ε * r₀ / 4 * 1) := by
          gcongr
          exact (hop _ _).trans (mul_le_mul p3.le e6 (norm_nonneg _) (by positivity))
      _ = ε / 2 * ‖y‖ := by rw [hcd]; field_simp; ring
  have a1 : |F (p, w x) - F (p, w x')| ≤ ε / 2 * ‖x - x'‖ := by
    have e3 := NearAt.lam_eq N h0 hS p2.1 p2.2 (hw' x' (x - x') 1) j
    rw [one_smul, add_sub_cancel] at e3
    have e4 : F (p, w x) + 1 * F (p, w 0) = F (p, w x') + 1 * F (p, w (x - x')) := by rw [← hlin, ← hlin]; exact e3
    have e5 : F (p, w x) - F (p, w x') = F (p, w (x - x')) - F (p, w 0) := by linarith
    rw [e5]; exact hΛ _
  have a2 : |F (p, w x') - F (g b + T x', w x')| ≤ ε / 2 * ‖x - x'‖ := by
    have e1 := h1 (p, w x') (hO' ⟨p1, hx2⟩) (g b + T x', w x') (hO' ⟨p1', hx2⟩)
    have e2 : ((p, w x') : P × (pairSc 3 δ h0.le hmono (Option ι)) 0) - (g b + T x', w x') = (T (x - x'), 0) := by
      rw [Prod.mk_sub_mk, sub_self, hp, add_sub_add_left_eq_sub, map_sub]
    rw [e2] at e1
    have e3 : (L.comp (ContinuousLinearMap.fst ℝ P ((pairSc 3 δ h0.le hmono (Option ι)) 0))) (T (x - x'), 0) = 0 := hLT _
    rw [e3, sub_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at e1
    refine e1.trans ?_
    calc ε / 2 / (‖T‖ + 1) * ‖T (x - x')‖ ≤ ε / 2 / (‖T‖ + 1) * ((‖T‖ + 1) * ‖x - x'‖) := by
          gcongr
          exact (T.le_opNorm _).trans (by gcongr; linarith)
      _ = ε / 2 * ‖x - x'‖ := by field_simp
  rw [zero_apply, sub_zero, Real.norm_eq_abs]
  change |F (p, w x) - F (g b + T x', w x')| ≤ _
  calc _ = |(F (p, w x) - F (p, w x')) + (F (p, w x') - F (g b + T x', w x'))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add a1 a2).trans (by linarith))

end Abstract

/-! ## 2. The reading of a section -/

section Reading

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-- The element of the pair space in the reading at the pair `j`. -/
def rdO : ∀ j : Pr X.B, (SecSp 𝒜 h) 0 → (orbitSc (finrank ℝ E) (wtP X j) (wtP_pos X j).le (wtP_mono X j)) 0
  | .inl z, ξ => (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2
  | .inr e, ξ => (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2

/-- The reading at a node, in terms of the values at the point and at the node. -/
theorem halfVal_node (e : FloorNode X.B) (b : Bool) (ξ ξ' : (SecSp 𝒜 h) 0) {p : ℝ × ℝ} (hp : C.T.s₁ ≤ p.1) :
    halfVal (rdO C (.inr e) ξ) b p - halfVal (rdO C (.inr e) ξ') b p =
      linAtP C (.inr e) (polP X (.inr e) b p) (SecSp.val ξ (polP X (.inr e) b p) - SecSp.val ξ' (polP X (.inr e) b p)) - linAtP C (.inr e) (nodeL e) (SecSp.val ξ (nodeL e) - SecSp.val ξ' (nodeL e)) := by
  have h1 : 0 ≤ p.1 := zero_le_one.trans (C.T.one_le.trans hp)
  have h2 : ∀ ξ : (SecSp 𝒜 h) 0, halfVal (rdO C (.inr e) ξ) b p = SFT.idProd (toRN (finrank ℝ E)).symm.toContinuousLinearMap
      (kn C.Λ (toRN (finrank ℝ E)) (.inr e) (polP X (.inr e) b p) (SecSp.val ξ (polP X (.inr e) b p)) - kn C.Λ (toRN (finrank ℝ E)) (.inr e) (nodeL e) (SecSp.val ξ (nodeL e))) := fun ξ => by
    have a1 : hlf C.Λ (toRN (finrank ℝ E)) (.inr e) b (C.T.rd (.inr e) ξ) p = (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).1 +
        (if b then valN (rdO C (.inr e) ξ) (dnP p) else valP (rdO C (.inr e) ξ) (upP p)) := by cases b <;> rfl
    have a2 := a1.symm.trans (C.T.hlf_rd (.inr e) b ξ p hp)
    rw [SecSp.tot, fld_node e b _ (polar_mem_disc _ h1), zero_add, rd_node_fst] at a2
    exact congrArg _ (eq_sub_of_add_eq' a2)
  rw [h2, h2, ← kn_sub, ← kn_sub, ← map_sub, ← map_sub, sub_sub_sub_comm]

lemma val_affine (ξ η ζ : (SecSp 𝒜 h) 0) (c : ℝ) (y : X.Srf.S) : SecSp.val (ξ + c • (η - ζ)) y - SecSp.val ξ y = c • (SecSp.val η y - SecSp.val ζ y) := by
  have e1 : SecSp.val (ξ + c • (η - ζ)) y = SecSp.val ξ y + c • (SecSp.val η y - SecSp.val ζ y) := by
    have := (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y).map_add (SecSp.sect ξ) (c • (SecSp.sect η - SecSp.sect ζ))
    rw [map_smul, map_sub] at this
    exact this
  rw [e1, add_sub_cancel_left]

/-- **The reading is affine in the section** near the ends; at an interface pair it does not depend on the parameters of the section. -/
theorem halfVal_rdO (j : Pr X.B) (ξ η ζ : (SecSp 𝒜 h) 0) (c : ℝ) (b : Bool) {p : ℝ × ℝ} (hp : C.T.s₁ ≤ p.1) :
    halfVal (rdO C j (ξ + c • (η - ζ))) b p + c • halfVal (rdO C j ζ) b p = halfVal (rdO C j ξ) b p + c • halfVal (rdO C j η) b p := by
  have key : halfVal (rdO C j (ξ + c • (η - ζ))) b p - halfVal (rdO C j ξ) b p = c • (halfVal (rdO C j η) b p - halfVal (rdO C j ζ) b p) := by
    rcases j with z | e
    · have h1 := halfVal_sub_iface C z b (ξ + c • (η - ζ)) ξ hp
      have h2 := halfVal_sub_iface C z b η ζ hp
      rw [val_affine, map_smul] at h1
      exact h1.trans (congrArg (c • ·) h2.symm)
    · rw [halfVal_node C e b _ _ hp, halfVal_node C e b _ _ hp, val_affine, val_affine, map_smul, map_smul, ← smul_sub]
  rw [sub_eq_iff_eq_add.1 key, smul_sub]; abel

/-- **The element of the pair space** in the variables of the neck. -/
def rdW (j : Pr X.B) (ξ : (SecSp 𝒜 h) 0) : (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0 := unswapSc (finrank ℝ E) (wtP X j) (wtP_pos X j).le (wtP_mono X j) 0 (rdO C j ξ)

theorem nearAt_rdW (j : Pr X.B) (ξ η ζ : (SecSp 𝒜 h) 0) (c : ℝ) : NearAt C.T.s₁ (rdW C j (ξ + c • (η - ζ)) + c • rdW C j ζ) (rdW C j ξ + c • rdW C j η) := by
  have h0 : 0 ≤ C.T.s₁ := zero_le_one.trans C.T.one_le
  have hk : 2 ≤ 3 + 0 := by norm_num
  have hr : ∀ ξ, ∃ g, IsRep hk (rdW C j ξ) g := fun ξ => by
    obtain ⟨u, v, e⟩ := exists_pr 0 (rdW C j ξ)
    exact ⟨_, e ▸ isRep_repF hk u v⟩
  choose g hg using hr
  have hl : ∀ (x y : (SecSp 𝒜 h) 0), IsRep hk (rdW C j x + c • rdW C j y) fun b y' => g x b y' + c • g y b y' := fun x y => by
    have := (hg y).lin (hg x) c
    rw [add_comm] at this
    simpa only [add_comm] using this
  refine nearAt_of_rep h0 (hl _ _) (hl _ _) fun b y hy => ?_
  have hv : ∀ ξ, g ξ b y = halfVal (rdO C j ξ) (!b) y := fun ξ => by
    have := isRep_unswap (rdO C j ξ) (hg ξ) (!b) (h0.trans_lt hy)
    rwa [Bool.not_not] at this
  rw [hv, hv, hv, hv]
  exact halfVal_rdO C j ξ η ζ c (!b) hy.le

theorem continuous_rdW (j : Pr X.B) : Continuous (rdW C j) := by
  have h1 : Continuous (C.T.rd j) := continuousOn_univ.1 (C.T.smooth_rd j 0).isSc0.continuousOn_base
  refine (unswapSc (finrank ℝ E) (wtP X j) (wtP_pos X j).le (wtP_mono X j) 0).continuous.comp ?_
  cases j with
  | inl z => exact continuous_snd.comp h1
  | inr e => exact continuous_snd.comp h1

end Reading

end SFT.Filler
