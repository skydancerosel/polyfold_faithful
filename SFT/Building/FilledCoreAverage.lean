import SFT.Building.FilledCoreSolve

/-!
# The retraction with fixed parameters on the low part of the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

For `s ≤ R/2 - 1` the splicing projection subtracts from `h` the sum `∑_k λ_k X_k(t)`, where the mean values `λ_k` are taken over the middle loop.

* `valP_projOp_low`, `valN_projOp_low`: this formula for the neck data `N`.
* `avE`: the map `t ↦ ∑_k λ_k X_k(t)` at a pair; at a node it does not depend on `t`.
* **`hlf_pjE`**: the reading of `pjE x` is that of `x` minus `avE`.
* **`tot_kfix`**: on the discs the section after the retraction is `tot ξ - β₀(s) Dκ_j⁻¹ (avE)`, for `s ≤ R/2 - 1`; `tot_kfix_off`: off the discs it does not change.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord
attribute [local instance] fintypeFreeX

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. One neck -/

section Neck

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (N : NeckData P (Option (Fin n)) κ)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {p : P} (ha0 : N.a p ≠ 0) (ha : ‖N.a p‖ < 1 / 4) (h : (orbitSc n δ h0 hmono) 0)

include ha0 ha in
/-- **For `s ≤ R/2 - 1` the projection subtracts the mean values.** -/
theorem valP_projOp_low (z : HalfP) {t : ℝ} (ht : z.2 = (t : S1)) (hz : z.1.1 ≤ glLength (N.a p) / 2 - 1) (i : Option (Fin n)) :
    crd i (valP (swapSc n δ h0 hmono 0 (N.projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 (unswapSc n δ h0 hmono 0 h))) z) =
      crd i (valP h z) - ∑ j, N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 (unswapSc n δ h0 hmono 0 h) j * N.Xx.B i j (p, t) := by
  have h3 := three_lt_half ha0 ha
  have hz' : z.1.1 ≤ glLength (N.a p) := by linarith
  rw [valP_projOp N hβ ha0 ha h z ht i, dif_pos hz', F3_low hβ hz, one_mul, glueVal, hβ.one_of_le _ (by linarith : z.1.1 - glLength (N.a p) / 2 ≤ -1), hβ.zero_of_ge (by linarith : 1 ≤ -(z.1.1 - glLength (N.a p) / 2)), one_smul, zero_smul, add_zero]

include ha0 ha in
/-- The same on `ℝ⁻ × S¹`. -/
theorem valN_projOp_low (z : HalfN) {t : ℝ} (ht : z.2 = (t : S1)) (hz : -z.1.1 ≤ glLength (N.a p) / 2 - 1) (i : Option (Fin n)) :
    crd i (valN (swapSc n δ h0 hmono 0 (N.projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 (unswapSc n δ h0 hmono 0 h))) z) =
      crd i (valN h z) - ∑ j, N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 (unswapSc n δ h0 hmono 0 h) j * N.Xy.B i j (p, t) := by
  have h3 := three_lt_half ha0 ha
  have hz' : -glLength (N.a p) ≤ z.1.1 := by linarith
  have e : (upPt (glLength (N.a p)) (glTwist (N.a p) : S1) z hz').1.1 = z.1.1 + glLength (N.a p) := rfl
  rw [valN_projOp N hβ ha0 ha h z ht i, dif_pos hz', F3_low hβ hz, one_mul, glueVal, hβ.zero_of_ge (by rw [e]; linarith : 1 ≤ (upPt (glLength (N.a p)) (glTwist (N.a p) : S1) z hz').1.1 - glLength (N.a p) / 2),
    hβ.one_of_le _ (by rw [e]; linarith : -((upPt (glLength (N.a p)) (glTwist (N.a p) : S1) z hz').1.1 - glLength (N.a p) / 2) ≤ -1), one_smul, zero_smul, zero_add, lowPt_upPt]

end Neck

/-! ## 2. The pairs -/

variable (C) in
/-- **The sum of the mean values at a pair**, `t ↦ ∑_k λ_k X_k(t)`. -/
def avE (ρ : Fin X.B.top → ℝ) (α : FloorNode X.B → ℂ) : ∀ j : Pr X.B, Bool → El C.Λ (toRN (finrank ℝ E)) j → ℝ → Tgt (finrank ℝ E)
  | .inl z, b, x => fun t => ofCrd fun i => ∑ k, (shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)).lam (ℓ := 3) (by norm_num) _ (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos.le (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono ((ρ (ifaceIdx X.hB z), x.1), 0) 0 (unswapSc _ _ _ _ 0 x.2) k *
      cond b ((shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)).Xy.B i k (((ρ (ifaceIdx X.hB z), x.1), 0), -t))
        ((shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)).Xx.B i k (((ρ (ifaceIdx X.hB z), x.1), 0), t))
  | .inr e, _, x => fun _ => ofCrd (ndLam (α e) x.2)

lemma crd_ofCrd' {N : ℕ} (i : Option (Fin N)) (v : Option (Fin N) → ℝ) : crd i (ofCrd v) = v i := by cases i <;> rfl

lemma tgt_ext {N : ℕ} {v w : Tgt N} (e : ∀ i, crd i v = crd i w) : v = w := (crdE N).injective (funext e)

lemma crd_sub' {N : ℕ} (i : Option (Fin N)) (v w : Tgt N) : crd i (v - w) = crd i v - crd i w := congrFun ((crdE N).map_sub v w) i

/-- **The reading of the projection for `s ≤ R/2 - 1`.** -/
theorem hlf_pjE {ρ : Fin X.B.top → ℝ} {α : FloorNode X.B → ℂ} {j : Pr X.B} {x : El C.Λ (toRN (finrank ℝ E)) j} (hx : x ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α j)
    (h : glE C.Λ (toRN (finrank ℝ E)) ρ α j x ≠ 0) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (glE C.Λ (toRN (finrank ℝ E)) ρ α j x) / 2 - 1) :
    hlf C.Λ (toRN (finrank ℝ E)) j b (pjE C ρ α j x) p = hlf C.Λ (toRN (finrank ℝ E)) j b x p - avE C ρ α j b x p.2 := by
  have h1 := norm_glE hx
  have e1 : (upP p).1.1 = p.1 := by change (clampP p.1).1 = p.1; rw [clampP_of_nonneg hp]
  have e2 : -(dnP p).1.1 = p.1 := by change -(clampN p.1).1 = p.1; rw [clampN_of_nonneg hp]; exact neg_neg _
  rcases j with z | e
  · rw [hlf_iface, hlf_iface, add_sub_assoc]
    refine congrArg (_ + ·) (tgt_ext fun i => ?_)
    rw [crd_sub']
    cases b
    · exact (valP_projOp_low _ X.hβ (p := ((ρ (ifaceIdx X.hB z), x.1), 0)) h h1 x.2 (upP p) rfl (by rw [e1]; exact hp') i).trans (congrArg (_ - ·) (by unfold avE; rw [crd_ofCrd']; rfl))
    · exact (valN_projOp_low _ X.hβ (p := ((ρ (ifaceIdx X.hB z), x.1), 0)) h h1 x.2 (dnP p) rfl (by rw [e2]; exact hp') i).trans (congrArg (_ - ·) (by unfold avE; rw [crd_ofCrd']; rfl))
  · cases b
    · change x.1 + _ = x.1 + _ - _
      rw [add_sub_assoc]
      refine congrArg (_ + ·) (tgt_ext fun i => ?_)
      rw [crd_sub']
      refine (valP_projOp_low (ndNeck _) X.hβ (p := α e) h h1 x.2 (upP p) rfl (by rw [e1]; exact hp') i).trans (congrArg (_ - ·) ?_)
      exact (sum_ndLam (a := α e) x.2 i p.2).trans (crd_ofCrd' i _).symm
    · change x.1 + _ = x.1 + _ - _
      rw [add_sub_assoc]
      refine congrArg (_ + ·) (tgt_ext fun i => ?_)
      rw [crd_sub']
      refine (valN_projOp_low (ndNeck _) X.hβ (p := α e) h h1 x.2 (dnP p) rfl (by rw [e2]; exact hp') i).trans (congrArg (_ - ·) ?_)
      exact (sum_ndLam (a := α e) x.2 i p.2).trans (crd_ofCrd' i _).symm

/-! ## 3. The section -/

/-- **The section after the retraction with fixed parameters**, on the discs of a neck with `a ≠ 0`, for `s ≤ R/2 - 1`. -/
theorem tot_kfix (p : (KSrc X 𝒜 h) 0) (j : Pr X.B) (b : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.1) (hy : (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z ∉ X.B.punct)
    (hx : C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2) ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j)
    (hne : glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)) ≠ 0)
    (hz' : z.1 ≤ glLength (glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) / 2 - 1) :
    SecSp.tot C.D (kerIncl X 𝒜 h 0 (kfix C p).1.2.2) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z) =
      SecSp.tot C.D (kerIncl X 𝒜 h 0 p.1.2.2) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z) -
        Real.smoothTransition z.1 • kL C.Λ (toRN (finrank ℝ E)) 𝒜 j ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z) (avE C p.1.1 p.1.2.1 j b (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)) z.2) := by
  have e : kerIncl X 𝒜 h 0 (kfix C p).1.2.2 = C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C p)
  have h1 := kL_smul C.Λ (toRN (finrank ℝ E)) 𝒜 j ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z) (-1) (avE C p.1.1 p.1.2.1 j b (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)) z.2)
  rw [e, C.T.tot_md _ _ j b z hz hy, hlf_pjE hx hne b hz hz', sub_sub_cancel_left, ← neg_one_smul ℝ (avE C p.1.1 p.1.2.1 j b _ z.2), h1, neg_one_smul, smul_neg, ← sub_eq_add_neg]

/-- Off the discs the section does not change. -/
theorem tot_kfix_off (p : (KSrc X 𝒜 h) 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) (hd : ∀ q, y ∉ X.𝓕.𝔅.disc (pairPt (B := X.B) q)) :
    SecSp.tot C.D (kerIncl X 𝒜 h 0 (kfix C p).1.2.2) y = SecSp.tot C.D (kerIncl X 𝒜 h 0 p.1.2.2) y := by
  have e : kerIncl X 𝒜 h 0 (kfix C p).1.2.2 = C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C p)
  rw [e]; exact C.T.tot_md_off _ _ y hy hd

/-- On the discs of a neck with `a = 0` the section does not change. -/
theorem tot_kfix_zero (p : (KSrc X 𝒜 h) 0) (hρ : ∀ m, 0 ≤ p.1.1 m) (j : Pr X.B) (b : Bool) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.𝓕.𝔅.disc (pairPt (j, b))) (hy' : y ∉ X.B.punct)
    (hx : C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2) ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j)
    (h0 : glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2)) = 0) :
    SecSp.tot C.D (kerIncl X 𝒜 h 0 (kfix C p).1.2.2) y = SecSp.tot C.D (kerIncl X 𝒜 h 0 p.1.2.2) y := by
  have e : kerIncl X 𝒜 h 0 (kfix C p).1.2.2 = C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C p)
  rw [e]
  refine C.T.tot_md_same _ _ ?_ b hy hy'
  exact (pjE_eq_self_iff C).2 ((liE_eq_self_iff X.hβ hρ hx).1 (liE_zero X.hβ hρ hx h0))

end SFT.Filler
