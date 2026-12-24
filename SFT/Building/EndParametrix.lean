import SFT.Building.EndPieces

/-!
# The local parametrices of the Cauchy–Riemann operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, Theorem 11.3 (stated there without proof); HWZ, *Applications of
Polyfold Theory I*, §4.4.

For a frame `Φ` (`SFT.EndSystem.EndBundle.Frame`) and cut-off functions `χ`, `χ₁`, `χ₂` with support in `U`, each one equal to `1` on the support of the one before,
the operator `N ξ = χ₁ Λ M⁻¹ (2 χ Λ' ξ(∂_s))`, `M` the model operator, satisfies `N T h = χ (h - s_h) + (raises the level)` and
`T N ξ = χ ξ + (raises the level)`. Here `s_h` is a section with the same asymptotic constants as `h`, which depends on the constants only
(`exists_consts` in `SFT/Building/EndFredholm`).

* `Frame.kc`: the coefficient of the remainders.
* **`Frame.model_left`**, **`Frame.model_right`**: the two identities on the cylinder.
* **`Frame.exists_localPar`**: the local parametrix.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth LocalPar)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Mdl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k k' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'}

lemma pval_congr (hk : 2 ≤ k) (hk' : 2 ≤ k') {u : Sp V k hd} {u' : Sp V k' hd'} (h : ∀ p, val hk u p = val hk' u' p) (z : ℂ) : pval hk u z = pval hk' u' z := by
  by_cases hz : z = 0
  · rw [hz, pval_zero, pval_zero]
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hz
    rw [pval_expPolar, pval_expPolar, h]

lemma mfn_zero {J₀ : ComplexStr V} {S : C(S¹, V →L[ℝ] V)} {Δ : ℝ} {f : ℝ × ℝ → V} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] fun _ => 0) : mfn J₀ S Δ f p = 0 := by
  rw [mfn, h.fderiv_eq, h.self_of_nhds]; simp

end SFT.Mdl

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Frame

variable {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} (Φ : B.Frame V A) {y : X.S} {Δ : ℝ}

/-! ## 1. The coefficient of the remainders -/

/-- `ε χ (Z - S - κ) + ∂_sχ + ∂_tχ J₀`. -/
def kc (Δ ε : ℝ) (χ : X.S → ℝ) (p : ℝ × ℝ) : V →L[ℝ] V :=
  open Classical in if p ∈ cyl X Φ.φ Φ.U then
    (ε * χ (X.polar Φ.φ p)) • (Φ.zo (X.polar Φ.φ p) - Φ.S (p.2 : S¹) - Mdl.kp Δ p.1 • ContinuousLinearMap.id ℝ V) +
      (fderiv ℝ (fun q => χ (X.polar Φ.φ q)) p (1, 0) • ContinuousLinearMap.id ℝ V + fderiv ℝ (fun q => χ (X.polar Φ.φ q)) p (0, 1) • Φ.J₀.J)
  else 0

/-- **The Leibniz rule for the model operator.** -/
lemma mfn_smul {χ : X.S → ℝ} {v : ℝ × ℝ → V} {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U) (hχ : DifferentiableAt ℝ (fun q => χ (X.polar Φ.φ q)) p)
    (hv : DifferentiableAt ℝ v p) {f : ℝ × ℝ → V} (e : f =ᶠ[𝓝 p] fun q => χ (X.polar Φ.φ q) • v q) :
    (fderiv ℝ f p (1, 0) + Φ.J₀.J (fderiv ℝ f p (0, 1)) + Φ.zo (X.polar Φ.φ p) (f p) =
      χ (X.polar Φ.φ p) • Mdl.mfn Φ.J₀ Φ.S Δ v p + Φ.kc Δ 1 χ p (v p)) ∧
    Mdl.mfn Φ.J₀ Φ.S Δ f p = χ (X.polar Φ.φ p) • (fderiv ℝ v p (1, 0) + Φ.J₀.J (fderiv ℝ v p (0, 1)) + Φ.zo (X.polar Φ.φ p) (v p)) + Φ.kc Δ (-1) χ p (v p) := by
  have h1 : ∀ w, fderiv ℝ f p w = χ (X.polar Φ.φ p) • fderiv ℝ v p w + fderiv ℝ (fun q => χ (X.polar Φ.φ q)) p w • v p := fun w => by
    rw [EventuallyEq.fderiv_eq e, fderiv_fun_smul hχ hv]; rfl
  constructor
  · rw [h1, h1, e.self_of_nhds, kc, if_pos hp, Mdl.mfn]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_sub, one_mul]
    abel
  · rw [Mdl.mfn, h1, h1, e.self_of_nhds, kc, if_pos hp]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    module

lemma kc_notMem {χ : W.Cut Φ.U} {ε : ℝ} {p : ℝ × ℝ} (hp : p ∉ cyl X Φ.φ (tsupport χ.χ)) : Φ.kc Δ ε χ.χ p = 0 := by
  unfold kc
  split_ifs with h
  · have h1 : X.polar Φ.φ p ∉ tsupport χ.χ := fun h' => hp ⟨h.1, h'⟩
    have h2 : (fun q => χ.χ (X.polar Φ.φ q)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(NodedSurface.continuousAt_polar h.1).eventually ((isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h1)] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have h3 : χ.χ (X.polar Φ.φ p) = 0 := image_eq_zero_of_notMem_tsupport h1
    rw [h2.fderiv_eq, h3]; simp
  · rfl

lemma kc_per {χ : X.S → ℝ} {ε : ℝ} (s t : ℝ) : Φ.kc Δ ε χ (s, t + 1) = Φ.kc Δ ε χ (s, t) := by
  have h1 : fderiv ℝ (fun q => χ (X.polar Φ.φ q)) (s, t + 1) = fderiv ℝ (fun q => χ (X.polar Φ.φ q)) (s, t) := by
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => χ (X.polar Φ.φ q)) (x := (s, t)) (0, 1)
    simp only [Prod.mk_add_mk, add_zero] at h2
    rw [← h2]
    congr 1
    funext q
    rw [show q + (0, 1) = (q.1, q.2 + 1) from Prod.ext (add_zero _) rfl, NodedSurface.polar_add_one]
  unfold kc
  by_cases h : (s, t) ∈ cyl X Φ.φ Φ.U
  · rw [if_pos h, if_pos (cyl_add_one.2 h), h1, NodedSurface.polar_add_one, show ((t + 1 : ℝ) : S¹) = (t : S¹) from AddCircle.coe_add_period 1 t]
  · rw [if_neg h, if_neg fun h' => h (cyl_add_one.1 h')]

lemma kc_smooth (hA : B.IsZeroOrder A) {χ : W.Cut Φ.U} {ε : ℝ} {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ (tsupport χ.χ)) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (Φ.kc Δ ε χ.χ) q := by
  have hU : p ∈ cyl X Φ.φ Φ.U := ⟨hp.1, χ.supp hp.2⟩
  have h1 := Φ.smooth_polar hU (f := χ.χ) fun y _ _ => χ.smooth y
  have h2 := Φ.smooth_polar hU (f := Φ.zo) fun y hy hW => Φ.smooth_zo hA hy hW
  filter_upwards [h1, h2, Φ.isOpen_cyl.eventually_mem hU] with q h1 h2 hq
  have h3 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (fun q => χ.χ (X.polar Φ.φ q)) q) q := h1.fderiv_right (m := ∞) (by simp)
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Φ.S (q.2 : S¹)) q := (ContDiff.comp Φ.smooth_S contDiff_snd).contDiffAt
  have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Mdl.kp Δ q.1) q := (Mdl.contDiff_kp.comp contDiff_fst).contDiffAt
  refine ContDiffAt.congr_of_eventuallyEq (f := fun q => (ε * χ.χ (X.polar Φ.φ q)) • (Φ.zo (X.polar Φ.φ q) - Φ.S (q.2 : S¹) - Mdl.kp Δ q.1 • ContinuousLinearMap.id ℝ V) +
      (fderiv ℝ (fun q => χ.χ (X.polar Φ.φ q)) q (1, 0) • ContinuousLinearMap.id ℝ V + fderiv ℝ (fun q => χ.χ (X.polar Φ.φ q)) q (0, 1) • Φ.J₀.J)) ?_ ?_
  · exact ((contDiffAt_const.mul h1).smul ((h2.sub h4).sub (h5.smul contDiffAt_const))).add
      (((h3.clm_apply contDiffAt_const).smul contDiffAt_const).add ((h3.clm_apply contDiffAt_const).smul contDiffAt_const))
  · filter_upwards [Φ.isOpen_cyl.mem_nhds hq] with r hr using if_pos hr

lemma kc_end {χ : W.Cut Φ.U} {ε : ℝ} (hx : Φ.x ∈ W.pts) (k m : ℕ) : P1WiEnd k (W.w m Φ.x) (Φ.kc Δ ε χ.χ) := by
  by_cases h : Φ.x ∈ tsupport χ.χ
  · obtain ⟨s, hs⟩ := Φ.exists_ge (Filter.inter_mem (Φ.isOpen.mem_nhds (χ.supp h)) (eventually_eventually_nhds.2 (χ.near _ hx)))
    refine ((Φ.rest hx k m).clm ((ε * χ.χ Φ.x) • ContinuousLinearMap.id ℝ (V →L[ℝ] V))).congr (s₁ := max s 2) fun p hp => ?_
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hs p ((le_max_left _ _).trans hp)
    have h3' : ∀ᶠ y in 𝓝 (X.polar Φ.φ p), χ.χ y = χ.χ Φ.x := h3
    have h5 : (fun q => χ.χ (X.polar Φ.φ q)) =ᶠ[𝓝 p] fun _ => χ.χ Φ.x := (NodedSurface.continuousAt_polar h1).eventually h3'
    rw [kc, if_pos ⟨h1, h2⟩, h5.fderiv_eq, h3'.self_of_nhds, Mdl.kp_zero (lt_of_lt_of_le one_lt_two ((le_max_right s 2).trans hp))]
    simp [zo]
  · obtain ⟨s, hs⟩ := eventually_notMem_cyl Φ.hφ (isClosed_tsupport χ.χ) h
    exact (end_zero (W.w_pos m _).le).congr (s₁ := s) fun p hp => (Φ.kc_notMem (hs p hp)).symm

/-- The operator with the coefficient `kc`: it improves the weight. -/
theorem exists_kcOp (hA : B.IsZeroOrder A) (χ : W.Cut Φ.U) (Δ ε : ℝ) {k m : ℕ} (hk : 3 ≤ k) :
    ∃ Q : Mdl.Sp V k (W.w_pos m Φ.x).le →L[ℝ] Mdl.Sp V k (W.w_pos (m + 1) Φ.x).le,
      ∀ u p, Mdl.val (show 2 ≤ k by omega) (Q u) p = Φ.kc Δ ε χ.χ p (Mdl.val (show 2 ≤ k by omega) u p) :=
  Φ.exists_mul hk (isClosed_tsupport χ.χ) χ.supp Φ.kc_per (fun _ hp => Φ.kc_notMem hp) (fun _ hp => Φ.kc_smooth hA hp) fun hx => Φ.kc_end hx k (m + 1)

/-! ## 2. The operators between the surface and the cylinder -/

variable {ℓ m : ℕ}

/-- **The form, read on the cylinder**: `ξ ↦ 2 χ Λ' ξ(∂_s)`. -/
theorem exists_readForm (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) : ∃ b : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le,
    ∀ ξ p, Mdl.val (show 2 ≤ ℓ + m by omega) (b ξ) p = rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p := by
  classical
  have hk : 2 ≤ ℓ + m := by omega
  let c : X.S → (B.sp ℓ hℓ) m →L[ℝ] V := fun y => (2 * χ.χ y) • (Φ.Λ' y ∘L ContinuousLinearMap.apply ℝ F (X.ds Φ.φ y) ∘L B.ev hℓ m y)
  have hc : ∀ ξ y, c y ξ = (2 * χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y)) := fun ξ y => rfl
  have e : ∀ ξ p, (if expPolar p ∈ Φ.φ.target then c (X.polar Φ.φ p) else 0) ξ = rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p := fun ξ p => by
    unfold rd; split_ifs <;> rfl
  obtain ⟨b, hb⟩ := exists_clm (fun p : ℝ × ℝ => if expPolar p ∈ Φ.φ.target then c (X.polar Φ.φ p) else 0) (fun p => Mdl.valL (V := V) (hd := (W.w_pos m Φ.x).le) hk p)
    (fun u v h => Mdl.val_injective hk h) fun ξ => by
    have hξ := B.ev_mem_forms ξ
    simp only [e]
    refine Φ.exists_rd hk (isClosed_tsupport χ.χ) χ.supp (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_smul]) (fun y hy hW => ?_) fun hx => ?_
    · have : Nonempty X.S := ⟨y⟩
      have hU := χ.supp hy
      have h1 := forms_hloc hξ hW Φ.hφ (Φ.sub hU) (smooth_ds Φ.hφ (Φ.sub hU))
      refine NodedSurface.hloc_smul (sobInvHloc_mul (X := X.conn) (M := Φ.Λ') ?_ h1) (Eventually.of_forall fun z => contMDiffAt_const.mul (χ.smooth z))
      filter_upwards [Φ.isOpen.mem_nhds hU, EndSystem.eventually_notMem hW] with z h1 h2 using Φ.smooth' z h1 h2
    · obtain ⟨s, hs⟩ := Φ.exists_ge (χ.near _ hx)
      refine (((Φ.bdd' hx).mul_end (forms_end hξ hx Φ.hφ)).clm ((2 * χ.χ Φ.x) • ContinuousLinearMap.id ℝ V)).congr (s₁ := s) fun p hp => ?_
      have h1 : χ.χ (X.polar Φ.φ p) = χ.χ Φ.x := (hs p hp).2.1
      rw [h1]; rfl
  exact ⟨b, fun ξ p => (hb ξ p).trans (e ξ p)⟩

/-- **The section, read on the cylinder**: `h ↦ χ Λ' π h`, for an operator `π` whose values vanish at the points with weights. -/
theorem exists_readSec (hB : B.IsMatched) (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) (π : (sec hB (ℓ + 1) (by omega)) m →L[ℝ] (sec hB (ℓ + 1) (by omega)) m)
    (hπ : ∀ h, ∀ x ∈ W.pts, sev hB (by omega) m x (π h) = 0) :
    ∃ a : (sec hB (ℓ + 1) (by omega)) m →L[ℝ] Mdl.Sp V (ℓ + m + 1) (W.w_pos m Φ.x).le,
      ∀ h p, Mdl.val (show 2 ≤ ℓ + m + 1 by omega) (a h) p = rd Φ.φ (fun y => χ.χ y • Φ.Λ' y (sev hB (by omega) m y (π h))) p := by
  classical
  have hk : 2 ≤ ℓ + m + 1 := by omega
  have ek : ℓ + 1 + m = ℓ + m + 1 := by omega
  let c : X.S → (sec hB (ℓ + 1) (by omega)) m →L[ℝ] V := fun y => χ.χ y • (Φ.Λ' y ∘L sev hB (by omega) m y ∘L π)
  have e : ∀ h p, (if expPolar p ∈ Φ.φ.target then c (X.polar Φ.φ p) else 0) h = rd Φ.φ (fun y => χ.χ y • Φ.Λ' y (sev hB (by omega) m y (π h))) p := fun h p => by
    unfold rd; split_ifs <;> rfl
  obtain ⟨a, ha⟩ := exists_clm (fun p : ℝ × ℝ => if expPolar p ∈ Φ.φ.target then c (X.polar Φ.φ p) else 0) (fun p => Mdl.valL (V := V) (hd := (W.w_pos m Φ.x).le) hk p)
    (fun u v h => Mdl.val_injective hk h) fun h => by
    have hh := (sev_mem hB (π h)).1
    simp only [e]
    refine Φ.exists_rd hk (isClosed_tsupport χ.χ) χ.supp (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]) (fun y hy hW => ?_) fun hx => ?_
    · have : Nonempty X.S := ⟨y⟩
      have hU := χ.supp hy
      have h1 := ek ▸ EndSystem.hloc_of_mem hh hW
      refine NodedSurface.hloc_smul (sobInvHloc_mul (X := X.conn) (M := Φ.Λ') ?_ h1) (Eventually.of_forall fun z => χ.smooth z)
      filter_upwards [Φ.isOpen.mem_nhds hU, EndSystem.eventually_notMem hW] with z h1 h2 using Φ.smooth' z h1 h2
    · obtain ⟨s, hs⟩ := Φ.exists_ge (χ.near _ hx)
      have h2 : EndClass (ℓ + m + 1) (W.w m Φ.x) (fun p => sev hB (by omega) m (X.polar Φ.φ p) (π h)) (sev hB (by omega) m Φ.x (π h)) :=
        ek ▸ EndSystem.end_of_mem hh hx Φ.hφ
      have h3 : P1WiEnd (ℓ + m + 1) (W.w m Φ.x) (fun p => sev hB (by omega) m (X.polar Φ.φ p) (π h)) :=
        P1WiEnd.congr h2 (s₁ := 0) fun p _ => by rw [hπ h _ hx, sub_zero]
      refine (((Φ.bdd' hx).mul_end h3).clm (χ.χ Φ.x • ContinuousLinearMap.id ℝ V)).congr (s₁ := s) fun p hp => ?_
      have h1 : χ.χ (X.polar Φ.φ p) = χ.χ Φ.x := (hs p hp).2.1
      rw [h1]; rfl
  exact ⟨a, fun h p => (ha h p).trans (e h p)⟩

/-- **From the cylinder to the sections**: `u ↦ χ Λ u`. -/
theorem exists_pushSec (hB : B.IsMatched) (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) {k : ℕ} (hk : k = ℓ + m) :
    ∃ e : Mdl.Sp V k (W.w_pos m Φ.x).le →L[ℝ] (sec hB ℓ hℓ) m, ∀ u y, sev hB hℓ m y (e u) = Φ.push χ.χ (show 2 ≤ k by omega) u y := by
  subst hk
  exact exists_clm (fun y => χ.χ y • (Φ.Λ y ∘L Mdl.pvalL (show 2 ≤ ℓ + m by omega) (Φ.φ y))) (fun y => sev hB hℓ m y) (fun u v h => sev_inj hB h)
    fun u => exists_sec hB (Φ.push_mem χ u)

/-- **From the cylinder to the forms**: `u ↦ ½ χ Λ u` on `∂_s`. -/
theorem exists_pushForm (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ f : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le →L[ℝ] (B.sp ℓ hℓ) m, ∀ u y, B.ev hℓ m y (f u) = (1 / 2 : ℝ) • Φ.pushF χ.χ (show 2 ≤ ℓ + m by omega) u y := by
  classical
  have hk : 2 ≤ ℓ + m := by omega
  let c : X.S → Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le →L[ℝ] E2 →L[ℝ] F := fun y =>
    (1 / 2 : ℝ) • if y ∈ W.pts then 0 else B.antiForm Φ.φ y ∘L (χ.χ y • (Φ.Λ y ∘L Mdl.pvalL hk (Φ.φ y)))
  have e : ∀ u y, c y u = (1 / 2 : ℝ) • Φ.pushF χ.χ hk u y := fun u y => by simp only [c, pushF]; split_ifs <;> rfl
  obtain ⟨f, hf⟩ := exists_clm c (fun y => B.ev hℓ m y) (fun u v h => B.ev_inj h) fun u => by
    simp only [e]; exact B.exists_form (Submodule.smul_mem _ (1 / 2 : ℝ) (Φ.pushF_mem χ hℓ u))
  exact ⟨f, fun u y => (hf u y).trans (e u y)⟩

/-! ## 3. The two identities -/

lemma val_polar {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U) :
    Mdl.pval hk u (Φ.φ (X.polar Φ.φ p)) = Mdl.val hk u p := by rw [NodedSurface.polar, Φ.φ.right_inv hp.1, Mdl.pval_expPolar]

/-- A form is determined by its value on `∂_s`. -/
lemma form_ext {ξ ξ' : X.S → E2 →L[ℝ] F} (h : B.IsForm ξ) (h' : B.IsForm ξ') (hy : y ∈ Φ.U) (hW : y ∉ W.pts)
    (e : ξ y (X.ds Φ.φ y) = ξ' y (X.ds Φ.φ y)) : ξ y = ξ' y := by
  rw [← antiForm_eq h hW Φ.hφ (Φ.sub hy) (Φ.ne_zero hy hW), e, antiForm_eq h' hW Φ.hφ (Φ.sub hy) (Φ.ne_zero hy hW)]

/-- **The first identity**: `M (χ Λ' h) = 2 χ Λ' (∂̄h + A h)(∂_s) + kc (Λ' h)`. -/
theorem model_left {h : X.S → F} (hh : ∀ y ∉ W.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y) (hp' : ∀ y ∉ W.pts, B.P y (h y) = h y) (χ : W.Cut Φ.U)
    {f : ℝ × ℝ → V} (hf : ∀ p, f p = rd Φ.φ (fun y => χ.χ y • Φ.Λ' y (h y)) p) (p : ℝ × ℝ) :
    Mdl.mfn Φ.J₀ Φ.S Δ f p = rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.cr A h y (X.ds Φ.φ y))) p + Φ.kc Δ (-1) χ.χ p (Φ.Λ' (X.polar Φ.φ p) (h (X.polar Φ.φ p))) := by
  have h0 : ∀ y ∉ tsupport χ.χ, χ.χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  by_cases hp : p ∈ cyl X Φ.φ Φ.U
  · have hW := Φ.polar_notMem hp
    have hv : DifferentiableAt ℝ (fun q => Φ.Λ' (X.polar Φ.φ q) (h (X.polar Φ.φ q))) p :=
      (NodedSurface.d_polar Φ.hφ hp.1 ((Φ.smooth' _ hp.2 hW).mdifferentiableAt (by simp))).differentiableAt.clm_apply (NodedSurface.d_polar Φ.hφ hp.1 (hh _ hW)).differentiableAt
    have hχ : DifferentiableAt ℝ (fun q => χ.χ (X.polar Φ.φ q)) p := (NodedSurface.d_polar Φ.hφ hp.1 ((χ.smooth _).mdifferentiableAt (by simp))).differentiableAt
    have e : f =ᶠ[𝓝 p] fun q => χ.χ (X.polar Φ.φ q) • Φ.Λ' (X.polar Φ.φ q) (h (X.polar Φ.φ q)) := by
      filter_upwards [Φ.isOpen_cyl.mem_nhds hp] with q hq
      rw [hf, Φ.rd_mem hq]
    rw [(Φ.mfn_smul hp hχ hv e).2, ← Φ.cr_frame hp (hh _ hW) hv, Φ.rd_mem hp, smul_smul, mul_comm (2 : ℝ)]
    filter_upwards [Φ.isOpen_cyl.mem_nhds hp] with q hq
    rw [Φ.proj _ hq.2 (Φ.polar_notMem hq), hp' _ (Φ.polar_notMem hq)]
  · have hp2 : p ∉ cyl X Φ.φ (tsupport χ.χ) := fun h' => hp ⟨h'.1, χ.supp h'.2⟩
    rw [Φ.kc_notMem hp2, Φ.rd_notMem (fun y hy => by rw [h0 y hy, mul_zero, zero_smul]) hp2, Mdl.mfn_zero, _root_.zero_apply, add_zero]
    filter_upwards [(isClosed_cyl (isClosed_tsupport χ.χ) (χ.supp.trans Φ.sub)).isOpen_compl.mem_nhds hp2] with q hq
    rw [hf, Φ.rd_notMem (fun y hy => by rw [h0 y hy, zero_smul]) hq]

/-- **The second identity**: `2 Λ' (∂̄ + A)(χ Λ w)(∂_s) = χ M w + kc w`. -/
theorem model_right (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 3 ≤ k) (w : Mdl.Sp V k hd) {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U) :
    (2 : ℝ) • Φ.Λ' (X.polar Φ.φ p) (B.cr A (Φ.push χ.χ (show 2 ≤ k by omega) w) (X.polar Φ.φ p) (X.ds Φ.φ (X.polar Φ.φ p))) =
      χ.χ (X.polar Φ.φ p) • Mdl.mfn Φ.J₀ Φ.S Δ (Mdl.val (show 2 ≤ k by omega) w) p + Φ.kc Δ 1 χ.χ p (Mdl.val (show 2 ≤ k by omega) w p) := by
  have hW := Φ.polar_notMem hp
  have hk2 : 2 ≤ k := by omega
  have hv : DifferentiableAt ℝ (Mdl.val hk2 w) p := (Mdl.contDiff_val hk w).differentiable one_ne_zero p
  have hχ : DifferentiableAt ℝ (fun q => χ.χ (X.polar Φ.φ q)) p := (NodedSurface.d_polar Φ.hφ hp.1 ((χ.smooth _).mdifferentiableAt (by simp))).differentiableAt
  rw [← (Φ.mfn_smul hp hχ hv EventuallyEq.rfl).1]
  refine Φ.cr_frame hp ?_ (hχ.smul hv) ?_
  · refine NodedSurface.mdiff_of_hloc hk ?_
    filter_upwards [EndSystem.eventually_notMem hW] with z hz using Φ.push_hloc χ hk2 w hz
  · filter_upwards [Φ.isOpen_cyl.mem_nhds hp] with q hq
    rw [push, Φ.val_polar hk2 w hq, map_smul]

/-! ## 4. The local parametrix -/

/-- **The local parametrix.** `T` is the operator `h ↦ ∂̄h + A h`, `s` raises the level and gives sections with the same values at the points with
weights, `c h = χ (h - s h)`, `c' ξ = χ ξ`. -/
theorem exists_localPar (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (m : ℕ) {T : ScOperator (sec hB (ℓ + 1) (by omega)) (B.sp ℓ hℓ)}
    (hT : ∀ m v y, B.ev hℓ m y (T m v) = B.cr A (fun z => sev hB (by omega) m z v) y)
    (s : (sec hB (ℓ + 1) (by omega)) m →L[ℝ] (sec hB (ℓ + 1) (by omega)) (m + 1))
    (hs : ∀ h, ∀ x ∈ W.pts, sev hB (by omega) (m + 1) x (s h) = sev hB (by omega) m x h)
    {χ χ₁ χ₂ : W.Cut Φ.U} (h1 : ∀ y ∈ tsupport χ.χ, χ₁.χ y = 1) (h2 : ∀ y ∈ tsupport χ₁.χ, χ₂.χ y = 1)
    (c : (sec hB (ℓ + 1) (by omega)) m →L[ℝ] (sec hB (ℓ + 1) (by omega)) m) (c' : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m)
    (hc : ∀ h, ∀ y ∉ W.pts, sev hB (by omega) m y (c h) = χ.χ y • (sev hB (by omega) m y h - sev hB (by omega) (m + 1) y (s h)))
    (hc' : ∀ ξ, ∀ y ∉ W.pts, B.ev hℓ m y (c' ξ) = χ.χ y • B.ev hℓ m y ξ) :
    Nonempty (LocalPar (fun _ : Unit => T) () m (fun _ => c) (fun _ => c')) := by
  classical
  let E := sec hB (ℓ + 1) (by omega)
  have hk0 : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  have hk2 : 2 ≤ ℓ + m + 1 + 1 := by omega
  have einc : ∀ (v : E (m + 1)) y, sev hB (by omega) m y (E.incl m v) = sev hB (by omega) (m + 1) y v := fun v y =>
    (sev_base hB (E.incl m v) y).symm.trans (sev_base hB v y)
  have finc : ∀ (v : (B.sp ℓ hℓ) (m + 1)) y, B.ev hℓ m y ((B.sp ℓ hℓ).incl m v) = B.ev hℓ (m + 1) y v := fun v y =>
    (B.ev_base ((B.sp ℓ hℓ).incl m v) y).symm.trans (B.ev_base v y)
  let π : E m →L[ℝ] E m := ContinuousLinearMap.id ℝ _ - E.incl m ∘L s
  have hπ : ∀ h y, sev hB (by omega) m y (π h) = sev hB (by omega) m y h - sev hB (by omega) (m + 1) y (s h) := fun h y => by
    change sev hB _ m y (h - E.incl m (s h)) = _
    rw [map_sub, einc]
  -- the model on two levels
  have gΔ : ∀ μ ∈ specSet (SFT.Fredholm.asymOp Φ.J₀ Φ.S), μ ∉ Ioo (-W.w (m + 2) Φ.x) 0 := Φ.gap (m + 2)
  have w1 : W.w m Φ.x < W.w (m + 2) Φ.x := W.mono Φ.x (by omega)
  have w2 : W.w (m + 1) Φ.x < W.w (m + 2) Φ.x := W.mono Φ.x (by omega)
  have w3 : W.w m Φ.x ≤ W.w (m + 1) Φ.x := (W.mono Φ.x).monotone (by omega)
  let M := Mdl.model Φ.symm Φ.smooth_S gΔ (ℓ + m) (W.w_pos m Φ.x) w1
  let M' := Mdl.model Φ.symm Φ.smooth_S gΔ (ℓ + m + 1) (W.w_pos (m + 1) Φ.x) w2
  obtain ⟨b, hb⟩ := Φ.exists_readForm χ hℓ m
  obtain ⟨b', hb'⟩ := Φ.exists_readForm χ hℓ (m + 1)
  obtain ⟨e, he⟩ := Φ.exists_pushSec hB χ₁ (ℓ := ℓ + 1) (by omega) m (k := ℓ + m + 1) (by omega)
  obtain ⟨e', he'⟩ := Φ.exists_pushSec hB χ₁ (ℓ := ℓ + 1) (by omega) (m + 1) (k := ℓ + m + 1 + 1) (by omega)
  have hπ0 : ∀ h, ∀ x ∈ W.pts, sev hB (by omega) m x (π h) = 0 := fun h x hx => by rw [hπ, hs h x hx, sub_self]
  obtain ⟨a, ha⟩ := Φ.exists_readSec hB χ hℓ m π hπ0
  obtain ⟨a₁, ha₁⟩ := Φ.exists_readSec hB χ₁ hℓ m π hπ0
  obtain ⟨Qm, hQm⟩ := Φ.exists_kcOp hA χ (W.w (m + 2) Φ.x) (-1) (k := ℓ + m + 1) (m := m) (by omega)
  obtain ⟨Qp, hQp⟩ := Φ.exists_kcOp hA χ₁ (W.w (m + 2) Φ.x) 1 (k := ℓ + m + 1) (m := m) (by omega)
  obtain ⟨f, hf⟩ := Φ.exists_pushForm χ₂ hℓ (m + 1)
  -- solutions on the two levels agree
  have lev : ∀ (g : Mdl.Sp V (ℓ + m) (W.w_pos m Φ.x).le) (g' : Mdl.Sp V (ℓ + m + 1) (W.w_pos (m + 1) Φ.x).le),
      (∀ p, Mdl.val hk0 g p = Mdl.val hk1 g' p) → E.incl m (e' (M'.symm g')) = e (M.symm g) := fun g g' hg => by
    refine sev_inj hB fun y => ?_
    rw [einc, he, he', push, push]
    congr 2
    exact (Mdl.pval_congr hk1 hk2 (Mdl.model_symm_level Φ.symm Φ.smooth_S gΔ (W.w_pos m Φ.x) w1 hk0 (W.w_pos (m + 1) Φ.x) w2 w3 hg) _).symm
  have hcrd : ∀ h y, y ∉ W.pts → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => sev hB (by omega) m z (π h)) y := fun h y hy =>
    mdiff_of_maps (by omega) (sev_mem hB (π h)).1 hy
  let r : E m →L[ℝ] Mdl.Sp V (ℓ + m + 1) (W.w_pos (m + 1) Φ.x).le := b' ∘L T (m + 1) ∘L s - Qm ∘L a₁
  have hr : ∀ h p, Mdl.val hk0 (b (T m h)) p = Mdl.val hk0 (M (a h)) p + Mdl.val hk1 (r h) p := fun h p => by
    have hTπ : ∀ y, B.cr A (fun z => sev hB (by omega) m z (π h)) y = B.ev hℓ m y (T m h) - B.ev hℓ (m + 1) y (T (m + 1) (s h)) := fun y => by
      rw [← hT, ← finc, T.incl_comm, ← map_sub, ← map_sub]; rfl
    have i1 := Φ.model_left (A := A) (Δ := W.w (m + 2) Φ.x) (hcrd h) (fun y _ => sev_proj hB (π h) y) χ (ha h) p
    rw [show Mdl.val hk0 (M (a h)) p = _ from Mdl.val_model Φ.symm Φ.smooth_S gΔ (W.w_pos m Φ.x) w1 hk0 (a h) p, i1]
    have i2 : Mdl.val hk1 (r h) p = Mdl.val hk1 (b' (T (m + 1) (s h))) p - Mdl.val hk1 (Qm (a₁ h)) p := map_sub (Mdl.valL hk1 p) _ _
    have i3 : Φ.kc (W.w (m + 2) Φ.x) (-1) χ.χ p (Φ.Λ' (X.polar Φ.φ p) (sev hB (by omega) m (X.polar Φ.φ p) (π h))) = Mdl.val hk1 (Qm (a₁ h)) p := by
      rw [hQm, ha₁]
      by_cases hp : p ∈ cyl X Φ.φ (tsupport χ.χ)
      · rw [Φ.rd_mem hp, h1 _ hp.2, one_smul]
      · rw [Φ.kc_notMem hp]; rfl
    rw [i2, i3, hb, show Mdl.val hk1 (b' (T (m + 1) (s h))) p = _ from hb' _ p]
    have i4 : rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.cr A (fun z => sev hB (by omega) m z (π h)) y (X.ds Φ.φ y))) p =
        rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.ev hℓ m y (T m h) (X.ds Φ.φ y))) p -
          rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.ev hℓ (m + 1) y (T (m + 1) (s h)) (X.ds Φ.φ y))) p := by
      unfold rd
      split_ifs
      · beta_reduce
        rw [hTπ, _root_.sub_apply, map_sub, smul_sub]
      · rw [sub_zero]
    rw [i4]; abel
  refine ⟨.fixed () (e ∘L (M.symm : _ →L[ℝ] _) ∘L b) (e' ∘L (M'.symm : _ →L[ℝ] _) ∘L b') (e' ∘L (M'.symm : _ →L[ℝ] _) ∘L r) (f ∘L Qp ∘L (M.symm : _ →L[ℝ] _) ∘L b)
    (fun ξ => ?_) (fun h => ?_) fun ξ => ?_⟩
  · refine lev _ _ fun p => ?_
    refine (hb ((B.sp ℓ hℓ).incl m ξ) p).trans (Eq.trans ?_ (hb' ξ p).symm)
    simp only [finc]
  · obtain ⟨q, hq⟩ := Mdl.exists_low (d := W.w m Φ.x) (hd := (W.w_pos m Φ.x).le) hk0 (W.w_pos (m + 1) Φ.x).le w3 (r h)
    have j1 : b (T m h) = M (a h) + q := Mdl.val_injective hk0 fun p => by
      rw [hr, ← hq p]; exact (map_add (Mdl.valL hk0 p) _ _).symm
    change e (M.symm (b (T m h))) = c h + E.incl m (e' (M'.symm (r h)))
    rw [lev q (r h) hq, j1, map_add, ContinuousLinearEquiv.symm_apply_apply, map_add]
    congr 1
    refine sev_inj hB fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB _).1 (sev_mem hB _).1 fun y hy => ?_) y
    rw [he, hc h y hy, ← hπ]
    by_cases hy1 : y ∈ tsupport χ₁.χ
    · have hU := χ₁.supp hy1
      obtain ⟨p, hp, -⟩ := exists_expPolar_eq (Φ.ne_zero hU hy)
      have hpt : expPolar p ∈ Φ.φ.target := hp ▸ Φ.φ.map_source (Φ.sub hU)
      have hpy : X.polar Φ.φ p = y := by rw [NodedSurface.polar, hp, Φ.φ.left_inv (Φ.sub hU)]
      have hpU : p ∈ cyl X Φ.φ Φ.U := ⟨hpt, hpy ▸ hU⟩
      rw [push, ← hp, Mdl.pval_expPolar, ha, Φ.rd_mem hpU, hpy, map_smul, Φ.proj y hU hy, sev_proj, smul_smul]
      by_cases hy2 : y ∈ tsupport χ.χ
      · rw [h1 y hy2, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy2, mul_zero]
    · have hy2 : χ.χ y = 0 := by
        by_contra hne
        exact hy1 (subset_tsupport _ (by rw [mem_support, h1 y (subset_tsupport _ hne)]; exact one_ne_zero))
      rw [Φ.push_off χ₁ hk1 _ hy1, hy2, zero_smul]
  · set w := M.symm (b ξ) with hw
    change T m (e w) = c' ξ + (B.sp ℓ hℓ).incl m (f (Qp w))
    refine B.ev_inj fun y => ?_
    have hew : (fun z => sev hB (by omega) m z (e w)) = Φ.push χ₁.χ hk1 w := funext fun z => he w z
    have f1 : B.IsForm fun y => B.ev hℓ m y (T m (e w)) := (B.ev_mem_forms _).1
    have f2 : B.IsForm fun y => B.ev hℓ m y (c' ξ + (B.sp ℓ hℓ).incl m (f (Qp w))) := (B.ev_mem_forms _).1
    by_cases hy : y ∈ W.pts
    · exact (f1.zero y hy).trans (f2.zero y hy).symm
    have v1 : B.ev hℓ m y (T m (e w)) = B.cr A (Φ.push χ₁.χ hk1 w) y := by rw [hT, hew]
    have v2 : B.ev hℓ m y (c' ξ + (B.sp ℓ hℓ).incl m (f (Qp w))) = χ.χ y • B.ev hℓ m y ξ + (1 / 2 : ℝ) • Φ.pushF χ₂.χ hk1 (Qp w) y := by
      rw [map_add, finc, hc' ξ y hy]; exact congrArg _ (hf (Qp w) y)
    have hy3 : y ∉ tsupport χ₁.χ → χ.χ y = 0 := fun hy1 => by
      by_contra hne
      exact hy1 (subset_tsupport _ (by rw [mem_support, h1 y (subset_tsupport _ hne)]; exact one_ne_zero))
    by_cases hU : y ∈ Φ.U
    · obtain ⟨p, hp, -⟩ := exists_expPolar_eq (Φ.ne_zero hU hy)
      have hpt : expPolar p ∈ Φ.φ.target := hp ▸ Φ.φ.map_source (Φ.sub hU)
      have hpy : X.polar Φ.φ p = y := by rw [NodedSurface.polar, hp, Φ.φ.left_inv (Φ.sub hU)]
      have hpU : p ∈ cyl X Φ.φ Φ.U := ⟨hpt, hpy ▸ hU⟩
      refine Φ.form_ext f1 f2 hU hy ?_
      have k0 := f1.proj hy (X.ds Φ.φ y)
      beta_reduce at k0 ⊢
      have k1 := Φ.model_right (A := A) (Δ := W.w (m + 2) Φ.x) χ₁ (show 3 ≤ ℓ + m + 1 by omega) w hpU
      rw [← Mdl.val_model Φ.symm Φ.smooth_S gΔ (W.w_pos m Φ.x) w1 hk0 w p, ← hQp w p,
        show Mdl.model Φ.symm Φ.smooth_S gΔ (ℓ + m) (W.w_pos m Φ.x) w1 w = b ξ from M.apply_symm_apply (b ξ), hb, Φ.rd_mem hpU, hpy] at k1
      have k2 : χ₂.χ y • Mdl.val hk1 (Qp w) p = Mdl.val hk1 (Qp w) p := by
        by_cases hy1 : y ∈ tsupport χ₁.χ
        · rw [h2 y hy1, one_smul]
        · rw [hQp, Φ.kc_notMem fun h => hy1 (hpy ▸ h.2)]; simp
      have k3 : χ₁.χ y * χ.χ y = χ.χ y := by
        by_cases hy1 : y ∈ tsupport χ.χ
        · rw [h1 y hy1, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hy1, mul_zero]
      have k4 : B.P y (B.ev hℓ m y ξ (X.ds Φ.φ y)) = B.ev hℓ m y ξ (X.ds Φ.φ y) := (B.ev_mem_forms ξ).1.proj hy _
      have k5 := congrArg (fun v => (1 / 2 : ℝ) • Φ.Λ y v) k1
      simp only [map_add, map_smul, Φ.proj y hU hy, k4, smul_add, smul_smul] at k5
      rw [← v1, k0] at k5
      norm_num at k5
      rw [k5, v2, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds χ₂ hk1 _ hU hy, push, ← hp, Mdl.pval_expPolar, ← map_smul (Φ.Λ y) (χ₂.χ y)]
      refine congrArg₂ (· + ·) (congrArg (· • B.ev hℓ m y ξ (X.ds Φ.φ y)) (by linear_combination k3)) ?_
      rw [← map_smul]
      exact (congrArg (fun v => Φ.Λ y ((1 / 2 : ℝ) • v)) k2.symm).trans (map_smul (Φ.Λ y) _ _)
    · have hy1 : y ∉ tsupport χ₁.χ := fun h => hU (χ₁.supp h)
      have hy2 : y ∉ tsupport χ₂.χ := fun h => hU (χ₂.supp h)
      have k1 : Φ.push χ₁.χ hk1 w =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ₁.χ).isOpen_compl.mem_nhds hy1] with z hz using Φ.push_off χ₁ hk1 w hz
      have k2 : X.d (Φ.push χ₁.χ hk1 w) y = 0 := by
        rw [NodedSurface.d, k1.mfderiv_eq]; exact mfderiv_const
      rw [v1, v2, hy3 hy1, Φ.pushF_off χ₂ hk1 _ hy2, cr_off A _ hy, k1.self_of_nhds, map_zero, dbar, if_neg hy, k2]
      simp

end Frame

end SFT.EndSystem.EndBundle
