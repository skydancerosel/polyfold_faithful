import SFT.Fredholm.TwoWeights
import SFT.Fredholm.TrivialCylinder

/-!
# The index along a map, with a weight for each periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §6.3, §18.3 and Definition 18.21: a weight sequence `0 < δ_0(γ) < δ_1(γ) < …` for each periodic
orbit `γ`, where `δ_m(γ)` is admissible for `γ`.  So for a map `ũ : ℝ × S¹ → ℝ × Q` from `P₋` to `P₊` the weight is `δ_m(P₋)` for `s → -∞` and `δ_m(P₊)` for
`s → ∞`.  In `SFT.Fredholm.MapIndex` the same weight is used at both ends; here this restriction is removed.

* `two_weights_regular`, `EndFrame.regAt`: **the decay of solutions**: if `h` has the weight `d`, `D h` the weight `c ≥ d` at one end, and there is no point of the
  spectrum up to `c` except `0`, then `h` has the weight `c` at this end.
* `AsymMap₂ Φ δ₋ δ₊`: a map which is asymptotic to `P₋` with the weights `δ₋` and to `P₊` with the weights `δ₊`.
* `AsymMap₂.op₂`: **the operator `(h, z) ↦ D_u(h + X_z)`** from `H^{k+1;δ₋_m,δ₊_m} ⊕ ℂ ⊕ ℂ` to `H^{k;δ₋_m,δ₊_m}` (`SFT.Fredholm.TwoWeights`).
* **`AsymMap₂.index_chern`**: its index is `μ^{φ₊}(P₊) - μ^{φ₋}(P₋) + 2 + 2 c₁(v^* ξ; φ₊, φ₋)`.
* **`AsymMap₂.index_weightSequence`**: the same for every weight sequence of Definition 18.21 and every pair of periodic orbits.
* `trivCyl₂`, `trivCyl₂_index`: the trivial cylinder, with different weights at the two ends.

The spaces are `H^{ℓ+m+1}` and `H^{ℓ+m}` with `ℓ + m ≥ 1`; the Lectures have `ℓ = 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### Decay of solutions -/

section Model

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {N : ℕ} {b : OrthonormalBasis (Fin N) ℝ V} {J : ComplexStr V}

/-- A strictly increasing sequence below `Δ` which begins with `d < c`. -/
theorem exists_seq {d c Δ : ℝ} (h0 : 0 < d) (h1 : d < c) (h2 : c < Δ) : ∃ σ : ℕ → ℝ, σ 0 = d ∧ σ 1 = c ∧ StrictMono σ ∧ (∀ m, 0 < σ m) ∧ ∀ m, σ m < Δ := by
  let σ : ℕ → ℝ := fun m => if m = 0 then d else Δ - (Δ - c) / m
  have e1 : ∀ m : ℕ, σ (m + 1) = Δ - (Δ - c) / ((m + 1 : ℕ) : ℝ) := fun m => if_neg (Nat.succ_ne_zero m)
  have e0 : σ 0 = d := if_pos rfl
  have e2 : σ 1 = c := by rw [e1 0]; simp
  have hm : StrictMono σ := strictMono_nat_of_lt_succ fun m => by
    rcases m with _ | m
    · rw [zero_add, e0, e2]; exact h1
    · rw [e1, e1]
      have : (Δ - c) / ((m + 1 + 1 : ℕ) : ℝ) < (Δ - c) / ((m + 1 : ℕ) : ℝ) := div_lt_div_of_pos_left (by linarith) (by positivity) (by push_cast; linarith)
      linarith
  refine ⟨σ, e0, e2, hm, fun m => ?_, fun m => ?_⟩
  · exact (e0 ▸ h0).trans_le (hm.monotone (Nat.zero_le m))
  · rcases m with _ | m
    · rw [e0]; linarith
    · rw [e1]; have : 0 < (Δ - c) / ((m + 1 : ℕ) : ℝ) := div_pos (by linarith) (by positivity)
      linarith

/-- **Solutions have the weight of the right side.**  Let `Z → S` at both ends, where `-J ∂_t - S` has no eigenvalue `μ` with `0 < |μ| < Δ`, and
`0 < d ≤ c < Δ`.  If `w ∈ H^{k+1,d}` and `∂_s w + J ∂_t w + Z w ∈ H^{k,c}`, then `w ∈ H^{k+1,c}`. -/
theorem two_weights_regular {S : C(S¹, V →L[ℝ] V)} {Z : Fin N → Fin N → ℝ × ℝ → ℝ} (hE : HasEnds b S S Z) {Δ : ℝ} (hg : GapEnds J Δ S S) {k : ℕ} (hk : 1 ≤ k)
    {d c : ℝ} (h0 : 0 < d) (hd : 0 ≤ d) (hdc : d ≤ c) (hc : c < Δ) {w : Fin N → Polyfold.CylinderSobolev.H (k + 1) hd}
    (h : Cl k c (vl (dOp k hd (matJ b J) Z hE.coef w))) : Cl (k + 1) c (vl w) := by
  rcases hdc.eq_or_lt with rfl | hlt
  · exact .of_vl w
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, k = ℓ + 1 := ⟨k - 1, by omega⟩
  obtain ⟨σ, rfl, rfl, hσ, hp, hl⟩ := exists_seq h0 hlt hc
  let D := hE.twoEnds hg hp hl
  obtain ⟨_, v, hv⟩ := h
  let w₀ : scUpN N ℓ σ (hp 0).le hσ 0 := loN (Fin N) (ℓ + 1) hd w
  let v₁ : scDnN N ℓ σ (hp 0).le hσ 1 := v
  have e : D.op ℓ hσ () 0 w₀ = (scDnN N ℓ σ (hp 0).le hσ).toBase 1 v₁ := by
    refine vl_ext (k := ℓ) (hd := hd) ?_
    have e1 : dOp ℓ hd (matJ b J) Z hE.coef (loN (Fin N) (ℓ + 1) hd w) = loN (Fin N) ℓ hd (dOp (ℓ + 1) hd (matJ b J) Z hE.coef w) :=
      funext fun i => (inclH_dOp hE.coef le_rfl w i).symm
    filter_upwards [hv] with y e2
    have e3 : vl (dOp ℓ hd (matJ b J) Z hE.coef (loN (Fin N) (ℓ + 1) hd w)) y = vl v y := by rw [e1, e2]; rfl
    exact e3
  obtain ⟨u, hu⟩ := (isScFredholm_iff.1 (D.isScFredholm ℓ hσ ()).1).2 1 w₀ ⟨v₁, e.symm⟩
  let u' : Fin N → Polyfold.CylinderSobolev.H (ℓ + 1 + 1) (hp 1).le := u
  refine ⟨(hp 1).le, u', .of_forall fun y => ?_⟩
  exact congrArg (fun q : Fin N → Polyfold.CylinderSobolev.H (ℓ + 1) hd => vl q y) hu

end Model

section Frame

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {δ : ℕ → ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem isOpen_far_p {R : ℝ} (hR : 0 ≤ R) : IsOpen {s : ℝ | s ∈ Ici (0 : ℝ) ∧ R < |s|} := by
  have : {s : ℝ | s ∈ Ici (0 : ℝ) ∧ R < |s|} = Ioi R := Set.ext fun s =>
    ⟨fun ⟨h, h'⟩ => by rwa [abs_of_nonneg h] at h', fun h => ⟨hR.trans (le_of_lt h), (show R < s from h).trans_le (le_abs_self _)⟩⟩
  rw [this]; exact isOpen_Ioi

theorem isOpen_far_m {R : ℝ} (hR : 0 ≤ R) : IsOpen {s : ℝ | s ∈ Iic (0 : ℝ) ∧ R < |s|} := by
  have : {s : ℝ | s ∈ Iic (0 : ℝ) ∧ R < |s|} = Iio (-R) := Set.ext fun s =>
    ⟨fun ⟨h, h'⟩ => by rw [abs_of_nonpos h] at h'; exact show s < -R by linarith,
      fun h => ⟨show s ≤ 0 by linarith [show s < -R from h], by have := neg_le_abs s; linarith [show s < -R from h]⟩⟩
  rw [this]; exact isOpen_Iio

/-- `η(s) = 1` on the support of `χ_±`; `η(s) = 0` near the other end. -/
def eta (e : Bool) (s : ℝ) : ℝ := bif e then stdCutoff (-s - 2) else stdCutoff (s - 2)

theorem contDiff_eta (e : Bool) : ContDiff ℝ ∞ (eta e) := by
  cases e
  · exact isCutoff_stdCutoff.smooth.comp (contDiff_id.sub contDiff_const)
  · exact isCutoff_stdCutoff.smooth.comp (contDiff_neg.sub contDiff_const)

theorem eta_eq_one (e : Bool) {s : ℝ} (h : chi e s ≠ 0) : eta e s = 1 := by
  cases e
  · refine isCutoff_stdCutoff.one_of_le _ ?_
    by_contra h1; exact h (chi_false_right (by linarith))
  · refine isCutoff_stdCutoff.one_of_le _ ?_
    by_contra h1; exact h (chi_true_left (by linarith))

namespace EndFrame

variable {Sm Sp : C(S¹, F →L[ℝ] F)} (Γ : EndFrame J₀ W δ Sm Sp) (e₀ : (κ → ℝ) ≃L[ℝ] W)

/-- `Z` is replaced by its limit near the other end. -/
def blend (e : Bool) (x : ℝ × ℝ) : SumV F →L[ℝ] SumV F := eta e x.1 • Γ.Z x + (1 - eta e x.1) • sumS (bif e then Sp else Sm) (x.2 : S¹)

theorem contDiff_blend (e : Bool) : ContDiff ℝ ∞ (Γ.blend e) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => sumS (bif e then Sp else Sm) (t : S¹) := by cases e <;> [exact Γ.lim_Zm.smooth_lim; exact Γ.lim_Zp.smooth_lim]
  have h1 := (contDiff_eta e).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  exact (h1.smul Γ.lim_Zp.smooth).add ((contDiff_const.sub h1).smul (h.comp contDiff_snd))

theorem hasEnds_blend {N : ℕ} (b : OrthonormalBasis (Fin N) ℝ (SumV F)) (e : Bool) :
    HasEnds b (sumS (bif e then Sp else Sm)) (sumS (bif e then Sp else Sm)) (matE b (Γ.blend e)) := by
  have hper : ∀ s t, Γ.blend e (s, t + 1) = Γ.blend e (s, t) := fun s t => by simp only [blend, Γ.per_Z, AddCircle.coe_add_period]
  have h1 : ∀ x, eta e x.1 = 1 → Γ.blend e x = Γ.Z x := fun x h => by rw [blend, h, one_smul, sub_self, zero_smul, add_zero]
  have h0 : ∀ x, eta e x.1 = 0 → Γ.blend e x = sumS (bif e then Sp else Sm) (x.2 : S¹) := fun x h => by rw [blend, h, zero_smul, sub_zero, one_smul, zero_add]
  cases e
  · refine endLim_hasEnds hper ((EndLim.of_t Γ.pos Γ.lim_Zm.smooth_lim).of_eq (Γ.contDiff_blend false) (R := 3) (fun x hx h => h0 x ?_) (isOpen_far_p (by norm_num)))
      (Γ.lim_Zm.of_eq (Γ.contDiff_blend false) (R := 0) (fun x hx _ => h1 x ?_) (isOpen_far_m le_rfl))
    · rw [abs_of_nonneg hx] at h; exact stdCutoff_zero (by linarith)
    · exact isCutoff_stdCutoff.one_of_le _ (by linarith [show x.1 ≤ 0 from hx])
  · refine endLim_hasEnds hper (Γ.lim_Zp.of_eq (Γ.contDiff_blend true) (R := 0) (fun x hx _ => h1 x ?_) (isOpen_far_p le_rfl))
      ((EndLim.of_t Γ.pos Γ.lim_Zp.smooth_lim).of_eq (Γ.contDiff_blend true) (R := 3) (fun x hx h => h0 x ?_) (isOpen_far_m (by norm_num)))
    · exact isCutoff_stdCutoff.one_of_le _ (by linarith [show 0 ≤ x.1 from hx])
    · rw [abs_of_nonpos hx] at h; exact stdCutoff_zero (by linarith)

/-- **Decay at one end**, for the operator `D` on the sections of the bundle: `0` is the only eigenvalue `μ` of `-(i ⊕ J₀) ∂_t - (0 ⊕ S_±)` with `|μ| < Δ`, and
`0 < d ≤ c < Δ`. -/
theorem regAt (e : Bool) {Δ : ℝ} (hg : GapEnds (sumCS J₀) Δ (sumS (bif e then Sp else Sm)) (sumS (bif e then Sp else Sm))) {k : ℕ} (hk : 1 ≤ k) {d c : ℝ}
    (h0 : 0 < d) (hd : 0 ≤ d) (hdc : d ≤ c) (hc : c < Δ) : (Γ.toCROp e₀).RegAt k hd e c := fun h hh hv hD => by
  let b := stdOrthonormalBasis ℝ (SumV F)
  let T := Γ.toTFrame e₀ b
  obtain ⟨w, hw⟩ := (T.equiv (k + 1) hd).surjective ⟨h, hh⟩
  have hw' : (T.equiv (k + 1) hd w : κ → Polyfold.CylinderSobolev.H (k + 1) hd) = h := congrArg Subtype.val hw
  have g1 := T.vl_equiv w
  rw [hw'] at g1
  -- `w` vanishes where `χ` does
  have g2 : ∀ᵐ y ∂cyl, chi e y.1 = 0 → vl w y = 0 := by
    filter_upwards [g1, hv] with y e1 e2 h3
    rw [← T.left y (vl w y), ← e1, e2 h3, map_zero]
  have g3 : (Γ.toCROp e₀).op k hd h = T.equiv k hd (dOp k hd (matJ b (sumCS J₀)) T.matZ (isCoefMat_matZ T) w) := by
    rw [← crTan_frame, CROp.coe_crTan, hw']
  have g4 : Cl k c (vl (dOp k hd (matJ b (sumCS J₀)) T.matZ (isCoefMat_matZ T) w)) := by
    refine (hD.mul T.coef_L).congr ?_
    filter_upwards [T.vl_equiv (dOp k hd (matJ b (sumCS J₀)) T.matZ (isCoefMat_matZ T) w)] with y e1
    rw [g3, e1, T.left]
  have hE := Γ.hasEnds_blend b e
  have g5 : Cl k c (vl (dOp k hd (matJ b (sumCS J₀)) (matE b (Γ.blend e)) hE.coef w)) := by
    refine g4.congr ?_
    filter_upwards [vl_dOp (J' := matJ b (sumCS J₀)) (isCoefMat_matZ T) w, vl_dOp (J' := matJ b (sumCS J₀)) hE.coef w, g2] with y e1 e2 e3
    rw [e1, e2]
    congr 2
    refine funext fun i => Finset.sum_congr rfl fun l _ => ?_
    by_cases h3 : chi e y.1 = 0
    · rw [e3 h3]; simp
    · have h4 : Γ.blend e y = Γ.Z y := by rw [blend, eta_eq_one e h3, one_smul, sub_self, zero_smul, add_zero]
      rw [Γ.matZ_toTFrame e₀ b, matE, matE, h4]
  refine ((two_weights_regular hE hg hk h0 hd hdc hc g5).mul T.coef_G).congr ?_
  filter_upwards [g1] with y e1 using e1.symm

end EndFrame

end Frame

/-! ### Decay at one end -/

section Ends

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {δ δ' : ℕ → ℝ} {I : Set ℝ}

/-- Smaller weights. -/
theorem EndLim.mono_weight {f : ℝ × ℝ → X} {g : ℝ → X} (h : EndLim δ I f g) (h0 : ∀ m, 0 < δ' m) (hle : ∀ m, δ' m ≤ δ m) : EndLim δ' I f g :=
  ⟨h0, h.smooth, h.smooth_lim, fun m => (h.dec m).mono (w' := expW (δ' m)) zero_le_one fun x _ => by
    rw [one_mul]; exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hle m) (abs_nonneg _)))⟩

/-- The half line of an end. -/
def half (e : Bool) : Set ℝ := bif e then Ici 0 else Iic 0

/-- If `f → 0` at one end with the weights `δ_m`, then `χ_± f` has the weights `δ_m`. -/
theorem smoothW_chi_mul (e : Bool) (hmono : StrictMono δ) {f : ℝ × ℝ → ℝ} (h : EndLim δ (half e) f fun _ => 0) (hf : ∀ s t, f (s, t + 1) = f (s, t)) (m : ℕ) :
    SmoothW (δ m) fun x => chi e x.1 * f x := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => chi e x.1 := (contDiff_chi e).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => chi e x.1 * f x := h1.mul h.smooth
  have hp : ∀ s t, chi e (s, t + 1).1 * f (s, t + 1) = chi e (s, t).1 * f (s, t) := fun s t => by rw [hf]
  cases e
  · have a1 : EndLim δ (Iic 0) (fun x : ℝ × ℝ => chi false x.1) fun _ => 1 := (EndLim.const h.pos (1 : ℝ)).of_eq h1 (R := 1)
      (fun x hx hx' => isCutoff_stdCutoff.one_of_le _ (by rw [abs_of_nonpos hx] at hx'; linarith)) (isOpen_far_m zero_le_one)
    refine smoothW_of_endLim hmono ((EndLim.const h.pos (0 : ℝ)).of_eq h2 (R := 1) (fun x hx hx' => ?_) (isOpen_far_p zero_le_one)) ((a1.smul h).congr rfl (by simp)) hp m
    rw [abs_of_nonneg hx] at hx'; rw [chi_false_right hx'.le, zero_mul]
  · have a1 : EndLim δ (Ici 0) (fun x : ℝ × ℝ => chi true x.1) fun _ => 1 := (EndLim.const h.pos (1 : ℝ)).of_eq h1 (R := 1)
      (fun x hx hx' => isCutoff_stdCutoff.one_of_le _ (by rw [abs_of_nonneg hx] at hx'; linarith)) (isOpen_far_p zero_le_one)
    refine smoothW_of_endLim hmono ((a1.smul h).congr rfl (by simp)) ((EndLim.const h.pos (0 : ℝ)).of_eq h2 (R := 1) (fun x hx hx' => ?_) (isOpen_far_m zero_le_one)) hp m
    rw [abs_of_nonpos hx] at hx'; change chi true x.1 * f x = 0; rw [chi_true_left (by linarith), zero_mul]

end Ends

/-! ### Maps with a weight for each end -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Pm Pp : PeriodicOrbit E Q}
  {ι : Type} [Fintype ι] [DecidableEq ι]

section General

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φm φp : SpecialCoord J J₀}

/-- `D_u X_z → 0` at one end, with the weights with which `ũ` converges at this end. -/
theorem AsymMap.lim_lin_end {Φ : Q → ι → ℝ} {δ δ' : ℕ → ℝ} (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ) {I : Set ℝ} {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀}
    (hP : IsReebOrbit H P) (hφ : φ.IsFor P) {r θ : ℝ} (ha : EndLim δ' I (fun x => u.a x - (P.T * x.1 + r)) fun _ => 0)
    (hv : EndLim δ' I (fun x => Φ (u.v x)) fun t => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) {z : ℂ × ℂ} {w : ℂ}
    (hz : EndLim δ' I (asymVec F z) fun _ => (sumE F).symm (w, 0)) : EndLim δ' I (u.lin 𝒜 (u.field z)) fun _ => 0 := by
  have hdt : EndLim δ' I (fun x => fderiv ℝ u.hat x (0, 1)) fun t => (0, deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t) := by
    refine (ha.dt.prodMk hv.dt).congr (funext fun x => ?_) (funext fun t => by simp)
    have h1 := (u.smooth_a.differentiable (by simp) x).hasFDerivAt
    have h2 := h1.sub (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).const_mul P.T).add_const r)
    have h3 := h1.prodMk (hv.smooth.differentiable (by simp) x).hasFDerivAt
    have h2' : HasFDerivAt (fun x => u.a x - (P.T * x.1 + r)) _ x := h2
    have h3' : HasFDerivAt u.hat _ x := h3
    rw [h2'.fderiv, h3'.fderiv]; simp
  have hzer : EndLim δ' I (u.zer 𝒜) fun t => 𝒜.zerF (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t)) := by
    have h := (hv.prodMk hdt).comp 𝒜.contDiff_zerF
    exact h
  have hproj : EndLim δ' I (u.proj 𝒜) fun t => idProd (𝒜.pr (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)))) := by
    have h := hv.comp (AsymMap.contDiff_idProd'.comp 𝒜.smooth_pr)
    exact h
  have h0 := hv.comp (𝓕 := fun y => (𝒜.A y (1, 0)).2) (contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const))
  have h1 : EndLim δ' I (u.field z) _ :=
    ((((h0.prodMk (EndLim.const hv.pos (0 : F →L[ℝ] (ι → ℝ)))).comp contDiff_mkFrame).clm_apply hz)).congr (funext (u.field_eq 𝒜 z)) rfl
  refine (hproj.clm_apply ((h1.ds.add ((hv.comp 𝒜.smooth_A).clm_apply h1.dt)).add (hzer.clm_apply h1))).congr rfl (funext fun t => ?_)
  rw [zero_add]
  exact ((congrArg _ (AsymMap.end_const 𝒜 hP hφ θ t w)).trans (map_zero _)).symm

/-- **A smooth map `(a, v) : ℝ × S¹ → ℝ × Q` which is asymptotic to `P₋` with the weights `δ₋` and to `P₊` with the weights `δ₊`.** -/
structure AsymMap₂ (Φ : Q → ι → ℝ) (δm δp : ℕ → ℝ) (φm : SpecialCoord J J₀) (Pm : PeriodicOrbit E Q) (φp : SpecialCoord J J₀) (Pp : PeriodicOrbit E Q)
    extends AsymMap Φ (fun m => min (δm m) (δp m)) φm Pm φp Pp where
  dec_ap : EndLim δp (Ici 0) (fun x => a x - (Pp.T * x.1 + rp)) fun _ => 0
  dec_am : EndLim δm (Iic 0) (fun x => a x - (Pm.T * x.1 + rm)) fun _ => 0
  dec_vp : EndLim δp (Ici 0) (fun x => Φ (v x)) fun t => Φ (φp.loop ((Pp.k * t + θp : ℝ) : S¹))
  dec_vm : EndLim δm (Iic 0) (fun x => Φ (v x)) fun t => Φ (φm.loop ((Pm.k * t + θm : ℝ) : S¹))

namespace AsymMap₂

variable {Φ : Q → ι → ℝ} {δm δp : ℕ → ℝ}

/-- The four limits with the weights `δ₋` and `δ₊` are enough. -/
def ofEnds (a : ℝ × ℝ → ℝ) (v : ℝ × ℝ → Q) (smooth_a : ContDiff ℝ ∞ a) (smooth_v : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v) (per_a : ∀ s t, a (s, t + 1) = a (s, t))
    (per_v : ∀ s t, v (s, t + 1) = v (s, t)) (rm rp θm θp : ℝ) (dec_ap : EndLim δp (Ici 0) (fun x => a x - (Pp.T * x.1 + rp)) fun _ => 0)
    (dec_am : EndLim δm (Iic 0) (fun x => a x - (Pm.T * x.1 + rm)) fun _ => 0)
    (dec_vp : EndLim δp (Ici 0) (fun x => Φ (v x)) fun t => Φ (φp.loop ((Pp.k * t + θp : ℝ) : S¹)))
    (dec_vm : EndLim δm (Iic 0) (fun x => Φ (v x)) fun t => Φ (φm.loop ((Pm.k * t + θm : ℝ) : S¹))) : AsymMap₂ Φ δm δp φm Pm φp Pp :=
  have h0 : ∀ m, 0 < min (δm m) (δp m) := fun m => lt_min (dec_am.pos m) (dec_ap.pos m)
  { a, v, smooth_a, smooth_v, per_a, per_v, rm, rp, θm, θp, dec_ap, dec_am, dec_vp, dec_vm
    lim_ap := dec_ap.mono_weight h0 fun _ => min_le_right _ _
    lim_am := dec_am.mono_weight h0 fun _ => min_le_left _ _
    lim_vp := dec_vp.mono_weight h0 fun _ => min_le_right _ _
    lim_vm := dec_vm.mono_weight h0 fun _ => min_le_left _ _ }

variable (u : AsymMap₂ Φ δm δp φm Pm φp Pp) (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)
  (hm : StrictMono δm) (hp : StrictMono δp)

include u in
theorem pos_m (m : ℕ) : 0 < δm m := u.dec_am.pos m

include u in
theorem pos_p (m : ℕ) : 0 < δp m := u.dec_ap.pos m

theorem _root_.SFT.Fredholm.strictMono_min {δm δp : ℕ → ℝ} (hm : StrictMono δm) (hp : StrictMono δp) : StrictMono fun m => min (δm m) (δp m) :=
  fun _ _ h => min_lt_min (hm h) (hp h)

include hPm hPp hφm hφp hm hp in
/-- **`D_u X_z` is of class `H^{k;δ₋_m,δ₊_m}`** for all `k` and `m`. -/
theorem asymAt (k m : ℕ) : (u.crop 𝒜).AsymAt k (δm m) (δp m) u.fieldL := by
  have key : ∀ (e : Bool) {δ : ℕ → ℝ} (hδ : StrictMono δ) (z : ℂ × ℂ) (h : EndLim δ (half e) (u.lin 𝒜 (u.field z)) fun _ => 0),
      Cl k (δ m) fun y => chi e y.1 • (u.crop 𝒜).fn (u.fieldL z) y := fun e δ hδ z h => by
    refine .of_smoothW (h.pos m).le fun i => ?_
    have h𝓕 : ContDiff ℝ ∞ fun v : ℝ × (ι → ℝ) => (vecE ι).symm v i := (contDiff_apply ℝ ℝ i).comp (vecE ι).symm.contDiff
    have h1 := smoothW_chi_mul e hδ ((h.comp h𝓕).congr rfl (funext fun _ => by simp)) (fun s t => by simp only [u.per_lin]) m
    have h2 : (fun x => (chi e x.1 • (u.crop 𝒜).fn (u.fieldL z) x) i) = fun x => chi e x.1 * (vecE ι).symm (u.lin 𝒜 (u.field z) x) i := funext fun x => by
      have h3 : (u.crop 𝒜).fn (u.fieldL z) x = (vecE ι).symm (u.lin 𝒜 (u.field z) x) := u.fn_crop 𝒜 ((u.contDiff_field 𝒜 z).differentiable (by simp)) x
      rw [Pi.smul_apply, h3, smul_eq_mul]
    rw [h2]; exact h1
  exact ⟨fun z => key false hm z (u.lim_lin_end 𝒜 hPm hφm u.dec_am u.dec_vm (endLim_asymVec_m u.pos_m z)),
    fun z => key true hp z (u.lim_lin_end 𝒜 hPp hφp u.dec_ap u.dec_vp (endLim_asymVec_p u.pos_p z))⟩

/-- **The operator `(h, z) ↦ D_u(h + X_z)`**, from `H^{k+1;δ₋_m,δ₊_m}(u^* T(ℝ × Q)) ⊕ ℂ ⊕ ℂ` to `H^{k;δ₋_m,δ₊_m}(u^* T(ℝ × Q))`. -/
def op₂ (k m : ℕ) : ((u.crop 𝒜).Tan₂ (k + 1) (u.pos_m m).le (u.pos_p m).le × (ℂ × ℂ)) →L[ℝ] (u.crop 𝒜).Tan₂ k (u.pos_m m).le (u.pos_p m).le :=
  (u.crop 𝒜).full₂ k (u.pos_m m).le (u.pos_p m).le (u.contDiff_fieldL 𝒜) (u.smoothW_field 𝒜 hPm hPp hφm hφp (strictMono_min hm hp) m)
    (u.asymAt 𝒜 hPm hPp hφm hφp hm hp k m)

/-- `op₂` is the restriction of the operator `AsymMap.op` with the weights `min(δ₋_m, δ₊_m)`; for the meaning on smooth sections see `AsymMap.op_smooth`. -/
theorem inc₂_op₂ (k m : ℕ) (h : (u.crop 𝒜).Tan₂ (k + 1) (u.pos_m m).le (u.pos_p m).le) (z : ℂ × ℂ) :
    (u.crop 𝒜).inc₂ k (u.pos_m m).le (u.pos_p m).le (u.op₂ 𝒜 hPm hPp hφm hφp hm hp k m (h, z)) =
      u.op 𝒜 hPm hPp hφm hφp (strictMono_min hm hp) k m ((u.crop 𝒜).inc₂ (k + 1) (u.pos_m m).le (u.pos_p m).le h, z) :=
  (u.crop 𝒜).inc₂_full₂ _ (h, z)

include hPm hPp hφm hφp in
/-- **The decay of solutions of `D_u h = f`** at both ends. -/
theorem regAt [T2Space Q] (e : Bool) {δ : ℕ → ℝ} (hδ : StrictMono δ) (h2 : ∀ m, δ m < 2 * Real.pi)
    (hs : ∀ m, ∀ μ ∈ specSet (SFT.asymOp (bif e then φp else φm) (bif e then Pp else Pm)), δ m < |μ|) {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (h0 : 0 < d) (hd : 0 ≤ d) (m : ℕ) (hdm : d ≤ δ m) :
    (u.crop 𝒜).RegAt k hd e (δ m) := by
  obtain ⟨𝓉, -⟩ := u.exists_triv 𝒜 hPp hφp
  have key : ∀ T : CROp (Option ι), (𝓉.endFrame 𝒜 hPm hPp hφm hφp).toCROp (vecE ι) = T → T.RegAt k hd e (δ m) := by
    rintro _ rfl
    cases e
    · obtain ⟨Δ, c1, c2⟩ := exists_gapEnds hδ h2 (Sm := twOrbit hPm hφm u.θm 𝓉.smooth_m) (Sp := twOrbit hPm hφm u.θm 𝓉.smooth_m)
        (fun m μ hμ => hs m μ (by rwa [spec_twOrbit] at hμ)) (fun m μ hμ => hs m μ (by rwa [spec_twOrbit] at hμ))
      exact (𝓉.endFrame 𝒜 hPm hPp hφm hφp).regAt (vecE ι) false c2 hk h0 hd hdm (c1 m)
    · obtain ⟨Δ, c1, c2⟩ := exists_gapEnds hδ h2 (Sm := twOrbit hPp hφp u.θp 𝓉.smooth_p) (Sp := twOrbit hPp hφp u.θp 𝓉.smooth_p)
        (fun m μ hμ => hs m μ (by rwa [spec_twOrbit] at hμ)) (fun m μ hμ => hs m μ (by rwa [spec_twOrbit] at hμ))
      exact (𝓉.endFrame 𝒜 hPm hPp hφm hφp).regAt (vecE ι) true c2 hk h0 hd hdm (c1 m)
  exact key _ (𝓉.toCROp_eq 𝒜 hPm hPp hφm hφp)

/-- The index of `op₂` is that of `AsymMap.op` with the weights `min(δ₋_m, δ₊_m)`, if solutions decay. -/
theorem index_op₂ (k m : ℕ) (rm : (u.crop 𝒜).RegAt k (u.pos m).le false (δm m)) (rp : (u.crop 𝒜).RegAt k (u.pos m).le true (δp m))
    (h1 : HasFiniteIndex (u.op 𝒜 hPm hPp hφm hφp (strictMono_min hm hp) k m).toLinearMap)
    (h2 : IsClosed ((u.op 𝒜 hPm hPp hφm hφp (strictMono_min hm hp) k m).range : Set ((u.crop 𝒜).Tan k (u.pos m).le))) :
    HasFiniteIndex (u.op₂ 𝒜 hPm hPp hφm hφp hm hp k m).toLinearMap ∧
      IsClosed ((u.op₂ 𝒜 hPm hPp hφm hφp hm hp k m).range : Set ((u.crop 𝒜).Tan₂ k (u.pos_m m).le (u.pos_p m).le)) ∧
      fredholmIndex (u.op₂ 𝒜 hPm hPp hφm hφp hm hp k m) = fredholmIndex (u.op 𝒜 hPm hPp hφm hφp (strictMono_min hm hp) k m) :=
  (u.crop 𝒜).index_full₂ (u.asymAt 𝒜 hPm hPp hφm hφp hm hp k m) rm rp h1 h2

end AsymMap₂

end General

/-! ### The theorem -/

section Main

variable [T2Space Q] {φm φp : StdCoord J} {Φ : Q → ι → ℝ} {δm δp : ℕ → ℝ}

set_option maxHeartbeats 800000 in
/-- **The index of the linearized Cauchy–Riemann operator along every map with asymptotic limits, with a weight for each end.**  Let `ũ : ℝ × S¹ → ℝ × Q` be smooth and
asymptotic to `P₋` with weights `0 < δ₋_0 < δ₋_1 < … < 2π` which are admissible for `P₋`, and to `P₊` with weights `0 < δ₊_0 < δ₊_1 < … < 2π` which are admissible for
`P₊`.  Then `(h, z) ↦ D_u(h + X_z)`, `H^{ℓ+m+1;δ₋_m,δ₊_m} ⊕ ℂ² → H^{ℓ+m;δ₋_m,δ₊_m}`, `ℓ + m ≥ 1`, has a finite-dimensional kernel, a closed image of finite
codimension, and the index `μ^{φ₊}(P₊) - μ^{φ₋}(P₋) + 2 + 2 c₁(v^* ξ; φ₊, φ₋)`. -/
theorem AsymMap₂.index_chern (u : AsymMap₂ Φ δm δp φm Pm φp Pp) (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm)
    (hφp : φp.IsFor Pp) (hm : StrictMono δm) (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi)
    (am : ∀ m, IsAdmissibleWeight J Pm (δm m)) (ap : ∀ m, IsAdmissibleWeight J Pp (δp m)) (ℓ m : ℕ) (hℓ : 1 ≤ ℓ + m) :
    HasFiniteIndex (u.op₂ 𝒜 hPm hPp hφm hφp hm hp (ℓ + m) m).toLinearMap ∧
      IsClosed ((u.op₂ 𝒜 hPm hPp hφm hφp hm hp (ℓ + m) m).range : Set ((u.crop 𝒜).Tan₂ (ℓ + m) (u.pos_m m).le (u.pos_p m).le)) ∧
      fredholmIndex (u.op₂ 𝒜 hPm hPp hφm hφp hm hp (ℓ + m) m) =
        orbitIndex hPp hφp ((ap 0).isNondegenerate hPp) - orbitIndex hPm hφm ((am 0).isNondegenerate hPm) + 2 + 2 * u.chern := by
  have h0 : ∀ m, 0 < min (δm m) (δp m) := u.pos
  obtain ⟨h1, h2, h3⟩ := u.toAsymMap.index_chern 𝒜 hPm hPp hφm hφp (strictMono_min hm hp) (fun m => (min_le_left _ _).trans_lt (hm2 m))
    (fun m => (am m).mono (h0 m) (min_le_left _ _)) (fun m => (ap m).mono (h0 m) (min_le_right _ _)) ℓ m
  have key := u.index_op₂ 𝒜 hPm hPp hφm hφp hm hp (ℓ + m) m
    (u.regAt 𝒜 hPm hPp hφm hφp false hm hm2 (fun m => spec_of_admissible hPm hφm (am m)) hℓ (h0 m) _ m (min_le_left _ _))
    (u.regAt 𝒜 hPm hPp hφm hφp true hp hp2 (fun m => spec_of_admissible hPp hφp (ap m)) hℓ (h0 m) _ m (min_le_right _ _)) h1 h2
  exact ⟨key.1, key.2.1, key.2.2.trans h3⟩

/-- **The index for a weight sequence of Definition 18.21**: for every pair of periodic orbits `P₋`, `P₊`, with the weights `δ_m(P₋)` and `δ_m(P₊)`. -/
theorem AsymMap₂.index_weightSequence (d : WeightSequence J) (Pm Pp : orbits H)
    (u : AsymMap₂ Φ (fun m => (d.δ m).δ (some Pm)) (fun m => (d.δ m).δ (some Pp)) φm Pm.1 φp Pp.1) (𝒜 : Ambient J Φ) (hφm : φm.IsFor Pm.1) (hφp : φp.IsFor Pp.1)
    (ℓ m : ℕ) (hℓ : 1 ≤ ℓ + m) :
    HasFiniteIndex (u.op₂ 𝒜 Pm.2 Pp.2 hφm hφp (d.strictMono _) (d.strictMono _) (ℓ + m) m).toLinearMap ∧
      IsClosed ((u.op₂ 𝒜 Pm.2 Pp.2 hφm hφp (d.strictMono _) (d.strictMono _) (ℓ + m) m).range : Set ((u.crop 𝒜).Tan₂ (ℓ + m) (u.pos_m m).le (u.pos_p m).le)) ∧
      fredholmIndex (u.op₂ 𝒜 Pm.2 Pp.2 hφm hφp (d.strictMono _) (d.strictMono _) (ℓ + m) m) =
        orbitIndex Pp.2 hφp (((d.δ 0).admissible Pp).isNondegenerate Pp.2) - orbitIndex Pm.2 hφm (((d.δ 0).admissible Pm).isNondegenerate Pm.2) + 2 + 2 * u.chern :=
  u.index_chern 𝒜 Pm.2 Pp.2 hφm hφp (d.strictMono _) (d.strictMono _) (fun m => (d.δ m).lt _) (fun m => (d.δ m).lt _) (fun m => (d.δ m).admissible Pm)
    (fun m => (d.δ m).admissible Pp) ℓ m hℓ

/-- **The trivial cylinder** `(T s, γ(k t))` with arbitrary weights at the two ends. -/
def trivCyl₂ (hΦ : IsProperEmbedding E Φ) (hm : ∀ m, 0 < δm m) (hp : ∀ m, 0 < δp m) (φ : StdCoord J) (P : PeriodicOrbit E Q) : AsymMap₂ Φ δm δp φ P φ P :=
  { trivCyl hΦ (fun m => lt_min (hm m) (hp m)) φ P with
    dec_ap := (trivCyl hΦ hp φ P).lim_ap
    dec_am := (trivCyl hΦ hm φ P).lim_am
    dec_vp := (trivCyl hΦ hp φ P).lim_vp
    dec_vm := (trivCyl hΦ hm φ P).lim_vm }

/-- **All hypotheses hold for the trivial cylinder with any two sequences of admissible weights**, and the index is `2`. -/
theorem trivCyl₂_index {φ : StdCoord J} {P : PeriodicOrbit E Q} (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hm : StrictMono δm) (hp : StrictMono δp)
    (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi) (am : ∀ m, IsAdmissibleWeight J P (δm m)) (ap : ∀ m, IsAdmissibleWeight J P (δp m))
    (ℓ m : ℕ) (hℓ : 1 ≤ ℓ + m) :
    fredholmIndex ((trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).op₂ 𝒜 hP hP hφ hφ hm hp (ℓ + m) m) = 2 := by
  have h0 : ∀ m, 0 < min (δm m) (δp m) := fun m => lt_min (am m).1 (ap m).1
  have h1 : (trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).chern = 0 :=
    (AsymMap.chern_eq 𝒜 hP hP hφ hφ (strictMono_min hm hp) (fun m => (min_le_left _ _).trans_lt (hm2 m)) (fun m => (am m).mono (h0 m) (min_le_left _ _))
      (fun m => (ap m).mono (h0 m) (min_le_right _ _)) (trivTriv 𝒜.emb h0 hP hφ)).trans (sub_self _)
  rw [(AsymMap₂.index_chern _ 𝒜 hP hP hφ hφ hm hp hm2 hp2 am ap ℓ m hℓ).2.2, h1]; ring

end Main

end SFT.Fredholm
