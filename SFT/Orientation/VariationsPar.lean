import SFT.Orientation.VariationsGerm
import SFT.Building.DropCylinderInterface
import SFT.Building.EndConstants
import SFT.Building.MovedPoints

/-!
# The parameters of the necks of a glued building, and their derivative

Sources: J. Fish, H. Hofer, *Polyfold and Fredholm Theory II* notes, arXiv 1808.04939, Definitions 3.12 and 3.17; *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Section 18.3; H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1.

At an interface pair `z` of a building the neck has the length `R` and the twist `ϑ` with `T R = φ(r) + c' - c`, where `c`, `c'` are the constants of the lower and the upper floor. In the coordinates `neckPar o₀ (z, e)` of the family of surfaces near a glued surface the neck is described by `z = dR + i dϑ`.

* `parLog`: the coordinates `(z, e)` of a parameter near `o₀`; `eventually_eq_neckPar`, `contDiffAt_parLog`.
* `parLog_iface`: at an interface pair `z = (φ(r) + c' - c - φ(r₀) - c'₀ + c₀)/T + i (ϑ - ϑ₀)`; **`hasFDerivAt_ifLog`**: its derivative `((φ'(r) ṙ + ċ' - ċ)/T, ϑ̇)`.
* `phaseDiff_eq`: `k ϑ̇` is the difference of the shifts along the orbit.
* **`hasFDerivAt_famLog`**: the derivative of the coordinates `(z, e)` of the domain of the glued building. It depends only on `ṙ`, on the differences of the constants of the two floors, and on the variation `v̇`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold

noncomputable section

namespace SFT.Orientation

/-! ## 1. The coordinates of a parameter -/

section Log

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O)

/-- `z_e` with `c(a_e) = c(a₀(e)) e^{-2π z_e}`. -/
def logAt (a₀ a : ℂ) : ℂ := -(2 * Real.pi : ℂ)⁻¹ * Complex.log (gluingConst a / gluingConst a₀)

lemma logAt_self (a₀ : ℂ) : logAt a₀ a₀ = 0 := by
  rw [logAt]
  by_cases h : gluingConst a₀ = 0
  · rw [h, div_zero, Complex.log_zero, mul_zero]
  · rw [div_self h, Complex.log_one, mul_zero]

lemma exp_logAt {a₀ a : ℂ} (h₀ : a₀ ≠ 0) (h : a ≠ 0) : gluingConst a₀ * Complex.exp (-2 * Real.pi * logAt a₀ a) = gluingConst a := by
  have h1 : gluingConst a₀ ≠ 0 := fun e => h₀ (gluingConst_eq_zero_iff.1 e)
  have h2 : gluingConst a ≠ 0 := fun e => h (gluingConst_eq_zero_iff.1 e)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : (-2 * Real.pi * logAt a₀ a : ℂ) = Complex.log (gluingConst a / gluingConst a₀) := by rw [logAt]; field_simp
  rw [e1, Complex.exp_log (div_ne_zero h2 h1), mul_div_cancel₀ _ h1]

lemma contDiffAt_logAt {a₀ : ℂ} (h₀ : a₀ ≠ 0) : ContDiffAt ℝ ∞ (logAt a₀) a₀ := by
  have h1 : gluingConst a₀ ≠ 0 := fun e => h₀ (gluingConst_eq_zero_iff.1 e)
  have h2 : ContDiffAt ℝ ∞ (fun a : ℂ => gluingConst a / gluingConst a₀) a₀ := (contDiff_gluingConst.contDiffAt).div_const _
  have h3 : ContDiffAt ℝ ∞ Complex.log (gluingConst a₀ / gluingConst a₀) := by
    rw [div_self h1]; exact ((Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane)).restrict_scalars ℝ
  exact contDiffAt_const.mul (ContDiffAt.comp a₀ (g := Complex.log) (f := fun a : ℂ => gluingConst a / gluingConst a₀) h3 h2)

/-- **The coordinates `(z, e)` of the parameter `q = (a, v)`** near `o₀`. -/
def parLog (q : F.Param) : F.Npar o₀ × F.𝔡.E := (toNpar o₀ fun e => logAt (o₀.1.1 e) (q.1 e), q.2 - o₀.1.2)

lemma parLog_self : parLog o₀ o₀.1 = 0 := by
  refine Prod.ext (Subtype.ext ?_) (sub_self _)
  exact toNpar_eq o₀ (a := fun e => logAt (o₀.1.1 e) (o₀.1.1 e)) (fun e _ => logAt_self _) |>.trans (funext fun e => logAt_self _)

lemma parLog_fst {q : F.Param} {e : α.X.nodes} (h : o₀.1.1 e ≠ 0) : (parLog o₀ q).1.1 e = logAt (o₀.1.1 e) (q.1 e) := if_neg h

/-- **They are smooth at `o₀`.** -/
theorem contDiffAt_parLog : ContDiffAt ℝ ∞ (parLog o₀) o₀.1 := by
  have h1 : ContDiffAt ℝ ∞ (fun q : F.Param => fun e => if o₀.1.1 e = 0 then (0 : ℂ) else logAt (o₀.1.1 e) (q.1 e)) o₀.1 := by
    refine contDiffAt_pi.2 fun e => ?_
    by_cases h : o₀.1.1 e = 0
    · simp only [h, if_true]; exact contDiffAt_const
    · simp only [h, if_false]
      exact ContDiffAt.comp (o₀.1) (g := logAt (o₀.1.1 e)) (f := fun q : F.Param => q.1 e) (contDiffAt_logAt h) ((contDiff_apply ℝ ℂ e).comp contDiff_fst).contDiffAt
  have h2 : parLog o₀ = fun q => (toNpar o₀ (fun e => if o₀.1.1 e = 0 then (0 : ℂ) else logAt (o₀.1.1 e) (q.1 e)), q.2 - o₀.1.2) := funext fun q => by
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) rfl
    change (if o₀.1.1 e = 0 then 0 else _) = (if o₀.1.1 e = 0 then 0 else _)
    split_ifs <;> rfl
  rw [h2]
  exact ((contDiff_toNpar o₀).contDiffAt.comp o₀.1 h1).prodMk (contDiffAt_snd.sub contDiffAt_const)

/-- **The parameters near `o₀` are `neckPar o₀ (z, e)`**, if the pairs which are nodes at `o₀` stay nodes. -/
theorem eventually_eq_neckPar : ∀ᶠ q in 𝓝 o₀.1, (∀ e, o₀.1.1 e = 0 → q.1 e = 0) → q = neckPar o₀ (parLog o₀ q) := by
  have h1 : ∀ᶠ q : F.Param in 𝓝 o₀.1, ∀ e, (o₀.1.1 e ≠ 0 → q.1 e ≠ 0) ∧ ‖gluingConst (q.1 e)‖ < 1 := by
    refine eventually_all.2 fun e => ?_
    have hc : ContinuousAt (fun q : F.Param => q.1 e) o₀.1 := ((continuous_apply e).comp continuous_fst).continuousAt
    have h3 : ∀ᶠ q : F.Param in 𝓝 o₀.1, ‖gluingConst (q.1 e)‖ < 1 := (continuous_gluingConst.norm.continuousAt.comp hc).eventually (gt_mem_nhds (norm_const_lt o₀ e))
    by_cases h : o₀.1.1 e = 0
    · filter_upwards [h3] with q hq using ⟨fun h' => absurd h h', hq⟩
    · filter_upwards [h3, hc.eventually_ne h] with q hq hq' using ⟨fun _ => hq', hq⟩
  filter_upwards [h1] with q hq h0
  refine Prod.ext (funext fun e => ?_) (add_sub_cancel _ _).symm
  change q.1 e = mulPar (o₀.1.1 e, neckFac o₀ (parLog o₀ q).1 e)
  by_cases h : o₀.1.1 e = 0
  · rw [h0 e h, h, mulPar_zero_left]
  · have e1 : gluingConst (o₀.1.1 e) * neckFac o₀ (parLog o₀ q).1 e = gluingConst (q.1 e) := by
      rw [neckFac, parLog_fst o₀ h]; exact exp_logAt h ((hq e).1 h)
    exact mulPar_unique (Complex.exp_ne_zero _) (by rw [e1]; exact (hq e).2) e1.symm

end Log

/-! ## 2. An interface pair -/

section Iface

variable {T : ℝ}

/-- `z(q) = (R - R₀) + i (ϑ - ϑ₀)` for the parameters `q = (r, (c, c', m, ϑ))` of an interface pair, `T R = φ(r) + c' - c`. -/
def ifLog (T : ℝ) (q₀ q : ℝ × W4) : ℂ :=
  (((Neck.expProfile q.1 + (q.2.2.1 - q.2.1)) / T - (Neck.expProfile q₀.1 + (q₀.2.2.1 - q₀.2.1)) / T : ℝ) : ℂ) + ((q.2.2.2.2 - q₀.2.2.2.2 : ℝ) : ℂ) * Complex.I

theorem parLog_iface (hT : 0 < T) {q₀ : ℝ × W4} (hr : 0 < q₀.1) (h₀ : q₀ ∈ parOpen T) : ∀ᶠ q in 𝓝 q₀, logAt (parGl T q₀) (parGl T q) = ifLog T q₀ q := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : ContinuousAt (ifLog T q₀) q₀ := by
    have h1 : ContinuousAt (fun q : ℝ × W4 => Neck.expProfile q.1) q₀ := ContinuousAt.comp (g := Neck.expProfile) (contDiffAt_expProfile hr.ne').continuousAt continuousAt_fst
    unfold ifLog
    refine (Complex.continuous_ofReal.continuousAt.comp (((h1.add ?_).div_const T).sub continuousAt_const)).add ((Complex.continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const)
    · exact (Continuous.sub (by fun_prop) (by fun_prop)).continuousAt
    · exact (Continuous.sub (by fun_prop) (by fun_prop)).continuousAt
  have h00 : ifLog T q₀ q₀ = 0 := by simp [ifLog]
  have hc' : ∀ᶠ q in 𝓝 q₀, ‖-2 * Real.pi * ifLog T q₀ q‖ < Real.pi := by
    have h1 : ContinuousAt (fun q => ‖-2 * Real.pi * ifLog T q₀ q‖) q₀ := (continuousAt_const.mul hc).norm
    refine h1.eventually (gt_mem_nhds ?_)
    beta_reduce; rw [h00, mul_zero, norm_zero]; exact Real.pi_pos
  filter_upwards [hc', (isOpen_parOpen T).mem_nhds h₀, continuousAt_fst.eventually (lt_mem_nhds hr)] with q h1 h2 h3
  have e1 := gluingConst_orbitGluing hT hr h₀.1 q₀.2.2.2.2
  have e2 := gluingConst_orbitGluing hT h3 h2.1 q.2.2.2.2
  have e3 : gluingConst (parGl T q) / gluingConst (parGl T q₀) = Complex.exp (-2 * Real.pi * ifLog T q₀ q) := by
    rw [parGl, parGl, e1, e2, expPolar, expPolar, ← Complex.exp_sub]
    congr 1
    rw [ifLog]; push_cast; ring
  have e4 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h1)
  rw [logAt, e3, Complex.log_exp e4.1 e4.2.le]
  field_simp

/-- **The derivative of the length and of the twist of the neck.** `T dR = φ'(r) dr + d(c' - c)`; the parameter `m` does not enter. -/
theorem hasFDerivAt_ifLog {q₀ : ℝ × W4} (hr : 0 < q₀.1) :
    ∃ D : (ℝ × W4) →L[ℝ] ℂ, HasFDerivAt (ifLog T q₀) D q₀ ∧ ∀ v, D v = ((T⁻¹ * (deriv Neck.expProfile q₀.1 * v.1 + (v.2.2.1 - v.2.1)) : ℝ) : ℂ) + (v.2.2.2.2 : ℂ) * Complex.I := by
  have h1 : HasFDerivAt (fun q : ℝ × W4 => Neck.expProfile q.1) (deriv Neck.expProfile q₀.1 • ContinuousLinearMap.fst ℝ ℝ W4) q₀ :=
    ((contDiffAt_expProfile hr.ne').differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt q₀ hasFDerivAt_fst
  let A : (ℝ × W4) →L[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) - ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ W4)
  let C : (ℝ × W4) →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).comp (ContinuousLinearMap.snd ℝ ℝ W4)
  have h2 : HasFDerivAt (fun q : ℝ × W4 => (Neck.expProfile q.1 + (q.2.2.1 - q.2.1)) / T - (Neck.expProfile q₀.1 + (q₀.2.2.1 - q₀.2.1)) / T) (T⁻¹ • (deriv Neck.expProfile q₀.1 • ContinuousLinearMap.fst ℝ ℝ W4 + A)) q₀ := by
    have h3 : HasFDerivAt (fun q : ℝ × W4 => T⁻¹ * (Neck.expProfile q.1 + A q)) (T⁻¹ • (deriv Neck.expProfile q₀.1 • ContinuousLinearMap.fst ℝ ℝ W4 + A)) q₀ := (h1.add A.hasFDerivAt).const_mul T⁻¹
    refine (h3.sub_const ((Neck.expProfile q₀.1 + (q₀.2.2.1 - q₀.2.1)) / T)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    change (Neck.expProfile q.1 + (q.2.2.1 - q.2.1)) / T - _ = T⁻¹ * (Neck.expProfile q.1 + (q.2.2.1 - q.2.1)) - _
    rw [div_eq_inv_mul (Neck.expProfile q.1 + (q.2.2.1 - q.2.1))]
  have h4 : HasFDerivAt (fun q : ℝ × W4 => q.2.2.2.2 - q₀.2.2.2.2) C q₀ := C.hasFDerivAt.sub_const _
  have h5 := (Complex.ofRealCLM.hasFDerivAt.comp q₀ h2).add ((Complex.ofRealCLM.hasFDerivAt.comp q₀ h4).mul_const Complex.I)
  refine ⟨_, h5, fun v => ?_⟩
  change ((T⁻¹ * (deriv Neck.expProfile q₀.1 * v.1 + (v.2.2.1 - v.2.1)) : ℝ) : ℂ) + Complex.I * ((v.2.2.2.2 : ℝ) : ℂ) = _
  rw [mul_comm Complex.I]

end Iface

/-! ## 3. The glued building -/

section Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

/-- The shift along the orbit at an interface pair: with the constants `(ċ, θ)` of the two floors, `θ` the coefficient of `∂_t` in the coordinate of each puncture, `k ϑ̇ = -(k θ' + k θ)`. The sign comes from the direction of `t` at the negative puncture of the upper floor. -/
theorem phaseDiff_eq (m : NPar B) (z : IfacePair B) (hk : covOf B z.1.2 = covOf B z.1.1) :
    (m.1 z).2.1 - (m.1 z).1 = (endConst m (.inr (.inl z))).1 - (endConst m (.inl z)).1 ∧ (m.1 z).2.2.2 = -(endConst m (.inr (.inl z))).2 - (endConst m (.inl z)).2 := by
  have h := covOf_ne_zero (B := B) z.1.1
  rw [endConst_lower, endConst_upper, hk]
  refine ⟨rfl, ?_⟩
  field_simp
  ring

variable (hB) in
/-- The parameters `(r, (c, c', m, ϑ))` of an interface pair. -/
def ifQ (z : IfacePair B) (x : (GSp δ hB N) 0) : ℝ × W4 := (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)

variable (hB) in
/-- They are linear in the parameter of the glued building. -/
def ifQL (z : IfacePair B) : (GSp δ hB N) 0 →L[ℝ] ℝ × W4 where
  toFun := ifQ hB z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply z).comp (continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))

variable (𝓕 : BuildingFamily B P F₀)

/-- The coordinates `(z, e)` of the domain of the glued building with the parameter `p`, relative to `p₀`, on the piece `c`. -/
def famLog (p₀ p : (𝓕.PSp N hB) 0) (c : I) : (𝓕.T.F c).Npar (𝓕.parO p₀ c) × (𝓕.T.F c).𝔡.E := parLog (𝓕.parO p₀ c) (𝓕.famPar p c)

variable {𝓕}

/-- **The derivative of the coordinates of the domain of the glued building.** At an interface pair `z` it is `(φ'(r) ṙ + ċ' - ċ)/T + i ϑ̇`, and the component in the parameters of the deformation is `v̇`. So it depends on the section only through the differences of the constants of the two floors. -/
theorem hasFDerivAt_famLog {p₀ : (𝓕.PSp N hB) 0} (hp : p₀.1 ∈ glueOpen hB) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hr : ∀ z, 0 < p₀.1.1 (ifaceIdx hB z)) (c : I) :
    ∃ D : (𝓕.PSp N hB) 0 →L[ℝ] (𝓕.T.F c).Npar (𝓕.parO p₀ c) × (𝓕.T.F c).𝔡.E, HasFDerivAt (fun p => famLog 𝓕 p₀ p c) D p₀ ∧ (∀ v, (D v).2 = v.2 c) ∧
      ∀ (z : IfacePair B) (e : (markedPieces B P c).X.nodes), Sym2.map (Sigma.mk c) e.1 = s(z.1.1, z.1.2) → ∀ v, (D v).1.1 e =
        (((perOf B z.1.1)⁻¹ * (deriv Neck.expProfile (p₀.1.1 (ifaceIdx hB z)) * v.1.1 (ifaceIdx hB z) + ((ifPar hB z v.1.2.2).2.1 - (ifPar hB z v.1.2.2).1)) : ℝ) : ℂ) + ((ifPar hB z v.1.2.2).2.2.2 : ℂ) * Complex.I := by
  have e0 : (𝓕.parO p₀ c).1 = 𝓕.famPar p₀ c := optO_val _ (hO c)
  have h1 : DifferentiableAt ℝ (fun p => 𝓕.famPar p c) p₀ := (𝓕.contDiffAt_famPar 0 (p := p₀) hp c).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (parLog (𝓕.parO p₀ c)) (𝓕.famPar p₀ c) := by rw [← e0]; exact (contDiffAt_parLog _).differentiableAt (by simp)
  have h3 := (h2.hasFDerivAt.comp p₀ h1.hasFDerivAt)
  refine ⟨_, h3, fun v => ?_, fun z e he v => ?_⟩
  · have a1 := ((ContinuousLinearMap.snd ℝ ((𝓕.T.F c).Npar (𝓕.parO p₀ c)) (𝓕.T.F c).𝔡.E).hasFDerivAt.comp p₀ h3)
    let W : (𝓕.PSp N hB) 0 →L[ℝ] (𝓕.T.F c).𝔡.E := (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (𝓕.S.G c).𝔡.E) c).comp (ContinuousLinearMap.snd ℝ ((GSp δ hB N) 0) 𝓕.DefPar)
    have a2 : HasFDerivAt (fun p : (𝓕.PSp N hB) 0 => W p - (𝓕.parO p₀ c).1.2) W p₀ := W.hasFDerivAt.sub_const _
    exact congrArg (fun T : (𝓕.PSp N hB) 0 →L[ℝ] (𝓕.T.F c).𝔡.E => T v) (a1.unique a2)
  · have k0 : (𝓕.parO p₀ c).1.1 e = parGl (perOf B z.1.1) (ifQ hB z p₀.1) := by rw [e0]; exact (congrArg (glPar p₀.1) he).trans (glPar_iface _ z)
    have hq : ifQ hB z p₀.1 ∈ parOpen (perOf B z.1.1) := hp.2.2 z
    have k1 : (𝓕.parO p₀ c).1.1 e ≠ 0 := by
      rw [k0]; exact fun h => (hr z).ne' ((orbitGluing_eq_zero_iff (r := (ifQ hB z p₀.1).1) hq.1 _).1 h)
    obtain ⟨D', d1, d2⟩ := hasFDerivAt_ifLog (T := perOf B z.1.1) (q₀ := ifQ hB z p₀.1) (hr z)
    let Λ : (𝓕.PSp N hB) 0 →L[ℝ] ℝ × W4 := (ifQL hB z).comp (ContinuousLinearMap.fst ℝ ((GSp δ hB N) 0) 𝓕.DefPar)
    have a2 : HasFDerivAt (fun p : (𝓕.PSp N hB) 0 => ifLog (perOf B z.1.1) (ifQ hB z p₀.1) (Λ p)) (D'.comp Λ) p₀ := HasFDerivAt.comp p₀ (g := ifLog (perOf B z.1.1) (ifQ hB z p₀.1)) (f := Λ) d1 Λ.hasFDerivAt
    have a3 : (fun p : (𝓕.PSp N hB) 0 => (famLog 𝓕 p₀ p c).1.1 e) =ᶠ[𝓝 p₀] fun p => ifLog (perOf B z.1.1) (ifQ hB z p₀.1) (Λ p) := by
      filter_upwards [Λ.continuous.continuousAt.eventually (parLog_iface (perOf_pos z.1.1) (hr z) hq)] with p hp'
      refine (parLog_fst _ k1).trans ?_
      rw [k0]
      exact (congrArg (logAt _) ((congrArg (glPar p.1) he).trans (glPar_iface _ z))).trans hp'
    let ev : (𝓕.T.F c).Npar (𝓕.parO p₀ c) × (𝓕.T.F c).𝔡.E →L[ℝ] ℂ := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (markedPieces B P c).X.nodes => ℂ) e).comp (((𝓕.T.F c).Npar (𝓕.parO p₀ c)).subtypeL.restrictScalars ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)
    have a1 := ev.hasFDerivAt.comp p₀ h3
    exact (congrArg (fun T : (𝓕.PSp N hB) 0 →L[ℝ] ℂ => T v) (a1.unique (a2.congr_of_eventuallyEq a3))).trans (d2 _)

end Building

end SFT.Orientation
