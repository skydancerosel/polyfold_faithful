import GWMemoir.P1NSmTo2
import GWMemoir.P1CornerEv

/-!
# The ghost-bubble chart and the smooth chart: the `Conf₃` component of the chart map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps) and Lemma 3.17 (p. 72), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.  The chart map
`τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2` sends `q = (a, η)` of the overlap to `(p, ξ)` with `p`
the triple of values of the object at its three marked points (`p1nst_tau_spec`).  This triple is
`p1nfEv s c η = (M_c(ex(u₀(zᵢ), η(zᵢ))))ᵢ`, `zᵢ` the marked points of the nodal domain, for
`a = 0` and for `a ≠ 0` (`p1nfObj_ev`).  Here it is shown to be sc-smooth on all of `O`.

* `p1nstEvAt y`: `x ↦ η_x(y)`, a continuous linear map on `E_{u₀}` (level `0`), for every point
  `y` of the nodal domain (the argument of `p1NEv`, which is the case `y = σ`);
  `p1nstEvAt_apply`.
* `p1nstEvLin s`: `q = (a, x) ↦ (η_x(zᵢ))ᵢ` on `ℂ ⊕ E_{u₀}`; `p1nstEvG s c`:
  `w ↦ (M_c(ex(u₀(zᵢ), wᵢ)))ᵢ`, `C^∞` into `(S²)³` (`contMDiff_p1nstEvG`); `p1nfEv` is their
  composite (`p1nfEv_eq_G`).
* **`p1nst_ev_isScSmooth`**: `q ↦ p1nfEv s c η_q` is sc-smooth from the M-polyfold `p1NPoly` of
  `O` into `(S²)³` (`p1cev_retract_comp`).
* **`p1nst_tau_fst`**: on the overlap the `Conf₃` component of `τ`, read in `(S²)³`, is this map;
  so it is the restriction of an sc-smooth map (`p1nst_tau_fst_isScSmooth`).
* **`p1nst_tau_xi_apply`**: on the overlap the section part of `τ` is, pointwise,
  `y ↦ ex_y⁻¹(M_p⁻¹ u_q M_{W(a)}(y))` (`ncM_exInv`); `p1nst_norm_hemi`: the normalized map sends
  each `y` into the open hemisphere centred at `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Evaluation of the sections of `E_{u₀}` at a point -/

section EvAt

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The evaluation at a point `y` of the nodal domain**, `x ↦ η_x(y)`, on `E_{u₀}`. -/
def p1nstEvAt (y : twoSpheres.S) : (p1NEuSc hA δ h0 hmono hD) 0 →L[ℝ] E2 where
  toFun x := p1NEta hA δ h0 hmono hD x y
  map_add' x x' := by
    have h := p1NEta_spec hA δ h0 hmono hD x
    have h' := p1NEta_spec hA δ h0 hmono hD x'
    rw [p1NEta_eq hA δ h0 hmono hD (x := x + x') (h.1.add h'.1) (h.2.2.1.add h'.2.2.1)]
    rfl
  map_smul' c x := by
    have h := p1NEta_spec hA δ h0 hmono hD x
    rw [p1NEta_eq hA δ h0 hmono hD (x := c • x) (h.1.smul c) (h.2.2.1.smul c)]
    rfl
  cont := by
    refine continuous_iff_seqContinuous.2 fun xs x hx => ?_
    have hv : Tendsto (fun n => (xs n).1) atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hx
    obtain ⟨η', hc', hr', hlim⟩ := exists_limit_section_nodal (p1NAtlas A hA)
      contMDiff_p1NFold.continuous hv
      (fun n => (p1NEta_spec hA δ h0 hmono hD (xs n)).1)
      (fun n => (p1NEta_spec hA δ h0 hmono hD (xs n)).2.2.1)
    have e := p1NEta_eq hA δ h0 hmono hD hc' hr'
    change Tendsto (fun n => p1NEta hA δ h0 hmono hD (xs n) y) atTop
      (𝓝 (p1NEta hA δ h0 hmono hD x y))
    rw [e]
    exact hlim _

lemma p1nstEvAt_apply (y : twoSpheres.S) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1nstEvAt hA δ h0 hmono hD y x = p1NEta hA δ h0 hmono hD x y := rfl

/-- **The linear part of the evaluation at the three marked points**:
`q = (a, x) ↦ (η_x(zᵢ))ᵢ`, `zᵢ` the marked points of the nodal domain `p1NDom0 s`. -/
def p1nstEvLin (s : Fin 3) :
    ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →L[ℝ] (Fin 3 → E2) :=
  ContinuousLinearMap.pi fun i =>
    (p1nstEvAt hA δ h0 hmono hD ((p1NDom0 s).marked i)).comp
      (ContinuousLinearMap.snd ℝ ℂ ((p1NEuSc hA δ h0 hmono hD) 0))

end EvAt

/-! ## 2. The values at the marked points -/

/-- **The values at the marked points of `M_c ∘ exp_{u₀}(w)`**:
`w ↦ (M_c(ex(u₀(zᵢ), wᵢ)))ᵢ`. -/
def p1nstEvG (s : Fin 3) (c : p1Conf3) (w : Fin 3 → E2) : Fin 3 → S2 :=
  fun i => p1Mob c (p1NLoc.ex ⟨p1NFold ((p1NDom0 s).marked i), w i⟩)

/-- **`p1nstEvG` is `C^∞`** from `(ℝ²)³` into `(S²)³`. -/
theorem contMDiff_p1nstEvG (s : Fin 3) (c : p1Conf3) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) (powModel E2 3) ∞ (p1nstEvG s c) := by
  refine p1ev_contMDiff_pi fun i => ?_
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) i).contDiff.contMDiff
  exact (contMDiff_p1Mob_left c).comp
    ((p1cev_contMDiff_ex (p1NFold ((p1NDom0 s).marked i))).comp hp)

section Ev

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **`p1nfEv` is the composite of the linear part and `p1nstEvG`.** -/
theorem p1nfEv_eq_G (s : Fin 3) (c : p1Conf3)
    (q : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :
    p1nfEv hA δ h0 hmono hD s c q.2 = p1nstEvG s c (p1nstEvLin hA δ h0 hmono hD s q) := rfl

variable (hA δ h0 hmono hD hG hσ hδ0 hβ) in
/-- **The evaluation at the three marked points is sc-smooth on `O`**: `q = (a, η) ↦
p1nfEv s c η` from the M-polyfold `p1NPoly` into `(S²)³`. -/
theorem p1nst_ev_isScSmooth (s : Fin 3) (c : p1Conf3) {r : ℝ} (hr : 0 < r) :
    (p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ hr).IsScSmoothMap (powMPolyfold E2 S2 3)
      fun z => (ULift.up (p1nfEv hA δ h0 hmono hD s c z.down.1.2) : ULift.{1} (Fin 3 → S2)) :=
  p1cev_retract_comp (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr) Homeomorph.ulift
    (p1nstEvLin hA δ h0 hmono hD s) (G := fun w => ULift.up (p1nstEvG s c w))
    (contMDiff_p1nstEvG s c)

end Ev

/-! ## 3. The `Conf₃` component of the chart map -/

section Tau

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **On the overlap, the `Conf₃` component of `τ`, read in `(S²)³`, is the evaluation at the
three marked points.** -/
theorem p1nst_tau_fst {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) :
    p1Pt (p1nstTau (ΦN) (Φs) q).1 = p1nfEv hA δ h0 hmono hD s c q.down.1.2 :=
  funext (p1nst_tau_spec s h hS h1 hN hr' hrR' h₂ hq).2.1

/-- **The `Conf₃` component of `τ` is the restriction to the overlap of an sc-smooth map** on
`O` into `(S²)³`. -/
theorem p1nst_tau_fst_isScSmooth :
    ∃ F : (ΦN).O → ULift.{1} (Fin 3 → S2), (ΦN).P.IsScSmoothMap (powMPolyfold E2 S2 3) F ∧
      ∀ q ∈ p1nstV (ΦN) (Φs), F q = ULift.up (p1Pt (p1nstTau (ΦN) (Φs) q).1) :=
  ⟨fun z => ULift.up (p1nfEv hA δ h0 hmono hD s c z.down.1.2),
    p1nst_ev_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ s c h.pos,
    fun q hq => by rw [p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hq]⟩

/-- **The section part of `τ`, pointwise**: on the overlap, the continuous section of
`ξ = τ(q).2` is `y ↦ ex_y⁻¹(M_p⁻¹ u_q M_{W(a)}(y))`, `ex_y⁻¹` the inverse of the radial local
addition on the open hemisphere at `y` (`ncM_exInv`). -/
theorem p1nst_tau_xi_apply {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) :
    ∃ ha0 : q.down.1.1 ≠ 0, ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1 y =
        ncM_exInv y (p1nstNorm c β s q.down ha0 (p1nstTau (ΦN) (Φs) q).1 y) := by
  obtain ⟨ha0, -, hex⟩ := p1nst_tau_spec s h hS h1 hN hr' hrR' h₂ hq
  exact ⟨ha0, fun y => (ncM_exInv_ex y _).symm.trans (congrArg (ncM_exInv y) (hex y))⟩

/-- **On the overlap the normalized map moves no point to the closed hemisphere opposite to
it**: `⟨y, M_p⁻¹ u_q M_{W(a)}(y)⟩ > 0` for every `y`, with `p` the `Conf₃` component of
`τ(q)`. -/
theorem p1nst_norm_hemi {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) :
    ∃ ha0 : q.down.1.1 ≠ 0, ∀ y : S2,
      p1nstNorm c β s q.down ha0 (p1nstTau (ΦN) (Φs) q).1 y ∈ ncM_hemi y := by
  obtain ⟨ha0, -, hex⟩ := p1nst_tau_spec s h hS h1 hN hr' hrR' h₂ hq
  exact ⟨ha0, fun y => hex y ▸ ncM_ex_mem_hemi y _⟩

end Tau

end GWMemoir
