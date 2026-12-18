import GWMemoir.P1NSmTo15

/-!
# The ghost-bubble chart and the smooth chart: the overlap is open, and the forward half

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`, with the cut-off
`β = stdCutoff` of the gluing.

## Off the overlap

At any point `x = (a, η)` with `0 < |a| < 1/2`, let `p(x)` be the triple of values at the marked
points (`p1nsConf`) and `Y_x(y) = M_{p(x)}⁻¹ M_c N(p1nsKE a Θ_a(y) A_x(y) Z_x(y))` the normalized
point (`p1nsYx`).  If the inputs `X` represent `A_x`, `ι Z_x`, the bump `ρ` is `1` at `λ(x)` and
`⟪y, Y_x(y)⟫ ≥ 2m` for all `y`, then the output blocks of the composition operator represent the
section `y ↦ ex_y⁻¹(Y_x(y))` (**`p1ns_SB_isRep`**, the computation of `p1ns_F_eq_xi` without the
overlap).

## The overlap is open

Near a point `q₀` of the overlap, `A_q` and `Z_q` are uniformly close to `A_{q₀}`, `Z_{q₀}`
(`p1ns_cst_sup_sub`, the inputs are continuous), and the inner product `⟪y, Y⟫` is uniformly
continuous on a neighbourhood of the compact set `{(a₀, p₀, y, A_{q₀}(y), Z_{q₀}(y))}`
(`IsCompact.uniformContinuousAt_of_continuousAt`).  Since `⟪y, Y_{q₀}(y)⟫ ≥ 2 p1nsMg` on the
overlap, `⟪y, Y_q(y)⟫ > p1nsMg` for `q` near `q₀`.  For such `q` the composition operator with
margin `m = p1nsMg / 2` gives the section `ξ' = ex⁻¹(Y_q)`, which vanishes at `e₀, e₁, e₂`; so it
lies in `H₀`, has norm `< r'` near `q₀`, and `ex(ξ') = M_p⁻¹ u_q M_{W(a)}`
(`p1nstNorm_eq_KE`): `q` lies in the overlap (`p1nst_mem_V_iff`).

* `p1nsYx`, `norm_p1nsKE_x`: the normalized point at `x`, and `|K| = 1`;
* **`p1ns_SB_isRep`**;
* `p1nst_U_marked`: the values of `u_x` at the marked points of `S_a`;
* **`p1nst_V_mem_nhds`**, **`isOpen_p1nstV`**: the overlap is open;
* **`p1nst_fwd`**: `τ` is sc-smooth on the overlap.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The section given by the normalized point -/

section Rep

variable {c : p1Conf3}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

variable (c hA δ h0 hmono hD) in
/-- **The normalized point at `x = (a, η)`**: `M_{p(x)}⁻¹ M_c N(p1nsKE a Θ_a(y) A_x(y) Z_x(y))`,
`p(x)` the triple of values at the marked points. -/
def p1nsYx (s : Fin 3) (x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) (y : S2) :
    S2 :=
  p1nsYS s c (x.1, p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s x), y,
    p1nsAq hA δ h0 hmono hD s x y, p1nsZq hA δ h0 hmono hD s x y)

/-- `|K| = 1` at the inputs `A_x`, `Z_x`. -/
lemma norm_p1nsKE_x (s : Fin 3) {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hΛ : x.1 ∈ t4kΛ) (y : S2) :
    ‖p1nsKE stdCutoff x.1 (p1nsThf s (x.1, y)) (p1nsAq hA δ h0 hmono hD s x y)
      (p1nsZq hA δ h0 hmono hD s x y)‖ = 1 := by
  rw [← p1nsTh_eq_f s hΛ]
  exact norm_p1nsKE isCutoff_stdCutoff hΛ _ (fun y hy => p1nsZeta_neck _ hy) (fun z => rfl) _
    (p1nsAf_far _)

lemma p1nsKE_x_ne_zero (s : Fin 3)
    {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (hΛ : x.1 ∈ t4kΛ) (y : S2) :
    p1nsKE stdCutoff x.1 (p1nsThf s (x.1, y)) (p1nsAq hA δ h0 hmono hD s x y)
      (p1nsZq hA δ h0 hmono hD s x y) ≠ 0 := by
  intro h0'
  have := norm_p1nsKE_x s hΛ y
  rw [h0', norm_zero] at this
  exact zero_ne_one this

/-- **`y ↦ Y_x(y)` is continuous.** -/
lemma p1ns_continuous_Yx (s : Fin 3)
    {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (hΛ : x.1 ∈ t4kΛ) :
    Continuous (p1nsYx c hA δ h0 hmono hD s x) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hf : Continuous fun y : S2 => ((x.1, p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s x), y,
      p1nsAq hA δ h0 hmono hD s x y, p1nsZq hA δ h0 hmono hD s x y) :
        ℂ × p1Conf3 × S2 × E3 × E2) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk
      ((p1ns_continuous_Aq hA δ h0 hmono hD s x).prodMk
        (p1ns_continuous_Zq hA δ h0 hmono hD s x hΛ))))
  exact ContinuousAt.comp (g := p1nsYS s c)
    (continuousAt_p1nsYS s c hΛ (p1nsKE_x_ne_zero s hΛ y)) hf.continuousAt

/-- **The output blocks represent `ex⁻¹(Y_x)`**: for `0 < |a| < 1/2`, inputs `X = (λ(x), v₁, v₂, ·)`
with `v₁ ~ A_x`, `v₂ ~ ι Z_x`, `ρ(λ(x)) = 1` and `⟪y, Y_x(y)⟫ ≥ 2m` for all `y`. -/
theorem p1ns_SB_isRep (s : Fin 3) (GB : GlueData (p1nsCst E3 As))
    {ρ : (Fin 8 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nsLamU s c)
    {m : ℝ} (hm : 0 < m) {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hΛ : x.1 ∈ t4kΛ) {X : (p1nsX 8 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 8 → ℝ) = p1nsLamL hA δ h0 hmono hD s x)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1nsAq hA δ h0 hmono hD s x) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As)
      (fun y => p1nsI23 (p1nsZq hA δ h0 hmono hD s x y)) X.2.2.1)
    (hρ1 : ρ (p1nsLamL hA δ h0 hmono hD s x) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ (y : E3) ((p1nsYx c hA δ h0 hmono hD s x y : S2) : E3)) :
    IsRep (fun y : sphere3.S => ncM_exInv y (p1nsYx c hA δ h0 hmono hD s x y))
      (p1nsSB GB δs h0s hmonos (p1nsCoefG s c As hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1nsCoefG s c As hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l,
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set Y := p1nsYx c hA δ h0 hmono hD s x
  change discCut p * p1nsG s c z ε ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (ncM_exInv y (Y y)))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nsLamOf P = p1nsLamL hA δ h0 hmono hD s x := by
    funext j
    change (X.1 : Fin 8 → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1nsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nsAOf P = p1nsAq hA δ h0 hmono hD s x y := by
    refine p1nsAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hZv : p1nsZOf P = p1nsZq hA δ h0 hmono hD s x y := by
    refine p1nsZOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h2p l, hchi, one_mul]
  have hdata : p1nsData s c z ε P = (x.1, p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s x),
      p1nsPl z ε p, p1nsAq hA δ h0 hmono hD s x y, p1nsZq hA δ h0 hmono hD s x y) := by
    unfold p1nsData
    rw [hlam, hpt, hAv, hZv, p1nsEnc_symm_lam]
  have hKn : ‖p1nsKEd s z (p1nsData s c z ε P)‖ ^ 2 = 1 := by
    rw [hdata]
    change ‖p1nsKE stdCutoff x.1 (p1nsThf s (x.1, y)) (p1nsAq hA δ h0 hmono hD s x y)
      (p1nsZq hA δ h0 hmono hD s x y)‖ ^ 2 = 1
    rw [norm_p1nsKE_x s hΛ y, one_pow]
  have hYf : p1nsYf stdCutoff s c z (p1nsData s c z ε P) = Y y := by
    rw [hdata]
    rfl
  have hhemi : Y y ∈ ncM_hemi y := by
    change 0 < inner ℝ (show S2 from y).1 ((Y y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hInd : 2 * m ≤ p1nsInd s c z (p1nsData s c z ε P) := by
    unfold p1nsInd
    rw [hYf, hdata]
    exact hmar y
  have hval : crd k (p1nsXiF stdCutoff s c z (p1nsData s c z ε P)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (ncM_exInv y (Y y))) := by
    have e := p1ns_tcc_exInv z (p1nsPl z ε p) hhemi
    unfold p1nsXiF
    rw [hYf, hdata]
    exact congrArg (crd k) e.symm
  unfold p1nsG p1nsGt
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep


/-! ## 2. The overlap is open -/

section Open

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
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

include h in
/-- **The values of `u_x` at the marked points of `S_a`**: `u_x(M_{W(a)}(eᵢ))` is the `i`-th value
`p1nfEv`. -/
lemma p1nst_U_marked (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) (i : Fin 3) :
    p1nstU c stdCutoff x (p1Mob (p1nstWx s x ha0) (pt i)) =
      p1nfEv hA δ h0 hmono hD s c x.1.2 i := by
  rw [p1Mob_eval, p1Pt_p1nstW]
  have e := p1nfObj_ev s h x i
  rw [p1nfObj_of_ne s h x ha0] at e
  exact e

/-- **The overlap is a neighbourhood of each of its points** (`β = stdCutoff`). -/
theorem p1nst_V_mem_nhds {q₀ : (ΦN).O} (hq₀ : q₀ ∈ p1nstV (ΦN) (Φs)) :
    p1nstV (ΦN) (Φs) ∈ 𝓝 q₀ := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  have ha0 := p1nst_V_ne_zero s h hS h1 hN hr' hrR' h₂ hq₀
  have ha₀ : q₀.down.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ q₀.down ha0
  obtain ⟨B, hBo, ha₀B, hBΛ, X, hXs, hXp⟩ :=
    p1ns_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s hmonos s ha₀
  set x₀ := q₀.down.1 with hx₀def
  set l₀ := p1nsLamL hA δ h0 hmono hD s x₀ with hl₀def
  set w₀ := p1nstEvLin hA δ h0 hmono hD s x₀ with hw₀def
  have hτ₀ : p1Pt (p1nstTau (ΦN) (Φs) q₀).1 = p1nstEvG s c w₀ :=
    (p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hq₀).trans (p1nfEv_eq_G s c x₀)
  have hw₀ : p1nsTri s c w₀ ∈ p1Conf3 := p1nsTri_mem s c hτ₀
  have hl₀ : l₀ ∈ p1nsLamU s c := by
    refine ⟨?_, ?_⟩
    · rw [hl₀def, p1nsEnc_symm_lam]; exact ha₀
    · rw [hl₀def, p1nsEnc_symm_lam]; exact hw₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1nsLamU s c) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : (Fin 8 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 8 → ℝ) → ℝ) ⊆ p1nsLamU s c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hM : 0 < p1nsMg As r' := p1nsMg_pos As hr'
  have hm' : 0 < p1nsMg As r' / 2 := by positivity
  set g := p1nsCoefG s c As hρ hρs hm'
  -- the `H₀` component on the base level
  set Ft : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
      (p1H0 hAs δs h0s hmonos) 0 := fun x =>
    p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_famDom (X := (p1NEuSc hA δ h0 hmono hD)) hBo
  have hFt : IsScSmooth (famDom (p1NEuSc hA δ h0 hmono hD) B) Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft (famDom (p1NEuSc hA δ h0 hmono hD) B) := (hFt 0).continuousOn_base
  have hXc : ContinuousOn X (famDom (p1NEuSc hA δ h0 hmono hD) B) := (hXs 0).continuousOn_base
  have hdo : IsOpen (famDom (p1NEuSc hA δ h0 hmono hD) B) := hBo.preimage continuous_fst
  have hx₀d : x₀ ∈ famDom (p1NEuSc hA δ h0 hmono hD) B := ha₀B
  have hπ : Continuous fun q : (ΦN).O =>
      (q.down.1 : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  -- the point `q₀`
  obtain ⟨hXl₀, hX1₀, hX2₀, -⟩ := hXp x₀ ha₀B
  have hρ1₀ : (ρb : (Fin 8 → ℝ) → ℝ) l₀ = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hFt₀ : Ft x₀ = p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q₀) := by
    change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x₀)) = _
    rw [p1ns_F_eq_xi s h hS h1 hN hr' hrR' h₂ GB hρ hρs hm' (by linarith) hq₀ hXl₀ hX1₀ hX2₀
      hρ1₀]
    exact p1H0Proj_of_mem hAs δs h0s hmonos _
  have hFt₀r : ‖Ft x₀‖ < r' := by rw [hFt₀]; exact p1ss_xi_lt _
  set p₀ := p1nsConf s c w₀ with hp₀def
  have hp₀ : p₀ = (p1nstTau (ΦN) (Φs) q₀).1 := p1nsConf_eq s c hτ₀
  -- the margin at `q₀`
  have hmar₀ : ∀ y : S2, 2 * p1nsMg As r' ≤ p1nsIP s c (x₀.1, p₀, y,
      p1nsAq hA δ h0 hmono hD s x₀ y, p1nsZq hA δ h0 hmono hD s x₀ y) := by
    intro y
    set ξ := p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q₀)
    set η := p1H0Sec hAs δs h0s hmonos ξ.1
    obtain ⟨hηc, hηr⟩ := p1H0Sec_spec hAs δs h0s hmonos ξ.1
    set η0 := p1NEta hA δ h0 hmono hD x₀.2
    obtain ⟨-, hxi⟩ := p1nst_tau_xi_eq_KE (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq₀
      (fun y hy => p1nsZeta_neck η0 hy) (fun z => rfl) (fun y hy => p1nsAf_far η0 hy)
    have hhemi := p1nst_KE_hemi (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq₀
      (fun y hy => p1nsZeta_neck η0 hy) (fun z => rfl) (fun y hy => p1nsAf_far η0 hy) y
    have hYn : p1nsYS s c (x₀.1, p₀, y, p1nsAq hA δ h0 hmono hD s x₀ y,
        p1nsZq hA δ h0 hmono hD s x₀ y) = p1MobInv (p1nstTau (ΦN) (Φs) q₀).1
          (p1Mob c (retr (p1nsKE stdCutoff x₀.1 (p1nsTh s x₀.1 y)
            (p1nsAf η0 (p1nsTh s x₀.1 y))
            (nodeSec_G stdCutoff x₀.1 (p1nsZeta p1nsChit η0) (p1nsTh s x₀.1 y))))) := by
      change p1MobInv p₀ (p1Mob c (retr (p1nsKE stdCutoff x₀.1 (p1nsThf s (x₀.1, y))
        (p1nsAq hA δ h0 hmono hD s x₀ y) (p1nsZq hA δ h0 hmono hD s x₀ y)))) = _
      rw [← hp₀, ← p1nsTh_eq_f s ha₀]
      rfl
    have hYex : ncM_ex ⟨y, η y⟩ = p1nsYS s c (x₀.1, p₀, y, p1nsAq hA δ h0 hmono hD s x₀ y,
        p1nsZq hA δ h0 hmono hD s x₀ y) := by
      have hxy := hxi y
      change η y = _ at hxy
      rw [hYn, hxy]
      exact ncM_ex_exInv hhemi
    have hinc : ‖incD y (η y)‖ ≤ p1IncK As * r' :=
      (p1_incD_sup_bound hηc hηr y).trans
        (mul_le_mul_of_nonneg_left (p1ss_xi_lt _).le (p1IncK_nonneg As))
    rw [two_p1nsMg]
    unfold p1nsIP
    rw [← hYex]
    exact p1ns_inner_ex_ge y (η y) hinc
  -- uniform continuity on the compact set of the data at `q₀`
  set f₀ : S2 → ℂ × p1Conf3 × S2 × E3 × E2 := fun y => (x₀.1, p₀, y,
      p1nsAq hA δ h0 hmono hD s x₀ y, p1nsZq hA δ h0 hmono hD s x₀ y) with hf₀def
  have hA₀c := p1ns_continuous_Aq hA δ h0 hmono hD s x₀
  have hZ₀c := p1ns_continuous_Zq hA δ h0 hmono hD s x₀ ha₀
  have hf₀ : Continuous f₀ :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk
      (hA₀c.prodMk hZ₀c)))
  have hK₀ : IsCompact (range f₀) := isCompact_range hf₀
  have hcK : ∀ k ∈ range f₀, ContinuousAt (p1nsIP s c) k := by
    rintro _ ⟨y, rfl⟩
    exact continuousAt_p1nsIP s c ha₀ (p1nsKE_x_ne_zero s ha₀ y)
  have hU := hK₀.uniformContinuousAt_of_continuousAt (p1nsIP s c) hcK
    (Metric.dist_mem_uniformity hM)
  obtain ⟨δu, hδu, hδ⟩ := Metric.mem_uniformity_dist.1 hU
  set C : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
  have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
  have hC : 0 < C := by positivity
  have hKC : ncLocK E3 ≤ C := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ C := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  -- the conditions near `q₀`
  have ev1 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, q.down.1 ∈ famDom (p1NEuSc hA δ h0 hmono hD) B :=
    hπ.continuousAt.preimage_mem_nhds (hdo.mem_nhds hx₀d)
  have ev2 : ∀ᶠ q : (ΦN).O in 𝓝 q₀,
      p1nsLamL hA δ h0 hmono hD s q.down.1 ∈ Metric.ball l₀ (R₁ / 4) :=
    ((p1nsLamL hA δ h0 hmono hD s).continuous.comp hπ).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds l₀ (by positivity))
  have ev3 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, ‖Ft q.down.1‖ < r' := by
    have hc : ContinuousAt (fun q : (ΦN).O => Ft q.down.1) q₀ :=
      ContinuousAt.comp (g := Ft) (hFtc.continuousAt (hdo.mem_nhds hx₀d)) hπ.continuousAt
    exact hc.norm.eventually_lt continuousAt_const hFt₀r
  have ev4 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, q.down.1.1 ∈ Metric.ball x₀.1 δu :=
    (continuous_fst.comp hπ).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev5 : ∀ᶠ q : (ΦN).O in 𝓝 q₀,
      p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s q.down.1) ∈ Metric.ball p₀ δu := by
    have hc : ContinuousAt (fun q : (ΦN).O =>
        p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s q.down.1)) q₀ :=
      ContinuousAt.comp (g := p1nsConf s c) (contMDiffAt_p1nsConf s c hw₀).continuousAt
        ((p1nstEvLin hA δ h0 hmono hD s).continuous.comp hπ).continuousAt
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev6 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, X q.down.1 ∈ Metric.ball (X x₀) (δu / C) := by
    have hc : ContinuousAt (fun q : (ΦN).O => X q.down.1) q₀ :=
      ContinuousAt.comp (g := X) (hXc.continuousAt (hdo.mem_nhds hx₀d)) hπ.continuousAt
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6] with q hq1 hq2 hq3 hq4 hq5 hq6
  -- the point `q`
  set x := q.down.1 with hxdef
  have hΛ : x.1 ∈ t4kΛ := hBΛ hq1
  have hqa0 : q.down.1.1 ≠ 0 := hΛ.1
  obtain ⟨hXl, hX1, hX2, -⟩ := hXp x hq1
  have hρ1 : (ρb : (Fin 8 → ℝ) → ℝ) (p1nsLamL hA δ h0 hmono hD s x) = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hq2).le)
  have hlU : p1nsLamL hA δ h0 hmono hD s x ∈ p1nsLamU s c :=
    hR₁s (Metric.mem_ball.2 (by have := Metric.mem_ball.1 hq2; linarith))
  have htri : p1nsTri s c (p1nstEvLin hA δ h0 hmono hD s x) ∈ p1Conf3 := by
    have := hlU.2
    rwa [p1nsEnc_symm_lam] at this
  set p := p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s x) with hpdef
  -- uniform closeness of the inputs
  have hΔ : ‖X x₀ - X x‖ < δu / C := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.1 hq6
  have hAc := p1ns_continuous_Aq hA δ h0 hmono hD s x
  have hZc := p1ns_continuous_Zq hA δ h0 hmono hD s x hΛ
  have hCΔ : C * ‖X x₀ - X x‖ < δu := by
    rw [lt_div_iff₀ hC] at hΔ
    linarith
  have hAcl : ∀ y : S2, ‖p1nsAq hA δ h0 hmono hD s x₀ y - p1nsAq hA δ h0 hmono hD s x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y
    have e2 : ‖(X x₀).2.1 - (X x).2.1‖ ≤ ‖X x₀ - X x‖ :=
      (norm_fst_le (X x₀ - X x).2).trans (norm_snd_le (X x₀ - X x))
    calc _ ≤ ncLocK E3 * ‖(X x₀).2.1 - (X x).2.1‖ := e1
      _ ≤ C * ‖X x₀ - X x‖ :=
          mul_le_mul hKC e2 (norm_nonneg _) hC.le
      _ < δu := hCΔ
  have hZcl : ∀ y : S2, ‖p1nsZq hA δ h0 hmono hD s x₀ y - p1nsZq hA δ h0 hmono hD s x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₀c) (p1nsI23.continuous.comp hZc)
      hX2₀ hX2 y
    have e2 : ‖(X x₀).2.2.1 - (X x).2.2.1‖ ≤ ‖X x₀ - X x‖ :=
      ((norm_fst_le (X x₀ - X x).2.2).trans (norm_snd_le (X x₀ - X x).2)).trans
        (norm_snd_le (X x₀ - X x))
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1nsZq hA δ h0 hmono hD s x₀ y) -
          p1nsI23 (p1nsZq hA δ h0 hmono hD s x y)‖ := p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X x₀).2.2.1 - (X x).2.2.1‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X x₀ - X x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X x₀ - X x‖ := by ring
      _ ≤ C * ‖X x₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δu := hCΔ
  -- the margin at `q`
  have hmar : ∀ y : S2, 2 * (p1nsMg As r' / 2) ≤
      inner ℝ (y : E3) ((p1nsYx c hA δ h0 hmono hD s x y : S2) : E3) := by
    intro y
    have hdist : dist (f₀ y) (x.1, p, y, p1nsAq hA δ h0 hmono hD s x y,
        p1nsZq hA δ h0 hmono hD s x y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_)))
      · rw [dist_comm]; exact Metric.mem_ball.1 hq4
      · rw [dist_comm]; exact Metric.mem_ball.1 hq5
      · change dist y y < δu
        rw [dist_self]; exact hδu
      · change dist (p1nsAq hA δ h0 hmono hD s x₀ y) (p1nsAq hA δ h0 hmono hD s x y) < δu
        rw [dist_eq_norm]; exact hAcl y
      · change dist (p1nsZq hA δ h0 hmono hD s x₀ y) (p1nsZq hA δ h0 hmono hD s x y) < δu
        rw [dist_eq_norm]; exact hZcl y
    have hu := hδ hdist (mem_range_self y)
    have h0y := hmar₀ y
    change dist (p1nsIP s c (f₀ y)) (p1nsIP s c (x.1, p, y, p1nsAq hA δ h0 hmono hD s x y,
        p1nsZq hA δ h0 hmono hD s x y)) < p1nsMg As r' at hu
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    change 2 * (p1nsMg As r' / 2) ≤ p1nsIP s c (x.1, p, y, p1nsAq hA δ h0 hmono hD s x y,
        p1nsZq hA δ h0 hmono hD s x y)
    change 2 * p1nsMg As r' ≤ p1nsIP s c (f₀ y) at h0y
    linarith
  have hhemi : ∀ y : S2, p1nsYx c hA δ h0 hmono hD s x y ∈ ncM_hemi y := fun y =>
    lt_of_lt_of_le (by positivity) (hmar y)
  -- the section `ξ' = ex⁻¹(Y_q)`
  have hrep := p1ns_SB_isRep s GB hρ hρs hm' hΛ hXl hX1 hX2 hρ1 hmar
  have hξc := p1ns_isContSection_exInv (p1ns_continuous_Yx (c := c) s hΛ) hhemi
  have hsec : p1nsSB GB δs h0s hmonos g 0 (X x) ∈ sectionSpace As δs h0s hmonos :=
    Submodule.le_topologicalClosure _ ⟨_, hξc, fun a b hab => by
      rw [show sphere3.nodes = ∅ from rfl] at hab; exact hab.elim, hrep⟩
  have hF1 := p1nsF_coe_of_mem hAs GB δs h0s hmonos g hsec
  have hrepF : IsRep (fun y : sphere3.S => ncM_exInv y (p1nsYx c hA δ h0 hmono hD s x y))
      (p1nsF hAs GB δs h0s hmonos g (X x)).1 := by
    rw [hF1]; exact hrep
  -- `Y_q` is the normalized map
  have hYN : ∀ y : S2, p1nsYx c hA δ h0 hmono hD s x y =
      p1nstNorm c stdCutoff s q.down hqa0 p y := by
    intro y
    rw [p1nstNorm_eq_KE (hβ := hβ) s q.down hqa0 p (fun y hy => p1nsZeta_neck _ hy)
      (fun z => rfl) (fun y hy => p1nsAf_far _ hy) y]
    change p1nsYS s c (x.1, p, y, p1nsAq hA δ h0 hmono hD s x y,
      p1nsZq hA δ h0 hmono hD s x y) = _
    unfold p1nsYS
    rw [← p1nsTh_eq_f s hΛ]
    rfl
  -- the triple of values
  have hev : ∀ i, p1Pt p i = p1nfEv hA δ h0 hmono hD s c q.down.1.2 i := by
    have hv : ((p : p1Conf3) : S2 × S2 × S2) = p1nsTri s c (p1nstEvLin hA δ h0 hmono hD s x) :=
      p1nsConf_val s c htri
    intro i
    rw [p1nfEv_eq_G]
    fin_cases i
    · change ((p : p1Conf3) : S2 × S2 × S2).1 = _
      rw [hv]; rfl
    · change ((p : p1Conf3) : S2 × S2 × S2).2.1 = _
      rw [hv]; rfl
    · change ((p : p1Conf3) : S2 × S2 × S2).2.2 = _
      rw [hv]; rfl
  -- `ξ'` vanishes at the marked points
  have hvan : ∀ i, ncM_exInv (pt i) (p1nsYx c hA δ h0 hmono hD s x (pt i)) = 0 := by
    intro i
    rw [hYN, p1nstNorm, p1nst_U_marked s h q.down hqa0 i, ← hev i, p1MobInv_eval,
      ncM_exInv_self]
  have hmemH0 : p1nsF hAs GB δs h0s hmonos g (X x) ∈ p1H0Sub hAs δs h0s hmonos :=
    (mem_p1H0Sub_iff hAs δs h0s hmonos hξc hrepF).2 hvan
  have hFtx : Ft x = ⟨_, hmemH0⟩ := p1H0Proj_of_mem hAs δs h0s hmonos ⟨_, hmemH0⟩
  have hsecx : p1H0Sec hAs δs h0s hmonos (Ft x).1 =
      fun y : sphere3.S => ncM_exInv y (p1nsYx c hA δ h0 hmono hD s x y) := by
    rw [hFtx]
    exact p1H0Sec_eq hAs δs h0s hmonos hξc hrepF
  refine (p1nst_mem_V_iff s h hS h1 hN hr' hrR' h₂ q).2 ⟨hqa0, p, Ft x, hq3, hev, fun y => ?_⟩
  rw [hsecx, ← hYN y]
  exact ncM_ex_exInv (hhemi y)

/-- **The overlap of `N_s` and the smooth chart is open** (`β = stdCutoff`). -/
theorem isOpen_p1nstV : IsOpen (p1nstV (ΦN) (Φs)) :=
  isOpen_iff_mem_nhds.2 fun _ hq => p1nst_V_mem_nhds s h hS h1 hN hr' hrR' h₂ hq

/-- **The forward half of the transition** (`β = stdCutoff`): the chart map `τ : N_s → Ψ_sm` is
sc-smooth on the overlap. -/
theorem p1nst_fwd :
    (ΦN).P.IsScSmoothOn (Φs).P (p1nstTau (ΦN) (Φs)) (p1nstV (ΦN) (Φs)) :=
  p1nst_fwd_of_isOpen s h hS h1 hN hr' hrR' h₂ (isOpen_p1nstV s h hS h1 hN hr' hrR' h₂)

end Open

end GWMemoir
