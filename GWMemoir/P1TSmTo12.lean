import GWMemoir.P1TSmTo11

/-!
# The charts at `D₁₂₃` and the smooth chart: the overlap is open, and the forward half

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`, with the cut-off
`β = stdCutoff` of the gluing.

## The overlap is open

Near a point `q₀` of the overlap, `A_q` and `Z_q` are uniformly close to `A_{q₀}`, `Z_{q₀}`
(`p1ns_cst_sup_sub`, the inputs are continuous), and the inner product `⟪y, Y⟫` is uniformly
continuous on a neighbourhood of the compact set `{(a₀, κ₀, p₀, y, A_{q₀}(y), Z_{q₀}(y))}`.  Since
`⟪y, Y_{q₀}(y)⟫ ≥ 2 p1nsMg` on the overlap (`p1ts_mar_tau`), `⟪y, Y_q(y)⟫ > p1nsMg` for `q` near
`q₀`.  For such `q` the composition operator with margin `m = p1nsMg / 2` gives the section
`ξ' = ex⁻¹(Y_q)`, which vanishes at `e₀, e₁, e₂` (`p1tst_U_marked`); so it lies in `H₀`, has norm
`< r'` near `q₀`, and `ex(ξ') = M_p⁻¹ u_q M_{W_T}` (`p1tstNorm_eq_KE`): `q` lies in the overlap
(`p1tst_mem_V_iff`).

* **`p1tst_V_mem_nhds`**, **`isOpen_p1tstV`**: the overlap of `T` and `Ψ_sm` is open;
* **`p1tst_fwd`**: `τ` is sc-smooth on the overlap;
* **`p1tst_localTrans_of_inv`**: the chart map and the local transition properties of
  `(T, Ψ_sm)` and `(Ψ_sm, T)` follow from the inverse half `P1TSmInvLoc` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Open

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hβ : IsCutoff stdCutoff}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The margin on the overlap**: `⟪y, Y_q(y)⟫ ≥ 2 p1nsMg` for `q ∈ V`. -/
theorem p1ts_mar_tau {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) (y : S2) :
    2 * p1nsMg As r' ≤ inner ℝ (y : E3) ((p1tsYz C hle l κ₀ c q.down.1 y : S2) : E3) := by
  obtain ⟨-, hY⟩ := p1ts_Yz_tau hr' hrR' h₂ (c := c) hq
  set ξ := p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q) with hξdef
  set η := p1H0Sec hAs δs h0s hmonos ξ.1 with hηdef
  obtain ⟨hηc, hηr⟩ := p1H0Sec_spec hAs δs h0s hmonos ξ.1
  have hYex : ncM_ex ⟨y, η y⟩ = p1tsYz C hle l κ₀ c q.down.1 y := by
    rw [(hY y).1]
    exact ncM_ex_exInv (hY y).2
  have hinc : ‖incD y (η y)‖ ≤ p1IncK As * r' :=
    (p1_incD_sup_bound hηc hηr y).trans
      (mul_le_mul_of_nonneg_left (p1ss_xi_lt _).le (p1IncK_nonneg As))
  have h2 := p1ns_inner_ex_ge y (η y) hinc
  rw [hYex, ← two_p1nsMg] at h2
  exact h2

/-- **The overlap is a neighbourhood of each of its points** (`β = stdCutoff`). -/
theorem p1tst_V_mem_nhds {q₀ : (ΦT).O} (hq₀ : q₀ ∈ p1nstV ΦT Φs) :
    p1nstV ΦT Φs ∈ 𝓝 q₀ := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨ha₀, -⟩ := p1ts_Yz_tau hr' hrR' h₂ (c := c) hq₀
  have hκ₁ : P1TripLam l (κ₀ + q₀.down.1.1.1) := p1tstK_lam q₀
  set U₀ := ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) ρ {x | ‖x‖ < r} with hU₀def
  have hU₀ : IsOpen U₀ := isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  obtain ⟨B, hBo, h₀B, hBΛ, X, hXs, hXp⟩ :=
    p1ts_exists_inputs C hle h1 As δs h0s hmonos l hΛo hΛ κ₀ hU₀ ha₀ hκ₁
  set z₀ := q₀.down.1 with hz₀def
  set l₀ := p1tsLam C l κ₀ z₀ with hl₀def
  set w₀ := p1tstMk C l κ₀ z₀ with hw₀def
  have hτ₀ : p1Pt (p1nstTau ΦT Φs q₀).1 = p1tstG c w₀ :=
    (p1tst_tau_fst hr' hrR' h₂ hq₀).trans (p1tst_ev_eq C hle l κ₀ c z₀)
  have hw₀ : p1tsTri c w₀ ∈ p1Conf3 := p1tsTri_mem c hτ₀
  have hl₀ : l₀ ∈ p1tsLamU l κ₀ c := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hl₀def, p1tsEnc_symm_lam]; exact ha₀
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hκ₁
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hw₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1tsLamU l κ₀ c) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1tsLamU l κ₀ c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hM : 0 < p1nsMg As r' := p1nsMg_pos As hr'
  have hm' : 0 < p1nsMg As r' / 2 := by positivity
  set g := p1tsCoefG l κ₀ c As hρb hρs hm'
  -- the `H₀` component on the base level
  set DX := p1tsXDom C Λ₀ κ₀ U₀ B with hDXdef
  set Ft : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 → (p1H0 hAs δs h0s hmonos) 0 :=
    fun x => p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hdo : IsOpen DX := isOpen_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hFt : IsScSmooth DX Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft DX := (hFt 0).continuousOn_base
  have hXc : ContinuousOn X DX := (hXs 0).continuousOn_base
  have hDXsub : DX ⊆ p1trcDom Λ₀ κ₀ U₀ := inter_subset_left
  have hlc := (continuousOn_p1tsLam C l hΛo hΛ κ₀ hU₀).mono hDXsub
  have hmc := (continuousOn_p1tstMk C l hΛo hΛ κ₀ hU₀).mono hDXsub
  have hz₀D : z₀ ∈ DX := ⟨p1t1O_sub_cr C hβ le_rfl le_rfl q₀.down.2, h₀B⟩
  have hπ : Continuous fun q : (ΦT).O =>
      (q.down.1 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  -- the point `q₀`
  obtain ⟨hXl₀, hX1₀, hX2₀, -⟩ := hXp z₀ hz₀D
  have hρ1₀ : (ρb : (Fin 10 → ℝ) → ℝ) l₀ = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hFt₀ : Ft z₀ = p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q₀) := by
    change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X z₀)) = _
    rw [p1ts_F_eq_xi hr' hrR' h₂ GB hρb hρs hm' (by linarith) hq₀ hXl₀ hX1₀ hX2₀ hρ1₀]
    exact p1H0Proj_of_mem hAs δs h0s hmonos _
  have hFt₀r : ‖Ft z₀‖ < r' := by rw [hFt₀]; exact p1ss_xi_lt _
  set a₀ := z₀.1.2 p1nbJ with ha₀def
  set κ₁ := κ₀ + z₀.1.1 with hκ₁def
  set p₀ := p1tsConf c w₀ with hp₀def
  -- uniform continuity on the compact set of the data at `q₀`
  set f₀ : S2 → ℂ × ℂ × p1Conf3 × S2 × E3 × E2 := fun y => (a₀, κ₁, p₀, y,
      p1tsAz C hle l κ₀ z₀ y, p1tsZz C hle l κ₀ z₀ y) with hf₀def
  have hA₀c := p1ts_continuous_Az C hle l κ₀ z₀
  have hZ₀c := p1ts_continuous_Zz C hle l κ₀ z₀ ha₀
  have hf₀ : Continuous f₀ :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.prodMk (hA₀c.prodMk hZ₀c))))
  have hmar₀ : ∀ y : S2, 2 * p1nsMg As r' ≤ p1tsIP l c (f₀ y) := fun y =>
    p1ts_mar_tau hr' hrR' h₂ hq₀ y
  have hK₀ : IsCompact (range f₀) := isCompact_range hf₀
  have hcK : ∀ k ∈ range f₀, ContinuousAt (p1tsIP l c) k := by
    rintro _ ⟨y, rfl⟩
    exact continuousAt_p1tsIP l c ha₀ hκ₁ (p1tsKE_z_ne_zero C hle l κ₀ ha₀ y)
  have hU := hK₀.uniformContinuousAt_of_continuousAt (p1tsIP l c) hcK
    (Metric.dist_mem_uniformity hM)
  obtain ⟨δu, hδu, hδ⟩ := Metric.mem_uniformity_dist.1 hU
  set Cc : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
  have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
  have hC : 0 < Cc := by positivity
  have hKC : ncLocK E3 ≤ Cc := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ Cc := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  -- the conditions near `q₀`
  have hca : ContinuousAt (fun q : (ΦT).O => (p1tsPar C q.down.1)) q₀ :=
    ((p1tsPar C).continuous.comp hπ).continuousAt
  have ev1 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, q.down.1 ∈ DX :=
    hπ.continuousAt.preimage_mem_nhds (hdo.mem_nhds hz₀D)
  have ev2 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, p1tsLam C l κ₀ q.down.1 ∈ Metric.ball l₀ (R₁ / 4) := by
    have hc : ContinuousAt (fun q : (ΦT).O => p1tsLam C l κ₀ q.down.1) q₀ :=
      ContinuousAt.comp (g := p1tsLam C l κ₀) (hlc.continuousAt (hdo.mem_nhds hz₀D))
        hπ.continuousAt
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds l₀ (by positivity))
  have ev3 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, ‖Ft q.down.1‖ < r' := by
    have hc : ContinuousAt (fun q : (ΦT).O => Ft q.down.1) q₀ :=
      ContinuousAt.comp (g := Ft) (hFtc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
    exact hc.norm.eventually_lt continuousAt_const hFt₀r
  have ev4 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, q.down.1.1.2 p1nbJ ∈ Metric.ball a₀ δu := by
    have hc : ContinuousAt (fun q : (ΦT).O => q.down.1.1.2 p1nbJ) q₀ :=
      continuous_fst.continuousAt.comp hca
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev4' : ∀ᶠ q : (ΦT).O in 𝓝 q₀, κ₀ + q.down.1.1.1 ∈ Metric.ball κ₁ δu := by
    have hc : ContinuousAt (fun q : (ΦT).O => κ₀ + q.down.1.1.1) q₀ :=
      continuousAt_const.add (continuous_snd.continuousAt.comp hca)
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev5 : ∀ᶠ q : (ΦT).O in 𝓝 q₀,
      p1tsConf c (p1tstMk C l κ₀ q.down.1) ∈ Metric.ball p₀ δu := by
    have hc0 : ContinuousAt (fun q : (ΦT).O => p1tstMk C l κ₀ q.down.1) q₀ :=
      ContinuousAt.comp (g := p1tstMk C l κ₀) (hmc.continuousAt (hdo.mem_nhds hz₀D))
        hπ.continuousAt
    have hc : ContinuousAt (fun q : (ΦT).O => p1tsConf c (p1tstMk C l κ₀ q.down.1)) q₀ :=
      ContinuousAt.comp (g := p1tsConf c) (contMDiffAt_p1tsConf c hw₀).continuousAt hc0
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev6 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, X q.down.1 ∈ Metric.ball (X z₀) (δu / Cc) := by
    have hc : ContinuousAt (fun q : (ΦT).O => X q.down.1) q₀ :=
      ContinuousAt.comp (g := X) (hXc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [ev1, ev2, ev3, ev4, ev4', ev5, ev6] with q hq1 hq2 hq3 hq4 hq4' hq5 hq6
  -- the point `q`
  set x := q.down.1 with hxdef
  have hB : (x.1.2 p1nbJ, κ₀ + x.1.1) ∈ t4kΛ ×ˢ {κ | P1TripLam l κ} := hBΛ hq1.2
  have hΛ' : x.1.2 p1nbJ ∈ t4kΛ := hB.1
  have hκ' : P1TripLam l (κ₀ + x.1.1) := hB.2
  have hqa0 : (p1tstX q).1.1 ≠ 0 := hΛ'.1
  obtain ⟨hXl, hX1, hX2, -⟩ := hXp x hq1
  have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1tsLam C l κ₀ x) = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hq2).le)
  have hlU : p1tsLam C l κ₀ x ∈ p1tsLamU l κ₀ c :=
    hR₁s (Metric.mem_ball.2 (by have := Metric.mem_ball.1 hq2; linarith))
  have htri : p1tsTri c (p1tstMk C l κ₀ x) ∈ p1Conf3 := by
    have := hlU.2.2
    rwa [p1tsEnc_symm_lam] at this
  set p := p1tsConf c (p1tstMk C l κ₀ x) with hpdef
  -- uniform closeness of the inputs
  have hΔ : ‖X z₀ - X x‖ < δu / Cc := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.1 hq6
  have hAc := p1ts_continuous_Az C hle l κ₀ x
  have hZc := p1ts_continuous_Zz C hle l κ₀ x hΛ'
  have hCΔ : Cc * ‖X z₀ - X x‖ < δu := by
    rw [lt_div_iff₀ hC] at hΔ
    linarith
  have hAcl : ∀ y : S2, ‖p1tsAz C hle l κ₀ z₀ y - p1tsAz C hle l κ₀ x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y
    have e2 : ‖(X z₀).2.1 - (X x).2.1‖ ≤ ‖X z₀ - X x‖ :=
      (norm_fst_le (X z₀ - X x).2).trans (norm_snd_le (X z₀ - X x))
    calc _ ≤ ncLocK E3 * ‖(X z₀).2.1 - (X x).2.1‖ := e1
      _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul hKC e2 (norm_nonneg _) hC.le
      _ < δu := hCΔ
  have hZcl : ∀ y : S2, ‖p1tsZz C hle l κ₀ z₀ y - p1tsZz C hle l κ₀ x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₀c) (p1nsI23.continuous.comp hZc)
      hX2₀ hX2 y
    have e2 : ‖(X z₀).2.2.1 - (X x).2.2.1‖ ≤ ‖X z₀ - X x‖ :=
      ((norm_fst_le (X z₀ - X x).2.2).trans (norm_snd_le (X z₀ - X x).2)).trans
        (norm_snd_le (X z₀ - X x))
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1tsZz C hle l κ₀ z₀ y) -
          p1nsI23 (p1tsZz C hle l κ₀ x y)‖ := p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X z₀).2.2.1 - (X x).2.2.1‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X z₀ - X x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X z₀ - X x‖ := by ring
      _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δu := hCΔ
  -- the margin at `q`
  have hmar : ∀ y : S2, 2 * (p1nsMg As r' / 2) ≤
      inner ℝ (y : E3) ((p1tsYz C hle l κ₀ c x y : S2) : E3) := by
    intro y
    have hdist : dist (f₀ y) (x.1.2 p1nbJ, κ₀ + x.1.1, p, y, p1tsAz C hle l κ₀ x y,
        p1tsZz C hle l κ₀ x y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))))
      · rw [dist_comm]; exact Metric.mem_ball.1 hq4
      · rw [dist_comm]; exact Metric.mem_ball.1 hq4'
      · rw [dist_comm]; exact Metric.mem_ball.1 hq5
      · change dist y y < δu
        rw [dist_self]; exact hδu
      · change dist (p1tsAz C hle l κ₀ z₀ y) (p1tsAz C hle l κ₀ x y) < δu
        rw [dist_eq_norm]; exact hAcl y
      · change dist (p1tsZz C hle l κ₀ z₀ y) (p1tsZz C hle l κ₀ x y) < δu
        rw [dist_eq_norm]; exact hZcl y
    have hu := hδ hdist (mem_range_self y)
    have h0y := hmar₀ y
    change dist (p1tsIP l c (f₀ y)) (p1tsIP l c (x.1.2 p1nbJ, κ₀ + x.1.1, p, y,
        p1tsAz C hle l κ₀ x y, p1tsZz C hle l κ₀ x y)) < p1nsMg As r' at hu
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    change 2 * (p1nsMg As r' / 2) ≤ p1tsIP l c (x.1.2 p1nbJ, κ₀ + x.1.1, p, y,
        p1tsAz C hle l κ₀ x y, p1tsZz C hle l κ₀ x y)
    linarith
  have hhemi : ∀ y : S2, p1tsYz C hle l κ₀ c x y ∈ ncM_hemi y := fun y =>
    lt_of_lt_of_le (by positivity) (hmar y)
  -- the section `ξ' = ex⁻¹(Y_q)`
  have hrep := p1ts_SB_isRep C hle l κ₀ c GB hρb hρs hm' hΛ' hXl hX1 hX2 hρ1 hmar
  have hξc := p1ns_isContSection_exInv (p1ts_continuous_Yz C hle l κ₀ c hΛ' hκ') hhemi
  have hsec : p1nsSB GB δs h0s hmonos g 0 (X x) ∈ sectionSpace As δs h0s hmonos :=
    Submodule.le_topologicalClosure _ ⟨_, hξc, fun a b hab => by
      rw [show sphere3.nodes = ∅ from rfl] at hab; exact hab.elim, hrep⟩
  have hF1 := p1nsF_coe_of_mem hAs GB δs h0s hmonos g hsec
  have hrepF : IsRep (fun y : sphere3.S => ncM_exInv y (p1tsYz C hle l κ₀ c x y))
      (p1nsF hAs GB δs h0s hmonos g (X x)).1 := by
    rw [hF1]; exact hrep
  -- `Y_q` is the normalized map
  have hYN : ∀ y : S2, p1tsYz C hle l κ₀ c x y =
      p1tstNorm c stdCutoff (p1tstK_lam q) (p1tstX q) hqa0 p y := by
    intro y
    rw [p1tstNorm_eq_KE q hqa0 p (fun y hy => p1nsZeta_neck _ hy) (fun z => rfl)
      (fun y hy => p1nsAf_far _ hy) y]
    unfold p1tsYz p1tsYS
    rw [← p1tsTh_eq_f l hΛ']
    rfl
  -- the triple of values
  have hev : ∀ i, p1Pt p i = p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l
      (p1tstK q) c (p1tstX q).1.2 i := fun i =>
    congrFun ((p1Pt_p1tsConf c htri).trans (p1tst_ev_eq C hle l κ₀ c x).symm) i
  -- `ξ'` vanishes at the marked points
  have hvan : ∀ i, ncM_exInv (pt i) (p1tsYz C hle l κ₀ c x (pt i)) = 0 := by
    intro i
    rw [hYN, p1tstNorm, p1tst_U_marked (p1tstK_lam q) hR (p1tstX q) hqa0 i, ← hev i,
      p1MobInv_eval, ncM_exInv_self]
  have hmemH0 : p1nsF hAs GB δs h0s hmonos g (X x) ∈ p1H0Sub hAs δs h0s hmonos :=
    (mem_p1H0Sub_iff hAs δs h0s hmonos hξc hrepF).2 hvan
  have hFtx : Ft x = ⟨_, hmemH0⟩ := p1H0Proj_of_mem hAs δs h0s hmonos ⟨_, hmemH0⟩
  have hsecx : p1H0Sec hAs δs h0s hmonos (Ft x).1 =
      fun y : sphere3.S => ncM_exInv y (p1tsYz C hle l κ₀ c x y) := by
    rw [hFtx]
    exact p1H0Sec_eq hAs δs h0s hmonos hξc hrepF
  refine (p1tst_mem_V_iff hr' hrR' h₂ q).2 ⟨hqa0, p, Ft x, hq3, hev, fun y => ?_⟩
  rw [hsecx, ← hYN y]
  exact ncM_ex_exInv (hhemi y)

/-- **The overlap of `T` and the smooth chart is open** (`β = stdCutoff`). -/
theorem isOpen_p1tstV : IsOpen (p1nstV ΦT Φs) :=
  isOpen_iff_mem_nhds.2 fun _ hq => p1tst_V_mem_nhds hr' hrR' h₂ hq

/-- **The forward half of the transition** (`β = stdCutoff`): the chart map `τ : T → Ψ_sm` is
sc-smooth on the overlap. -/
theorem p1tst_fwd :
    (ΦT).P.IsScSmoothOn (Φs).P (p1nstTau ΦT Φs) (p1nstV ΦT Φs) :=
  p1tst_fwd_of_isOpen hr' hrR' h₂ (isOpen_p1tstV hr' hrR' h₂)

/-- **The local transition property of `(T, Ψ_sm)` and of `(Ψ_sm, T)`, and the chart map, from
the inverse half alone** (`β = stdCutoff`). -/
theorem p1tst_localTrans_of_inv
    (hI : P1TSmInvLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut)) :
    (∃ g, T4gChartTo ΦT Φs (p1nstV ΦT Φs) (p1nstTau ΦT Φs) g) ∧
      T4gLocalTrans Ob haut ΦT Φs ∧ T4gLocalTrans Ob haut Φs ΦT :=
  p1tst_localTrans_of_fwd_inv hr' hrR' h₂ (isOpen_p1tstV hr' hrR' h₂)
    (p1tst_fwdLoc hr' hrR' h₂) hI

end Open

end GWMemoir
