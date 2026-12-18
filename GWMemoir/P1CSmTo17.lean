import GWMemoir.P1CSmTo16

/-!
# The corner charts and the smooth chart: the overlap is open, and the forward half

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12,
Theorem 3.13 and Lemma 3.17 (pp. 69–74), with Theorem 2.55 (p. 56), for the chart map
`τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`, with the cut-off `β = stdCutoff` of the gluing.

## The overlap is open

Near a point `q₀` of the overlap, the three inputs at `q` are uniformly close to those at `q₀`
(`p1ns_cst_sup_sub`, the inputs are continuous), and the inner product `⟪y, Y⟫` is uniformly
continuous on a neighbourhood of the compact set
`{(a₁⁰, a₂⁰, p₀, y, A_{q₀}(y), Z₁(y), Z₂(y))}`.  Since `⟪y, Y_{q₀}(y)⟫ ≥ 2 p1nsMg` on the
overlap (`p1cs_mar_tau`), `⟪y, Y_q(y)⟫ > p1nsMg` for `q` near `q₀`.  For such `q` the
composition operator with margin `m = p1nsMg / 2` gives the section `ξ' = ex⁻¹(Y_q)`, which
vanishes at `e₀, e₁, e₂` (`p1cst_U_marked`); so it lies in `H₀`, has norm `< r'` near `q₀`, and
`ex(ξ') = M_p⁻¹ u_q M_{W_C}` (**`p1csYz_eq_norm`**): `q` lies in the overlap
(`p1cst_mem_V_iff`).

* **`p1cst_V_mem_nhds`**, **`isOpen_p1cstV`**: the overlap of `C` and `Ψ_sm` is open;
* **`p1cst_fwd`**: `τ_C` is sc-smooth on the overlap;
* **`p1cst_localTrans_of_inv`**: the chart map and the local transition properties of
  `(C, Ψ_sm)` and `(Ψ_sm, C)` follow from the inverse half `P1CSmInvLoc` alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Open

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {hβ : IsCutoff stdCutoff} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The normalized point is the normalized map** at every point `q` of the corner chart with
`0 < |a₁|, |a₂| < 1/2`, with the triple `p(q)` of values. -/
theorem p1csYz_eq_norm (q : (ΦC).O) (hΛ : q.down.1.1 ∈ t4kΛ ×ˢ t4kΛ) (y : S2) :
    p1csYz C τ κ q.down.1 y = p1cstNorm C κ stdCutoff τ (p1cstQ q) hΛ.1.1 hΛ.2.1
      (p1csConf κ τ (p1cevLin C τ q.down.1)) y := by
  rw [p1cstNorm_eq_KE q hΛ.1.1 hΛ.2.1 _ (fun y hy => p1csAf_far _ hy) y]
  unfold p1csYz p1csYS
  simp only
  unfold p1cstKq
  rw [p1cst_th_eq q hΛ.1.1 hΛ.2.1 y]
  unfold p1csAz p1csZ1z p1csZ2z
  rw [p1csKz_eq isCutoff_stdCutoff hΛ.1, ← p1cgSc_eq_S hΛ.1]
  rfl

/-- **The overlap is a neighbourhood of each of its points** (`β = stdCutoff`). -/
theorem p1cst_V_mem_nhds {q₀ : (ΦC).O} (hq₀ : q₀ ∈ p1nstV ΦC Φs) :
    p1nstV ΦC Φs ∈ 𝓝 q₀ := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨hΛ₀, -⟩ := p1cs_Yz_tau hr' hrR' h₂ (κ := κ) hq₀
  obtain ⟨B, hBo, h₀B, hBΛ, X, hXs, hXp⟩ :=
    p1cs_exists_inputs C τ As δs h0s hmonos hΛ₀.1 hΛ₀.2
  set z₀ := q₀.down.1 with hz₀def
  set l₀ := p1csLam C τ z₀ with hl₀def
  set w₀ := p1cevLin C τ z₀ with hw₀def
  have hw₀ : p1csTri κ τ w₀ ∈ p1Conf3 := p1cs_tri_tau hr' hrR' h₂ hq₀
  have hl₀ : l₀ ∈ p1csLamU κ τ := p1cs_lam_mem hr' hrR' h₂ hq₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1csLamU κ τ) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1csLamU κ τ := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hM : 0 < p1nsMg As r' := p1nsMg_pos As hr'
  have hm' : 0 < p1nsMg As r' / 2 := by positivity
  set g := p1csCoefG κ τ As hρb hρs hm'
  -- the `H₀` component on the base level
  set DX := famDom (ntEuSc C) B with hDXdef
  set Ft : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (p1H0 hAs δs h0s hmonos) 0 :=
    fun x => p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  have hdo : IsOpen DX := hBo.preimage continuous_fst
  have hFt : IsScSmooth DX Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft DX := (hFt 0).continuousOn_base
  have hXc : ContinuousOn X DX := (hXs 0).continuousOn_base
  have hz₀D : z₀ ∈ DX := h₀B
  have hπ : Continuous fun q : (ΦC).O => (q.down.1 : (parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  -- the point `q₀`
  obtain ⟨hXl₀, hX1₀, hX2₀, hX3₀⟩ := hXp z₀ hz₀D
  have hρ1₀ : (ρb : (Fin 10 → ℝ) → ℝ) l₀ = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hFt₀ : Ft z₀ = p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q₀) := by
    change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X z₀)) = _
    rw [p1cs_F_eq_xi hr' hrR' h₂ GB hρb hρs hm' (by linarith) hq₀ hXl₀ hX1₀ hX2₀ hX3₀ hρ1₀]
    exact p1H0Proj_of_mem hAs δs h0s hmonos _
  have hFt₀r : ‖Ft z₀‖ < r' := by rw [hFt₀]; exact p1ss_xi_lt _
  set p₀ := p1csConf κ τ w₀ with hp₀def
  -- uniform continuity on the compact set of the data at `q₀`
  set f₀ : S2 → P1csW := fun y => (z₀.1.1, z₀.1.2, p₀, y, p1csAz C τ z₀ y, p1csZ1z C τ z₀ y,
    p1csZ2z C τ z₀ y) with hf₀def
  have hA₀c := p1cs_continuous_Az C τ z₀
  have hZ₀c := p1cs_continuous_Z1z C τ hΛ₀.1
  have hW₀c := p1cs_continuous_Z2z C τ hΛ₀.2
  have hf₀ : Continuous f₀ :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.prodMk (hA₀c.prodMk (hZ₀c.prodMk hW₀c)))))
  have hmar₀ : ∀ y : S2, 2 * p1nsMg As r' ≤ p1csIP τ κ (f₀ y) := fun y =>
    p1cs_mar_tau hr' hrR' h₂ hq₀ y
  have hK₀ : IsCompact (range f₀) := isCompact_range hf₀
  have hcK : ∀ k ∈ range f₀, ContinuousAt (p1csIP τ κ) k := by
    rintro _ ⟨y, rfl⟩
    exact continuousAt_p1csIP τ κ hΛ₀.1 hΛ₀.2 (p1csKE_z_ne_zero C τ hΛ₀ y)
  have hU := hK₀.uniformContinuousAt_of_continuousAt (p1csIP τ κ) hcK
    (Metric.dist_mem_uniformity hM)
  obtain ⟨δu, hδu, hδ⟩ := Metric.mem_uniformity_dist.1 hU
  set Cc : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
  have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
  have hCc : 0 < Cc := by positivity
  have hKC : ncLocK E3 ≤ Cc := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ Cc := by
    rw [hCdef]
    nlinarith [norm_nonneg p1nsP32]
  -- the conditions near `q₀`
  have hca : Continuous fun q : (ΦC).O => q.down.1.1 := continuous_fst.comp hπ
  have ev1 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, q.down.1 ∈ DX :=
    hπ.continuousAt.preimage_mem_nhds (hdo.mem_nhds hz₀D)
  have ev2 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, p1csLam C τ q.down.1 ∈ Metric.ball l₀ (R₁ / 4) :=
    ((p1csLam C τ).continuous.comp hπ).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds l₀ (by positivity))
  have ev3 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, ‖Ft q.down.1‖ < r' := by
    have hc : ContinuousAt (fun q : (ΦC).O => Ft q.down.1) q₀ :=
      ContinuousAt.comp (g := Ft) (hFtc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
    exact hc.norm.eventually_lt continuousAt_const hFt₀r
  have ev4 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, q.down.1.1.1 ∈ Metric.ball z₀.1.1 δu :=
    (continuous_fst.comp hca).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev4' : ∀ᶠ q : (ΦC).O in 𝓝 q₀, q.down.1.1.2 ∈ Metric.ball z₀.1.2 δu :=
    (continuous_snd.comp hca).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev5 : ∀ᶠ q : (ΦC).O in 𝓝 q₀,
      p1csConf κ τ (p1cevLin C τ q.down.1) ∈ Metric.ball p₀ δu := by
    have hc0 : ContinuousAt (fun q : (ΦC).O => p1cevLin C τ q.down.1) q₀ :=
      ((p1cevLin C τ).continuous.comp hπ).continuousAt
    have hc : ContinuousAt (fun q : (ΦC).O => p1csConf κ τ (p1cevLin C τ q.down.1)) q₀ :=
      ContinuousAt.comp (g := p1csConf κ τ) (contMDiffAt_p1csConf κ τ hw₀).continuousAt hc0
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
  have ev6 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, X q.down.1 ∈ Metric.ball (X z₀) (δu / Cc) := by
    have hc : ContinuousAt (fun q : (ΦC).O => X q.down.1) q₀ :=
      ContinuousAt.comp (g := X) (hXc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [ev1, ev2, ev3, ev4, ev4', ev5, ev6] with q hq1 hq2 hq3 hq4 hq4' hq5 hq6
  -- the point `q`
  set x := q.down.1 with hxdef
  have hΛ' : x.1 ∈ t4kΛ ×ˢ t4kΛ := hBΛ hq1
  obtain ⟨hXl, hX1, hX2, hX3⟩ := hXp x hq1
  have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1csLam C τ x) = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hq2).le)
  have hlU : p1csLam C τ x ∈ p1csLamU κ τ :=
    hR₁s (Metric.mem_ball.2 (by have := Metric.mem_ball.1 hq2; linarith))
  have htri : p1csTri κ τ (p1cevLin C τ x) ∈ p1Conf3 := by
    have := hlU.2.2
    rwa [p1csEnc_symm_lam] at this
  set p := p1csConf κ τ (p1cevLin C τ x) with hpdef
  -- uniform closeness of the inputs
  have hΔ : ‖X z₀ - X x‖ < δu / Cc := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.1 hq6
  have hAc := p1cs_continuous_Az C τ x
  have hZc := p1cs_continuous_Z1z C τ hΛ'.1
  have hWc := p1cs_continuous_Z2z C τ hΛ'.2
  have hCΔ : Cc * ‖X z₀ - X x‖ < δu := by
    rw [lt_div_iff₀ hCc] at hΔ
    linarith
  have hAcl : ∀ y : S2, ‖p1csAz C τ z₀ y - p1csAz C τ x y‖ < δu := by
    intro y
    have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y
    have e2 : ‖(X z₀).2.1 - (X x).2.1‖ ≤ ‖X z₀ - X x‖ :=
      (norm_fst_le (X z₀ - X x).2).trans (norm_snd_le (X z₀ - X x))
    calc _ ≤ ncLocK E3 * ‖(X z₀).2.1 - (X x).2.1‖ := e1
      _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul hKC e2 (norm_nonneg _) hCc.le
      _ < δu := hCΔ
  have hZ' : ∀ {Z₀ Z : S2 → E2} {v₀ v : (blocks (p1nsCst E3 As) δs h0s hmonos) 0},
      Continuous Z₀ → Continuous Z →
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Z₀ y)) v₀ →
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Z y)) v →
      ‖v₀ - v‖ ≤ ‖X z₀ - X x‖ → ∀ y : S2, ‖Z₀ y - Z y‖ < δu := by
    intro Z₀ Z v₀ v hc₀ hc hr₀ hr hvv y
    have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hc₀) (p1nsI23.continuous.comp hc)
      hr₀ hr y
    calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (Z₀ y) - p1nsI23 (Z y)‖ := p1ns_norm_sub_le_I23 _ _
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖v₀ - v‖) :=
          mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X z₀ - X x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvv hK0) (norm_nonneg _)
      _ = (‖p1nsP32‖ * ncLocK E3) * ‖X z₀ - X x‖ := by ring
      _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
      _ < δu := hCΔ
  have hZcl : ∀ y : S2, ‖p1csZ1z C τ z₀ y - p1csZ1z C τ x y‖ < δu :=
    hZ' hZ₀c hZc hX2₀ hX2 (((norm_fst_le (X z₀ - X x).2.2).trans
      (norm_snd_le (X z₀ - X x).2)).trans (norm_snd_le (X z₀ - X x)))
  have hWcl : ∀ y : S2, ‖p1csZ2z C τ z₀ y - p1csZ2z C τ x y‖ < δu :=
    hZ' hW₀c hWc hX3₀ hX3 (((norm_snd_le (X z₀ - X x).2.2).trans
      (norm_snd_le (X z₀ - X x).2)).trans (norm_snd_le (X z₀ - X x)))
  -- the margin at `q`
  have hmar : ∀ y : S2, 2 * (p1nsMg As r' / 2) ≤
      inner ℝ (y : E3) ((p1csYz C τ κ x y : S2) : E3) := by
    intro y
    have hdist : dist (f₀ y) (x.1.1, x.1.2, p, y, p1csAz C τ x y, p1csZ1z C τ x y,
        p1csZ2z C τ x y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_)))))
      · rw [dist_comm]; exact Metric.mem_ball.1 hq4
      · rw [dist_comm]; exact Metric.mem_ball.1 hq4'
      · rw [dist_comm]; exact Metric.mem_ball.1 hq5
      · change dist y y < δu
        rw [dist_self]; exact hδu
      · change dist (p1csAz C τ z₀ y) (p1csAz C τ x y) < δu
        rw [dist_eq_norm]; exact hAcl y
      · change dist (p1csZ1z C τ z₀ y) (p1csZ1z C τ x y) < δu
        rw [dist_eq_norm]; exact hZcl y
      · change dist (p1csZ2z C τ z₀ y) (p1csZ2z C τ x y) < δu
        rw [dist_eq_norm]; exact hWcl y
    have hu := hδ hdist (mem_range_self y)
    have h0y := hmar₀ y
    change dist (p1csIP τ κ (f₀ y)) (p1csIP τ κ (x.1.1, x.1.2, p, y, p1csAz C τ x y,
        p1csZ1z C τ x y, p1csZ2z C τ x y)) < p1nsMg As r' at hu
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    change 2 * (p1nsMg As r' / 2) ≤ p1csIP τ κ (x.1.1, x.1.2, p, y, p1csAz C τ x y,
        p1csZ1z C τ x y, p1csZ2z C τ x y)
    linarith
  have hhemi : ∀ y : S2, p1csYz C τ κ x y ∈ ncM_hemi y := fun y =>
    lt_of_lt_of_le (by positivity) (hmar y)
  -- the section `ξ' = ex⁻¹(Y_q)`
  have hrep := p1cs_SB_isRep C τ κ GB hρb hρs hm' hΛ' hXl hX1 hX2 hX3 hρ1 hmar
  have hξc := p1ns_isContSection_exInv (p1cs_continuous_Yz C τ κ hΛ') hhemi
  have hsec : p1nsSB GB δs h0s hmonos g 0 (X x) ∈ sectionSpace As δs h0s hmonos :=
    Submodule.le_topologicalClosure _ ⟨_, hξc, fun a b hab => by
      rw [show sphere3.nodes = ∅ from rfl] at hab; exact hab.elim, hrep⟩
  have hF1 := p1nsF_coe_of_mem hAs GB δs h0s hmonos g hsec
  have hrepF : IsRep (fun y : sphere3.S => ncM_exInv y (p1csYz C τ κ x y))
      (p1nsF hAs GB δs h0s hmonos g (X x)).1 := by
    rw [hF1]; exact hrep
  -- `Y_q` is the normalized map
  have hYN : ∀ y : S2, p1csYz C τ κ x y =
      p1cstNorm C κ stdCutoff τ (p1cstQ q) hΛ'.1.1 hΛ'.2.1 p y :=
    fun y => p1csYz_eq_norm q hΛ' y
  -- the triple of values
  have hev : ∀ i, p1Pt p i = p1cEv C κ τ q.down.1 i := fun i =>
    congrFun (p1Pt_p1csConf κ τ htri) i
  -- `ξ'` vanishes at the marked points
  have hvan : ∀ i, ncM_exInv (pt i) (p1csYz C τ κ x (pt i)) = 0 := by
    intro i
    rw [hYN]
    unfold p1cstNorm
    rw [p1cst_U_marked hL hR hβ τ (p1cstQ q) hΛ'.1.1 hΛ'.2.1 i]
    change ncM_exInv (pt i) (p1MobInv p (p1cEv C κ τ q.down.1 i)) = 0
    rw [← hev i, p1MobInv_eval, ncM_exInv_self]
  have hmemH0 : p1nsF hAs GB δs h0s hmonos g (X x) ∈ p1H0Sub hAs δs h0s hmonos :=
    (mem_p1H0Sub_iff hAs δs h0s hmonos hξc hrepF).2 hvan
  have hFtx : Ft x = ⟨_, hmemH0⟩ := p1H0Proj_of_mem hAs δs h0s hmonos ⟨_, hmemH0⟩
  have hsecx : p1H0Sec hAs δs h0s hmonos (Ft x).1 =
      fun y : sphere3.S => ncM_exInv y (p1csYz C τ κ x y) := by
    rw [hFtx]
    exact p1H0Sec_eq hAs δs h0s hmonos hξc hrepF
  refine (p1cst_mem_V_iff hr' hrR' h₂ q).2 ⟨hΛ'.1.1, hΛ'.2.1, p, Ft x, hq3, hev, fun y => ?_⟩
  rw [hsecx, ← hYN y]
  exact ncM_ex_exInv (hhemi y)

/-- **The overlap of a corner chart and the smooth chart is open** (`β = stdCutoff`). -/
theorem isOpen_p1cstV : IsOpen (p1nstV ΦC Φs) :=
  isOpen_iff_mem_nhds.2 fun _ hq => p1cst_V_mem_nhds hr' hrR' h₂ hq

/-- **The forward half of the transition** (`β = stdCutoff`): the chart map `τ_C : C → Ψ_sm`
is sc-smooth on the overlap. -/
theorem p1cst_fwd :
    (ΦC).P.IsScSmoothOn (Φs).P (p1nstTau ΦC Φs) (p1nstV ΦC Φs) :=
  p1cst_fwd_of_isOpen hr' hrR' h₂ (isOpen_p1cstV hr' hrR' h₂)

/-- **The local transition property of `(C, Ψ_sm)` and of `(Ψ_sm, C)`, and the chart map, from
the inverse half alone** (`β = stdCutoff`). -/
theorem p1cst_localTrans_of_inv
    (hI : P1CSmInvLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut)) :
    (∃ g, T4gChartTo ΦC Φs (p1nstV ΦC Φs) (p1nstTau ΦC Φs) g) ∧
      T4gLocalTrans Ob haut ΦC Φs ∧ T4gLocalTrans Ob haut Φs ΦC :=
  p1cst_localTrans_of_fwd_inv hr' hrR' h₂ (isOpen_p1cstV hr' hrR' h₂)
    (p1cst_fwdLoc hr' hrR' h₂) hI

end Open

end GWMemoir
