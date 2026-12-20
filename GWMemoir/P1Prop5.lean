import GWMemoir.P1Prop4
import GWMemoir.P1CSmTo17

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the corner charts off the overlap at `a₁, a₂ ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the corner charts `C` of `GWMemoir.P1CSmTo1` and the smooth
chart: the analogue of `p1propG_closed` (`GWMemoir.P1Prop4`) with the inputs of the proof of
`p1cst_V_mem_nhds` (`GWMemoir.P1CSmTo17`).

At a point `q ∉ V` of `C` with `a₁, a₂ ≠ 0` one of the following holds, and each persists near
`q`: the triple of values `p(q)` lies outside a closed ball `B̄(o₁, ρ)` inside `Conf₃`; some inner
product `⟪y, Y_q(y)⟫` is `< 2m` (`m = p1nsMg`); or `|F(q)| ≥ r' > R` for the `H₀` component `F`
of the composition operator.

* **`p1propGC_closed`**: every point `q ∉ V` of `C` with `a₁, a₂ ≠ 0` has a neighbourhood whose
  objects are isomorphic to no object `Ψ_sm(p, ξ)` with `d(p, o₁) < ρ` and `|ξ| < R`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section GlC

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

/-- **Off the overlap at `a₁, a₂ ≠ 0`, for a corner chart**: for `R < r'` and a closed ball
`B̄(o₁, ρ')` of `(S²)³` inside `Conf₃`, every point `q₀ ∉ V` of `C` with `a₁, a₂ ≠ 0` has a
neighbourhood whose objects are isomorphic to no object `Ψ_sm(p, ξ)` with `d(p, o₁) < ρ'` and
`|ξ| < R`. -/
theorem p1propGC_closed (o₁ : S2 × S2 × S2) {ρ' R : ℝ}
    (hρc : ∀ t : S2 × S2 × S2, dist t o₁ ≤ ρ' → t ∈ p1Conf3) (hRr : R < r')
    {q₀ : (ΦC).O} (ha1 : (p1cstQ q₀).1.1.1 ≠ 0) (ha2 : (p1cstQ q₀).1.1.2 ≠ 0)
    (hq₀ : q₀ ∉ p1nstV ΦC Φs) :
    ∀ᶠ q in 𝓝 q₀, ∀ z : (Φs).O, dist (z.1 : S2 × S2 × S2) o₁ < ρ' →
      ‖p1ssXi hAs δs h0s hmonos z‖ < R →
        IsEmpty (StableMap.Iso ((ΦC).obj q).1 ((Φs).obj z).1) := by
  have hπ : Continuous fun q : (ΦC).O => (q.down.1 : (parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hiso : ∀ (q : (ΦC).O) (z : (Φs).O),
      Nonempty (StableMap.Iso ((ΦC).obj q).1 ((Φs).obj z).1) →
        q ∈ p1nstV ΦC Φs ∧ p1nstTau ΦC Φs q = z := fun q z ⟨f⟩ =>
    ⟨⟨z, ⟨f⟩⟩, (p1nstTau_eq_of_iso f).symm⟩
  have hTri : ∀ q ∈ p1nstV ΦC Φs, p1csTri κ τ (p1cevLin C τ q.down.1) =
      ((p1nstTau ΦC Φs q).1 : S2 × S2 × S2) := fun q hq => by
    have hτ : p1Pt (p1nstTau ΦC Φs q).1 = p1cevG κ τ (p1cevLin C τ q.down.1) :=
      p1cst_tau_fst hr' hrR' h₂ hq
    rw [p1csTri, ← hτ]
    rfl
  set z₀ := q₀.down.1 with hz₀def
  have hΛ₀ : z₀.1 ∈ t4kΛ ×ˢ t4kΛ := ⟨p1cst_mem_t4kΛ₁ q₀ ha1, p1cst_mem_t4kΛ₂ q₀ ha2⟩
  obtain ⟨B, hBo, h₀B, hBΛ, X, hXs, hXp⟩ :=
    p1cs_exists_inputs C τ As δs h0s hmonos hΛ₀.1 hΛ₀.2
  set w₀ := p1cevLin C τ z₀ with hw₀def
  set DX := famDom (ntEuSc C) B with hDXdef
  have hdo : IsOpen DX := hBo.preimage continuous_fst
  have hz₀D : z₀ ∈ DX := h₀B
  have hc0 : ContinuousAt (fun q : (ΦC).O => p1cevLin C τ q.down.1) q₀ :=
    ((p1cevLin C τ).continuous.comp hπ).continuousAt
  by_cases hTd : dist (p1csTri κ τ w₀) o₁ ≤ ρ'
  swap
  · have hc : ContinuousAt (fun q : (ΦC).O => p1csTri κ τ (p1cevLin C τ q.down.1)) q₀ :=
      (continuous_p1csTri κ τ).continuousAt.comp hc0
    filter_upwards [continuousAt_const.eventually_lt (hc.dist continuousAt_const)
      (not_le.1 hTd)] with q hq z hz _
    refine ⟨fun f => ?_⟩
    obtain ⟨hqV, hτ⟩ := hiso q z ⟨f⟩
    have e := hTri q hqV
    rw [hτ] at e
    change ρ' < dist (p1csTri κ τ (p1cevLin C τ q.down.1)) o₁ at hq
    rw [e] at hq
    linarith
  have hw₀ : p1csTri κ τ w₀ ∈ p1Conf3 := hρc _ hTd
  set l₀ := p1csLam C τ z₀ with hl₀def
  have hl₀ : l₀ ∈ p1csLamU κ τ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hl₀def, p1csEnc_symm_lam]; exact hΛ₀.1
    · rw [hl₀def, p1csEnc_symm_lam]; exact hΛ₀.2
    · rw [hl₀def, p1csEnc_symm_lam]; exact hw₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1csLamU κ τ) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1csLamU κ τ := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hM : 0 < p1nsMg As r' := p1nsMg_pos As hr'
  have hm' : 0 < p1nsMg As r' / 2 := by positivity
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  set g := p1csCoefG κ τ As hρb hρs hm'
  set Ft : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (p1H0 hAs δs h0s hmonos) 0 :=
    fun x => p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  have hFt : IsScSmooth DX Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft DX := (hFt 0).continuousOn_base
  have hXc : ContinuousOn X DX := (hXs 0).continuousOn_base
  obtain ⟨hXl₀, hX1₀, hX2₀, hX3₀⟩ := hXp z₀ hz₀D
  have hρ1₀ : (ρb : (Fin 10 → ℝ) → ℝ) l₀ = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  set p₀ := p1csConf κ τ w₀ with hp₀def
  have hca : Continuous fun q : (ΦC).O => q.down.1.1 := continuous_fst.comp hπ
  have ev1 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, q.down.1 ∈ DX :=
    hπ.continuousAt.preimage_mem_nhds (hdo.mem_nhds hz₀D)
  have ev2 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, p1csLam C τ q.down.1 ∈ Metric.ball l₀ (R₁ / 4) :=
    ((p1csLam C τ).continuous.comp hπ).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds l₀ (by positivity))
  by_cases hmar : ∀ y : S2, 2 * p1nsMg As r' ≤ p1csIP τ κ (z₀.1.1, z₀.1.2, p₀, y,
      p1csAz C τ z₀ y, p1csZ1z C τ z₀ y, p1csZ2z C τ z₀ y)
  · by_cases hF : ‖Ft z₀‖ < r'
    · -- `q₀` would lie in the overlap
      exfalso
      apply hq₀
      have hmar' : ∀ y : S2, 2 * (p1nsMg As r' / 2) ≤
          inner ℝ (y : E3) ((p1csYz C τ κ z₀ y : S2) : E3) := by
        intro y
        have hy := hmar y
        change 2 * (p1nsMg As r' / 2) ≤ p1csIP τ κ (z₀.1.1, z₀.1.2, p₀, y,
          p1csAz C τ z₀ y, p1csZ1z C τ z₀ y, p1csZ2z C τ z₀ y)
        linarith
      have hhemi : ∀ y : S2, p1csYz C τ κ z₀ y ∈ ncM_hemi y := fun y =>
        lt_of_lt_of_le (by positivity) (hmar' y)
      have hrep := p1cs_SB_isRep C τ κ GB hρb hρs hm' hΛ₀ hXl₀ hX1₀ hX2₀ hX3₀ hρ1₀ hmar'
      have hξc := p1ns_isContSection_exInv (p1cs_continuous_Yz C τ κ hΛ₀) hhemi
      have hsec : p1nsSB GB δs h0s hmonos g 0 (X z₀) ∈ sectionSpace As δs h0s hmonos :=
        Submodule.le_topologicalClosure _ ⟨_, hξc, fun a b hab => by
          rw [show sphere3.nodes = ∅ from rfl] at hab; exact hab.elim, hrep⟩
      have hF1 := p1nsF_coe_of_mem hAs GB δs h0s hmonos g hsec
      have hrepF : IsRep (fun y : sphere3.S => ncM_exInv y (p1csYz C τ κ z₀ y))
          (p1nsF hAs GB δs h0s hmonos g (X z₀)).1 := by
        rw [hF1]; exact hrep
      have hYN : ∀ y : S2, p1csYz C τ κ z₀ y =
          p1cstNorm C κ stdCutoff τ (p1cstQ q₀) hΛ₀.1.1 hΛ₀.2.1 p₀ y :=
        fun y => p1csYz_eq_norm q₀ hΛ₀ y
      have hev : ∀ i, p1Pt p₀ i = p1cEv C κ τ q₀.down.1 i := fun i =>
        congrFun (p1Pt_p1csConf κ τ hw₀) i
      have hvan : ∀ i, ncM_exInv (pt i) (p1csYz C τ κ z₀ (pt i)) = 0 := by
        intro i
        rw [hYN]
        unfold p1cstNorm
        rw [p1cst_U_marked hL hR hβ τ (p1cstQ q₀) hΛ₀.1.1 hΛ₀.2.1 i]
        change ncM_exInv (pt i) (p1MobInv p₀ (p1cEv C κ τ q₀.down.1 i)) = 0
        rw [← hev i, p1MobInv_eval, ncM_exInv_self]
      have hmemH0 : p1nsF hAs GB δs h0s hmonos g (X z₀) ∈ p1H0Sub hAs δs h0s hmonos :=
        (mem_p1H0Sub_iff hAs δs h0s hmonos hξc hrepF).2 hvan
      have hFtx : Ft z₀ = ⟨_, hmemH0⟩ := p1H0Proj_of_mem hAs δs h0s hmonos ⟨_, hmemH0⟩
      have hsecx : p1H0Sec hAs δs h0s hmonos (Ft z₀).1 =
          fun y : sphere3.S => ncM_exInv y (p1csYz C τ κ z₀ y) := by
        rw [hFtx]
        exact p1H0Sec_eq hAs δs h0s hmonos hξc hrepF
      refine (p1cst_mem_V_iff hr' hrR' h₂ q₀).2 ⟨hΛ₀.1.1, hΛ₀.2.1, p₀, Ft z₀, hF, hev,
        fun y => ?_⟩
      rw [hsecx, ← hYN y]
      exact ncM_ex_exInv (hhemi y)
    · -- `|F| > R` near `q₀`
      have hc : ContinuousAt (fun q : (ΦC).O => Ft q.down.1) q₀ :=
        ContinuousAt.comp (g := Ft) (hFtc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
      have ev3 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, R < ‖Ft q.down.1‖ :=
        continuousAt_const.eventually_lt hc.norm (by linarith [not_lt.1 hF])
      filter_upwards [ev1, ev2, ev3] with q hq1 hq2 hq3 z _ hzR
      refine ⟨fun f => ?_⟩
      obtain ⟨hqV, hτ⟩ := hiso q z ⟨f⟩
      obtain ⟨hXl, hX1, hX2, hX3⟩ := hXp q.down.1 hq1
      have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1csLam C τ q.down.1) = 1 :=
        ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hq2).le)
      have e := p1cs_F_eq_xi hr' hrR' h₂ GB hρb hρs hm' (by linarith) hqV hXl hX1 hX2 hX3 hρ1
      have hFq : Ft q.down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q) := by
        change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X q.down.1)) = _
        rw [e]
        exact p1H0Proj_of_mem hAs δs h0s hmonos _
      rw [hFq, hτ] at hq3
      linarith
  · -- an inner product `< 2m` at `q₀` stays `< 2m` near `q₀`
    push Not at hmar
    obtain ⟨y₀, hy₀⟩ := hmar
    set k₀ : P1csW := (z₀.1.1, z₀.1.2, p₀, y₀, p1csAz C τ z₀ y₀, p1csZ1z C τ z₀ y₀,
      p1csZ2z C τ z₀ y₀) with hk₀def
    have hcIP : ContinuousAt (p1csIP τ κ) k₀ :=
      continuousAt_p1csIP τ κ hΛ₀.1 hΛ₀.2 (p1csKE_z_ne_zero C τ hΛ₀ y₀)
    obtain ⟨δu, hδu, hδ⟩ := Metric.continuousAt_iff.1 hcIP (2 * p1nsMg As r' - p1csIP τ κ k₀)
      (by linarith)
    have hA₀c := p1cs_continuous_Az C τ z₀
    have hZ₀c := p1cs_continuous_Z1z C τ hΛ₀.1
    have hW₀c := p1cs_continuous_Z2z C τ hΛ₀.2
    set Cc : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
    have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
    have hCc : 0 < Cc := by positivity
    have hKC : ncLocK E3 ≤ Cc := by
      rw [hCdef]
      nlinarith [norm_nonneg p1nsP32]
    have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ Cc := by
      rw [hCdef]
      nlinarith [norm_nonneg p1nsP32]
    have ev4 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, q.down.1.1.1 ∈ Metric.ball z₀.1.1 δu :=
      (continuous_fst.comp hca).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev4' : ∀ᶠ q : (ΦC).O in 𝓝 q₀, q.down.1.1.2 ∈ Metric.ball z₀.1.2 δu :=
      (continuous_snd.comp hca).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev5 : ∀ᶠ q : (ΦC).O in 𝓝 q₀,
        p1csConf κ τ (p1cevLin C τ q.down.1) ∈ Metric.ball p₀ δu := by
      have hc : ContinuousAt (fun q : (ΦC).O => p1csConf κ τ (p1cevLin C τ q.down.1)) q₀ :=
        ContinuousAt.comp (g := p1csConf κ τ) (contMDiffAt_p1csConf κ τ hw₀).continuousAt hc0
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev6 : ∀ᶠ q : (ΦC).O in 𝓝 q₀, X q.down.1 ∈ Metric.ball (X z₀) (δu / Cc) := by
      have hc : ContinuousAt (fun q : (ΦC).O => X q.down.1) q₀ :=
        ContinuousAt.comp (g := X) (hXc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [ev1, ev4, ev4', ev5, ev6] with q hq1 hq4 hq4' hq5 hq6 z _ _
    refine ⟨fun f => ?_⟩
    obtain ⟨hqV, -⟩ := hiso q z ⟨f⟩
    set x := q.down.1 with hxdef
    have hΛ' : x.1 ∈ t4kΛ ×ˢ t4kΛ := hBΛ hq1
    obtain ⟨hXl, hX1, hX2, hX3⟩ := hXp x hq1
    have hΔ : ‖X z₀ - X x‖ < δu / Cc := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.mem_ball.1 hq6
    have hAc := p1cs_continuous_Az C τ x
    have hZc := p1cs_continuous_Z1z C τ hΛ'.1
    have hWc := p1cs_continuous_Z2z C τ hΛ'.2
    have hCΔ : Cc * ‖X z₀ - X x‖ < δu := by
      rw [lt_div_iff₀ hCc] at hΔ
      linarith
    have hAcl : ‖p1csAz C τ z₀ y₀ - p1csAz C τ x y₀‖ < δu := by
      have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y₀
      have e2 : ‖(X z₀).2.1 - (X x).2.1‖ ≤ ‖X z₀ - X x‖ :=
        (norm_fst_le (X z₀ - X x).2).trans (norm_snd_le (X z₀ - X x))
      calc _ ≤ ncLocK E3 * ‖(X z₀).2.1 - (X x).2.1‖ := e1
        _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul hKC e2 (norm_nonneg _) hCc.le
        _ < δu := hCΔ
    have hZ' : ∀ {Z₀ Z : S2 → E2} {v₀ v : (blocks (p1nsCst E3 As) δs h0s hmonos) 0},
        Continuous Z₀ → Continuous Z →
        IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Z₀ y)) v₀ →
        IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (Z y)) v →
        ‖v₀ - v‖ ≤ ‖X z₀ - X x‖ → ‖Z₀ y₀ - Z y₀‖ < δu := by
      intro Z₀ Z v₀ v hc₀ hc hr₀ hr hvv
      have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hc₀) (p1nsI23.continuous.comp hc)
        hr₀ hr y₀
      calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (Z₀ y₀) - p1nsI23 (Z y₀)‖ := p1ns_norm_sub_le_I23 _ _
        _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖v₀ - v‖) :=
            mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
        _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X z₀ - X x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvv hK0) (norm_nonneg _)
        _ = (‖p1nsP32‖ * ncLocK E3) * ‖X z₀ - X x‖ := by ring
        _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
        _ < δu := hCΔ
    have hZcl : ‖p1csZ1z C τ z₀ y₀ - p1csZ1z C τ x y₀‖ < δu :=
      hZ' hZ₀c hZc hX2₀ hX2 (((norm_fst_le (X z₀ - X x).2.2).trans
        (norm_snd_le (X z₀ - X x).2)).trans (norm_snd_le (X z₀ - X x)))
    have hWcl : ‖p1csZ2z C τ z₀ y₀ - p1csZ2z C τ x y₀‖ < δu :=
      hZ' hW₀c hWc hX3₀ hX3 (((norm_snd_le (X z₀ - X x).2.2).trans
        (norm_snd_le (X z₀ - X x).2)).trans (norm_snd_le (X z₀ - X x)))
    have hdist : dist ((x.1.1, x.1.2, p1csConf κ τ (p1cevLin C τ x), y₀, p1csAz C τ x y₀,
        p1csZ1z C τ x y₀, p1csZ2z C τ x y₀) : P1csW) k₀ < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_)))))
      · exact Metric.mem_ball.1 hq4
      · exact Metric.mem_ball.1 hq4'
      · exact Metric.mem_ball.1 hq5
      · change dist y₀ y₀ < δu
        rw [dist_self]; exact hδu
      · rw [dist_eq_norm, norm_sub_rev]; exact hAcl
      · rw [dist_eq_norm, norm_sub_rev]; exact hZcl
      · rw [dist_eq_norm, norm_sub_rev]; exact hWcl
    have hu := hδ hdist
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    have hm : 2 * p1nsMg As r' ≤ p1csIP τ κ (x.1.1, x.1.2, p1csConf κ τ (p1cevLin C τ x), y₀,
        p1csAz C τ x y₀, p1csZ1z C τ x y₀, p1csZ2z C τ x y₀) :=
      p1cs_mar_tau hr' hrR' h₂ hqV y₀
    linarith

end GlC

/-! ## For the family -/

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The closure condition of `ends` at the glued points of `C_{s,j}` off the overlap**, at every
point `o` of the smooth chart: a neighbourhood `U` of `o` such that every point `q ∉ V` of
`C_{s,j}` with `a₁, a₂ ≠ 0` has a neighbourhood whose objects are isomorphic to no object at a
point of `U` (`p1propGC_closed`). -/
theorem p1prop_endsGlC (s : Fin 3) (j : Fin nC) (o : (p1g2Psi D .sm).O) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧ ∀ q : (p1g2Psi D (.C s j)).O,
      q.down.1.1.1 ≠ 0 → q.down.1.1.2 ≠ 0 → q ∉ p1g2V D (.C s j) →
        ∀ᶠ q' in 𝓝 q, ∀ p ∈ U, IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1
          ((p1g2Psi D (.C s j)).obj q').1) := by
  obtain ⟨ρ, hρ, hρc⟩ := p1prop_conf_ball o.1
  obtain ⟨hUo, hoU, hR⟩ := p1prop_sm_nbhd D o hρ
  refine ⟨_, hUo, hoU, fun q ha1 ha2 hq => ?_⟩
  have H := p1propGC_closed (C := D.CC) (h1 := D.hC1) (hL := D.hL) (hβ := isCutoff_stdCutoff)
    (hR := D.hRC s j) (hD := D.hDC s j) (τ := p1cdTau s) (hC := p1g2Sub D (.C s j))
    (haut := p1g2_haut D) (hAs := D.hAs) D.rSm_pos D.rSm_le (p1g2Sub D .sm)
    (o.1 : S2 × S2 × S2) hρc hR ha1 ha2 hq
  filter_upwards [H] with q' hq' p hp
  exact ⟨fun f => (hq' p hp.1 hp.2).false f.symm⟩

end Family

end GWMemoir
