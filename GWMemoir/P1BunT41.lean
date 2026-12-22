import GWMemoir.P1BunT40
import GWMemoir.P1BunW1
import GWMemoir.P1TSmTo10

/-!
# The parameters and the base data of the chart at three marked points on the ghost

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
§4 (pp. 101–121): over the overlap of the chart `T` with the smooth chart `Ψ_sm`, a point
`q = (λ, a, η)` with `τ(q) = (p, ξ)` satisfies
`M_p⁻¹ M_c (⊕_a exp(η))(Θ_T(a, κ₀ + λ)(y)) = ex_id(ξ)(y)`.

* `p1bvPT l κ₀ c`: the parameters `(a, Θ, N)` on `ℝ¹⁰ ∋ (a, λ, w)`; **`p1bvPT_smAt`**: they are
  smooth on `p1tsLamU`;
* **`p1bvT_base`**: the base data `P1BvtBase` on the overlap;
* `p1bvT_lam`: the parameters of a point of the overlap;
* **`p1bvT_exists_amb`**: `(λ, a, η) ↦ ((a, λ, w), ξ)` is near every point of the overlap the
  restriction of an sc-smooth map of the ambient space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The parameters -/

section Par

/-- **The parameters of `T` with centre `(κ₀, c)`.** -/
def p1bvPT (l κ₀ : ℂ) (c : p1Conf3) : P1BvtPar 10 where
  a L := (p1tsEnc.symm L).1.1
  Θ L := p1bvThT l (p1tsEnc.symm L).1.1 (κ₀ + (p1tsEnc.symm L).1.2)
  N L := p1bu1Aut c (p1tsConf c (p1tsEnc.symm L).2)

variable {l κ₀ : ℂ} {c : p1Conf3}

lemma p1bvPT_conf {L : Fin 10 → ℝ} (h : L ∈ p1tsLamU l κ₀ c) (w : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : (Fin 10 → ℝ) × S2 => p1tsConf c (p1tsEnc.symm q.1).2) (L, w) := by
  have h2 : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1tsEnc.symm L).2 :=
    contDiff_snd.comp p1tsEnc.symm.contDiff
  have h3 : ContMDiffAt 𝓘(ℝ, Fin 10 → ℝ) p1I3 ∞
      (fun L : Fin 10 → ℝ => p1tsConf c (p1tsEnc.symm L).2) L :=
    ContMDiffAt.comp (g := p1tsConf c) (f := fun L : Fin 10 → ℝ => (p1tsEnc.symm L).2) L
      (contMDiffAt_p1tsConf c h.2.2) h2.contMDiff.contMDiffAt
  exact ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => p1tsConf c (p1tsEnc.symm L).2)
    (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, w) h3 contMDiffAt_fst

lemma p1bvPT_sΘ {L : Fin 10 → ℝ} (h : L ∈ p1tsLamU l κ₀ c) (y : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin 10 → ℝ) × S2 => (p1bvPT l κ₀ c).Θ q.1 q.2) (L, y) := by
  have ha : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1tsEnc.symm L).1.1 :=
    contDiff_fst.comp (contDiff_fst.comp p1tsEnc.symm.contDiff)
  have hk : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => κ₀ + (p1tsEnc.symm L).1.2 :=
    contDiff_const.add (contDiff_snd.comp (contDiff_fst.comp p1tsEnc.symm.contDiff))
  have hin : ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) ∞
      (fun q : (Fin 10 → ℝ) × S2 =>
        ((p1tsEnc.symm q.1).1.1, κ₀ + (p1tsEnc.symm q.1).1.2, q.2)) (L, y) :=
    (ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => (p1tsEnc.symm L).1.1)
      (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) ha.contMDiff.contMDiffAt
      contMDiffAt_fst).prodMk ((ContMDiffAt.comp
        (g := fun L : Fin 10 → ℝ => κ₀ + (p1tsEnc.symm L).1.2)
        (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) hk.contMDiff.contMDiffAt
        contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hT := ContMDiffAt.comp (g := p1tsThf l) (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)))
    (f := fun q : (Fin 10 → ℝ) × S2 =>
      ((p1tsEnc.symm q.1).1.1, κ₀ + (p1tsEnc.symm q.1).1.2, q.2)) (L, y)
    (contMDiffAt_p1tsThf l h.1 h.2.1 y) hin
  refine hT.congr_of_eventuallyEq ?_
  have hc : Continuous fun q : (Fin 10 → ℝ) × S2 => (p1tsEnc.symm q.1).1.1 :=
    ha.continuous.comp continuous_fst
  filter_upwards [(isOpen_t4kΛ.preimage hc).mem_nhds h.1] with q hq
  exact p1tsTh_eq_f l hq _ _

/-- **The parameters are smooth on `p1tsLamU`.** -/
theorem p1bvPT_smAt {L : Fin 10 → ℝ} (h : L ∈ p1tsLamU l κ₀ c) : (p1bvPT l κ₀ c).SmAt L where
  ha := h.1
  sΘ := p1bvPT_sΘ h
  sφ w := p1bv_cmdAt_mobInv (p1bvPT_conf h w) (p1bv_cmdAt_mob contMDiffAt_const contMDiffAt_snd)
  sψ w := p1bv_cmdAt_mobInv contMDiffAt_const (p1bv_cmdAt_mob (p1bvPT_conf h w) contMDiffAt_snd)

end Par

/-! ## 2. The overlap -/

section Pair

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

/-- **The base data hold on the overlap**: at `q = (λ, a, η)` with `τ(q) = (p, ξ)`,
`P1BvtBase a Θ_T(a, κ₀ + λ) η (M_p⁻¹ M_c) ξ`, for radii of the smooth chart at most `s2Rad`. -/
theorem p1bvT_base (hrS : r' ≤ s2Rad jStd As) {q : (ΦT).O} (hq : q ∈ p1nstV (ΦT) (Φs)) :
    P1BvtBase (q.down.1.1.2 p1nbJ) (p1bvThT l (q.down.1.1.2 p1nbJ) (κ₀ + q.down.1.1.1))
      (ntKEta C q.down.1.2) (p1bu1Aut c (p1nstTau (ΦT) (Φs) q).1)
      (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦT) (Φs) q)).1) := by
  obtain ⟨ha0, -, hex⟩ := p1tst_tau_spec hr' hrR' h₂ hq
  have haΛ : q.down.1.1.2 p1nbJ ∈ t4kΛ := p1tst_mem_t4kΛ q ha0
  refine ⟨haΛ, p1bu1_hU _, fun y => ?_, p1bvThT_holo l haΛ _, fun y => ?_⟩
  · have hs := p1H0Sec_spec hAs δs h0s hmonos
      (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦT) (Φs) q)).1
    refine p1h_isUnit_transport hAs δs h0s hmonos hs.1 ?_ hs.2 y
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (p1ss_xi_lt (p1nstTau (ΦT) (Φs) q)) hrS
  · have h := hex y
    rw [p1tstNorm, p1tstU_W q ha0, p1tst_theta_eq] at h
    rw [p1bu1Aut_φ, ← p1bw_kEta C hle]
    exact h.symm

/-- The parameters of a point of the overlap: they lie in `p1tsLamU`, and `a`, `Θ`, `N` are
`a`, `Θ_T(a, κ₀ + λ)`, `M_p⁻¹ M_c` with `(p, ξ) = τ(λ, a, η)`. -/
lemma p1bvT_lam {q : (ΦT).O} (hq : q ∈ p1nstV (ΦT) (Φs)) :
    p1tsLam C l κ₀ q.down.1 ∈ p1tsLamU l κ₀ c ∧
      (p1bvPT l κ₀ c).a (p1tsLam C l κ₀ q.down.1) = q.down.1.1.2 p1nbJ ∧
      (p1bvPT l κ₀ c).Θ (p1tsLam C l κ₀ q.down.1) =
        p1bvThT l (q.down.1.1.2 p1nbJ) (κ₀ + q.down.1.1.1) ∧
      (p1bvPT l κ₀ c).N (p1tsLam C l κ₀ q.down.1) = p1bu1Aut c (p1nstTau (ΦT) (Φs) q).1 := by
  have ha0 := p1tst_V_ne_zero hr' hrR' h₂ hq
  have hτ : p1Pt (p1nstTau ΦT Φs q).1 = p1tstG c (p1tstMk C l κ₀ q.down.1) :=
    (p1tst_tau_fst hr' hrR' h₂ hq).trans (p1tst_ev_eq C hle l κ₀ c q.down.1)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [p1tsEnc_symm_lam]; exact p1tst_mem_t4kΛ q ha0
  · rw [p1tsEnc_symm_lam]; exact p1tstK_lam q
  · rw [p1tsEnc_symm_lam]; exact p1tsTri_mem c hτ
  · change (p1tsEnc.symm _).1.1 = _
    rw [p1tsEnc_symm_lam]
  · change p1bvThT l (p1tsEnc.symm _).1.1 (κ₀ + (p1tsEnc.symm _).1.2) = _
    rw [p1tsEnc_symm_lam]
  · change p1bu1Aut c (p1tsConf c (p1tsEnc.symm _).2) = _
    rw [p1tsEnc_symm_lam, p1tsConf_eq c hτ]

/-- **`(λ, a, η) ↦ (L, ξ)` is the restriction of an sc-smooth map** of the ambient space, near
every point of the overlap. -/
theorem p1bvT_exists_amb {q₀ : (ΦT).O} (hq₀ : q₀ ∈ p1nstV (ΦT) (Φs)) :
    ∃ G : Set ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0), IsOpen G ∧ q₀.down.1 ∈ G ∧
      ∃ m : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 → (p1buCX As 10 δs h0s hmonos) 0,
        IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C))
          (F := p1buCX As 10 δs h0s hmonos) G m ∧
        ∀ q ∈ p1nstV (ΦT) (Φs), q.down.1 ∈ G →
          ((m q.down.1).1 : Fin 10 → ℝ) = p1tsLam C l κ₀ q.down.1 ∧
          (m q.down.1).2 = (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦT) (Φs) q)).1.1 := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  have ha0 := p1tst_V_ne_zero hr' hrR' h₂ hq₀
  have hκ₁ : P1TripLam l (κ₀ + q₀.down.1.1.1) := p1tstK_lam q₀
  set U₀ := ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) ρ {x | ‖x‖ < r} with hU₀def
  have hU₀ : IsOpen U₀ := isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  obtain ⟨B, hBo, h₀B, -, X, hXs, hXp⟩ :=
    p1ts_exists_inputs C hle h1 As δs h0s hmonos l hΛo hΛ κ₀ hU₀ (p1tst_mem_t4kΛ q₀ ha0) hκ₁
  set l₀ := p1tsLam C l κ₀ q₀.down.1 with hl₀def
  have hl₀ : l₀ ∈ p1tsLamU l κ₀ c := (p1bvT_lam hr' hrR' h₂ hq₀).1
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1tsLamU l κ₀ c) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1tsLamU l κ₀ c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  set g := p1tsCoefG l κ₀ c As hρb hρs (p1nsMg_pos As hr')
  set DX := p1tsXDom C Λ₀ κ₀ U₀ B with hDXdef
  have hd := isScDomain_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hDXo : IsOpen DX := isOpen_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hDXsub : DX ⊆ p1trcDom Λ₀ κ₀ U₀ := inter_subset_left
  have hlc := (continuousOn_p1tsLam C l hΛo hΛ κ₀ hU₀).mono hDXsub
  set G : Set ((parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
    DX ∩ p1tsLam C l κ₀ ⁻¹' Metric.ball l₀ (R₁ / 4) with hGdef
  have hGo : IsOpen G := hlc.isOpen_inter_preimage hDXo Metric.isOpen_ball
  have hdG : IsScDomain (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) G :=
    (relOpen_of_isOpen hGo).isScDomain
  have hFt : IsScSmooth DX (fun x => p1nsF hAs GB δs h0s hmonos g (X x)) :=
    (p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
      (mapsTo_univ _ _)
  have hF2 : IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C))
      (F := blocks As δs h0s hmonos) G (fun x => (p1nsF hAs GB δs h0s hmonos g (X x)).1) :=
    ((p1ncbIncl (ncM_sectionsDense δs h0s hmonos As hAs)).isScSmooth (isScDomain_univ _)).comp
      hdG (isScDomain_univ _) (hFt.of_subset hdG inter_subset_left) (mapsTo_univ _ _)
  have hF1 : IsScSmooth (E := parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C))
      (F := ScBanach.const (Fin 10 → ℝ)) G (p1tsLam C l κ₀) :=
    (p1tsLam_isScSmooth C l hΛo hΛ κ₀ hU₀).of_subset hdG (inter_subset_left.trans hDXsub)
  refine ⟨G, hGo, ⟨⟨p1t1O_sub_cr C hβ le_rfl le_rfl q₀.down.2, h₀B⟩, ?_⟩, _,
    hF1.scPair hdG hF2, fun q hq hqG => ⟨rfl, ?_⟩⟩
  · rw [mem_preimage, Metric.mem_ball, dist_self]; positivity
  · obtain ⟨hXl, hX1, hX2, -⟩ := hXp q.down.1 hqG.1
    have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1tsLam C l κ₀ q.down.1) = 1 :=
      ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (le_of_lt hqG.2))
    exact congrArg Subtype.val (p1ts_F_eq_xi hr' hrR' h₂ GB hρb hρs
      (p1nsMg_pos As hr') le_rfl hq hXl hX1 hX2 hρ1)

end Pair

end GWMemoir
