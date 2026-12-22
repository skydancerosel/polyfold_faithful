import GWMemoir.P1BunX17

/-!
# The fibre maps near the maps with a node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

**`p1bx18_exists`**: for a family of domain maps `(D, C)` along a lift `f` with neck data
(`GWMemoir.P1bxTr`) and a point `u₀ = (0, x₀)` with `x₀`, `x₀'` small there are, near `u₀`, fibre
maps `T_q`, sc-smooth with their `[1]`-part across `a = 0`, such that the representative of an
anti-linear pair `F` goes to the representative of a pair `F'` with

* `M' F'₁ = dg (M F₁)(D ·) dD` and `K' F'₂ = dg (K F₂)(C ·) dC` for `a = 0`;
* `H'_{a'} F' = dg (H_a F)(D ·) dD` for `a ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The relations for the far parts -/

section Rel

variable {g : HolAutS2} {D C : S2D} {b b' c : ℂ} {η η' : Section E2 twoSpheres} {S : ℝ}
  (M : P1bxMix g D C b b' c η η' S)

include M

lemma p1bx18_rel1 (y : S2) (h : 1 - p1bxTh S y ≠ 0) :
    g.φ (p1bu1G c η (D y)) = p1bu1G c η' y := by
  obtain ⟨h1, h2, h3, h4⟩ := M.farP y fun h' => h (by rw [h', sub_self])
  have hW : y ∈ p1bxWp b' := h4.imp_right fun h => by rw [h]; exact one_ne_zero
  have e := M.relP y hW
  rw [p1bx11_MP_far η' h4, p1bx11_MP_far η h3] at e
  rw [p1bx10_G_one η h2, p1bx10_G_one η' h1, e]

lemma p1bx18_rel2 (y : S2) (h : 1 - p1bxTh S (t4kI c y) ≠ 0) :
    g.φ (p1bu1G c η (p1bxHat c C y)) = p1bu1G c η' y := by
  obtain ⟨h1, h2, h3, h4⟩ := M.farM (t4kI c y) fun h' => h (by rw [h', sub_self])
  have hW : t4kI c y ∈ p1bxWm b' := h4.imp_right fun h => by rw [h]; exact zero_ne_one
  have e := M.relM _ hW
  rw [p1bx11_MM_far η' M.lt' h4, p1bx11_MM_far η M.lt h3] at e
  have e1 := p1bx10_G_zero M.mem η' h1
  rw [t4kI_invol M.mem] at e1
  have e2 : p1bu1G c η (p1bxHat c C y) = p1bxPre η (Sum.inr (C (t4kI c y))) :=
    p1bx10_G_zero M.mem η h2
  rw [e1, e2, e]

end Rel

lemma P1bxNeck.mono {Q P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {G G' : Set Q} {κ : Q → P} {aS aT : Q → ℂ} {D C : Q → S2D} {B : Set P} {N : ℕ} {h₁ : ℝ}
    {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ} (H : P1bxNeck G κ aS aT D C B N h₁ Ψp Ψm) (h : G' ⊆ G) :
    P1bxNeck G' κ aS aT D C B N h₁ Ψp Ψm where
  one_le := H.one_le
  maps := fun _ hq => H.maps (h hq)
  mapP := H.mapP
  mapM := H.mapM
  dispP := H.dispP
  dispM := H.dispM
  lt_half := fun q hq => H.lt_half q (h hq)
  lt_half' := fun q hq => H.lt_half' q (h hq)
  zero_iff := fun q hq => H.zero_iff q (h hq)
  len := fun q hq => H.len q (h hq)
  main := fun q hq => H.main q (h hq)
  ghost := fun q hq => H.ghost q (h hq)

/-! ## 2. The fibre maps -/

section Main

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom ℂ EU) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable {G : Set QQ} {f : QQ → QQ} {g : HolAutS2} {Λ : Set P} {Dm Cm : P → S2D}
  {Nd Nc : P × S2 → S2} {κf : QQ → P} {κn : QQ → Pn} {B : Set Pn} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ}

/-- **What the fibre maps do**: `a`, `η` belong to the source, `a'`, `η'` to the target. -/
def P1bxGoal (g : HolAutS2) (D Cd : S2D) (a a' : ℂ) (η η' : Section E2 twoSpheres)
    (w w' : (ntFib C) 0) : Prop :=
  ∀ F : Form E2 twoSpheres,
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
    repC (F : Form E2 sphTree2.X) w.1 → ∃ F' : Form E2 twoSpheres,
      repC (F' : Form E2 sphTree2.X) w'.1 ∧
      (a' = 0 →
        (∀ z, (p1bu1M η' z).comp (F' (Sum.inl z)) = p1bxOmP g D a η F z) ∧
        ∀ z, (p1bxKM η' z).comp (F' (Sum.inr z)) = p1bxOmM g Cd a η F z) ∧
      ∀ ha' : a' ∈ t4kΛ, (p1bu1TrN ha' η' (p1bu1_hU _)).H F' = p1bxOmP g D a η F

include hC1 hAs hG hs1 in
/-- **The fibre maps near a map with a node.** -/
theorem p1bx18_exists (H : P1bxTr C hA hD G f g Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm)
    {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
    (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    {r : ℝ} (hr : P1bx6Rad hA C.δ C.h0 C.hmono hD As r)
    (hsm : ∀ x : (EU) 0, ‖x‖ < r → P1bxSmN C.δ C.h0 C.hmono hA hD x)
    {u₀ : QQ} (hu₀ : u₀ ∈ G) (h0 : u₀.1 = 0) (hx₀ : ‖u₀.2‖ < r) (hx₀' : ‖(f u₀).2‖ < r) :
    ∃ (G' : Set QQ) (T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := ℂ) (W := EU) (X := ntFib C) (Y := ntFib C) G' T ∧
      ∀ q ∈ G', ∀ w, P1bxGoal C g (Dm (κf q)) (Cm (κf q)) q.1 (f q).1 (ηe q.2) (ηe (f q).2)
        w (T q w) := by
  classical
  have hGo := H.isOpen
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hx₀
  have h0' := H.zero hu₀ h0
  obtain ⟨O, Ge, S₀, Tg, hS₀, hreg⟩ := H.exists_reg (fun j => (hs1 j).ge) hu₀ h0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h₁1 := H.neck.one_le
  obtain ⟨S, hS, hdisc⟩ := p1bx9_exists_S (p1bvA0 C) (p1bvA0_glue C) (S₀ + 1 + h₁ + N)
  have hS1 : 1 ≤ S := by linarith
  obtain ⟨S₁, hS₁, hd⟩ := p1bx17_maps H.Λ_open H.Nd_smooth H.Nd_eq (H.maps hu₀) (H.fixD hu₀ h0)
    (S + 1)
  obtain ⟨S₂, hS₂, hcm⟩ := p1bx17_maps H.Λ_open H.Nc_smooth H.Nc_eq (H.maps hu₀) (H.fixC hu₀ h0)
    (S + 1)
  set S' := max S₁ S₂ with hS'
  obtain ⟨ε, hε, hεb⟩ := p1bx17_small_b S'
  -- the fixed parameter
  set m : ℝ := min (min ε r) (min (ntSpA1 C) (1 / 2)) with hm
  have hm0 : 0 < m := lt_min (lt_min hε hr0) (lt_min (ntSpA1_pos C) (by norm_num))
  set c : ℂ := ((m / 2 : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = m / 2 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hcm' : ‖c‖ < m := by rw [hcn]; linarith
  have hcε : ‖c‖ < ε := hcm'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcr : ‖c‖ < r := hcm'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcA : ‖c‖ < ntSpA1 C := hcm'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcΛ : c ∈ t4kΛ := ⟨fun h => by rw [h, norm_zero] at hcn; linarith,
    hcm'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- the neighbourhood
  have hfc : ContinuousAt f u₀ :=
    (H.smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have hκc : ContinuousAt κf u₀ :=
    (H.κf_smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have c1 : ContinuousAt (fun q : QQ => q.1) u₀ := continuous_fst.continuousAt
  have c2 : ContinuousAt (fun q : QQ => q.2) u₀ := continuous_snd.continuousAt
  have c3 : ContinuousAt (fun q : QQ => (f q).1) u₀ := ContinuousAt.comp (g := Prod.fst)
    continuous_fst.continuousAt hfc
  have ev : ∀ᶠ q in 𝓝 u₀, q ∈ G ∧ ‖q.1‖ < ε ∧ ‖(f q).1‖ < ε ∧ ‖q.2‖ < r ∧
      (∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Dm (κf q) z) ≤ p1nnHs S₁) ∧
      (∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Cm (κf q) z) ≤ p1nnHs S₂) ∧
      (P1bxSmN C.δ C.h0 C.hmono hA hD q.2 → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηe q.2)) ∧
      (q.1 ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength q.1) := by
    have e1 : ∀ᶠ q in 𝓝 u₀, ‖q.1‖ < ε :=
      c1.norm.eventually (gt_mem_nhds (by change ‖u₀.1‖ < ε; rw [h0, norm_zero]; exact hε))
    have e2 : ∀ᶠ q in 𝓝 u₀, ‖(f q).1‖ < ε :=
      c3.norm.eventually (gt_mem_nhds (by change ‖(f u₀).1‖ < ε; rw [h0', norm_zero]; exact hε))
    have e3 : ∀ᶠ q in 𝓝 u₀, ‖q.2‖ < r := c2.norm.eventually (gt_mem_nhds hx₀)
    have e4 : ∀ᶠ q in 𝓝 u₀, q.1 ≠ 0 → 4 * (N : ℝ) + 2 + 2 * S₀ ≤ glLength q.1 := by
      have := eventually_le_glLength (4 * (N : ℝ) + 2 + 2 * S₀)
      have h5 : Tendsto (fun q : QQ => q.1) (𝓝 u₀) (𝓝 (0 : ℂ)) := h0 ▸ c1
      exact h5.eventually this
    filter_upwards [hGo.mem_nhds hu₀, e1, e2, e3, hκc.eventually hd, hκc.eventually hcm,
      c2.eventually hreg, e4] with q q1 q2 q3 q4 q5 q6 q7 q8
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
  obtain ⟨G₁, hG₁, hG₁o, hu₁⟩ := _root_.mem_nhds_iff.1 ev
  have hG₁G : G₁ ⊆ G := fun q hq => (hG₁ hq).1
  have hd₁ : IsScDomain (parDom ℂ EU) G₁ := (relOpen_of_isOpen hG₁o).isScDomain
  have hmix : ∀ q ∈ G₁, P1bxMix g (Dm (κf q)) (Cm (κf q)) q.1 (f q).1 c (ηe q.2) (ηe (f q).2) S :=
    fun q hq => by
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hG₁ hq
      exact H.mix q1 hS1 (hS₁.trans (le_max_left _ _)) hεb hcΛ hcε q2 q3
        (fun z hz => (q5 z hz).trans (p1nnHs_mono' (le_max_left _ _)))
        fun z hz => (q6 z hz).trans (p1nnHs_mono' (le_max_right _ _))
  -- the far parts
  have hΩ₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun z => 1 - p1bxTh S z :=
    contMDiff_const.sub (contMDiff_p1bxTh S)
  have hΩ₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun z => 1 - p1bxTh S (t4kI c z) :=
    contMDiff_const.sub ((contMDiff_p1bxTh S).comp (t4kI c).contMDiff)
  obtain ⟨G₂, hG₂o, hu₂, hG₂, -, T₁, hT₁, hT₁s⟩ := p1bx8_exists_far C hAs hA C.δ C.h0 C.hmono hD
    hG hs1 hC1 hr hcΛ hcr hcA hG₁o hu₁ hx₀ (H.smooth.of_subset hd₁ hG₁G) hx₀' g hΩ₁ H.Λ_open
    H.Nd_smooth H.Nd_eq H.holD (H.κf_smooth.of_subset hd₁ hG₁G) (H.maps hu₀)
  obtain ⟨G₃, hG₃o, hu₃, hG₃, -, T₂, hT₂, hT₂s⟩ := p1bx8_exists_far C hAs hA C.δ C.h0 C.hmono hD
    hG hs1 hC1 hr hcΛ hcr hcA hG₁o hu₁ hx₀ (H.smooth.of_subset hd₁ hG₁G) hx₀' g hΩ₂ H.Λ_open
    (Nf := fun p => t4kI c (Nc (p.1, t4kI c p.2)))
    (fun κ hκ y => by
      have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞
          (fun p : P × S2 => (p.1, t4kI c p.2)) (κ, y) :=
        contMDiffAt_fst.prodMk ((t4kI c).contMDiff.contMDiffAt.comp (κ, y) contMDiffAt_snd)
      exact (t4kI c).contMDiff.contMDiffAt.comp (κ, y)
        (ContMDiffAt.comp (κ, y) (H.Nc_smooth κ hκ (t4kI c y)) h1))
    (D := fun κ => p1bxHat c (Cm κ))
    (fun κ hκ y => congrArg (t4kI c) (H.Nc_eq κ hκ (t4kI c y)))
    (fun κ hκ => p1bx17_holo_trans (p1bx17_holo_trans (p1bx17_I_holo c) (H.holC κ hκ))
      (p1bx17_I_holo c))
    (H.κf_smooth.of_subset hd₁ hG₁G) (H.maps hu₀)
  -- the neck part
  have hd₄ : IsOpen (G₂ ∩ G₃) := hG₂o.inter hG₃o
  have h4G₁ : G₂ ∩ G₃ ⊆ G₁ := fun q hq => hG₂ hq.1
  have h4G : G₂ ∩ G₃ ⊆ G := h4G₁.trans hG₁G
  have hd₅ : IsScDomain (parDom ℂ EU) (G₂ ∩ G₃) := (relOpen_of_isOpen hd₄).isScDomain
  obtain ⟨T₃, hT₃, hT₃s⟩ := p1bx15_exists_neck C hC1 hA hD hs1 (H.neck.mono h4G) hb₀ Tg hS₀ hS hd₄
    hbs (H.κn_smooth.of_subset hd₅ h4G) hdisc
    (fun q hq => hsm _ (hG₁ (h4G₁ hq)).2.2.2.1)
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.1 (hsm _ (hG₁ (h4G₁ hq)).2.2.2.1) _
      (H.neck.lt_half q (h4G hq)))
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.2)
    (fun q hq => H.holD _ (H.maps (h4G hq))) (fun q hq => H.holC _ (H.maps (h4G hq)))
  refine ⟨G₂ ∩ G₃, fun q => T₁ q + T₂ q + T₃ q, hd₄, ⟨hu₂, hu₃⟩, h4G,
    ((hT₁.mono hd₄ inter_subset_left).add hd₄ (hT₂.mono hd₄ inter_subset_right)).add hd₄ hT₃, ?_⟩
  intro q hq w F hF hw
  have M := hmix q (h4G₁ hq)
  obtain ⟨ν, -, n2, n3, n4⟩ := hT₃s q hq F w hF hw
  have r1 := hT₁s q hq.1 (p1bx18_rel1 M) F w hF hw
  have r2 := hT₂s q hq.2 (p1bx18_rel2 M) F w hF hw
  refine ⟨p1bxF' g (Dm (κf q)) (Cm (κf q)) M.mem (ηe q.2) (ηe (f q).2) S F ν,
    (r1.add r2).add n2, fun h => p1bx16_zero M n3 n4 h, fun ha' => p1bx16_ne M n3 n4 ha'.1 ha'⟩

end Main

end GWMemoir
