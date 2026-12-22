import GWMemoir.P1NCa16

/-!
# The lift to a chart with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node, whose ghost sphere carries two marked points.

* `p1nc1_exists_ext`: the change of target in the chart at `e₂`, near the ghost map;
* **`p1nc1_liftN`**: near a point where the map of a source family is that of a section `x₀′` of a
  chart with one node up to the domain maps, there is an sc-smooth `X(s)` in the splicing core, with
  `X(s₀) = x₀′`, and a lift `P1ncLift`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Tools -/

section Tools

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2} {θ : S 0 → S2 → E2}
  {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}

/-- **The change of target in the chart at `e₂`** near the values of the ghost map, if these values
go to the chart at `e₂`. -/
theorem p1nc1_exists_ext (H : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x) {κ κ' f : p1Conf3}
    {u' : S2 → S2} (hu' : ∀ y, u' y ∈ (φp).source)
    (hbu : ∀ y, u' y = p1ng1Tg κ κ' ((φp).symm (θ s₀ (p1Mob f y)))) :
    ∃ (O : Set E2) (Ge : E2 → E2), IsOpen O ∧ (∀ y, θ s₀ y ∈ O) ∧ ContDiff ℝ ∞ Ge ∧
      (∀ v ∈ O, p1ng1Tg κ κ' ((φp).symm v) ∈ (φp).source) ∧
      ∀ v ∈ O, Ge v = φp (p1ng1Tg κ κ' ((φp).symm v)) := by
  have hc : Continuous (θ s₀) := by
    have h1 : θ s₀ = fun y => (p1NEta hA δ h0 hmono hD (x s₀) (Sum.inr y) : E2) :=
      funext fun y => (H.ghost s₀ H.far.mem y).symm
    have h2 : (fun y => (p1NEta hA δ h0 hmono hD (x s₀) (Sum.inr y) : E2)) =
        fun y => φp (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (x s₀)) (Sum.inr y)) := by
      funext y
      change _ = φp (p1NLoc.ex ⟨pt 2, _⟩)
      rw [p1cc_ex_pt2]
      exact ((φp).right_inv (s2_mem_target _ _)).symm
    rw [h1, h2]
    exact (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      ((p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (x s₀)).1).comp continuous_inr)
      fun y => p1ng1_inr_source _ y
  obtain ⟨O, Ge, h1, h2, h3, h4, h5⟩ := p1ng1_exists_ext (contMDiff_p1ng1Tg κ κ')
    (K := range (θ s₀)) (isCompact_range hc) (by
      rintro _ ⟨y, rfl⟩
      have h := hbu (p1MobInv f y)
      rw [p1Mob_p1MobInv] at h
      rw [← h]; exact hu' _)
  exact ⟨O, Ge, h1, fun y => h2 (mem_range_self y), h3, h4, h5⟩

end Tools

/-! ## 2. The lift to a chart with one node -/

section LiftN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)

local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- **A lift with values in a chart with one node.** -/
structure P1ncLiftN (κ κ' : p1Conf3) (N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)) {S : ScBanach}
    (U : Set (S 0)) (s₀ : S 0) (a c : S 0 → ℂ) (V u : S 0 → S2 → S2) (e f : p1Conf3)
    (x₀' : (p1NEuSc hB δ h0 hmono hDB) 0) (P : S 0 → ℂ × P1tcW)
    (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0) : Prop where
  lift : P1ncLift κ κ' U s₀ a c V u e f 1 P (fun _ => 1)
    (fun s y => p1NPre p1NLoc (ηB (X s)) (Sum.inl y))
    fun s y => p1NPre p1NLoc (ηB (X s)) (Sum.inr y)
  smooth : IsScSmooth U X
  base : X s₀ = x₀'
  mem_N : ∀ s ∈ U, X s ∈ N₂
  fst_lt : ∀ s ∈ U, ‖(P s).1‖ < saA1 hGC
  proj : ∀ s ∈ U, p1NProj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff (P s).1 (X s) = X s

set_option maxHeartbeats 1600000 in
-- the domain maps, the lift and the projection are combined
include hG hs1 hsB hδ0 hδ hW in
/-- **The lift to a chart with one node.** -/
theorem p1nc1_liftN {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    (HS : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x) {κ κ' e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hcc : p1Mob e (nodeU_chart.symm 1) = nodeU_chart.symm (c s₀))
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hbV : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inl y) = p1ng1Tg κ κ' (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) =
      p1ng1Tg κ κ' ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : ∃ (z : S2) (k : E2), (extChartAt 𝓘(ℝ, E2) z).symm k = pt 1 ∧
      Injective (fderiv ℝ (p1nnF z κ' (p1Pt κ' 1) x₀') k))
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hx₀' : x₀' ∈ N₂) :
    ∃ (V₁ : Set (S 0)) (P : S 0 → ℂ × P1tcW) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0),
      V₁ ⊆ U ∧ P1ncLiftN hB hDB hGC hσD κ κ' N₂ V₁ s₀ a c V (fun s y => (φp).symm (θ s y)) e f
        x₀' P X := by
  have hUo := HS.far.isOpen
  have hs₀ := HS.far.mem
  have hg := contMDiff_p1ng1Tg κ κ'
  obtain ⟨O, Ge, hOo, hθO, hGe, hOs, hO⟩ :=
    p1nc1_exists_ext HS (κ := κ) (κ' := κ') (f := f) (fun y => p1ng1_inr_source (ηB x₀') y) hbu
  -- the moved point
  have hfix : p1NPre p1NLoc (ηB x₀') (Sum.inl (pt 1)) = pt 1 := by
    have h : p1Mob κ' (p1NPre p1NLoc (ηB x₀') (Sum.inl (pt 1))) = p1Pt κ' 1 :=
      (p1NMap0_eta p1NLoc hB δ h0 hmono hDB κ' x₀').1
    rw [← p1Mob_eval] at h
    exact p1Mob_injective κ' h
  obtain ⟨U₁, w₁, hU₁o, hs₁, hU₁, hw₁, hb₁, hv₁⟩ := p1nc1_moved_one hA δ h0 hmono hD hB hDB hG hs1
    HS.far he2 (i := 1) (by decide) (Eventually.of_forall hbV) hfix hn
  have hU₁d := p1nsi_isScDomain hU₁o
  have HS₁ := HS.mono hU₁o hs₁ hU₁
  -- the domain maps
  have hw0 : IsScSmooth (F := ScBanach.const ℂ) U₁ fun s => (c s)⁻¹ :=
    IsScSmooth.comp (E := S) (F := ScBanach.const ℂ) (G := ScBanach.const ℂ) hU₁d
      (p1nsi_isScDomain isOpen_ne) (IsScSmooth.of_contDiffOn_finiteDimensional
        (p1nsi_isScDomain (isOpen_ne (x := (0 : ℂ)))) (contDiffOn_id.inv fun v hv => hv))
      HS₁.c_smooth fun s hs => HS₁.c_ne s hs
  have hU0 : ∀ s ∈ U₁, p1ttU (c s)⁻¹ = nodeU_chart.symm (c s) := fun s hs => by
    rw [p1ttU_of (inv_ne_zero (HS₁.c_ne s hs)), one_div, inv_inv]
  have hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U₁ fun s => ((c s)⁻¹, w₁ s) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => (v, (0 : ℂ))) (by fun_prop) hU₁o hw0
    have e2 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), v)) (by fun_prop) hU₁o hw₁
    refine IsScSmooth.congr hU₁d (fun s _ => ?_) (e1.add hU₁d e2)
    change ((c s)⁻¹ + 0, 0 + w₁ s) = _
    rw [add_zero, zero_add]
  have he0 : p1Mob e (pt 0) = p1ttU (c s₀)⁻¹ := by
    rw [hU0 s₀ hs₁, ← hcc, nodeSa_chi_symm_one]
  obtain ⟨V₂, P, c', hV₂, Hd⟩ := p1nc1_dom hU₁o hs₁ HS₁.a_smooth HS₁.c_smooth hws HS₁.c_ne
    HS₁.a_zero (fun h => by
      have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [he0, ← hb₁]; exact congrArg p1ttU h
      exact absurd (pt_injective (p1Mob_injective e h')) (by decide)) (e := e) (f := f)
    one_ne_zero he2 he0 hb₁.symm hcc hf2 hf
  have hc' : ∀ s ∈ V₂, c' s = 1 := fun s hs => by
    have h1 := Hd.scale hs (pt 0)
    rw [Hd.B0 s hs, p1nc1Sc_pt0 (Hd.c_ne s hs), ← hU0 s (hV₂ hs), ← Hd.A0 s hs] at h1
    have h2 := p1Mob_injective _ h1
    rw [p1nc1Sc_pt0 (Hd.c'_ne s hs), ← nodeSa_chi_symm_one] at h2
    have h3 := congrArg nodeU_chart h2
    rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h3
  have hV₂d := p1nsi_isScDomain Hd.isOpen
  have Hd₁ := Hd.congr' (c₁ := fun _ => 1) (p1cc_sm_comp (f := fun _ : ℂ => (1 : ℂ))
    contDiff_const Hd.isOpen Hd.c_smooth) hc'
  -- the lift
  have HS₂ := HS₁.mono Hd.isOpen Hd.mem hV₂
  obtain ⟨V₃, hV₃o, hs₃, hV₃, X, hX, hX0, hneck, HX⟩ := p1nc1_toN hA hG hs1 hg hOo hGe hOs hO hD hB
    hDB hGC hsB hδ0 hδ hW HS₂ Hd₁.par hθO (fun s hs => by
      change p1ng1Tg κ κ' (V s (p1Mob (p1ncDA (P s) (c s) 1) (pt 1))) = pt 1
      rw [Hd₁.A1 s hs]; exact hv₁ s (hV₂ hs)) hN₂o hadm₂ hx₀'
    (fun y => (hbV y).trans (congrArg (fun z => p1ng1Tg κ κ' (V s₀ z)) (Hd₁.DA_base y).symm))
    (fun y => (hbu y).trans (congrArg (fun z => p1ng1Tg κ κ' ((φp).symm (θ s₀ z)))
      (Hd₁.DC_base y).symm))
  have hV₃d := p1nsi_isScDomain hV₃o
  -- the projection
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₃ fun s => (P s).1 :=
    p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hV₃o
      (Hd₁.P_smooth.of_subset hV₃d hV₃)
  have hPc : ContinuousOn (fun s => ‖(P s).1‖) V₃ := hP1.isSc1.isSc0.continuousOn_base.norm
  set V₄ : Set (S 0) := V₃ ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio (saA1 hGC) with hV₄
  have hV₄o : IsOpen V₄ := hPc.isOpen_inter_preimage hV₃o isOpen_Iio
  have hs₄ : s₀ ∈ V₄ := ⟨hs₃, by
    change ‖(P s₀).1‖ < _; rw [Hd₁.P_zero, norm_zero]; exact saA1_pos hGC⟩
  have hV₄d := p1nsi_isScDomain hV₄o
  set X' : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1NProj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff (P s).1 (X s) with hX'
  have hX's : IsScSmooth V₄ X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 isCutoff_stdCutoff hV₄d
    (hP1.of_subset hV₄d inter_subset_left) (hX.of_subset hV₄d inter_subset_left) fun s hs => hs.2
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff _
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ Hd₁.P_zero).trans hX0
  have hX'c : ContinuousOn X' V₄ := hX's.isSc1.isSc0.continuousOn_base
  set V₅ : Set (S 0) := V₄ ∩ X' ⁻¹' N₂ with hV₅
  have hV₅o : IsOpen V₅ := hX'c.isOpen_inter_preimage hV₄o hN₂o
  have hs₅ : s₀ ∈ V₅ := ⟨hs₄, (congrArg (· ∈ N₂) hX'0).mpr hx₀'⟩
  have h53 : V₅ ⊆ V₃ := fun s hs => hs.1.1
  refine ⟨V₅, P, X', h53.trans (hV₃.trans (hV₂.trans hU₁)), ?_⟩
  exact
    { lift :=
        { dom := ⟨_, Hd₁.mono hV₅o hs₅ (h53.trans hV₃)⟩
          neck := by
            obtain ⟨ε, h₁, Hy, hd⟩ := hneck
            exact ⟨ε, h₁, Hy, fun s hs => hd s (h53 hs)⟩
          par := fun s hs => (HX s (h53 hs)).2.1
          rel := fun s hs => by
            obtain ⟨m1, -, m3⟩ := HX s (h53 hs)
            refine ⟨fun h => ?_, fun h w => ?_⟩
            · rw [hX'z s ((Hd₁.zero s (hV₃ (h53 hs))).1 h)]
              exact m3.zero h
            · have ha' : (P s).1 ≠ 0 := fun h' => h ((Hd₁.zero s (hV₃ (h53 hs))).2 h')
              obtain ⟨ζ, hζ⟩ := hadm₂ _ m1
              obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.2
              refine Eq.trans ?_ (m3.ne h w)
              rw [p1ncPair_one, p1ncPair_one]
              exact p1inw_gl_proj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff hsB ha' hs.1.2 (X s)
                hζ hζ' w }
      smooth := hX's.of_subset (p1nsi_isScDomain hV₅o) inter_subset_left
      base := hX'0
      mem_N := fun s hs => hs.2
      fst_lt := fun s hs => hs.1.2
      proj := fun s hs => congrArg (fun L => L (X s))
        (p1NProj_idem hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff hs.1.2) }

end LiftN

end GWMemoir
