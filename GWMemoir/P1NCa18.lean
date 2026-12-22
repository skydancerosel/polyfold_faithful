import GWMemoir.P1NCa17
import GWMemoir.P1TCa15

/-!
# The lift to a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node, whose ghost sphere carries two marked points.

The corner chart has the parameters `(a₁, a₂)`; the point has `a₁ ≠ 0`, `a₂ = 0`.  The new
parameters are `a₂′ = P₁` and `a₁′` with `c(a₁′) = c′`.

* `p1nc1_V_low`, `p1nc1_OA_fix`: the maps of a corner chart on the first sphere;
* `p1nc1_par_a`: the parameter `a₁′` as an sc-smooth function;
* **`p1nc1_liftC`**: near a point where the map of a source family is that of a point `(a₁′, 0, ξ′)`
  of a corner chart up to the domain maps, there is an sc-smooth map `Q(s)` into the set of the
  chart with `Q(s₀) = (a₁′, 0, ξ′)`, and a lift `P1ncLift`.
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

/-! ## 1. The maps of a corner chart on the first sphere -/

section Low

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- Away from the first node the glued map is the map of the first sphere. -/
lemma p1nc1_V_low {a : ℂ} (ha : a ∈ t4kΛ) (ξ : (ntEuSc C) 0) {y : S2} (hy : p1nsHt y ≤ 4 / 5) :
    p1nc1V a ξ y = p1ccUx ξ (NTSph.comp chain3.k 0 y) :=
  p1ns_gl_far isCutoff_stdCutoff ha _ hy

/-- The marked points of the first sphere are fixed. -/
lemma p1nc1_OA_fix (ξ : (ntEuSc C) 0) {i : Fin 3} (hi : i ≠ 2) :
    p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 ξ)) (Sum.inl (pt i)) = pt i := by
  obtain ⟨e0, e1⟩ := p1cc_eta_sig hσ ξ
  rw [p1ccUx_OA_inl, p1ccUx_A]
  fin_cases i
  · change p1NLoc.ex ⟨pt 0, (ntocEta C ξ (NTSph.comp chain3.k 0 (pt 0)) : E2)⟩ = pt 0
    rw [e0]; exact p1NLoc.ex_zero _
  · change p1NLoc.ex ⟨pt 1, (ntocEta C ξ (NTSph.comp chain3.k 0 (pt 1)) : E2)⟩ = pt 1
    rw [e1]; exact p1NLoc.ex_zero _
  · exact absurd rfl hi

end Low

/-! ## 2. The parameter `a₁′` -/

/-- **`a₁′` with `c(a₁′) = c′`** near a point `b ≠ 0`. -/
theorem p1nc1_par_a {b : ℂ} (hb : b ∈ t4kΛ) (hbη : ‖sdnl_cZ b‖ < sdnl_η) {S : ScBanach}
    {U : Set (S 0)} (hU : IsOpen U) {s₀ : S 0} (hs₀ : s₀ ∈ U) {c' : S 0 → ℂ}
    (hc' : IsScSmooth (F := ScBanach.const ℂ) U c') (hc₀ : c' s₀ = nodeSa_c b) :
    ∃ (U' : Set (S 0)) (A : S 0 → ℂ), IsOpen U' ∧ s₀ ∈ U' ∧ U' ⊆ U ∧
      IsScSmooth (F := ScBanach.const ℂ) U' A ∧ A s₀ = b ∧
      ∀ s ∈ U', A s ∈ t4kΛ ∧ c' s = nodeSa_c (A s) := by
  have hcb : sdnl_cZ b = nodeSa_c b := sdnl_cZ_eq hb.1
  have hb0 : sdnl_cZ b ≠ 0 := fun h => hb.1 (p1pm_cZ_eq_zero.1 h)
  rw [← hcb] at hc₀
  set D : Set ℂ := {k | (k / sdnl_cZ b, b) ∈ p1pmDom} with hD
  have hιs : ContDiff ℝ ∞ fun k : ℂ => (k / sdnl_cZ b, b) :=
    (contDiff_id.div_const _).prodMk contDiff_const
  have hDo : IsOpen D := p1pm_isOpen_dom.preimage hιs.continuous
  have h0D : sdnl_cZ b ∈ D := by
    refine ⟨by rw [div_self hb0]; exact one_ne_zero, ?_⟩
    simp only
    rw [div_self hb0, one_mul]; exact hbη
  have hKc : ContinuousOn c' U := (hc' 0).continuousOn_base
  have hV₁o : IsOpen (U ∩ c' ⁻¹' D) := hKc.isOpen_inter_preimage hU hDo
  have hV₁d := p1nsi_isScDomain hV₁o
  have hs₁ : s₀ ∈ U ∩ c' ⁻¹' D := ⟨hs₀, (congrArg (· ∈ D) hc₀).mpr h0D⟩
  set A : S 0 → ℂ := fun s => p1pm (c' s / sdnl_cZ b) b with hA
  have hpm : ContDiffOn ℝ ∞ (fun k : ℂ => p1pm (k / sdnl_cZ b) b) D :=
    p1pm_contDiffOn.comp (g := fun p : ℂ × ℂ => p1pm p.1 p.2) hιs.contDiffOn fun k hk => hk
  have hAs : IsScSmooth (F := ScBanach.const ℂ) (U ∩ c' ⁻¹' D) A :=
    (IsScSmooth.of_contDiffOn_finiteDimensional (E := ScBanach.const ℂ)
      (p1nsi_isScDomain hDo) hpm).comp hV₁d (p1nsi_isScDomain hDo)
      (hc'.of_subset hV₁d inter_subset_left) fun s hs => hs.2
  have hA0 : A s₀ = b := by
    have e1 : A s₀ = p1pm (sdnl_cZ b / sdnl_cZ b) b :=
      congrArg (fun k => p1pm (k / sdnl_cZ b) b) hc₀
    rw [e1, div_self hb0, p1pm_one]
  have hAc : ContinuousOn A (U ∩ c' ⁻¹' D) := (hAs 0).continuousOn_base
  have hV₂o := hAc.isOpen_inter_preimage hV₁o isOpen_t4kΛ
  refine ⟨_, A, hV₂o, ⟨hs₁, (congrArg (· ∈ t4kΛ) hA0).mpr hb⟩,
    inter_subset_left.trans inter_subset_left,
    hAs.of_subset (p1nsi_isScDomain hV₂o) inter_subset_left, hA0, fun s hs => ⟨hs.2, ?_⟩⟩
  have hs2 : A s ∈ t4kΛ := hs.2
  rw [← sdnl_cZ_eq hs2.1, hA]
  simp only
  rw [p1pm_cZ hs.1.2, div_mul_cancel₀ _ hb0]

/-! ## 3. The lift -/

section LiftC

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hL : C.L = p1NLoc)
  (hD : P1NDense hA C.δ C.h0 C.hmono) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)

/-- **A lift with values in a corner chart** near a point with `a₁ ≠ 0`, `a₂ = 0`. -/
structure P1ncLiftC (C : NTChart chain3 ntCentre3) (κ κ' : p1Conf3) (r' : ℝ) {S : ScBanach}
    (U : Set (S 0)) (s₀ : S 0) (a c : S 0 → ℂ) (V u : S 0 → S2 → S2) (e f : p1Conf3)
    (q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0) (P : S 0 → ℂ × P1tcW)
    (Q : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0) : Prop where
  lift : P1ncLift κ κ' U s₀ a c V u e f (nodeSa_c q₀'.1.1) P (fun s => nodeSa_c (Q s).1.1)
    (fun s => p1nc1V (Q s).1.1 (Q s).2) fun s => p1nc1U (Q s).2
  smooth : IsScSmooth (F := parDom (ℂ × ℂ) (ntEuSc C)) U Q
  base : Q s₀ = q₀'
  mem_O : ∀ s ∈ U, Q s ∈ p1cuO C isCutoff_stdCutoff r'
  fst_ne : ∀ s ∈ U, (Q s).1.1 ≠ 0
  snd : ∀ s ∈ U, (Q s).1.2 = (P s).1

set_option maxHeartbeats 1600000 in
-- the domain maps, the lift and the projection are combined
include hG hs1 h1 hσ hL hW in
/-- **The lift to a corner chart**, near a point with `a₁ ≠ 0`, `a₂ = 0`. -/
theorem p1nc1_liftC {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
    (HS : P1ncSrc hA C.δ C.h0 C.hmono hD U s₀ V θ a c x) {κ κ' e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {r' : ℝ} {q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (hq₀' : q₀' ∈ p1cuO C isCutoff_stdCutoff r')
    (h₁ : q₀'.1.1 ≠ 0) (h₂ : q₀'.1.2 = 0)
    (hcc : p1Mob e (nodeU_chart.symm (nodeSa_c q₀'.1.1)) = nodeU_chart.symm (c s₀))
    (hbV : ∀ y, p1nc1V q₀'.1.1 q₀'.2 y = p1ng1Tg κ κ' (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1nc1U q₀'.2 y = p1ng1Tg κ κ' ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : ∀ i : Fin 3, i ≠ 2 → ∃ (z : S2) (k : E2), (extChartAt 𝓘(ℝ, E2) z).symm k = pt i ∧
      Injective (fderiv ℝ (p1nnF z κ' (p1Pt κ' i) (p1ccOA hσ 0 q₀'.2)) k))
    {N₂ : Set ((p1ccE2 C) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C x) ζ)
    (hx₀' : p1ccPB h1 q₀'.2 ∈ N₂) :
    ∃ (V₁ : Set (S 0)) (P : S 0 → ℂ × P1tcW) (Q : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0),
      V₁ ⊆ U ∧ P1ncLiftC C κ κ' r' V₁ s₀ a c V (fun s y => (φp).symm (θ s y)) e f q₀' P Q := by
  have hs₀ := HS.far.mem
  have hg := contMDiff_p1ng1Tg κ κ'
  obtain ⟨m1, m2, m3, m4⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 hq₀'
  have hbA : ‖q₀'.1.1‖ < ntSpA1 C := lt_of_le_of_lt (norm_fst_le q₀'.1) m1
  have hbΛ : q₀'.1.1 ∈ t4kΛ := ⟨h₁, ntSpA1_half C hbA⟩
  obtain ⟨O, Ge, hOo, hθO, hGe, hOs, hO⟩ :=
    p1nc1_exists_ext HS (κ := κ) (κ' := κ') (f := f) (u' := p1nc1U q₀'.2) (fun y => by
      rw [p1nc1_U_eq]; exact (φp).map_target (s2_mem_target _ _)) hbu
  -- the moved points
  have hlow : ∀ i : Fin 3, i ≠ 2 → ∀ᶠ y in 𝓝 (pt i : S2), p1nsHt y ≤ 4 / 5 := fun i hi => by
    have h : p1nsHt (pt i : S2) < 4 / 5 := by
      fin_cases i
      · exact p1nsHt_pt0.trans_lt (by norm_num)
      · exact p1nsHt_pt1.trans_lt (by norm_num)
      · exact absurd rfl hi
    exact (contMDiff_p1nsHt.continuous.continuousAt.eventually (gt_mem_nhds h)).mono
      fun y hy => le_of_lt hy
  obtain ⟨U₁, w, hU₁o, hs₁, hU₁, hws, hw01, hb0, hb1, hv⟩ := p1nc1_moved hA C.δ C.h0 C.hmono hD
    (p1csA1_isStdNeck C) (p1ccD1 C) hG hs1 HS.far he2 (x₀' := p1ccOA hσ 0 q₀'.2)
    (fun i hi => (hlow i hi).mono fun y hy => by
      rw [← hbV, p1nc1_V_low hbΛ _ hy]; exact p1ccUx_OA_inl hσ q₀'.2 y)
    (fun i hi => p1nc1_OA_fix hσ q₀'.2 hi) hn
  have HS₁ := HS.mono hU₁o hs₁ hU₁
  -- the domain maps
  obtain ⟨V₂, P, c', hV₂, Hd⟩ := p1nc1_dom hU₁o hs₁ HS₁.a_smooth HS₁.c_smooth hws HS₁.c_ne
    HS₁.a_zero hw01 (e := e) (f := f) (nodeSa_c_ne_zero q₀'.1.1) he2 hb0 hb1 hcc hf2 hf
  -- the parameter `a₁′`
  obtain ⟨V₃, A₁, hV₃o, hs₃, hV₃, hA₁s, hA₁0, hA₁⟩ := p1nc1_par_a hbΛ
    (p1tc1_cZ_small C h1 h₁ hbA) Hd.isOpen Hd.mem Hd.c'_smooth Hd.c'_base
  have Hd₃ := Hd.mono hV₃o hs₃ hV₃
  have HS₃ := HS₁.mono hV₃o hs₃ (hV₃.trans hV₂)
  -- the lift
  obtain ⟨V₄, hV₄o, hs₄, hV₄, ξ, hξ, hneck, Hξ⟩ := p1nc1_toC hA hG hs1 hg hOo hGe hOs hO h1 hσ hD
    hW HS₃ Hd₃.par hA₁s (fun s hs => (hA₁ s hs).1) (fun s hs => (hA₁ s hs).2) hθO
    (fun s hs => by
      change p1ng1Tg κ κ' (V s (p1Mob (p1ncDA (P s) (c s) (c' s)) (pt 0))) = pt 0
      rw [Hd₃.A0 s hs]; exact (hv s (hV₂ (hV₃ hs))).1)
    (fun s hs => by
      change p1ng1Tg κ κ' (V s (p1Mob (p1ncDA (P s) (c s) (c' s)) (pt 1))) = pt 1
      rw [Hd₃.A1 s hs]; exact (hv s (hV₂ (hV₃ hs))).2) hN₂o hadm₂ hx₀'
    (fun y => by
      rw [hA₁0]
      exact (hbV y).trans (congrArg (fun z => p1ng1Tg κ κ' (V s₀ z)) (Hd₃.DA_base y).symm))
    (fun y => (hbu y).trans (congrArg (fun z => p1ng1Tg κ κ' ((φp).symm (θ s₀ z)))
      (Hd₃.DC_base y).symm))
  have hV₄d := p1nsi_isScDomain hV₄o
  -- the projection
  have hP4 := Hd₃.P_smooth.of_subset hV₄d hV₄
  have hqs : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) V₄
      fun s => ((A₁ s, ((P s).1, ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => ((v, ((0 : ℂ), ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar))
      (by fun_prop) hV₄o (hA₁s.of_subset hV₄d hV₄)
    have e2 := p1cc_sm_comp (f := fun v : ℂ × P1tcW =>
      (((0 : ℂ), (v.1, ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar)) (by fun_prop) hV₄o hP4
    refine IsScSmooth.congr hV₄d (fun s _ => ?_) (e1.add hV₄d e2)
    change ((A₁ s + 0, (0 + (P s).1, ((0 : ℂ) + 0, (0 : ℂ) + 0))) : ℂ × p1ccPar) = _
    simp
  have hqc : ContinuousOn (fun s => ‖(A₁ s, (P s).1)‖) V₄ :=
    (((hA₁s 0).continuousOn_base.mono hV₄).prodMk (hP4 0).continuousOn_base.fst).norm
  set V₅ : Set (S 0) := V₄ ∩ (fun s => ‖(A₁ s, (P s).1)‖) ⁻¹' Iio (ntSpA1 C) with hV₅
  have hV₅o : IsOpen V₅ := hqc.isOpen_inter_preimage hV₄o isOpen_Iio
  have hV₅d := p1nsi_isScDomain hV₅o
  have hq1 : (A₁ s₀, (P s₀).1) = q₀'.1 := Prod.ext hA₁0 (Hd₃.P_zero.trans h₂.symm)
  have hs₅ : s₀ ∈ V₅ := ⟨hs₄, by change ‖_‖ < _; rw [hq1]; exact m1⟩
  set Q : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0 := fun s =>
    p1ccPrj C isCutoff_stdCutoff (A₁ s, ((P s).1, ((0 : ℂ), (0 : ℂ)))) (ξ s) with hQ
  have hQs : IsScSmooth (F := parDom (ℂ × ℂ) (ntEuSc C)) V₅ Q :=
    p1ccPrj_smooth C isCutoff_stdCutoff hV₅o (hqs.of_subset hV₅d inter_subset_left)
      (hξ.of_subset hV₅d inter_subset_left) fun s hs => hs.2
  have hu : ∀ ζ : (ntEuSc C) 0, ntExp ntCentre3 p1NLoc (ntocEta C ζ) = p1ccUx ζ := fun _ => rfl
  -- the maps after the projection
  have hpr0 : ∀ s ∈ V₅, (P s).1 = 0 →
      p1nc1V (A₁ s) (Q s).2 = p1nc1V (A₁ s) (ξ s) ∧ p1nc1U (Q s).2 = p1nc1U (ξ s) :=
      fun s hs h => by
    refine p1ncPair_inj (c := nodeSa_c (A₁ s)) ?_
    rw [p1nc1_pair_eq, p1nc1_pair_eq]
    exact funext fun t => p1ij_gl10_proj C h1 isCutoff_stdCutoff (a := (A₁ s, (P s).1)) hs.2
      (hA₁ s (hV₄ hs.1)).1.1 (ξ s) h t
  have hQ0 : Q s₀ = q₀' := by
    refine Prod.ext hq1 ?_
    have hξ0 : P1ncPair (p1nc1V q₀'.1.1 (ξ s₀)) (p1nc1U (ξ s₀)) (nodeSa_c q₀'.1.1) =
        P1ncPair (p1nc1V q₀'.1.1 q₀'.2) (p1nc1U q₀'.2) (nodeSa_c q₀'.1.1) := by
      obtain ⟨r1, r2⟩ := (Hξ s₀ hs₄).2.zero HS.a_zero
      rw [hA₁0] at r1
      have k1 : p1nc1V q₀'.1.1 (ξ s₀) = p1nc1V q₀'.1.1 q₀'.2 := funext fun y => by
        rw [r1 y, hbV y]
        exact congrArg (fun z => p1ng1Tg κ κ' (V s₀ z)) (Hd₃.DA_base y)
      have k2 : p1nc1U (ξ s₀) = p1nc1U q₀'.2 := funext fun y => by
        rw [r2 y, hbu y]
        exact congrArg (fun z => p1ng1Tg κ κ' ((φp).symm (θ s₀ z))) (Hd₃.DC_base y)
      rw [k1, k2]
    rw [p1nc1_pair_eq, p1nc1_pair_eq] at hξ0
    have hQ2 : (Q s₀).2 = ntProj C isCutoff_stdCutoff (p1ccrPar q₀'.1) (ξ s₀) := by
      change ntProj C isCutoff_stdCutoff (p1ccrPar (A₁ s₀, (P s₀).1)) (ξ s₀) = _
      rw [hq1]
    rw [hQ2]
    refine p1ci_inj10 C h1 hL isCutoff_stdCutoff p1Std (a := q₀'.1) m1
      (congrArg (fun L => L (ξ s₀)) (ntProj_idem C isCutoff_stdCutoff (p1ci_norm_par C m1))) m2 h₁
      (funext fun t => ?_)
    change p1Mob p1Std (p1cgGl10 (ntExp ntCentre3 C.L _) _ _ t) =
      p1Mob p1Std (p1cgGl10 (ntExp ntCentre3 C.L _) _ _ t)
    rw [hL, p1ij_gl10_proj C h1 isCutoff_stdCutoff (a := q₀'.1) m1 h₁ (ξ s₀) h₂ t]
    exact congrArg (p1Mob p1Std) (congrFun hξ0 t)
  have hQc : ContinuousOn Q V₅ := (hQs 0).continuousOn_base
  set V₆ : Set (S 0) := V₅ ∩ Q ⁻¹' {q | ‖q.2‖ < r' ∧ ‖q.1‖ < p1cuRho C} with hV₆
  have hV₆o : IsOpen V₆ := hQc.isOpen_inter_preimage hV₅o
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))
  have hs₆ : s₀ ∈ V₆ := ⟨hs₅, by change _ ∧ _; rw [hQ0]; exact ⟨m3, m4⟩⟩
  have h64 : V₆ ⊆ V₄ := fun s hs => hs.1.1
  have h63 : V₆ ⊆ V₃ := h64.trans hV₄
  have hV₆d := p1nsi_isScDomain hV₆o
  have hcs : ∀ s ∈ V₆, c' s = nodeSa_c (Q s).1.1 := fun s hs => (hA₁ s (h63 hs)).2
  have Hd₆ := (Hd₃.mono hV₆o hs₆ h63).congr' (c₁ := fun s => nodeSa_c (Q s).1.1)
    (IsScSmooth.congr hV₆d (fun s hs => hcs s hs) ((Hd₃.mono hV₆o hs₆ h63).c'_smooth)) hcs
  refine ⟨V₆, P, Q, h63.trans (hV₃.trans (hV₂.trans hU₁)), ?_⟩
  exact
    { lift :=
        { dom := ⟨_, Hd₆⟩
          neck := by
            obtain ⟨ε, h₁', Hy, hd⟩ := hneck
            rw [show c' s₀ = nodeSa_c (Q s₀).1.1 from hcs s₀ hs₆] at Hy
            refine ⟨ε, h₁', Hy, fun s hs => ?_⟩
            have h := hd s (h64 hs)
            simp only [hcs s hs, hcs s₀ hs₆] at h
            exact h
          par := fun s hs => (Hξ s (h64 hs)).1
          rel := fun s hs => by
            have hR := (Hξ s (h64 hs)).2
            have hcs' := hcs s hs
            have hA : p1ncCA ((P s).1, ((P s).2, (c' s, c s))) =
                p1ncDA (P s) (c s) (nodeSa_c (Q s).1.1) := by rw [hcs']; rfl
            rw [hA] at hR
            refine ⟨fun h => ?_, fun h w => ?_⟩
            · obtain ⟨k1, k2⟩ := hpr0 s hs.1 ((Hd₃.zero s (h63 hs)).1 h)
              have h' := hR.zero h
              rw [← k1, ← k2] at h'
              exact h'
            · have ha' : (P s).1 ≠ 0 := fun h' => h ((Hd₃.zero s (h63 hs)).2 h')
              refine Eq.trans ?_ (hR.ne h w)
              change p1NGl _ _ (P1ncPair (p1nc1V (A₁ s) (Q s).2) (p1nc1U (Q s).2)
                (nodeSa_c (A₁ s))) w = _
              rw [p1nc1_pair_eq, p1nc1_pair_eq]
              exact p1ij_gl11_proj C h1 isCutoff_stdCutoff (a := (A₁ s, (P s).1)) hs.1.2
                (hA₁ s (h63 hs)).1.1 (ξ s) ha' w }
      smooth := hQs.of_subset hV₆d inter_subset_left
      base := hQ0
      mem_O := fun s hs => (p1cuO_mem_iff C isCutoff_stdCutoff).2 ⟨hs.1.2,
        congrArg (fun L => L (ξ s)) (ntProj_idem C isCutoff_stdCutoff (p1ci_norm_par C hs.1.2)),
        hs.2⟩
      fst_ne := fun s hs => (hA₁ s (h63 hs)).1.1
      snd := fun s hs => rfl }

end LiftC

end GWMemoir
