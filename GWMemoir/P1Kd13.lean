import GWMemoir.P1Kd12

/-!
# The lifts between charts on the chain and charts at nodal centres, with their parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39.

The lifts of `GWMemoir.P1Hw8` and `GWMemoir.P1Hw9` with the sc-smooth parameters `P(s)` of the
domain maps `D_{P(s)}`, `C_{P(s)}`, which enter the data of the fibre maps.

* **`p1kd13_liftN`**: the lift to a chart at a twisted nodal centre;
* **`p1kd13_liftC`**: the lift to a twisted chart on the chain near `a₁ ≠ 0 = a₂`;
* `P1hwLiftN.lf`, `P1hwLiftC.lf`: these lifts as lifts between families of twisted maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Values in a chart at a nodal centre -/

section LiftN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 1600000 in
-- the lift is combined with the projection
include hG hs1 hGC hsB hδ0 hδ hW in
/-- **The lift to a chart at a twisted nodal centre**, with the parameters of its domain maps. -/
theorem p1kd13_liftN {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    {cs ds : Q → S2 → p1Conf3} {Λs : Set Q} {b : S 0 → Q} {Ts : S 0 → P1hdTw twoSpheres} {ρ : ℝ}
    (HS : P1hwSrc U s₀ V θ a c x cs ds Λs b Ts ρ) (T' : P1hdTw twoSpheres) {e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hcc : p1Mob e (nodeU_chart.symm 1) = nodeU_chart.symm (c s₀))
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hbV : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      p1Mob (cs (b s₀) (p1Mob e y)) (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      p1Mob (ds (b s₀) (p1Mob f y)) ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀') (pt 1)))
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hx₀' : x₀' ∈ N₂) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (V₁ : Set (S 0)) (P : S 0 → ℂ × P1tcW) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0),
      V₁ ⊆ U ∧ IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V₁ P ∧
      P1hwLiftN hB hDB hGC hσD T' N₂ η₀ V₁ s₀ Ts
        (fun s => P1ncPair (V s) (fun y => (φp).symm (θ s y)) (c s)) a f x₀' (fun s => (P s).1) X
        (fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))
        := by
  obtain ⟨V₄, P, X, hV₄o, hs₄, hV₄, hPs, hX, hP0, hX0, HX⟩ := p1hw_liftN_core hA hG hs1 hD hB hDB
    hGC hsB hδ0 hδ hW HS T' he2 hf2 hcc hf hbV hbu hn hN₂o hadm₂ hx₀'
  have hV₄d := p1nsi_isScDomain hV₄o
  -- the projection
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₄ fun s => (P s).1 :=
    p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hV₄o
      hPs
  have hPc : ContinuousOn (fun s => ‖(P s).1‖) V₄ := hP1.isSc1.isSc0.continuousOn_base.norm
  set V₅ : Set (S 0) := V₄ ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio (min η₀ (saA1 hGC)) with hV₅
  have hV₅o : IsOpen V₅ := hPc.isOpen_inter_preimage hV₄o isOpen_Iio
  have hs₅ : s₀ ∈ V₅ := ⟨hs₄, by
    change ‖(P s₀).1‖ < _; rw [hP0, norm_zero]; exact lt_min hη₀ (saA1_pos hGC)⟩
  have hV₅d := p1nsi_isScDomain hV₅o
  have hlt : ∀ s ∈ V₅, ‖(P s).1‖ < saA1 hGC := fun s hs =>
    lt_of_lt_of_le hs.2 (min_le_right _ _)
  set X' : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1NProj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff (P s).1 (X s) with hX'
  have hX's : IsScSmooth V₅ X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 isCutoff_stdCutoff hV₅d
    (hP1.of_subset hV₅d inter_subset_left)
    (hX.of_subset hV₅d inter_subset_left) hlt
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff _
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ hP0).trans hX0
  have hX'c : ContinuousOn X' V₅ := hX's.isSc1.isSc0.continuousOn_base
  set V₆ : Set (S 0) := V₅ ∩ X' ⁻¹' N₂ with hV₆
  have hV₆o : IsOpen V₆ := hX'c.isOpen_inter_preimage hV₅o hN₂o
  have hs₆ : s₀ ∈ V₆ := ⟨hs₅, (congrArg (· ∈ N₂) hX'0).mpr hx₀'⟩
  have hV₆d := p1nsi_isScDomain hV₆o
  have h64 : V₆ ⊆ V₄ := fun s hs => hs.1.1
  refine ⟨V₆, P, X', h64.trans hV₄, hPs.of_subset hV₆d h64, ?_⟩
  exact
    { isOpen := hV₆o
      mem := hs₆
      fst_smooth := hP1.of_subset hV₆d h64
      snd_smooth := hX's.of_subset hV₆d inter_subset_left
      fst_base := hP0
      snd_base := hX'0
      mem_N := fun s hs => hs.2
      fst_lt := fun s hs => ⟨lt_of_lt_of_le hs.1.2 (min_le_left _ _), hlt s hs.1⟩
      proj := fun s hs => congrArg (fun L => L (X s))
        (p1NProj_idem hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff (hlt s hs.1))
      rel := fun s hs => by
        refine (HX s (h64 hs)).2.congr (fun h => by rw [hX'z s h]) fun ha' y => ?_
        have m1 := (HX s (h64 hs)).1
        obtain ⟨ζ, hζ⟩ := hadm₂ _ m1
        obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.2
        exact p1inw_gl_proj hB δ h0 hmono hDB hGC hσD isCutoff_stdCutoff hsB ha' (hlt s hs.1)
          (X s) hζ hζ' y }

/-- The lift as a lift between two families of twisted maps. -/
theorem P1hwLiftN.lf {T' : P1hdTw twoSpheres} {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} {η₀ : ℝ}
    {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {T : Q → P1hdTw twoSpheres} {l : S 0 → Q}
    {W : S 0 → twoSpheres.S → S2} {a : S 0 → ℂ} {f : p1Conf3}
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} {P : S 0 → ℂ × P1tcW}
    {X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0} {Λ : Set Q}
    (L : P1hwLiftN hB hDB hGC hσD T' N₂ η₀ U s₀ (fun s => T (l s)) W a f x₀' (fun s => (P s).1) X
      (fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)))
    (hPs : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U P)
    (has : IsScSmooth (F := ScBanach.const ℂ) U a) (hls : IsScSmooth (F := ScBanach.const Q) U l)
    (hl : ∀ s ∈ U, l s ∈ Λ) :
    P1kdLf T (fun _ : ℂ => T') Λ univ U s₀ a l a f W (fun s => p1NPre p1NLoc (ηB (X s))) P where
  isOpen := L.isOpen
  mem := L.mem
  a_smooth := has
  l_smooth := hls
  k_smooth := has
  P_smooth := hPs
  l_mem := hl
  k_mem _ _ := mem_univ _
  P_zero := L.fst_base
  rel := L.rel

end LiftN

/-! ## 2. Values in a chart on the chain -/

section LiftC

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hL : C.L = p1NLoc)
  (hD : P1NDense hA C.δ C.h0 C.hmono) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {A' : P1hdTw chain3.X} {ρ' : ℝ} (hA' : P1hhFlat A' ρ') (hρ1 : ρ' ≤ 1) {σ' : ℝ}
  (hσ' : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ' → Real.exp (-Real.pi * glLength a) ≤ ρ')

set_option maxHeartbeats 1600000 in
-- the lift is combined with the projection
include hG hs1 h1 hσ hL hW hρ1 hσ' in
/-- **The lift to a twisted chart on the chain**, near a point with `a₁ ≠ 0`, `a₂ = 0`, with the
parameters of its domain maps. -/
theorem p1kd13_liftC {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
    {cs ds : Q → S2 → p1Conf3} {Λs : Set Q} {b : S 0 → Q} {Ts : S 0 → P1hdTw twoSpheres} {ρ : ℝ}
    (HS : P1hwSrc U s₀ V θ a c x cs ds Λs b Ts ρ) {e f : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) (hf2 : p1Mob f (pt 2) = pt 2)
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {r' : ℝ} {q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
    (hq₀' : q₀' ∈ p1cuO C isCutoff_stdCutoff r' ∩ {q | ‖q.1‖ < σ'})
    (h₁ : q₀'.1.1 ≠ 0) (h₂ : q₀'.1.2 = 0)
    (hcc : p1Mob e (nodeU_chart.symm (nodeSa_c q₀'.1.1)) = nodeU_chart.symm (c s₀))
    (hbV : ∀ y, p1Mob (p1hfC (p1hhT1 A') q₀'.1.1 y) (p1nc1V q₀'.1.1 q₀'.2 y) =
      p1Mob (cs (b s₀) (p1Mob e y)) (V s₀ (p1Mob e y)))
    (hbu : ∀ y, p1Mob (p1hhCmp A' 2 y) (p1nc1U q₀'.2 y) =
      p1Mob (ds (b s₀) (p1Mob f y)) ((φp).symm (θ s₀ (p1Mob f y))))
    (hn : ∀ i : Fin 3, i ≠ 2 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C) (p1hhCmp A' 0)
        (p1ccOA hσ 0 q₀'.2)) (pt i)))
    {N₂ : Set ((p1ccE2 C) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C x) ζ)
    (hx₀' : p1ccPB h1 q₀'.2 ∈ N₂) :
    ∃ (V₁ : Set (S 0)) (P : S 0 → ℂ × P1tcW) (Y : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0),
      V₁ ⊆ U ∧ IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V₁ P ∧
      (∀ s ∈ V₁, (Y s).1.2 = (P s).1) ∧ (P s₀).1 = 0 ∧ P1hwLiftC hA' r' σ' V₁ s₀ Ts
        (fun s => P1ncPair (V s) (fun y => (φp).symm (θ s y)) (c s)) a f q₀' Y
        (fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
        (fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) := by
  obtain ⟨m1, m2, m3, m4⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 hq₀'.1
  have hbA : ‖q₀'.1.1‖ < ntSpA1 C := lt_of_le_of_lt (norm_fst_le q₀'.1) m1
  obtain ⟨V₄, P, A₁, ξ, hV₄o, hs₄, hV₄, hP4, hA₁s, hξ, hP0, hA₁0, ⟨hb1, hb2⟩, Hξ⟩ :=
    p1hw_liftC_core hA hG hs1 h1 hσ hD hW hA' hρ1 hσ' HS he2 hf2 hf h₁ hbA
      ((norm_fst_le q₀'.1).trans_lt hq₀'.2) hcc hbV hbu hn hN₂o hadm₂ hx₀'
  have hV₄d := p1nsi_isScDomain hV₄o
  -- the projection
  have hqs : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) V₄
      fun s => ((A₁ s, ((P s).1, ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar) := by
    have e1 := p1cc_sm_comp (f := fun v : ℂ => ((v, ((0 : ℂ), ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar))
      (by fun_prop) hV₄o hA₁s
    have e2 := p1cc_sm_comp (f := fun v : ℂ × P1tcW =>
      (((0 : ℂ), (v.1, ((0 : ℂ), (0 : ℂ)))) : ℂ × p1ccPar)) (by fun_prop) hV₄o hP4
    refine IsScSmooth.congr hV₄d (fun s _ => ?_) (e1.add hV₄d e2)
    change ((A₁ s + 0, (0 + (P s).1, ((0 : ℂ) + 0, (0 : ℂ) + 0))) : ℂ × p1ccPar) = _
    simp
  have hqc : ContinuousOn (fun s => ‖(A₁ s, (P s).1)‖) V₄ :=
    ((hA₁s 0).continuousOn_base.prodMk (hP4 0).continuousOn_base.fst).norm
  set V₅ : Set (S 0) := V₄ ∩ (fun s => ‖(A₁ s, (P s).1)‖) ⁻¹' Iio (ntSpA1 C) with hV₅
  have hV₅o : IsOpen V₅ := hqc.isOpen_inter_preimage hV₄o isOpen_Iio
  have hV₅d := p1nsi_isScDomain hV₅o
  have hq1 : (A₁ s₀, (P s₀).1) = q₀'.1 := Prod.ext hA₁0 (hP0.trans h₂.symm)
  have hs₅ : s₀ ∈ V₅ := ⟨hs₄, by change ‖_‖ < _; rw [hq1]; exact m1⟩
  set Y : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0 := fun s =>
    p1ccPrj C isCutoff_stdCutoff (A₁ s, ((P s).1, ((0 : ℂ), (0 : ℂ)))) (ξ s) with hY
  have hYs : IsScSmooth (F := parDom (ℂ × ℂ) (ntEuSc C)) V₅ Y :=
    p1ccPrj_smooth C isCutoff_stdCutoff hV₅o (hqs.of_subset hV₅d inter_subset_left)
      (hξ.of_subset hV₅d inter_subset_left) fun s hs => hs.2
  have hY0 : Y s₀ = q₀' := by
    refine Prod.ext hq1 ?_
    have hξ0 : P1ncPair (p1nc1V q₀'.1.1 (ξ s₀)) (p1nc1U (ξ s₀)) (nodeSa_c q₀'.1.1) =
        P1ncPair (p1nc1V q₀'.1.1 q₀'.2) (p1nc1U q₀'.2) (nodeSa_c q₀'.1.1) := by
      rw [funext hb1, funext hb2]
    rw [p1nc1_pair_eq, p1nc1_pair_eq] at hξ0
    have hQ2 : (Y s₀).2 = ntProj C isCutoff_stdCutoff (p1ccrPar q₀'.1) (ξ s₀) := by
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
  have hYc : ContinuousOn Y V₅ := (hYs 0).continuousOn_base
  set V₆ : Set (S 0) := V₅ ∩ Y ⁻¹' ({q | ‖q.2‖ < r' ∧ ‖q.1‖ < p1cuRho C} ∩ {q | ‖q.1‖ < σ'})
    with hV₆
  have hV₆o : IsOpen V₆ := hYc.isOpen_inter_preimage hV₅o
    (((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const)).inter
        (isOpen_lt continuous_fst.norm continuous_const))
  have hs₆ : s₀ ∈ V₆ := ⟨hs₅, by change (_ ∧ _) ∧ _; rw [hY0]; exact ⟨⟨m3, m4⟩, hq₀'.2⟩⟩
  have h64 : V₆ ⊆ V₄ := fun s hs => hs.1.1
  refine ⟨V₆, P, Y, h64.trans hV₄, hP4.of_subset (p1nsi_isScDomain hV₆o) h64, fun s hs => rfl, hP0,
    ?_⟩
  exact
    { isOpen := hV₆o
      mem := hs₆
      smooth := hYs.of_subset (p1nsi_isScDomain hV₆o) inter_subset_left
      base := hY0
      mem_O := fun s hs => ⟨(p1cuO_mem_iff C isCutoff_stdCutoff).2 ⟨hs.1.2,
        congrArg (fun L => L (ξ s)) (ntProj_idem C isCutoff_stdCutoff (p1ci_norm_par C hs.1.2)),
        hs.2.1⟩, hs.2.2⟩
      fst_ne := fun s hs => (Hξ s (h64 hs)).1.1.1
      rel := fun s hs => by
        have hne := (Hξ s (h64 hs)).1.1.1
        refine (Hξ s (h64 hs)).2.congr (fun h => ?_) fun h y => ?_
        · change P1ncPair (p1nc1V (A₁ s) (Y s).2) (p1nc1U (Y s).2) (nodeSa_c (A₁ s)) = _
          rw [p1nc1_pair_eq, p1nc1_pair_eq]
          exact funext fun t => p1ij_gl10_proj C h1 isCutoff_stdCutoff (a := (A₁ s, (P s).1))
            hs.1.2 hne (ξ s) h t
        · change p1NGl _ _ (P1ncPair (p1nc1V (A₁ s) (Y s).2) (p1nc1U (Y s).2)
            (nodeSa_c (A₁ s))) y = _
          rw [p1nc1_pair_eq, p1nc1_pair_eq]
          exact p1ij_gl11_proj C h1 isCutoff_stdCutoff (a := (A₁ s, (P s).1)) hs.1.2
            hne (ξ s) h y }

/-- The lift as a lift between two families of twisted maps. -/
theorem P1hwLiftC.lf {r' : ℝ} {S : ScBanach} {U : Set (S 0)} {s₀ : S 0}
    {T : Q → P1hdTw twoSpheres} {l : S 0 → Q} {W : S 0 → twoSpheres.S → S2} {a : S 0 → ℂ}
    {f : p1Conf3} {q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0} {P : S 0 → ℂ × P1tcW}
    {Y : S 0 → (parDom (ℂ × ℂ) (ntEuSc C)) 0} {Λ : Set Q}
    (L : P1hwLiftC hA' r' σ' U s₀ (fun s => T (l s)) W a f q₀' Y
      (fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)))
    (hPs : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U P) (hY : ∀ s ∈ U, (Y s).1.2 = (P s).1)
    (hP0 : (P s₀).1 = 0)
    (has : IsScSmooth (F := ScBanach.const ℂ) U a) (hls : IsScSmooth (F := ScBanach.const Q) U l)
    (hl : ∀ s ∈ U, l s ∈ Λ) :
    P1kdLf T (p1hwT10 hA') Λ (p1hwL σ') U s₀ a l (fun s => (Y s).1.1) f W
      (fun s => P1ncPair (p1nc1V (Y s).1.1 (Y s).2) (p1nc1U (Y s).2) (nodeSa_c (Y s).1.1)) P where
  isOpen := L.isOpen
  mem := L.mem
  a_smooth := has
  l_smooth := hls
  k_smooth := p1cc_sm_comp (f := fun v : ℂ × ℂ => v.1) contDiff_fst L.isOpen
    (L.smooth.fst (p1nsi_isScDomain L.isOpen))
  P_smooth := hPs
  l_mem := hl
  k_mem s hs := ⟨⟨L.fst_ne s hs, (norm_fst_le _).trans_lt
    ((((p1cuO_mem_iff C isCutoff_stdCutoff).1 (L.mem_O s hs).1).1).trans_le (ntSpA1_le_half C))⟩,
    (norm_fst_le _).trans_lt (L.mem_O s hs).2⟩
  P_zero := hP0
  rel s hs := by have h := L.rel s hs; rw [hY s hs] at h; exact h

end LiftC

end GWMemoir
