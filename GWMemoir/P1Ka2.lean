import GWMemoir.P1Ka1
import GWMemoir.P1Hk11
import GWMemoir.P1Hn10
import GWMemoir.P1Ht11

/-!
# The lift near a nodal object with its parameters, and the data of the fibre maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73),
Theorem 2.57 (pp. 57–58) and Proposition 3.39, for two charts at twisted centres with one node.

* **`p1ka2_lift`**: the lift of `GWMemoir.p1hk3_lift` with the map `P` into the parameters of the
  domain maps;
* `P1kaDisc`: the discs on which the twists are constant, for one pair of parameters;
* **`p1ka2_exists_tr`**: the lift gives the data `P1hnTr` of the fibre maps, with the changes of the
  target `M_{T'(y)}⁻¹ M_{T(M_e y)}` on the two spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 1600000 in
-- the domain maps, the lift and the projection are combined
include hG hs1 hsB hδ0 hδ hW in
/-- **The lift between two twisted nodal charts near `a = 0`, with the parameter map** `P` of the
domain maps: the statement of `GWMemoir.p1hk3_lift` with `a' = (P s).1` and the domain maps
`p1ttCf`, `p1ttCg` at `P s`. -/
theorem p1ka2_lift (T T' : P1hdTw twoSpheres) {S : ScBanach} {U : Set (S 0)} (hU : IsOpen U)
    {s₀ : S 0} (hs₀ : s₀ ∈ U) {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth U x) (ha₀ : a s₀ = 0)
    (hadm₁ : ∀ s ∈ U, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {e f : p1Conf3} (he0 : p1Mob e (pt 0) = pt 0) (he2 : p1Mob e (pt 2) = pt 2)
    (hf2 : p1Mob f (pt 2) = pt 2)
    (hf : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0))
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hrel : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inl y) =
      p1hfMap0 T (ηA (x s₀)) (Sum.inl (p1Mob e y)))
    (hrelg : ∀ y, p1hfMap0 T' (ηB x₀') (Sum.inr y) =
      p1hfMap0 T (ηA (x s₀)) (Sum.inr (p1Mob f y)))
    (hn : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀') (pt 1)))
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    (hx₀' : x₀' ∈ N₂) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (V : Set (S 0)) (P : S 0 → ℂ × P1tcW) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0), V ⊆ U ∧
      P1hk3Lift hA hD hB hDB T T' β V s₀ a x f x₀' (fun s => (P s).1) X
        (fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
        (fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) ∧
      IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) V P ∧
      (∀ s ∈ V, P s ∈ p1ttLa p1tcK1 p1tcK2 ∧ sdnl_cZ (a s) =
        Complex.exp (2 * Real.pi * (p1tcDm (P s) - p1tcDp (P s))) * sdnl_cZ (P s).1) ∧
      ∀ s ∈ V, X s ∈ N₂ ∧ ‖(P s).1‖ < η₀ ∧ ‖(P s).1‖ < saA1 hGC ∧
        p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) = X s := by
  have hCT := p1hf_smooth_inl T
  have hCT' := p1hf_smooth_inl T'
  have h12 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)
  -- the moved point
  set Q : S2 := p1Mob e (pt 1) with hQ
  have hQ2 : Q ≠ pt 2 := fun h => h12 (p1Mob_injective e (h.trans he2.symm))
  have hbase : p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) (x s₀) Q =
      p1Mob (T'.c (Sum.inl (pt 1))) (pt 1) :=
    (hrel (pt 1)).symm.trans (p1hk1U_sigma hB δ h0 hmono hDB (fun y => T'.c (Sum.inl y)) x₀')
  have hinjQ := p1hk3_inj_comp (e := e) (P := pt 1) (Q := Q)
    (U := p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) (x s₀)) rfl hrel
    (p1hk2_mdiff hB δ h0 hmono hDB hGC hsB hCT' x₀' h12) hn
  obtain ⟨O, w₁, hO, hx₀O, hw₁s, hw₁b, hw₁⟩ :=
    p1hk2_moved hA δ h0 hmono hD hG hs1 hCT hQ2 hbase hinjQ
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  set U₁ : Set (S 0) := U ∩ x ⁻¹' O with hU₁
  have hU₁o : IsOpen U₁ := hxc.isOpen_inter_preimage hU hO
  have hs₁ : s₀ ∈ U₁ := ⟨hs₀, hx₀O⟩
  have hU₁d := p1nsi_isScDomain hU₁o
  have hw : IsScSmooth (F := ScBanach.const ℂ) U₁ fun s => w₁ (x s) :=
    IsScSmooth.comp hU₁d (p1nsi_isScDomain hO) hw₁s (hxs.of_subset hU₁d inter_subset_left)
      fun s hs => hs.2
  have hws : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U₁ fun s => ((1 : ℂ), w₁ (x s)) :=
    p1cc_sm_comp (f := fun v : ℂ => ((1 : ℂ), v)) (by fun_prop) hU₁o hw
  have hcs : IsScSmooth (F := ScBanach.const ℂ) U₁ fun _ => (1 : ℂ) :=
    p1cc_sm_comp (f := fun _ : ℂ => (1 : ℂ)) contDiff_const hU₁o hw
  have hU1 : p1ttU (1 : ℂ) = pt 0 := by
    rw [p1ttU_of one_ne_zero, one_div, inv_one, nodeSa_chi_symm_one]
  -- the domain maps
  obtain ⟨V₂, P, c', hV₂, Hd⟩ := p1nc1_dom hU₁o hs₁ (has.of_subset hU₁d inter_subset_left) hcs hws
    (fun _ _ => one_ne_zero) ha₀ (fun h => by
      have h' : p1Mob e (pt 0) = p1Mob e (pt 1) := by
        rw [he0, ← hU1, ← hQ, ← hw₁b]; exact congrArg p1ttU h
      exact absurd (pt_injective (p1Mob_injective e h')) (by decide)) (e := e) (f := f)
    one_ne_zero he2 (he0.trans hU1.symm) hw₁b.symm (by rw [nodeSa_chi_symm_one, he0]) hf2 hf
  have hc' : ∀ s ∈ V₂, c' s = 1 := fun s hs => by
    have h1 := Hd.scale hs (pt 0)
    rw [Hd.B0 s hs, p1nc1Sc_pt0 (Hd.c_ne s hs), nodeSa_chi_symm_one] at h1
    have h2 := p1Mob_injective _ (h1.trans ((Hd.A0 s hs).trans hU1).symm)
    rw [p1nc1Sc_pt0 (Hd.c'_ne s hs), ← nodeSa_chi_symm_one] at h2
    have h3 := congrArg nodeU_chart h2
    rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h3
  have hDA : ∀ s ∈ V₂, ∀ y, p1tcD (P s) y = p1Mob (p1ncDA (P s) 1 (c' s)) y := fun s hs y => by
    have h1 := Hd.scale hs y
    rw [hc' s hs, p1nc1Sc_one] at h1
    rw [hc' s hs]
    exact ((p1nc1Sc_one _).symm.trans h1.symm)
  have hP₀ : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext Hd.P_zero rfl
  have hD₀ : ∀ y, p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp ((0 : ℂ), (P s₀).2)) y = p1Mob e y :=
      fun y => by
    rw [← hP₀]; exact (hDA s₀ Hd.mem y).trans (Hd.DA_base y)
  have hC₀ : ∀ y, p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm ((0 : ℂ), (P s₀).2)) y = p1Mob f y :=
      fun y => by
    rw [← hP₀]; exact Hd.DC_base y
  have hV₂d := p1nsi_isScDomain Hd.isOpen
  have hV₂U : V₂ ⊆ U := hV₂.trans inter_subset_left
  -- the lift
  obtain ⟨V₃, hV₃o, hs₃, hV₃, X, hX, hX0, -, HX⟩ := p1he_lift_hf hA hD hG hs1 hB hDB hGC hσD hsB
    hδ0 hδ hW hβ T T' (p1tc1_coef (P s₀).2) Hd.isOpen (has.of_subset hV₂d hV₂U)
    (hxs.of_subset hV₂d hV₂U) Hd.P_smooth Hd.P_B Hd.zero Hd.mem hP₀
    (fun s hs => by
      have h1 : p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (pt 1) = p1ttU (w₁ (x s)) :=
        (hDA s hs (pt 1)).trans (Hd.A1 s hs)
      rw [h1]
      exact hw₁ (x s) (hV₂ hs).2)
    (fun s hs => hadm₁ s (hV₂U hs)) hN₂o hadm₂ hx₀'
    (fun y => (hrel y).trans (congrArg (fun z => p1hfMap0 T (ηA (x s₀)) (Sum.inl z)) (hD₀ y).symm))
    (fun y => (hrelg y).trans (congrArg (fun z => p1hfMap0 T (ηA (x s₀)) (Sum.inr z)) (hC₀ y).symm))
    (lt_min hη₀ (saA1_pos hGC))
  have hV₃d := p1nsi_isScDomain hV₃o
  -- the projection
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₃ fun s => (P s).1 :=
    p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hV₃o (Hd.P_smooth.of_subset hV₃d hV₃)
  set X' : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0 := fun s =>
    p1NProj hB δ h0 hmono hDB hGC hσD hβ (P s).1 (X s) with hX'
  have hlt : ∀ s ∈ V₃, ‖(P s).1‖ < saA1 hGC := fun s hs =>
    (HX s hs).2.1.trans_le (min_le_right _ _)
  have hX's : IsScSmooth V₃ X' := p1ng1_proj_comp hB hDB hGC hσD hδ0 hβ hV₃d hP1 hX hlt
  have hX'z : ∀ s, (P s).1 = 0 → X' s = X s := fun s h => by
    rw [hX']; simp only [h]; exact p1NProj_zero hB δ h0 hmono hDB hGC hσD hβ _
  have hX'0 : X' s₀ = x₀' := (hX'z s₀ Hd.P_zero).trans hX0
  have hX'c : ContinuousOn X' V₃ := hX's.isSc1.isSc0.continuousOn_base
  set V₅ : Set (S 0) := V₃ ∩ X' ⁻¹' N₂ with hV₅
  have hV₅o : IsOpen V₅ := hX'c.isOpen_inter_preimage hV₃o hN₂o
  have hs₅ : s₀ ∈ V₅ := ⟨hs₃, (congrArg (· ∈ N₂) hX'0).mpr hx₀'⟩
  have hV₅d := p1nsi_isScDomain hV₅o
  refine ⟨V₅, P, X', fun s hs => hV₂U (hV₃ hs.1), ?_,
    Hd.P_smooth.of_subset hV₅d fun s hs => hV₃ hs.1,
    fun s hs => ⟨(HX s hs.1).2.2.1, (HX s hs.1).2.2.2.1⟩, fun s hs =>
      ⟨hs.2, (HX s hs.1).2.1.trans_le (min_le_left _ _), hlt s hs.1,
        congrArg (fun L => L (X s)) (p1NProj_idem hB δ h0 hmono hDB hGC hσD hβ (hlt s hs.1))⟩⟩
  exact
    { isOpen := hV₅o
      mem := hs₅
      fst_smooth := hP1.of_subset hV₅d inter_subset_left
      snd_smooth := hX's.of_subset hV₅d inter_subset_left
      fst_base := Hd.P_zero
      snd_base := hX'0
      zero := fun s hs => Hd.zero s (hV₃ hs.1)
      D0 := fun s hs => Hd.B0 s (hV₃ hs.1)
      C0 := fun s hs => Hd.C0 s (hV₃ hs.1)
      C1 := fun s hs => Hd.C1 s (hV₃ hs.1)
      rel_zero := fun s hs h => by
        obtain ⟨-, -, -, -, r, -⟩ := HX s hs.1
        have hPz := (Hd.zero s (hV₃ hs.1)).1 h
        refine ⟨p1tt_cf_zero_at hPz, ?_, fun y => ?_, fun y => ?_⟩
        · rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hPz
        · rw [hX'z s hPz]; exact (r h y).1
        · rw [hX'z s hPz]; exact (r h y).2
      rel_ne := fun s hs h => by
        obtain ⟨m1, -, -, -, -, r⟩ := HX s hs.1
        have ha' : (P s).1 ≠ 0 := fun h' => h ((Hd.zero s (hV₃ hs.1)).2 h')
        obtain ⟨ζ, hζ⟩ := hadm₂ _ m1
        obtain ⟨ζ', hζ'⟩ := hadm₂ _ hs.2
        refine ⟨fun y => Eq.trans ?_ ((r h).1 y), (r h).2⟩
        exact congrArg (p1Mob (p1hfC T' (P s).1 y)) (p1inw_gl_proj hB δ h0 hmono hDB hGC hσD hβ hsB
          ha' (hlt s hs.1) (X s) hζ hζ' y) }

end Lift

/-! ## 2. The data of the fibre maps -/

/-- **The discs on which the twists are constant**, for the domain maps `M_e`, `M_f` and the gluing
parameters `a`, `a'`. -/
def P1kaDisc (T T' : P1hdTw twoSpheres) (e f : p1Conf3) (a a' : ℂ) : Prop :=
  ∃ ρ ρ' r : ℝ, P1hfFlat T ρ ∧ P1hfFlat T' ρ' ∧ Real.exp (-Real.pi * glLength a) ≤ ρ ∧
    Real.exp (-Real.pi * glLength a') ≤ ρ' ∧ Real.exp (-Real.pi * glLength a') ≤ r ∧
    (∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r →
      p1Mob e y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob e y)‖ ≤ ρ) ∧
    ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r →
      p1Mob f y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob f y)‖ ≤ ρ

/-- **The families of the target maps** near a parameter whose domain maps keep the node. -/
theorem p1ka2_near (T T' : P1hdTw twoSpheres) {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]
    {Λ : Set Pa} (hΛ : IsOpen Λ) {cf cg : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
    (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    (hf : p1Mob (cf κ₀) (pt 2) = pt 2) (hg : p1Mob (cg κ₀) (pt 2) = pt 2) :
    ∃ (g : HolAutS2) (Λ' : Set Pa), Λ' ⊆ Λ ∧ κ₀ ∈ Λ' ∧
      P1hnNear g (fun κ => p1hn10Gm T T' (cf κ)) (fun κ => p1hn10Gg T T' (cg κ)) Λ' := by
  obtain ⟨c₀, hc₀⟩ := T.const _ p1hf_node_mem
  obtain ⟨c₀', hc₀'⟩ := T'.const _ p1hf_node_mem
  have n1 := continuous_inl.continuousAt.eventually (hc₀ _ (Sym2.mem_mk_left _ _))
  have n2 := continuous_inr.continuousAt.eventually (hc₀ _ (Sym2.mem_mk_right _ _))
  have n3 := continuous_inl.continuousAt.eventually (hc₀' _ (Sym2.mem_mk_left _ _))
  have n4 := continuous_inr.continuousAt.eventually (hc₀' _ (Sym2.mem_mk_right _ _))
  obtain ⟨N₁, hN₁, h₁, e₁⟩ := p1he_near_mob (hcf κ₀ hκ₀) hf n1
  obtain ⟨N₂, hN₂, h₂, e₂⟩ := p1he_near_mob (hcg κ₀ hκ₀) hg n2
  have sm : ∀ {c : S2 → p1Conf3} {h : Pa → p1Conf3}, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c →
      (∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ h κ) → ∀ l ∈ Λ, ∀ y : S2,
        ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun q : Pa × S2 => c (p1Mob (h q.1) q.2)) (l, y) := fun {c h} hc hh l hl y =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := c) (f := fun q : Pa × S2 => p1Mob (h q.1) q.2) (l, y)
      (hc _) (p1bv_cmdAt_mob (I := 𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) (f := fun q : Pa × S2 => h q.1)
        (ContMDiffAt.comp (I' := 𝓘(ℝ, Pa)) (g := h) (f := Prod.fst) (l, y) (hh l hl)
          contMDiffAt_fst) contMDiffAt_snd)
  have sm' : ∀ {c : S2 → p1Conf3}, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c → ∀ (l : Pa) (y : S2),
      ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : Pa × S2 => c q.2) (l, y) :=
    fun {c} hc l y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := c) (f := Prod.snd) (l, y) (hc _)
      contMDiffAt_snd
  refine ⟨p1hnAut c₀ c₀', Λ ∩ (N₁ ∩ N₂), inter_subset_left, ⟨hκ₀, h₁, h₂⟩,
    p1hnNear_of (hΛ.inter (hN₁.inter hN₂))
      (cm := fun κ y => T.c (Sum.inl (p1Mob (cf κ) y))) (cm' := fun _ y => T'.c (Sum.inl y))
      (cg := fun κ y => T.c (Sum.inr (p1Mob (cg κ) y))) (cg' := fun _ y => T'.c (Sum.inr y))
      (fun l hl y => sm (p1hf_smooth_inl T) hcf l hl.1 y) (fun l _ y => sm' (p1hf_smooth_inl T') l y)
      (fun l hl y => sm (p1hf_smooth_inr T) hcg l hl.1 y) (fun l _ y => sm' (p1hf_smooth_inr T') l y)
      ?_⟩
  filter_upwards [e₁, e₂, n3, n4] with y a₁ a₂ a₃ a₄ κ hκ
  exact ⟨a₁ κ hκ.2.1, a₃, a₂ κ hκ.2.2, a₄⟩

section Tr

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGC : GlueCharts Bt)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

variable {T T' : P1hdTw twoSpheres} {a : SS → ℂ} {x : SS → EA 0} {s₀ : SS} {x₀' : EB 0} {f : p1Conf3}
  {V₁ : Set SS} {P : SS → ℂ × P1tcW} {X : SS → EB 0}

set_option maxHeartbeats 1000000 in
-- the neck data, the target maps and the relations are combined
/-- **A lift gives the data `P1hnTr`** near `s₀`, and the discs of the twists. -/
theorem p1ka2_exists_tr
    (L : P1hk3Lift hA hD hB hDB T T' stdCutoff V₁ s₀ a x f x₀' (fun s => (P s).1) X
      (fun s => p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (fun s => p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)))
    (hPs : IsScSmooth (E := parDom V W) (F := ScBanach.const (ℂ × P1tcW)) V₁ P)
    (hPa : ∀ s ∈ V₁, P s ∈ p1ttLa p1tcK1 p1tcK2 ∧ sdnl_cZ (a s) =
      Complex.exp (2 * Real.pi * (p1tcDm (P s) - p1tcDp (P s))) * sdnl_cZ (P s).1)
    (hlt : ∀ s ∈ V₁, ‖(P s).1‖ < saA1 hGC)
    (has : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a)
    (hxs : IsScSmooth (E := parDom V W) (F := EA) V₁ x) :
    ∃ (g : HolAutS2) (Λg : Set (ℂ × P1tcW)) (h₁ : ℝ) (G : Set SS) (B : Set (ℂ × P1tcW)) (N : ℕ)
      (Ψp Ψm : (ℂ × P1tcW) × (ℝ × ℝ) → ℝ × ℝ), s₀ ∈ G ∧ G ⊆ V₁ ∧
      P1hnTr C hA hD hB hDB G a (fun s => (P s).1) x X g
        (fun κ => p1hn10Gm T T' (p1ttCf p1tcK1 p1tcK2 p1tcDp κ))
        (fun κ => p1hn10Gg T T' (p1ttCg p1tcK1 p1tcK2 p1tcDm κ)) Λg P (p1ttLa p1tcK1 p1tcK2)
        p1bwtD p1bwtC (fun p => p1tcD p.1 p.2) (fun p => p1tcC p.1 p.2) P
        (fun s => p1bwtKn h₁ (P s)) B N h₁ Ψp Ψm ∧
      ∀ s ∈ G, a s ≠ 0 → P1kaDisc T T' (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
        (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) (a s) (P s).1 := by
  have Co := p1tc1_coef (P s₀).2
  obtain ⟨h₁, O, B, N, Ψp, Ψm, h1, hO, hO0, hKs, hKm, hmp, hmm, hdp, hdm, HO⟩ := p1bwt_neckL Co
  obtain ⟨q1, q2, q3, q4⟩ := p1tc_smooth
  obtain ⟨hLo, hcf, hcg⟩ := p1tt_families q1 q2 q3 q4
  have hP0 : (P s₀).1 = 0 := L.fst_base
  have ha0 : a s₀ = 0 := (L.zero s₀ L.mem).2 hP0
  have hκ₀ := (hPa s₀ L.mem).1
  have f2 : p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s₀)) (pt 2) = pt 2 := p1tt_cf_zero_at hP0
  have g2 : p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hP0
  obtain ⟨g, Λg, hΛg, hs₀g, hnear⟩ := p1ka2_near T T' hLo hcf hcg hκ₀ f2 g2
  -- the discs
  obtain ⟨ρ, hT⟩ := p1hf_exists_flat T
  obtain ⟨ρ', hT'⟩ := p1hf_exists_flat T'
  obtain ⟨N₁, hN₁, n₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ₀) f2 hT.pos
  obtain ⟨N₃, hN₃, n₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ₀) g2 hT.pos
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hT.pos
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hT'.pos (lt_min hr₁ hr₂))
  have hPc : ContinuousOn P V₁ := hPs.isSc1.isSc0.continuousOn_base
  have hac : ContinuousOn (fun s => ‖a s‖) V₁ := has.isSc1.isSc0.continuousOn_base.norm
  set O' : Set (ℂ × P1tcW) := (O ∩ Λg) ∩ ((N₁ ∩ N₃) ∩ {κ | ‖κ.1‖ < e₂}) with hO'
  have hO'o : IsOpen O' := (hO.inter hnear.isOpen).inter ((hN₁.inter hN₃).inter
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
  set G : Set SS := (V₁ ∩ P ⁻¹' O') ∩ (V₁ ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) with hG
  have hGo : IsOpen G := (hPc.isOpen_inter_preimage L.isOpen hO'o).inter
    (hac.isOpen_inter_preimage L.isOpen isOpen_Iio)
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hGV : G ⊆ V₁ := fun s hs => hs.1.1
  have hGO : ∀ s ∈ G, P s ∈ O := fun s hs => hs.1.2.1.1
  have hOd : IsScDomain (ScBanach.const (ℂ × P1tcW)) O := (relOpen_of_isOpen hO).isScDomain
  have hl' : ∀ s ∈ G, ‖(P s).1‖ < 1 / 2 := fun s hs =>
    (hlt s (hGV hs)).trans_le (saA1_le_half hGC)
  have hab : ∀ s ∈ G, a s = p1tcB (P s) := fun s hs =>
    (HO (P s) (hGO s hs)).2.1 (a s) (hPa s (hGV hs)).2
  have hl : ∀ s ∈ G, ‖a s‖ < 1 / 2 := fun s hs => by
    rw [hab s hs]; exact (HO (P s) (hGO s hs)).1
  have hz : ∀ s ∈ G, (P s).1 = 0 ↔ a s = 0 := fun s hs => (L.zero s (hGV hs)).symm
  have hdisc : ∀ s ∈ G, a s ≠ 0 → P1kaDisc T T' (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
      (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) (a s) (P s).1 := fun s hs h => by
    have t1 := E₁ _ h hs.2.2
    have t2 := E₂ _ (fun e => h ((hz s hs).1 e)) hs.1.2.2.2
    refine ⟨ρ, ρ', min r₁ r₂, hT, hT', t1, t2.trans (min_le_left _ _), t2.trans (min_le_right _ _),
      fun y hy hr => H₁ _ hs.1.2.2.1.1 y hy (hr.trans (min_le_left _ _)),
      fun y hy hr => H₂ _ hs.1.2.2.1.2 y hy (hr.trans (min_le_right _ _))⟩
  have hconj : ∀ s ∈ G, a s ≠ 0 → ∀ y, p1tcC (P s) y =
      t4kI (a s) (p1tcD (P s) (t4kI (P s).1 y)) := fun s hs h0 y => by
    have hb := p1bx11_mem (hl s hs) h0
    have hb' := p1bx11_mem (hl' s hs) fun h => h0 ((hz s hs).1 h)
    rw [p1bx19_I hb' y]
    have h2 := (L.rel_ne s (hGV hs) h0).2 y
    have e1 : ∀ {b : ℂ}, b ∈ t4kΛ → ∀ y, p1ng1Inv (nodeSa_c b) y = t4kI b y := fun {b} hb y => by
      rw [p1bx19_I hb y, sdnl_cZ_eq hb.1]
    rw [e1 hb', e1 hb] at h2
    have h3 := congrArg (t4kI (a s)) h2
    rw [t4kI_invol hb] at h3
    rw [← p1bx19_I hb' y]
    exact h3.symm
  have hap : ∀ (c c' : p1Conf3) (v w : S2), p1Mob c' v = p1Mob c w → v = (p1hnAut c c').φ w :=
    fun c c' v w h => by rw [p1hnAut_φ, ← h, p1MobInv_p1Mob]
  have relP0 : ∀ s ∈ G, ∀ z, p1bxMP (P s).1 (p1NEta hB C.δ C.h0 C.hmono hDB (X s)) z =
      (p1hnGP (P s).1 (p1hn10Gm T T' (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)))
        (p1hn10Gg T T' (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))) z).φ
        (p1bxMP (a s) (p1NEta hA C.δ C.h0 C.hmono hD (x s)) (p1bwtD (P s) z)) := fun s hs z => by
    by_cases h0 : a s = 0
    · rw [p1bxMP, if_pos ((hz s hs).2 h0), p1bxMP, if_pos h0, p1hnGP_far (Or.inl ((hz s hs).2 h0))]
      exact hap _ _ _ _ ((L.rel_zero s (hGV hs) h0).2.2.1 z)
    · have h0' : (P s).1 ≠ 0 := fun h => h0 ((hz s hs).1 h)
      obtain ⟨ρ, ρ', r, d1, d2, d3, d4, d5, d6, d7⟩ := hdisc s hs h0
      obtain ⟨r1, r2⟩ := L.rel_ne s (hGV hs) h0
      have e := p1hn10_GP d1 d2 h0' (hl' s hs) d3 d4 d5 d6 d7 r2 z
      rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0]
      refine Eq.trans ?_ (congrArg (fun G : HolAutS2 => G.φ _) e.symm)
      exact hap _ _ _ _ (r1 z)
  refine ⟨g, Λg, h₁, G, B, N, Ψp, Ψm, ⟨⟨L.mem, ⟨⟨?_, hs₀g⟩, ⟨n₁, n₃⟩, ?_⟩⟩, L.mem, ?_⟩, hGV, ?_,
    hdisc⟩
  · have e : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext hP0 rfl
    rw [e]; exact hO0
  · change ‖(P s₀).1‖ < e₂; rw [hP0, norm_zero]; exact he₂
  · change ‖a s₀‖ < e₁; rw [ha0, norm_zero]; exact he₁
  exact
  { isOpen := hGo
    a_smooth := has.of_subset hGd hGV
    a'_smooth := L.fst_smooth.of_subset hGd hGV
    smooth := hxs.of_subset hGd hGV
    smooth' := L.snd_smooth.of_subset hGd hGV
    neck :=
    { one_le := h1
      maps := fun s hs => hKm (hGO s hs)
      mapP := hmp
      mapM := hmm
      dispP := hdp
      dispM := hdm
      lt_half := hl
      lt_half' := hl'
      zero_iff := hz
      len := fun s hs h => by
        rw [hab s hs]; exact (HO (P s) (hGO s hs)).2.2.1 fun h0 => h ((hz s hs).1 h0)
      main := fun s hs r t hr hc =>
        (HO (P s) (hGO s hs)).2.2.2.1 r t hr (hc.imp (hz s hs).2 id)
      ghost := fun s hs r t hr hc =>
        (HO (P s) (hGO s hs)).2.2.2.2 r t hr (hc.imp (hz s hs).2 id) }
    κn_smooth := by
      have h2 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const (ℂ × P1tcW)) O
          (p1bwtKn h₁) := isScSmooth_of_contDiffOn_const_finiteDim hOd hKs
      exact IsScSmooth.comp hGd hOd h2 (hPs.of_subset hGd hGV) fun s hs => hGO s hs
    κf_smooth := hPs.of_subset hGd hGV
    Λ_open := hLo
    maps := fun s hs => (hPa s (hGV hs)).1
    Nd_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCf p1tcK1 p1tcK2 p1tcDp p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCf p1tcK1 p1tcK2 p1tcDp)
        (f := Prod.fst) (κ, y) (hcf κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nc_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCg p1tcK1 p1tcK2 p1tcDm p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCg p1tcK1 p1tcK2 p1tcDm)
        (f := Prod.fst) (κ, y) (hcg κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nd_eq := fun _ _ _ => rfl
    Nc_eq := fun _ _ _ => rfl
    holD := fun _ _ => p1bxMd_holo _
    holC := fun _ _ => p1bxMd_holo _
    target := hnear
    lf_smooth := hPs.of_subset hGd hGV
    lf_maps := fun s hs => hs.1.2.1.2
    relP := fun s hs z _ => relP0 s hs z
    relM := fun s hs w _ => by
      by_cases h0 : a s = 0
      · rw [p1bxMM, if_pos ((hz s hs).2 h0), p1bxMM, if_pos h0,
          p1hnGM_far (hl' s hs) (Or.inl ((hz s hs).2 h0))]
        exact hap _ _ _ _ ((L.rel_zero s (hGV hs) h0).2.2.2 w)
      · have hb := p1bx11_mem (hl s hs) h0
        have h0' : (P s).1 ≠ 0 := fun h => h0 ((hz s hs).1 h)
        have h := relP0 s hs (t4kI (P s).1 w)
        rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0] at h
        rw [p1bxMM, if_neg h0', p1bxMM, if_neg h0, p1hnGM_ne h0']
        have e : t4kI (a s) (p1bwtC (P s) w) = p1tcD (P s) (t4kI (P s).1 w) := by
          rw [p1bwtC_apply, hconj s hs h0 w, t4kI_invol hb]
        rw [e]
        exact h
    conj := hconj }

end Tr

end GWMemoir
