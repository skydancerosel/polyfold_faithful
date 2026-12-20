import GWMemoir.P1Prop11Inv
import GWMemoir.P1Glob2Fin

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `smAt` at the corner charts, and
`P1G2Proper` from the field `nodal`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `smAt` of `P1G2Proper`
(`GWMemoir.P1Glob2T3`) at the corner charts `C_{s,j}`.

* **`p1prop11_smAt_C`**: the field `smAt` at `C_{s,j}` and every point `o`, for a family whose
  corner chart has its constraints at `σ = (A e₀, A e₁)`.  For
  `U = {‖a‖ < A'', ‖v‖ < r''}` and `q_n → q` with `Ψ_sm(q_n) ≅ C(p_n)`, `p_n ∈ U`, a subsequence
  has `a(p_n) → a'`; both components of `a'` are nonzero (bubbling: the two marked points of the
  objects come together, as in `p1prop6_C_near_zero`), and `q = τ(p)` for a point `p` of the
  overlap (`p1prop11_mem_of_lim`);
* **`p1prop11_exists_cover_smAt`**: for every number `nT` of charts at `D₁₂₃` a covering family
  with `εN < d(c₁, c₀)` at the ghost-bubble centres, the constraints of the corner chart at
  `σ = (A e₀, A e₁)`, the field `ends` of `P1G2Proper`, and the field `smAt` at every chart;
* **`p1prop11_proper_of_nodal`**: for such a family, `P1G2Proper D` from the field `nodal`
  alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section FamilyC

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nC)

local notation "ΦC'" => p1cstT D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
  (p1cdTau s) (p1g2Sub D (P1GIdx.C s j)) (haut := p1g2_haut D)
local notation "Φs'" => p1ssLift (δ := D.δs) (hA := D.hAs) D.rSm_pos D.rSm_le
  (p1g2Sub D P1GIdx.sm) (haut := p1g2_haut D)

/-- The vector component of a point of `C_{s,j}` is continuous. -/
lemma p1prop11_continuous_v :
    Continuous (fun x : (p1g2Psi D (.C s j)).O => x.down.1.2) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)

set_option maxHeartbeats 4000000 in
/-- **The field `smAt` of `P1G2Proper` at the corner chart `C_{s,j}`**, at every point `o`,
for a family whose corner chart has its constraints at `σ = (A e₀, A e₁)`. -/
theorem p1prop11_smAt_C (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
    (o : (p1g2Psi D (.C s j)).O) :
    ∃ U : Set (p1g2Psi D (.C s j)).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D (.C s j)) (p1g2Psi D .sm) U := by
  have : SecondCountableTopology (p1g2Psi D .sm).O := p1g2_hSC D .sm
  have hmo := (p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 o.down.2
  set M := min (ntSpA1 D.CC) (p1cuRho D.CC) with hM
  have hoM : ‖o.down.1.1‖ < M := lt_min hmo.1 hmo.2.2.2
  set A'' := (‖o.down.1.1‖ + M) / 2 with hA''
  have hA''M : A'' < M := by rw [hA'']; linarith
  set r'' := (‖o.down.1.2‖ + D.rC s j) / 2 with hr''
  have hr''lt : r'' < D.rC s j := by rw [hr'']; linarith [hmo.2.2.1]
  have hMh : M ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨{x | ‖x.down.1.1‖ < A'' ∧ ‖x.down.1.2‖ < r''},
    (isOpen_lt (p1prop6_continuous_Ca D s j).norm continuous_const).inter
      (isOpen_lt (p1prop11_continuous_v D s j).norm continuous_const),
    ⟨by rw [hA'']; linarith, by rw [hr'']; linarith [hmo.2.2.1]⟩, ?_⟩
  refine p1prop8_closedAt_of_seq fun q ps q' hpU hiso hq => ?_
  have : Nonempty (Φs').O := ⟨(p1Std, ULift.up ⟨0, mem_ball_self D.rSm_pos⟩)⟩
  have hV : ∀ n, ps n ∈ p1nstV (ΦC') (Φs') := fun n => ⟨q' n, hiso n⟩
  have hτ : ∀ n, q' n = p1nstTau (ΦC') (Φs') (ps n) := fun n =>
    p1cst_tau_eq (C := D.CC) (h1 := D.hC1) (hL := D.hL)
      (hβ := isCutoff_stdCutoff) (hR := D.hRC s j) (hD := D.hDC s j) (τ := p1cdTau s)
      (hC := p1g2Sub D (P1GIdx.C s j)) (haut := p1g2_haut D)
      D.rSm_pos D.rSm_le (p1g2Sub D .sm) (hiso n).some
  have hKc : IsCompact (closedBall (0 : ℂ × ℂ) A'') := isCompact_closedBall _ _
  have hKn : ∀ n, (ps n).down.1.1 ∈ closedBall (0 : ℂ × ℂ) A'' := fun n =>
    mem_closedBall_zero_iff.2 (hpU n).1.le
  obtain ⟨a', ha'K, φ, hφ, hlim⟩ := hKc.tendsto_subseq hKn
  have ha'M : ‖a'‖ < M := (mem_closedBall_zero_iff.1 ha'K).trans_lt hA''M
  have hτ' : Tendsto (fun n => p1nstTau (ΦC') (Φs') (ps (φ n))) atTop (𝓝 q) :=
    (hq.comp hφ.tendsto_atTop).congr fun n => hτ _
  -- bubbling: both components of the limit parameter are nonzero
  have ha0 : a'.1 ≠ 0 ∧ a'.2 ≠ 0 := by
    by_contra hne
    have h0 : a'.1 = 0 ∨ a'.2 = 0 := by tauto
    set c := D.κC s j
    have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
      dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
    obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1prop_sm_equi D.hAs D.δs D.h0s D.hmonos q.1 q.2.down.1 hg0
    have hb₂ : ‖a'.2‖ < 1 / 2 := ((norm_snd_le a').trans_lt ha'M).trans_le hMh
    obtain ⟨η, hη, hW⟩ := p1prop6_mobInv_C (p1cdTau s) hb₂ h0 hδ'
    have hWo : IsOpen {p : (p1g2Psi D .sm).O | dist p.1 q.1 < ρ ∧
        ‖p.2.down.1 - q.2.down.1‖ < ρ} :=
      (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
        (isOpen_lt ((p1prop_continuous_xi D).sub continuous_const).norm continuous_const)
    have hqW : q ∈ {p : (p1g2Psi D .sm).O | dist p.1 q.1 < ρ ∧
        ‖p.2.down.1 - q.2.down.1‖ < ρ} := by
      refine ⟨?_, ?_⟩
      · rw [dist_self]; exact hρ
      · rw [sub_self, norm_zero]; exact hρ
    have e1 : ∀ᶠ n in atTop, q' (φ n) ∈ {p : (p1g2Psi D .sm).O | dist p.1 q.1 < ρ ∧
        ‖p.2.down.1 - q.2.down.1‖ < ρ} :=
      (hq.comp hφ.tendsto_atTop).eventually (hWo.mem_nhds hqW)
    have e2 : ∀ᶠ n in atTop, ‖(ps (φ n)).down.1.1.1 - a'.1‖ < η :=
      (((continuous_fst.tendsto _).comp hlim).sub_const a'.1).norm.eventually
        (gt_mem_nhds (by rw [sub_self, norm_zero]; exact hη))
    have e3 : ∀ᶠ n in atTop, ‖(ps (φ n)).down.1.1.2 - a'.2‖ < η :=
      (((continuous_snd.tendsto _).comp hlim).sub_const a'.2).norm.eventually
        (gt_mem_nhds (by rw [sub_self, norm_zero]; exact hη))
    obtain ⟨n, ⟨hp1, hp2⟩, hn2, hn3⟩ := (e1.and (e2.and e3)).exists
    set p := q' (φ n)
    set q'' := ps (φ n)
    have f := (hiso (φ n)).some.symm
    obtain ⟨h₁, h₂⟩ := p1cst_V_ne_zero (C := D.CC) (h1 := D.hC1) (hL := D.hL)
      (hβ := isCutoff_stdCutoff) (hR := D.hRC s j) (hD := D.hDC s j) (τ := p1cdTau s)
      (hC := p1g2Sub D (P1GIdx.C s j)) (haut := p1g2_haut D)
      D.rSm_pos D.rSm_le
      (p1g2Sub D .sm) (hV (φ n))
    obtain ⟨e0, e1'⟩ := p1prop6_C_iso_sig D s j p q'' f h₁ h₂
    have hd := hW q''.down.1.1.1 q''.down.1.1.2 h₁ (p1co_half₁ (p1cuPt q''.down)) h₂
      (p1co_half₂ (p1cuPt q''.down)) hn2 hn3
    have h := hequi p.1 p.2.down.1 hp1 hp2 _ _ hd
    exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1'.symm) h)
  have ha' : Tendsto (fun n => p1cstA (hR := D.hRC s j) (hD := D.hDC s j) (τ := p1cdTau s)
      (hC := p1g2Sub D (P1GIdx.C s j)) (haut := p1g2_haut D) (h1 := D.hC1) (hL := D.hL)
      (ps (φ n))) atTop (𝓝 a') := hlim
  obtain ⟨p, hpV, hpτ⟩ := p1prop11_mem_of_lim (h1 := D.hC1) (hL := D.hL)
    (hβ := isCutoff_stdCutoff) (hR := D.hRC s j) (hD := D.hDC s j) (τ := p1cdTau s)
    (hC := p1g2Sub D (P1GIdx.C s j)) (haut := p1g2_haut D) (hAs := D.hAs)
    D.rSm_pos D.rSm_le (p1g2Sub D .sm) hσ D.rSm_le_nsi D.hcov (fun n => hV _) hτ' ha'
    ha0.1 ha0.2 (ha'M.trans_le (min_le_left _ _)) (ha'M.trans_le (min_le_right _ _)) hr''lt
    (fun n => (hpU _).2.le)
  obtain ⟨f⟩ := p1nstTau_iso hpV
  rw [hpτ] at f
  exact ⟨p, ⟨f⟩⟩

end FamilyC

/-! ## A covering family with `ends` and `smAt` at every chart -/

/-- **A covering family with the field `ends` of `P1G2Proper` and the field `smAt` at every
chart** (at every point, in particular off the overlap), for every number `nT` of charts at
`D₁₂₃`, with `εN < d(c₁, c₀)` at every ghost-bubble centre and the constraints of the corner chart
at `σ = (A e₀, A e₁)`. -/
theorem p1prop11_exists_cover_smAt (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D i).O, ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D i) (p1g2Psi D .sm) U) := by
  obtain ⟨nN, nC, D, hc, hmid, hends, hσ⟩ := p1g2fin_exists_cover nT
  refine ⟨nN, nC, D, hc, hmid, hσ, hends, fun i hi o => ?_⟩
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact p1prop9_smAt_N D s j hmid o
  | T j => exact p1prop10_smAt_T D j o
  | C s j => exact p1prop11_smAt_C D s j hσ o

/-- **`P1G2Proper D` from the field `nodal` alone**, for a family with `εN < d(c₁, c₀)` at every
ghost-bubble centre and the constraints of the corner chart at `σ = (A e₀, A e₁)` (as the family
of `p1prop11_exists_cover_smAt`): the field `ends` is `p1prop7_ends`, the field `smAt` is
`p1prop9_smAt_N`, `p1prop10_smAt_T` and `p1prop11_smAt_C`. -/
theorem p1prop11_proper_of_nodal {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
    (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
    (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
      ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
        T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U) :
    P1G2Proper D := by
  refine p1g2fin_proper D hmid (fun i hi o _ => ?_) nodal
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact p1prop9_smAt_N D s j hmid o
  | T j => exact p1prop10_smAt_T D j o
  | C s j => exact p1prop11_smAt_C D s j hσ o

end GWMemoir
