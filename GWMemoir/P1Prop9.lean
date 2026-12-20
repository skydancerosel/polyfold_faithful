import GWMemoir.P1Prop8

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `smAt` at the ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `smAt` of `P1G2Proper`
(`GWMemoir.P1Glob2T3`) at the ghost-bubble charts `N_{s,j}`.

For a point `o` of `N_{s,j}` take `U = {|a| < A'', ‖η‖ < r''}` with `|a_o| < A'' < a₁` and
`‖η_o‖ < r'' < r`.  Let `q_n → q` in the smooth chart with `Ψ_sm(q_n) ≅ N(p_n)`, `p_n ∈ U`
(`p1prop8_closedAt_of_seq`).  Then `p_n` lies in the overlap and `q_n = τ(p_n)`.

* If the value of `q` at the main label is `c₁`, it is more than `εN` away from `c₀`, and no
  object near `q` is isomorphic to an object of `N_{s,j}` (`p1prop_ends_N_ev`).
* Otherwise bubbling (`p1prop_N_near_zero`) gives `|a_n| ≥ a₀ > 0` for large `n`; a subsequence
  has `a_n → a'` with `a₀ ≤ |a'| ≤ A''`, and `q = τ(p)` for a point `p` of the overlap
  (`p1prop8_mem_of_lim`).

**`p1prop9_smAt_N`**: the field `smAt` at `N_{s,j}` and every point `o`, when the middle value of
every ghost-bubble centre is more than `εN` away from its main value (as for the covering family
`p1prop7_exists_cover`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (s : Fin 3) (j : Fin nN)

local notation "ΦN'" => p1nstN s (D.hRN s j) (D.hSN s j) D.h1 (p1g2Sub D (P1GIdx.N s j))
  (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff) (haut := p1g2_haut D)
local notation "Φs'" => p1ssLift (δ := D.δs) (hA := D.hAs) D.rSm_pos D.rSm_le
  (p1g2Sub D P1GIdx.sm) (haut := p1g2_haut D)

/-- The section component of a point of `N_{s,j}` is continuous. -/
lemma p1prop9_continuous_eta :
    Continuous (fun x : (p1g2Psi D (.N s j)).O => x.down.1.2) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)

set_option maxHeartbeats 4000000 in
/-- **The field `smAt` of `P1G2Proper` at the ghost-bubble chart `N_{s,j}`**, at every point
`o`, when the middle value of every ghost-bubble centre is more than `εN` away from its main
value. -/
theorem p1prop9_smAt_N (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
    (o : (p1g2Psi D (.N s j)).O) :
    ∃ U : Set (p1g2Psi D (.N s j)).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D (.N s j)) (p1g2Psi D .sm) U := by
  have : SecondCountableTopology (p1g2Psi D .sm).O := p1g2_hSC D .sm
  have hmo := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 o.down.2
  set A'' := (‖o.down.1.1‖ + saA1 D.hG) / 2 with hA''
  set r'' := (‖o.down.1.2‖ + D.rN s j) / 2 with hr''
  have hA''lt : A'' < saA1 D.hG := by rw [hA'']; linarith [hmo.1]
  have hr''lt : r'' < D.rN s j := by rw [hr'']; linarith [hmo.2.2]
  refine ⟨{x | ‖x.down.1.1‖ < A'' ∧ ‖x.down.1.2‖ < r''},
    (isOpen_lt (p1prop_continuous_a D s j).norm continuous_const).inter
      (isOpen_lt (p1prop9_continuous_eta D s j).norm continuous_const),
    ⟨by rw [hA'']; linarith [hmo.1], by rw [hr'']; linarith [hmo.2.2]⟩, ?_⟩
  refine p1prop8_closedAt_of_seq fun q ps q' hpU hiso hq => ?_
  have : Nonempty (Φs').O := ⟨(p1Std, ULift.up ⟨0, mem_ball_self D.rSm_pos⟩)⟩
  have hV : ∀ n, ps n ∈ p1nstV (ΦN') (Φs') := fun n => ⟨q' n, hiso n⟩
  have hτ : ∀ n, q' n = p1nstTau (ΦN') (Φs') (ps n) := fun n =>
    p1nst_tau_eq s (D.hRN s j) (D.hSN s j) D.h1 (p1g2Sub D (.N s j)) D.rSm_pos D.rSm_le
      (p1g2Sub D .sm) (hiso n).some
  by_cases hqm : p1Pt q.1 (p1NMain s) = p1Pt (D.cN s j) 1
  · have hi : D.εN < dist (p1Pt q.1 (p1NMain s)) (p1propNc D s j (p1NMain s)) := by
      rw [hqm, p1propNc, if_pos rfl]; exact hmid s j
    obtain ⟨W, hWo, hqW, hW, -⟩ := p1prop_ends_N_ev D s j q hi
    obtain ⟨n, hn⟩ := (hq.eventually (hWo.mem_nhds hqW)).exists
    exact ((hW _ hn (ps n)).false (hiso n).some.symm).elim
  obtain ⟨W, hWo, hqW, a₀, ha₀, hW⟩ := p1prop_N_near_zero D s j q hqm
  have hev : ∀ᶠ n in atTop, a₀ ≤ ‖(ps n).down.1.1‖ := by
    filter_upwards [hq.eventually (hWo.mem_nhds hqW)] with n hn
    by_contra hlt
    push Not at hlt
    exact (hW _ hn (ps n) hlt).false (hiso n).some.symm
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  have hKc : IsCompact ({a : ℂ | a₀ ≤ ‖a‖} ∩ closedBall 0 A'') :=
    (isCompact_closedBall 0 A'').inter_left (isClosed_le continuous_const continuous_norm)
  have hK : ∀ n, (ps (n + N₀)).down.1.1 ∈ {a : ℂ | a₀ ≤ ‖a‖} ∩ closedBall 0 A'' := fun n =>
    ⟨hN₀ _ (Nat.le_add_left _ _), mem_closedBall_zero_iff.2 (hpU _).1.le⟩
  obtain ⟨a', ha'K, φ, hφ, hlim⟩ := hKc.tendsto_subseq hK
  have hφt : Tendsto (fun n => φ n + N₀) atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop
  have hτ' : Tendsto (fun n => p1nstTau (ΦN') (Φs') (ps (φ n + N₀))) atTop (𝓝 q) :=
    (hq.comp hφt).congr fun n => hτ _
  have ha'0 : a' ≠ 0 := fun e => by
    have := ha'K.1
    change a₀ ≤ ‖a'‖ at this
    rw [e, norm_zero] at this
    linarith
  have ha'A : ‖a'‖ < saA1 D.hG := (mem_closedBall_zero_iff.1 ha'K.2).trans_lt hA''lt
  obtain ⟨p, hpV, hpτ⟩ := p1prop8_mem_of_lim (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0)
    (hβ := isCutoff_stdCutoff) (haut := p1g2_haut D) (hAs := D.hAs) s (D.hRN s j) (D.hSN s j)
    D.h1 (p1g2Sub D (.N s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) D.rSm_le_nsi D.hcov
    (fun n => hV _) hτ' hlim ha'0 ha'A hr''lt (fun n => (hpU _).2.le)
  obtain ⟨f⟩ := p1nstTau_iso hpV
  rw [hpτ] at f
  exact ⟨p, ⟨f⟩⟩

end Family

end GWMemoir
