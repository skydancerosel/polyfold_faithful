import GWMemoir.P1NCa19
import GWMemoir.P1TCa17

/-!
# The transitions between the charts with one node and the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73),
Proposition 3.39 and Theorem 3.13, for the transitions between the charts `N_{s,j}` and `C_{s',j'}`
of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near the maps with one node.  These points have `a = 0` in `N_{s,j}` and
`a₁ ≠ 0`, `a₂ = 0` in `C_{s',j'}`.

* `P1nc1RadD`: the conditions on the charts of a family;
* `p1nc1_nf_psiN`, `p1nc1_nf_psiC`: the normal forms of the objects of the family;
* **`P1nc1AmbNC`**, **`P1nc1AmbCN`**: the data of the transitions in geometric form (domain maps,
  parameters, relations of the maps for `a = 0` and of the glued maps for `a ≠ 0`);
* **`p1nc1_transition_NC`**, **`p1nc1_transition_CN`**: the transitions are the ambient maps of the
  data;
* **`p1nc1_NCZero`**: the nodal part `P1g10NCZero` of the transitions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

set_option hygiene false in
local notation "EUD" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "ENN" => (ScBanach.const ℂ).prod (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)
set_option hygiene false in
local notation "ECC" => parDom (ℂ × ℂ) (ntEuSc D.CC)
set_option hygiene false in
local notation "ηD" => p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-! ## 1. The conditions and the normal forms -/

/-- **The conditions on the charts of the family**: the stabilization points of the chain, the
weights, and the radius functions `R` (charts with one node) and `R'` (corner charts). -/
structure P1nc1RadD (R R' : p1Conf3 → ℝ) : Prop where
  sig : ∃ e : D.CC.s = 2, D.CC.σ = ntSig3 ∘ Fin.cast e
  wt_lt : ∀ m, D.CT.δ m < 2 * Real.pi
  wt : ∃ κw Dw, P1ndtWt D.CT.δ κw Dw
  radN : P1ncRadN D.hA D.hDN R
  radC : P1ncRadC D.CC D.hC1 sig R'

variable {D}

/-- The normal form of the objects of `N_{s,j}`. -/
theorem p1nc1_nf_psiN (s : Fin 3) (j : Fin nN) (q : (p1g2Psi D (.N s j)).O) :
    P1ncNF stdCutoff (D.cN s j) q.down.1.1 (p1NPre p1NLoc (ηD q.down.1.2)) (p1ncLN s)
      ((p1g2Psi D (.N s j)).obj q).1 :=
  p1nc1_nf_N s (D.hRN s j) q.down

/-- The normal form of the objects of `C_{s,j}` with `a₁ ≠ 0`. -/
theorem p1nc1_nf_psiC (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O)
    (h₁ : q.down.1.1.1 ≠ 0) :
    P1ncNF stdCutoff (D.κC s j) q.down.1.1.2 (P1ncPair (p1nc1V q.down.1.1.1 q.down.1.2)
      (p1nc1U q.down.1.2) (nodeSa_c q.down.1.1.1)) (p1cdTau s) ((p1g2Psi D (.C s j)).obj q).1 :=
  p1nc1_nf_C D.hL (D.hRC s j) (p1cuPt q.down) (p1cdTau s) h₁

lemma p1nc1_a1 (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) (h₁ : q.down.1.1.1 ≠ 0) :
    q.down.1.1.1 ∈ t4kΛ :=
  ⟨h₁, p1co_half₁ (p1cuPt q.down)⟩

/-- An object in normal form over `a = 0` has one node. -/
theorem P1ncNF.nodes_one {β : ℝ → ℝ} {κ : p1Conf3} {a : ℂ} {F : twoSpheres.S → S2}
    {l : Fin 3 → Fin 3} {d : ℝ} {α : StableMap omS2 3 3 d} (H : P1ncNF β κ a F l α) (ha : a = 0) :
    α.dom.nodes.ncard = 1 := by
  obtain ⟨hz, f, -⟩ := H.1 ha
  exact (p1cd_nodes_ncard f).symm.trans (Set.ncard_singleton _)

/-- **The partner of a point over `a = 0` of `N_{s,j}`** has `a₁ ≠ 0`. -/
theorem p1nc1_partner_ne {s : Fin 3} {j : Fin nN} {s' : Fin 3} {j' : Fin nC}
    {q : (p1g2Psi D (.N s j)).O} {q' : (p1g2Psi D (.C s' j')).O} (ha : q.down.1.1 = 0)
    (g : StableMap.Iso ((p1g2Psi D (.N s j)).obj q).1 ((p1g2Psi D (.C s' j')).obj q').1) :
    q'.down.1.1.1 ≠ 0 := by
  have key : ∀ α : StableMap omS2 3 3 (D.CT.δ 0), α.dom = p1NDom0 s →
      StableMap.Iso α ((p1g2Psi D (.C s' j')).obj q').1 → q'.down.1.1.1 ≠ 0 := by
    intro α hα f
    have f' := f.φ
    rw [hα] at f'
    exact (p1mx_type_N (D.hRC s' j') isCutoff_stdCutoff (p1cuPt q'.down) f').2.1
  refine key _ ?_ g
  change (p1nfObj s (D.hRN s j) q.down).dom = _
  rw [p1nfObj_of_zero s (D.hRN s j) q.down ha]; rfl

/-! ## 2. The data of the transitions -/

/-- **The data of the transition from `N_{s,j}` to `C_{s',j'}` near `y₀`** (`a = 0`), with image
`y₀'`
(`a₁′ ≠ 0`, `a₂′ = 0`).  `e`, `f` are the maps of the two spheres at `y₀`, in the coordinate of the
first sphere and of the ghost sphere, `f` is compatible with the labels (`lab`), and `(P, Q)` is the
lift: `P = (a₂′, (κ₁, κ₂, d₊, d₋))`, and `Q = ((a₁′, a₂′), ξ′)` is the ambient map. -/
structure P1nc1AmbNC (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC) (y₀ : ENN 0)
    (y₀' : ECC 0) (e f : p1Conf3) (W : Set (ENN 0)) (P : ENN 0 → ℂ × P1tcW) (Q : ENN 0 → ECC 0) :
    Prop where
  lab : P1ncLab f (p1ncLN s) (p1cdTau s')
  lift : P1ncLiftC (S := ENN) D.CC (D.cN s j) (D.κC s' j') (D.rC s' j') W y₀ (fun z => z.1)
    (fun _ => 1) (fun z y => p1NPre p1NLoc (ηD z.2) (Sum.inl y))
    (fun z y => p1NPre p1NLoc (ηD z.2) (Sum.inr y)) e f y₀' P Q

/-- **The data of the transition from `C_{s',j'}` to `N_{s,j}` near `y₀`** (`a₁ ≠ 0`, `a₂ = 0`),
with
image `y₀'` (`a′ = 0`): `(P, X)` is the lift, `P = (a′, (κ₁, κ₂, d₊, d₋))`, and `(P₁, X)` is the
ambient map. -/
structure P1nc1AmbCN (s' : Fin 3) (j' : Fin nC) (s : Fin 3) (j : Fin nN) (y₀ : ECC 0)
    (y₀' : ENN 0) (e f : p1Conf3) (W : Set (ECC 0)) (P : ECC 0 → ℂ × P1tcW) (X : ECC 0 → EUD 0) :
    Prop where
  lab : P1ncLab f (p1cdTau s') (p1ncLN s)
  lift : P1ncLiftN (S := ECC) D.hA D.hDN D.hG D.hσ (D.κC s' j') (D.cN s j) {x | ‖x‖ < D.rN s j} W y₀
    (fun q => q.1.2) (fun q => sdnl_cZ q.1.1) (fun q => p1nc1V q.1.1 q.2) (fun q => p1nc1U q.2) e f
    y₀'.2 P X
  src : ∀ q ∈ W, q.1.1 ≠ 0
  img : y₀'.1 = 0

variable {s s' : Fin 3} {j : Fin nN} {j' : Fin nC} {R R' : p1Conf3 → ℝ}

theorem p1nc1_exists_NC (H : P1nc1RadD D R R') (hrN : ∀ s j, D.rN s j ≤ R (D.cN s j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) (y₀ : (p1g2Psi D (.N s j)).O)
    (y₀' : (p1g2Psi D (.C s' j')).O) (ha : y₀.down.1.1 = 0)
    (hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.N s j)).obj y₀).1
      ((p1g2Psi D (.C s' j')).obj y₀').1)) :
    y₀'.down.1.1.1 ≠ 0 ∧ y₀'.down.1.1.2 = 0 ∧ ∃ e f W P Q,
      P1nc1AmbNC s j s' j' y₀.down.1 y₀'.down.1 e f W P Q := by
  obtain ⟨κw, Dw, hW⟩ := H.wt
  obtain ⟨g⟩ := id hiso
  have h₁ := p1nc1_partner_ne ha g
  have hm := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 y₀.down.2
  have HS := p1nc1_srcN H.radN (D.cN s j) (z₀ := y₀.down.1) ha (hm.2.2.trans_le (hrN s j))
  obtain ⟨h₂, e, f, W, P, Q, -, hl, L⟩ := p1nc1_to_C (C := D.CC) (S := ENN) D.hG D.h1 D.hC1 H.sig
    D.hL (hD := D.hDN) hW H.radC HS
    (u := fun z y => p1NPre p1NLoc (ηD z.2) (Sum.inr y)) (fun z y => p1cc_ex_pt2 _)
    (κ := D.cN s j) (κ' := D.κC s' j') (l := p1ncLN s) (τ := p1cdTau s') (r' := D.rC s' j')
    (q₀' := y₀'.down.1) y₀'.down.2 h₁ (lt_of_lt_of_le (p1co_lt (p1cuPt y₀'.down)) (hrC s' j'))
    ((p1nc1_nf_psiN s j y₀).congr rfl (p1ncPair_one _).symm) (p1nc1_nf_psiC s' j' y₀' h₁) hiso
  exact ⟨h₁, h₂, e, f, W, P, Q, hl, L⟩

theorem p1nc1_exists_CN (H : P1nc1RadD D R R') (hrN : ∀ s j, D.rN s j ≤ R (D.cN s j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) (y₀ : (p1g2Psi D (.C s' j')).O)
    (y₀' : (p1g2Psi D (.N s j)).O) (h₁ : y₀.down.1.1.1 ≠ 0) (h₂ : y₀.down.1.1.2 = 0)
    (hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.C s' j')).obj y₀).1
      ((p1g2Psi D (.N s j)).obj y₀').1)) :
    y₀'.down.1.1 = 0 ∧ ∃ e f W P X, P1nc1AmbCN s' j' s j y₀.down.1 y₀'.down.1 e f W P X := by
  obtain ⟨κw, Dw, hW⟩ := H.wt
  have hm := (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
    isCutoff_stdCutoff).1 y₀'.down.2
  have HS := p1nc1_srcC D.hC1 H.sig H.radC (D.κC s' j') (q₀ := y₀.down.1) (p1nc1_a1 s' j' y₀ h₁) h₂
    (lt_of_lt_of_le (p1co_lt (p1cuPt y₀.down)) (hrC s' j'))
  obtain ⟨h₂', e, f, W, P, X, hWU, hl, L⟩ := p1nc1_to_N (S := ECC) (δ := D.CT.δ) (hB := D.hA)
    (hDB := D.hDN) (p1csA2_glueCharts D.CC) (p1cc_s0A2 D.hC1) D.hG D.hσ D.h1 D.CT.hδ0 H.wt_lt hW
    H.radN HS (u := fun q => p1nc1U q.2) (fun q y => p1nc1_U_eq _ _) (κ := D.κC s' j')
    (κ' := D.cN s j) (l := p1cdTau s') (l' := p1ncLN s) (p1ncLN_surj s) (r' := D.rN s j) (hrN s j)
    (a₀' := y₀'.down.1.1) (x₀' := y₀'.down.1.2) hm.2.2
    ((p1nc1_nf_psiC s' j' y₀ h₁).congr rfl (by rw [sdnl_cZ_eq h₁])) (p1nc1_nf_psiN s j y₀') hiso
  exact ⟨h₂', e, f, W, P, X, hl, L, fun q hq => (hWU hq).1.1, h₂'⟩

/-! ## 3. The transition is the ambient map -/

section NC

variable {y₀ : ENN 0} {y₀' : ECC 0} {e f : p1Conf3} {W : Set (ENN 0)} {P : ENN 0 → ℂ × P1tcW}
  {Q : ENN 0 → ECC 0}

theorem P1nc1AmbNC.isOpen (H : P1nc1AmbNC s j s' j' y₀ y₀' e f W P Q) : IsOpen W ∧ y₀ ∈ W := by
  obtain ⟨w, h⟩ := H.lift.lift.dom
  exact ⟨h.isOpen, h.mem⟩

theorem P1nc1AmbNC.iso (H : P1nc1AmbNC s j s' j' y₀ y₀' e f W P Q)
    (y : (p1g2Psi D (.N s j)).O) (y' : (p1g2Psi D (.C s' j')).O) (hy : y.down.1 ∈ W)
    (h : y'.down.1 = Q y.down.1) :
    Nonempty (StableMap.Iso ((p1g2Psi D (.N s j)).obj y).1
      ((p1g2Psi D (.C s' j')).obj y').1) := by
  have hn := p1nc1_nf_psiC s' j' y' (by rw [h]; exact H.lift.fst_ne _ hy)
  rw [h] at hn
  exact H.lift.lift.iso hy H.lab ((p1nc1_nf_psiN s j y).congr rfl (p1ncPair_one _).symm)
    (hn.congr (H.lift.snd _ hy) rfl)

/-- **The transition `N_{s,j} → C_{s',j'}` is the ambient map `Q`** on the domain `W` of the
data. -/
theorem P1nc1AmbNC.tau (H : P1nc1AmbNC s j s' j' y₀ y₀' e f W P Q)
    {y : (p1g2Psi D (.N s j)).O} (hy : y.down.1 ∈ W) :
    y ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) ∧
      (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) y).down.1 = Q y.down.1 := by
  have := p1g2_hG D (.C s' j')
  set y' : (p1g2Psi D (.C s' j')).O := ULift.up ⟨_, H.lift.mem_O _ hy⟩ with hy'
  have hiso := H.iso y y' hy rfl
  obtain ⟨g⟩ := id hiso
  refine ⟨⟨y', hiso⟩, ?_⟩
  have h : y' = p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) y := p1nstTau_eq_of_iso g
  rw [← h]

theorem P1nc1AmbNC.isoLift {q₀ : (p1g2Psi D (.N s j)).O} (q₀' : (p1g2Psi D (.C s' j')).O)
    (H : P1nc1AmbNC s j s' j' q₀.down.1 y₀' e f W P Q) :
    P1nlIsoLift (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) q₀ := by
  obtain ⟨hWo, hW0⟩ := H.isOpen
  refine ⟨{q | q.down.1 ∈ W}, hWo.preimage
    (continuous_subtype_val.comp continuous_uliftDown), hW0, p1tc1Gm q₀'.down Q, ?_,
    fun q hq => H.iso q _ hq (p1tc1Gm_val (H.lift.mem_O _ hq))⟩
  exact p1tc1Gm_smooth (by simp) (p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
      D.CT.hδ0 isCutoff_stdCutoff (D.rN s j)) (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
      D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos)
    (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s' j'))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s' j').pos) q₀'.down hWo H.lift.smooth H.lift.mem_O

end NC

section CN

variable {y₀ : ECC 0} {y₀' : ENN 0} {e f : p1Conf3} {W : Set (ECC 0)} {P : ECC 0 → ℂ × P1tcW}
  {X : ECC 0 → EUD 0}

theorem P1nc1AmbCN.isOpen (H : P1nc1AmbCN s' j' s j y₀ y₀' e f W P X) : IsOpen W ∧ y₀ ∈ W := by
  obtain ⟨w, h⟩ := H.lift.lift.dom
  exact ⟨h.isOpen, h.mem⟩

/-- The ambient map of the transition `C_{s',j'} → N_{s,j}` is sc-smooth, with values in the set of
the chart. -/
theorem P1nc1AmbCN.smooth (H : P1nc1AmbCN s' j' s j y₀ y₀' e f W P X) :
    IsScSmooth (F := ENN) W (fun q => ((P q).1, X q)) ∧ ((P y₀).1, X y₀) = y₀' ∧
      ∀ q ∈ W, (((P q).1, X q) : ENN 0) ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
        D.CT.hδ0 isCutoff_stdCutoff (D.rN s j) := by
  obtain ⟨hWo, hW0⟩ := H.isOpen
  obtain ⟨w, h⟩ := H.lift.lift.dom
  exact ⟨(p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hWo h.P_smooth).scPair
      (p1nsi_isScDomain hWo) H.lift.smooth, Prod.ext (h.P_zero.trans H.img.symm) H.lift.base,
    fun q hq => (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff).2 ⟨H.lift.fst_lt _ hq, H.lift.proj _ hq, H.lift.mem_N _ hq⟩⟩

theorem P1nc1AmbCN.iso (H : P1nc1AmbCN s' j' s j y₀ y₀' e f W P X)
    (y : (p1g2Psi D (.C s' j')).O) (y' : (p1g2Psi D (.N s j)).O) (hy : y.down.1 ∈ W)
    (h : y'.down.1 = ((P y.down.1).1, X y.down.1)) :
    Nonempty (StableMap.Iso ((p1g2Psi D (.C s' j')).obj y).1
      ((p1g2Psi D (.N s j)).obj y').1) := by
  have h₁ := H.src _ hy
  have hn := p1nc1_nf_psiN s j y'
  rw [h] at hn
  exact H.lift.lift.iso hy H.lab ((p1nc1_nf_psiC s' j' y h₁).congr rfl (by rw [sdnl_cZ_eq h₁]))
    (hn.congr rfl (p1ncPair_one _).symm)

/-- **The transition `C_{s',j'} → N_{s,j}` is the ambient map `(P₁, X)`** on the domain `W` of the
data. -/
theorem P1nc1AmbCN.tau (H : P1nc1AmbCN s' j' s j y₀ y₀' e f W P X)
    {y : (p1g2Psi D (.C s' j')).O} (hy : y.down.1 ∈ W) :
    y ∈ p1nstV (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j)) ∧
      (p1nstTau (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j)) y).down.1 =
        ((P y.down.1).1, X y.down.1) := by
  have := p1g2_hG D (.N s j)
  set y' : (p1g2Psi D (.N s j)).O := ULift.up ⟨_, H.smooth.2.2 _ hy⟩ with hy'
  have hiso := H.iso y y' hy rfl
  obtain ⟨g⟩ := id hiso
  refine ⟨⟨y', hiso⟩, ?_⟩
  have h : y' = p1nstTau (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j)) y := p1nstTau_eq_of_iso g
  rw [← h]

theorem P1nc1AmbCN.isoLift {q₀ : (p1g2Psi D (.C s' j')).O} (q₀' : (p1g2Psi D (.N s j)).O)
    (H : P1nc1AmbCN s' j' s j q₀.down.1 y₀' e f W P X) :
    P1nlIsoLift (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j)) q₀ := by
  obtain ⟨hWo, hW0⟩ := H.isOpen
  refine ⟨{q | q.down.1 ∈ W}, hWo.preimage
    (continuous_subtype_val.comp continuous_uliftDown), hW0,
    p1tc1Gm q₀'.down (fun q => (((P q).1, X q) : ENN 0)), ?_,
    fun q hq => H.iso q _ hq (p1tc1Gm_val (H.smooth.2.2 _ hq))⟩
  exact p1tc1Gm_smooth (by simp) (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s' j'))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s' j').pos)
    (p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
      D.CT.hδ0 isCutoff_stdCutoff (D.rN s j)) (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
      D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos) q₀'.down hWo H.smooth.1 H.smooth.2.2

end CN

/-! ## 4. The transitions -/

/-- **The transition `N_{s,j} → C_{s',j'}` near a point with `a = 0`**: the image has `a₁′ ≠ 0`,
`a₂′ = 0`, and there are data `P1nc1AmbNC` on an open set `W` containing the point, on which the
transition is the ambient map `Q`. -/
theorem p1nc1_transition_NC (H : P1nc1RadD D R R') (hrN : ∀ s j, D.rN s j ≤ R (D.cN s j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) {y₀ : (p1g2Psi D (.N s j)).O}
    (hy₀ : y₀ ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j'))) (ha : y₀.down.1.1 = 0) :
    ∃ y₀' : (p1g2Psi D (.C s' j')).O, y₀'.down.1.1.1 ≠ 0 ∧ y₀'.down.1.1.2 = 0 ∧
      ∃ e f W P Q, P1nc1AmbNC s j s' j' y₀.down.1 y₀'.down.1 e f W P Q ∧
        ∀ y : (p1g2Psi D (.N s j)).O, y.down.1 ∈ W →
          y ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) ∧
          (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) y).down.1 = Q y.down.1 := by
  obtain ⟨y₀', hiso⟩ := hy₀
  obtain ⟨h₁, h₂, e, f, W, P, Q, A⟩ := p1nc1_exists_NC H hrN hrC y₀ y₀' ha hiso
  exact ⟨y₀', h₁, h₂, e, f, W, P, Q, A, fun y hy => A.tau hy⟩

/-- **The transition `C_{s',j'} → N_{s,j}` near a point with `a₁ ≠ 0`, `a₂ = 0`**: the image has
`a′ = 0`, and there are data `P1nc1AmbCN` on an open set `W` containing the point, on which the
transition is the ambient map `(P₁, X)`. -/
theorem p1nc1_transition_CN (H : P1nc1RadD D R R') (hrN : ∀ s j, D.rN s j ≤ R (D.cN s j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) {y₀ : (p1g2Psi D (.C s' j')).O}
    (hy₀ : y₀ ∈ p1nstV (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j))) (h₁ : y₀.down.1.1.1 ≠ 0)
    (h₂ : y₀.down.1.1.2 = 0) :
    ∃ y₀' : (p1g2Psi D (.N s j)).O, y₀'.down.1.1 = 0 ∧
      ∃ e f W P X, P1nc1AmbCN s' j' s j y₀.down.1 y₀'.down.1 e f W P X ∧
        ∀ y : (p1g2Psi D (.C s' j')).O, y.down.1 ∈ W →
          y ∈ p1nstV (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j)) ∧
          (p1nstTau (p1g2Psi D (.C s' j')) (p1g2Psi D (.N s j)) y).down.1 =
            ((P y.down.1).1, X y.down.1) := by
  obtain ⟨y₀', hiso⟩ := hy₀
  obtain ⟨h₁', e, f, W, P, X, A⟩ := p1nc1_exists_CN H hrN hrC y₀ y₀' h₁ h₂ hiso
  exact ⟨y₀', h₁', e, f, W, P, X, A, fun y hy => A.tau hy⟩

/-- **The nodal part of the transitions between a chart with one node and a corner chart.** -/
theorem p1nc1_NCZero (H : P1nc1RadD D R R') (hrN : ∀ s j, D.rN s j ≤ R (D.cN s j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) (s : Fin 3) (j : Fin nN) (s' : Fin 3) (j' : Fin nC) :
    P1g10NCZero D s j s' j' := by
  intro q hq _ ha
  have := p1g2_hG D (.N s j)
  have := p1g2_hG D (.C s' j')
  obtain ⟨y, hy, ⟨g⟩⟩ : ∃ y : (p1g2Psi D (.C s' j')).O,
      p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) q = y ∧
        Nonempty (StableMap.Iso ((p1g2Psi D (.N s j)).obj q).1
          ((p1g2Psi D (.C s' j')).obj y).1) := ⟨_, rfl, p1nstTau_iso hq⟩
  obtain ⟨h₁, h₂, _, _, _, _, _, A⟩ := p1nc1_exists_NC H hrN hrC q y ha ⟨g⟩
  obtain ⟨-, _, _, _, _, _, B⟩ := p1nc1_exists_CN H hrN hrC y q h₁ h₂ ⟨g.symm⟩
  have h := B.isoLift q
  rw [← hy] at h
  exact p1nl_scLocAt_of_isoLift (A.isoLift y) h

end Zero

end GWMemoir
