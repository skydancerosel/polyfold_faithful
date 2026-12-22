import GWMemoir.P1TCa15
import GWMemoir.P1CSmFin1
import GWMemoir.P1Fin7

/-!
# The nodal part of the transitions between a chart at `D₁₂₃` and a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps), Theorem 1.12.

* `P1tc1RadD`, **`p1tc1_exists_rho`**: one pair of radius functions `(R, R')` for all families on
  the charts `p1mob8CT` and `p1mob8CC`;
* `P1tc1AmbTC`, `P1tc1AmbCT`: the data of the transition near a point with one node, from a chart
  at `D₁₂₃` to a corner chart and from a corner chart to a chart at `D₁₂₃`;
* **`p1tc1_transition_TC`**, **`p1tc1_transition_CT`**: near every overlap point with `a = 0` the
  transition is the ambient map `Q` of these data;
* **`p1tc1_TCZero`**: `P1g2TCZero D j s j'` for `r_{T,j} ≤ R(c_j)`, `r_{C,s,j'} ≤ R'(κ_{s,j'})`;
* **`p1tc1_small_TC`**: this property is small on the covering families;
* witness: `p1tc1_exists_fam` (families below all sizes with the radius conditions).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

set_option hygiene false in
local notation "ETT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc D.CT)
set_option hygiene false in
local notation "ECC" => parDom (ℂ × ℂ) (ntEuSc D.CC)

/-! ## 1. The hypotheses on the charts -/

/-- **The conditions on the charts of the family**: the stabilization points of the chain, the
weights, and the radius functions `R` (charts at `D₁₂₃`) and `R'` (corner charts). -/
structure P1tc1RadD (R R' : p1Conf3 → ℝ) : Prop where
  sig : ∃ e : D.CC.s = 2, D.CC.σ = ntSig3 ∘ Fin.cast e
  wt_lt : ∀ m, D.CT.δ m < 2 * Real.pi
  wt : ∃ κw Dw, P1ndtWt D.CT.δ κw Dw
  radT : P1tcRadT D.CT R
  radC : P1tcRadC D.CC R'

variable {D}

/-- The point `(a, η)` of a point of `T_j`, on the ambient space. -/
abbrev p1tc1X (z : ETT 0) := p1ttJ D.CT D.hle z

/-! ## 2. The normal forms on the uniformizers -/

theorem p1tc1_nf_psiT (j : Fin nT) (q : (p1g2Psi D (.T j)).O) :
    P1tcNF stdCutoff (D.cT j) (p1tc1X (D := D) q.down.1).1
      (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (p1tc1X (D := D) q.down.1).2)) (p1tcMT (D.lT j) (D.κT j + q.down.1.1.1))
      ((p1g2Psi D (.T j)).obj q).1 :=
  p1tc1_nf_T (p1tuLam (D.hΛT j) (p1t1In q.down)) (D.hRT j)
    (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In q.down)) (p1tuPt_lt (p1t1In q.down)))

theorem p1tc1_nf_psiC (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O)
    (h₂ : q.down.1.1.2 ≠ 0) :
    P1tcNF stdCutoff (D.κC s j) q.down.1.1.1
      (p1NPre p1NLoc (p1tcGs q.down.1.1.2 (ntocEta D.CC q.down.1.2)))
      (p1tcMC (p1cdTau s) (nodeSa_c q.down.1.1.2)) ((p1g2Psi D (.C s j)).obj q).1 :=
  p1tc1_nf_C D.hL (D.hRC s j) (p1cuPt q.down) (p1cdTau s) h₂

lemma p1tc1_kap_ne (j : Fin nT) (q : (p1g2Psi D (.T j)).O) :
    D.lT j ≠ 0 ∧ D.κT j + q.down.1.1.1 ≠ 0 :=
  have h : P1TripLam (D.lT j) (D.κT j + q.down.1.1.1) := p1tuLam (D.hΛT j) (p1t1In q.down)
  ⟨p1tco_lam_ne_zero h, h.1⟩

lemma p1tc1_a2 (s : Fin 3) (j : Fin nC) (q : (p1g2Psi D (.C s j)).O) (h₂ : q.down.1.1.2 ≠ 0) :
    q.down.1.1.2 ∈ t4kΛ :=
  ⟨h₂, p1co_half₂ (p1cuPt q.down)⟩

/-! ## 3. The data of the transition -/

/-- **The data of the transition from `T_j` to `C_{s,j'}` near `y₀`** (`a = 0`), with image `y₀'`
(`a₁′ = 0`, `a₂′ ≠ 0`): `x₀'` is the glued section of `y₀'` at the node of the two ghost spheres,
`e`, `f` are the automorphisms of the two spheres (`rel`), `(P, K, X)` is the lift, i.e. the
gluing parameter `P₁` and the parameters `P₂` of the domain maps, the constant `K` of the marks
and the section `X` (`lift`: all relations for `a ≠ 0` and `a = 0`), and `Q = ((a₁′, a₂′), ξ′)` is
the ambient map with `a₁′ = P₁`, `c(a₂′) = K` and glued section `X` (`map`). -/
structure P1tc1AmbTC (j : Fin nT) (s : Fin 3) (j' : Fin nC) (y₀ : ETT 0) (y₀' : ECC 0)
    (x₀' : (p1ccE1 D.CC) 0) (e f : p1Conf3) (N₂ : Set ((p1ccE1 D.CC) 0)) (V : Set (ETT 0))
    (P : ETT 0 → ℂ × P1tcW) (K : ETT 0 → ℂ) (X : ETT 0 → (p1ccE1 D.CC) 0) (W : Set (ETT 0))
    (Q : ETT 0 → ECC 0) : Prop where
  rel : P1tc1Rel0 (p1nb_isStdNeck D.CT) (p1nb_dense D.CT) (p1csA1_isStdNeck D.CC) (p1ccD1 D.CC)
    (D.cT j) (D.κC s j') (p1tc1X (D := D) y₀).2 x₀' e f
  sec : p1ccEt1 D.CC x₀' = p1tcGs y₀'.1.2 (ntocEta D.CC y₀'.2)
  lift : P1tc1Lift (S := ETT) (p1nb_isStdNeck D.CT) (p1nb_dense D.CT) (p1csA1_isStdNeck D.CC)
    (p1ccD1 D.CC) (p1csA1_glueCharts D.CC)
    (p1n_sigDisc_of_one (p1csA1_isStdNeck D.CC) (p1cc_s0A1 D.hC1)) isCutoff_stdCutoff
    (p1tcMC (p1cdTau s)) (D.cT j) (D.κC s j') N₂ (fun z => (p1tc1X (D := D) z).1)
    (fun z => (p1tc1X (D := D) z).2) (fun z => p1tcMT (D.lT j) (D.κT j + z.1.1)) y₀ x₀' e f
    (sdnl_cZ y₀'.1.2) V P K X
  map : P1tc1MapC D.CC (D.rC s j') y₀' y₀ V P K X W Q

/-- **The data of the transition from `C_{s,j'}` to `T_j` near `y₀`** (`a₁ = 0`, `a₂ ≠ 0`), with
image `y₀'` (`a′ = 0`): `x(q)` is the glued section of `q` at the node of the two ghost spheres
(`src`), `(P, K, X)` is the lift, and `Q = (κ′ - κ_j, a′, η′)` is the ambient map with `a′ = P₁`,
`κ′ = K`, `η′ = X` (`map`). -/
structure P1tc1AmbCT (s : Fin 3) (j' : Fin nC) (j : Fin nT) (y₀ : ECC 0) (y₀' : ETT 0)
    (x : ECC 0 → (p1ccE1 D.CC) 0) (e f : p1Conf3)
    (N₂ : Set ((p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)) 0))
    (V : Set (ECC 0)) (P : ECC 0 → ℂ × P1tcW) (K : ECC 0 → ℂ)
    (X : ECC 0 → (p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)) 0)
    (W : Set (ECC 0)) (Q : ECC 0 → ETT 0) : Prop where
  rel : P1tc1Rel0 (p1csA1_isStdNeck D.CC) (p1ccD1 D.CC) (p1nb_isStdNeck D.CT) (p1nb_dense D.CT)
    (D.κC s j') (D.cT j) (x y₀) (p1tc1X (D := D) y₀').2 e f
  lift : P1tc1Lift (S := ECC) (p1csA1_isStdNeck D.CC) (p1ccD1 D.CC) (p1nb_isStdNeck D.CT)
    (p1nb_dense D.CT) (p1nb_glueCharts D.CT) (p1nb_sigDisc D.CT) isCutoff_stdCutoff
    (p1tcMT (D.lT j)) (D.κC s j') (D.cT j) N₂ (fun q => q.1.1) x
    (fun q => p1tcMC (p1cdTau s) (sdnl_cZ q.1.2)) y₀ (p1tc1X (D := D) y₀').2 e f
    (D.κT j + y₀'.1.1) V P K X
  map : P1tc1MapT D.CT D.hle (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j) y₀' y₀ V P K X W Q
  src : ∀ q ∈ V, q.1.2 ≠ 0 ∧ p1ccEt1 D.CC (x q) = p1tcGs q.1.2 (ntocEta D.CC q.2)

variable {j : Fin nT} {s : Fin 3} {j' : Fin nC} {R R' : p1Conf3 → ℝ}

theorem p1tc1_exists_TC (H : P1tc1RadD D R R') (hrT : ∀ j, D.rT j ≤ R (D.cT j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) (y₀ : (p1g2Psi D (.T j)).O)
    (y₀' : (p1g2Psi D (.C s j')).O) (ha : p1g2A D j y₀ = 0) (h₂' : y₀'.down.1.1.2 ≠ 0)
    (hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.T j)).obj y₀).1
      ((p1g2Psi D (.C s j')).obj y₀').1)) :
    y₀'.down.1.1.1 = 0 ∧ ∃ x₀' e f N₂ V P K X W Q,
      P1tc1AmbTC j s j' y₀.down.1 y₀'.down.1 x₀' e f N₂ V P K X W Q := by
  obtain ⟨κw, Dw, hW⟩ := H.wt
  obtain ⟨hl, hκ⟩ := p1tc1_kap_ne j y₀
  have hq : ‖(p1tc1X (D := D) y₀.down.1).2‖ < R (D.cT j) :=
    lt_of_lt_of_le (p1to_lt (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In y₀.down))
      (p1tuPt_lt (p1t1In y₀.down)))) (hrT j)
  obtain ⟨h₁', x₀', e, f, N₂, V, P, K, X, W, Q, h1, h2, h3, h4⟩ :=
    p1tc1_amb_TC (CT := D.CT) (C₀ := D.CC₀) D.hle D.hE D.hT1 H.sig D.hC1 D.hL H.wt_lt hW H.radT
      H.radC (p1cdTau s) hl (c := D.cT j) (c' := D.κC s j') (r' := D.rC s j')
      (q₀ := y₀.down.1) (q₀' := y₀'.down.1) ha hκ hq y₀'.down.2 h₂'
      (lt_of_lt_of_le (p1co_lt (p1cuPt y₀'.down)) (hrC s j')) (p1tc1_nf_psiT j y₀)
      (p1tc1_nf_psiC s j' y₀' h₂') hiso
  exact ⟨h₁', x₀', e, f, N₂, V, P, K, X, W, Q, h1, h2, h3, h4⟩

theorem p1tc1_exists_CT (H : P1tc1RadD D R R') (hrT : ∀ j, D.rT j ≤ R (D.cT j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) (y₀ : (p1g2Psi D (.C s j')).O)
    (y₀' : (p1g2Psi D (.T j)).O) (h₁ : y₀.down.1.1.1 = 0) (h₂ : y₀.down.1.1.2 ≠ 0)
    (hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.C s j')).obj y₀).1
      ((p1g2Psi D (.T j)).obj y₀').1)) :
    p1g2A D j y₀' = 0 ∧ ∃ x e f N₂ V P K X W Q,
      P1tc1AmbCT s j' j y₀.down.1 y₀'.down.1 x e f N₂ V P K X W Q := by
  obtain ⟨κw, Dw, hW⟩ := H.wt
  obtain ⟨hl, hκ⟩ := p1tc1_kap_ne j y₀'
  have hr : ‖(p1tc1X (D := D) y₀'.down.1).2‖ < D.rT j :=
    p1to_lt (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In y₀'.down))
      (p1tuPt_lt (p1t1In y₀'.down)))
  obtain ⟨h₁', x, e, f, N₂, V, P, K, X, W, Q, h1, h3, h4, h5⟩ :=
    p1tc1_amb_CT (CT := D.CT) (C₀ := D.CC₀) D.hle D.hE D.hT1 H.sig D.hC1 H.wt_lt hW H.radT
      H.radC (p1cdTau s) hl D.hEc (c := D.κC s j') (c' := D.cT j) (D.hΛo j) (r' := D.rT j)
      (ρ' := D.ρT j) (q₀ := y₀.down.1) (q₀' := y₀'.down.1) h₁ (p1tc1_a2 s j' y₀ h₂)
      (lt_of_lt_of_le (p1co_lt (p1cuPt y₀.down)) (hrC s j')) y₀'.down.2 hκ hr
      (lt_of_lt_of_le hr (hrT j)) (p1tc1_nf_psiC s j' y₀ h₂) (p1tc1_nf_psiT j y₀') hiso
  exact ⟨h₁', x, e, f, N₂, V, P, K, X, W, Q, h1, h3, h4, h5⟩

/-- **The partner of an overlap point with `a = 0`.** -/
theorem p1tc1_partner {q : (p1g2Psi D (.T j)).O}
    (hq : q ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j'))) :
    ∃ y : (p1g2Psi D (.C s j')).O, p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) q = y ∧
      y.down.1.1.2 ≠ 0 ∧ Nonempty (StableMap.Iso ((p1g2Psi D (.T j)).obj q).1
        ((p1g2Psi D (.C s j')).obj y).1) :=
  ⟨_, rfl, (p1g2_TC_overlap j s j' hq).1, p1nstTau_iso hq⟩

/-! ## 4. The transition is the ambient map -/

section TC

variable {y₀ : ETT 0} {y₀' : ECC 0} {x₀' : (p1ccE1 D.CC) 0} {e f : p1Conf3}
  {N₂ : Set ((p1ccE1 D.CC) 0)} {V : Set (ETT 0)} {P : ETT 0 → ℂ × P1tcW} {K : ETT 0 → ℂ}
  {X : ETT 0 → (p1ccE1 D.CC) 0} {W : Set (ETT 0)} {Q : ETT 0 → ECC 0}

/-- The isomorphism of the objects in normal form. -/
theorem P1tc1AmbTC.iso_nf (H : P1tc1AmbTC j s j' y₀ y₀' x₀' e f N₂ V P K X W Q) {z : ETT 0}
    (hz : z ∈ W) {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (hα : P1tcNF stdCutoff (D.cT j) (p1tc1X (D := D) z).1
      (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)
        (p1tc1X (D := D) z).2)) (p1tcMT (D.lT j) (D.κT j + z.1.1)) α)
    (hα' : P1tcNF stdCutoff (D.κC s j') (Q z).1.1
      (p1NPre p1NLoc (p1tcGs (Q z).1.2 (ntocEta D.CC (Q z).2)))
      (p1tcMC (p1cdTau s) (nodeSa_c (Q z).1.2)) α') : Nonempty (α.Iso α') := by
  have L := H.lift
  have M := H.map
  have h1 := M.fst z hz
  have h2 := M.glue z hz
  have h3 := (sdnl_cZ_eq (M.snd_ne z hz)).symm.trans (M.cZ z hz)
  have hz' := M.sub hz
  clear M H
  refine P1tc1Lift.iso L hz' hα ?_
  exact hα'.congr h1 (congrArg (p1NPre p1NLoc) h2) (congrArg (p1tcMC (p1cdTau s)) h3)

theorem P1tc1AmbTC.iso (H : P1tc1AmbTC j s j' y₀ y₀' x₀' e f N₂ V P K X W Q)
    (y : (p1g2Psi D (.T j)).O) (y' : (p1g2Psi D (.C s j')).O) (hy : y.down.1 ∈ W)
    (h : y'.down.1 = Q y.down.1) :
    Nonempty (StableMap.Iso ((p1g2Psi D (.T j)).obj y).1 ((p1g2Psi D (.C s j')).obj y').1) := by
  have h₂ := H.map.snd_ne _ hy
  have hn := p1tc1_nf_psiC s j' y' (by rw [h]; exact h₂)
  rw [h] at hn
  exact H.iso_nf hy (p1tc1_nf_psiT j y) hn

/-- **The transition `T_j → C_{s,j'}` is the ambient map `Q`** on the domain `W` of the data. -/
theorem P1tc1AmbTC.tau (H : P1tc1AmbTC j s j' y₀ y₀' x₀' e f N₂ V P K X W Q)
    {y : (p1g2Psi D (.T j)).O} (hy : y.down.1 ∈ W) :
    y ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) ∧
      (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) y).down.1 = Q y.down.1 := by
  have := p1g2_hG D (.C s j')
  set y' : (p1g2Psi D (.C s j')).O := ULift.up ⟨_, H.map.mem_O _ hy⟩ with hy'
  have hiso := H.iso y y' hy rfl
  obtain ⟨g⟩ := id hiso
  refine ⟨⟨y', hiso⟩, ?_⟩
  have h : y' = p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) y := p1nstTau_eq_of_iso g
  rw [← h]

theorem P1tc1AmbTC.isoLift {q₀ : (p1g2Psi D (.T j)).O} (q₀' : (p1g2Psi D (.C s j')).O)
    (H : P1tc1AmbTC j s j' q₀.down.1 y₀' x₀' e f N₂ V P K X W Q) :
    P1nlIsoLift (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) q₀ := by
  refine ⟨{q | q.down.1 ∈ W}, H.map.isOpen.preimage
    (continuous_subtype_val.comp continuous_uliftDown), H.map.mem, p1tc1Gm q₀'.down Q, ?_,
    fun q hq => H.iso q _ hq (p1tc1Gm_val (H.map.mem_O _ hq))⟩
  exact p1tc1Gm_smooth (by simp) (p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j)
      (D.rT j) (D.ρT j)) (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j))
    (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j'))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j').pos) q₀'.down H.map.isOpen H.map.smooth
    H.map.mem_O

end TC

section CT

variable {y₀ : ECC 0} {y₀' : ETT 0} {x : ECC 0 → (p1ccE1 D.CC) 0} {e f : p1Conf3}
  {N₂ : Set ((p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)) 0)}
  {V : Set (ECC 0)} {P : ECC 0 → ℂ × P1tcW} {K : ECC 0 → ℂ}
  {X : ECC 0 → (p1NEuSc (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT)) 0}
  {W : Set (ECC 0)} {Q : ECC 0 → ETT 0}

theorem P1tc1AmbCT.iso (H : P1tc1AmbCT s j' j y₀ y₀' x e f N₂ V P K X W Q)
    (y : (p1g2Psi D (.C s j')).O) (y' : (p1g2Psi D (.T j)).O) (hy : y.down.1 ∈ W)
    (h : y'.down.1 = Q y.down.1) :
    Nonempty (StableMap.Iso ((p1g2Psi D (.C s j')).obj y).1 ((p1g2Psi D (.T j)).obj y').1) := by
  obtain ⟨h₂, hx⟩ := H.src _ (H.map.sub hy)
  have hn := p1tc1_nf_psiT j y'
  rw [h] at hn
  exact P1tc1MapT.iso H.lift H.map hy
    ((p1tc1_nf_psiC s j' y h₂).congr rfl (congrArg (p1NPre p1NLoc) hx.symm)
      (congrArg (p1tcMC (p1cdTau s)) (sdnl_cZ_eq h₂).symm)) hn

/-- **The transition `C_{s,j'} → T_j` is the ambient map `Q`** on the domain `W` of the data. -/
theorem P1tc1AmbCT.tau (H : P1tc1AmbCT s j' j y₀ y₀' x e f N₂ V P K X W Q)
    {y : (p1g2Psi D (.C s j')).O} (hy : y.down.1 ∈ W) :
    y ∈ p1nstV (p1g2Psi D (.C s j')) (p1g2Psi D (.T j)) ∧
      (p1nstTau (p1g2Psi D (.C s j')) (p1g2Psi D (.T j)) y).down.1 = Q y.down.1 := by
  have := p1g2_hG D (.T j)
  set y' : (p1g2Psi D (.T j)).O := ULift.up ⟨_, H.map.mem_O _ hy⟩ with hy'
  have hiso := H.iso y y' hy rfl
  obtain ⟨g⟩ := id hiso
  refine ⟨⟨y', hiso⟩, ?_⟩
  have h : y' = p1nstTau (p1g2Psi D (.C s j')) (p1g2Psi D (.T j)) y := p1nstTau_eq_of_iso g
  rw [← h]

theorem P1tc1AmbCT.isoLift {q₀ : (p1g2Psi D (.C s j')).O} (q₀' : (p1g2Psi D (.T j)).O)
    (H : P1tc1AmbCT s j' j q₀.down.1 y₀' x e f N₂ V P K X W Q) :
    P1nlIsoLift (p1g2Psi D (.C s j')) (p1g2Psi D (.T j)) q₀ := by
  refine ⟨{q | q.down.1 ∈ W}, H.map.isOpen.preimage
    (continuous_subtype_val.comp continuous_uliftDown), H.map.mem, p1tc1Gm q₀'.down Q, ?_,
    fun q hq => H.iso q _ hq (p1tc1Gm_val (H.map.mem_O _ hq))⟩
  exact p1tc1Gm_smooth (by simp) (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j'))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j').pos)
    (p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j))
    (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j)) q₀'.down H.map.isOpen
    H.map.smooth H.map.mem_O

end CT

/-! ## 5. The transitions -/

/-- **The transition `T_j → C_{s,j'}` near a point with `a = 0`**: the image has `a₁′ = 0`,
`a₂′ ≠ 0`, and there are data `P1tc1AmbTC` on an open set `W` containing the point, on which the
transition is the ambient map `Q`. -/
theorem p1tc1_transition_TC (H : P1tc1RadD D R R') (hrT : ∀ j, D.rT j ≤ R (D.cT j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) {y₀ : (p1g2Psi D (.T j)).O}
    (hy₀ : y₀ ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j'))) (ha : p1g2A D j y₀ = 0) :
    ∃ y₀' : (p1g2Psi D (.C s j')).O, y₀'.down.1.1.1 = 0 ∧ y₀'.down.1.1.2 ≠ 0 ∧
      ∃ x₀' e f N₂ V P K X W Q,
        P1tc1AmbTC j s j' y₀.down.1 y₀'.down.1 x₀' e f N₂ V P K X W Q ∧
        ∀ y : (p1g2Psi D (.T j)).O, y.down.1 ∈ W →
          y ∈ p1nstV (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) ∧
          (p1nstTau (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) y).down.1 = Q y.down.1 := by
  obtain ⟨y₀', -, h₂', hiso⟩ := p1tc1_partner hy₀
  obtain ⟨h₁', x₀', e, f, N₂, V, P, K, X, W, Q, A⟩ :=
    p1tc1_exists_TC H hrT hrC y₀ y₀' ha h₂' hiso
  exact ⟨y₀', h₁', h₂', x₀', e, f, N₂, V, P, K, X, W, Q, A, fun y hy => A.tau hy⟩

/-- **The transition `C_{s,j'} → T_j` near a point with `a₁ = 0`, `a₂ ≠ 0`**: the image has
`a′ = 0`, and there are data `P1tc1AmbCT` on an open set `W` containing the point, on which the
transition is the ambient map `Q`. -/
theorem p1tc1_transition_CT (H : P1tc1RadD D R R') (hrT : ∀ j, D.rT j ≤ R (D.cT j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) {y₀ : (p1g2Psi D (.C s j')).O}
    (hy₀ : y₀ ∈ p1nstV (p1g2Psi D (.C s j')) (p1g2Psi D (.T j))) (h₁ : y₀.down.1.1.1 = 0)
    (h₂ : y₀.down.1.1.2 ≠ 0) :
    ∃ y₀' : (p1g2Psi D (.T j)).O, p1g2A D j y₀' = 0 ∧
      ∃ x e f N₂ V P K X W Q,
        P1tc1AmbCT s j' j y₀.down.1 y₀'.down.1 x e f N₂ V P K X W Q ∧
        ∀ y : (p1g2Psi D (.C s j')).O, y.down.1 ∈ W →
          y ∈ p1nstV (p1g2Psi D (.C s j')) (p1g2Psi D (.T j)) ∧
          (p1nstTau (p1g2Psi D (.C s j')) (p1g2Psi D (.T j)) y).down.1 = Q y.down.1 := by
  obtain ⟨y₀', hiso⟩ := hy₀
  obtain ⟨h₁', x, e, f, N₂, V, P, K, X, W, Q, A⟩ :=
    p1tc1_exists_CT H hrT hrC y₀ y₀' h₁ h₂ hiso
  exact ⟨y₀', h₁', x, e, f, N₂, V, P, K, X, W, Q, A, fun y hy => A.tau hy⟩

/-- **The nodal part of the transitions between a chart at `D₁₂₃` and a corner chart.** -/
theorem p1tc1_TCZero (H : P1tc1RadD D R R') (hrT : ∀ j, D.rT j ≤ R (D.cT j))
    (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j)) (j : Fin nT) (s : Fin 3) (j' : Fin nC) :
    P1g2TCZero D j s j' := by
  intro q hq ha
  have := p1g2_hG D (.T j)
  have := p1g2_hG D (.C s j')
  obtain ⟨y, hy, h₂', ⟨g⟩⟩ := p1tc1_partner hq
  obtain ⟨h₁', _, _, _, _, _, _, _, _, _, _, A⟩ := p1tc1_exists_TC H hrT hrC q y ha h₂' ⟨g⟩
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, B⟩ :=
    p1tc1_exists_CT H hrT hrC y q h₁' h₂' ⟨g.symm⟩
  have h := B.isoLift q
  rw [← hy] at h
  exact p1nl_scLocAt_of_isoLift (A.isoLift y) h

end Zero

/-! ## 6. The radius functions on the chosen charts -/

/-- **One pair of radius functions for all families on the charts `p1mob8CT`, `p1mob8CC`.** -/
theorem p1tc1_exists_rho : ∃ R R' : p1Conf3 → ℝ, (∀ c, 0 < R c) ∧ (∀ c, 0 < R' c) ∧
    ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC), D.CT = p1mob8CT → D.CC₀ = p1mob8CC →
      P1tc1RadD D R R' := by
  obtain ⟨hs1, hL, -, -, -, hσ, -⟩ := p1corner_exists_chart.choose_spec
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hT1 : ∀ j, (ntA2 p1mob8CT).s0 j = 1 := p1nb_D123.choose_spec.1
  have hσ' : ∃ e : (p1gCC p1mob8CC p1mob8CT).s = 2,
      (p1gCC p1mob8CC p1mob8CT).σ = ntSig3 ∘ Fin.cast e := hσ
  have hW : ∃ κw Dw, P1ndtWt p1mob8CT.δ κw Dw := ⟨_, _, by rw [hδ]; exact p1ndtWt_nodeWeights⟩
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  obtain ⟨R, hR⟩ := p1tc1_exists_radT p1mob8CT hT1
  obtain ⟨R', hR'⟩ := p1tc1_exists_radC (p1gCC p1mob8CC p1mob8CT) hσ' hs1
  refine ⟨R, R', hR.1, hR'.1, fun {nN nT nC} D hD hD' => ?_⟩
  have kT : ∀ CT : NTChart sphTree2 ntCentre2, CT = p1mob8CT →
      (∀ m, CT.δ m < 2 * Real.pi) ∧ (∃ κw Dw, P1ndtWt CT.δ κw Dw) ∧ P1tcRadT CT R := by
    rintro _ rfl
    exact ⟨hδ2, hW, hR⟩
  have kC : ∀ CC : NTChart chain3 ntCentre3, CC = p1gCC p1mob8CC p1mob8CT →
      (∃ e : CC.s = 2, CC.σ = ntSig3 ∘ Fin.cast e) ∧ P1tcRadC CC R' := by
    rintro _ rfl
    exact ⟨hσ', hR'⟩
  have hC := kC D.CC (by change p1gCC D.CC₀ D.CT = _; rw [hD, hD'])
  exact ⟨hC.1, (kT D.CT hD).1, (kT D.CT hD).2.1, (kT D.CT hD).2.2, hC.2⟩

/-! ## 7. The property on the covering families -/

/-- **The radius conditions are small.** -/
theorem p1tc1_small_rad : P1faSmall fun F => ∃ R R' : p1Conf3 → ℝ, P1tc1RadD F.D R R' ∧
    (∀ j, F.D.rT j ≤ R (F.D.cT j)) ∧ ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j) := by
  obtain ⟨R, R', hR0, hR0', hR⟩ := p1tc1_exists_rho
  exact ⟨{ p1faOne with
      T := fun _ c => R c, hT := fun _ c _ _ => hR0 c, C := fun _ c => R' c,
      hC := fun _ c => hR0' c },
    fun F hF => ⟨R, R', hR F.D hF.CT hF.CC₀, hF.rT, hF.rC⟩⟩

/-- **The nodal part of the transitions between the charts at `D₁₂₃` and the corner charts is
small.** -/
theorem p1tc1_small_TC : P1faSmall fun F => ∀ j s j', P1g2TCZero F.D j s j' :=
  p1tc1_small_rad.mono fun _ ⟨_, _, H, hT, hC⟩ => p1tc1_TCZero H hT hC

/-- **Families with this property exist below all sizes.** -/
theorem p1tc1_exists_fam (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    (∃ R R' : p1Conf3 → ℝ, P1tc1RadD F.D R R' ∧ (∀ j, F.D.rT j ≤ R (F.D.cT j)) ∧
      ∀ s j, F.D.rC s j ≤ R' (F.D.κC s j)) ∧ ∀ j s j', P1g2TCZero F.D j s j' :=
  (p1tc1_small_rad.and p1tc1_small_TC).exists_fit ρ

end GWMemoir
