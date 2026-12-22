import GWMemoir.P1TCa16
import GWMemoir.P1CCa23
import GWMemoir.P1OffTC

/-!
# The transitions between the corner charts at the points `a₁ = 0`, `a₂ ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps), Theorem 1.12.

* `P1tcCC01`: the local form at the overlap points with `a₁ = 0`, `a₂ ≠ 0`;
  `P1tcCC10`: at the overlap points with `a₁ ≠ 0`, `a₂ = 0`;
  **`p1tc1_ccOne`**: together they give `P1ccOne`;
* **`p1tc1_CC_type`**: isomorphisms of the objects keep `a₂ ≠ 0` for the points with `a₁ = 0`
  (all three marked points lie on the ghost component);
* `P1tc1AmbCC`, **`p1tc1_transition_CC`**: near every such overlap point the image has `a₁′ = 0`,
  `a₂′ ≠ 0`, and the transition is the ambient map `Q` of the data;
* **`p1tc1_CC01`**: `P1tcCC01 D s j s' j'` for `r_{C} ≤ R'(κ)`, for all pairs of corner charts;
  for `s ≠ s'` there are no such overlap points (`p1tc1_CC_corner`), and the proof does not use
  this;
* **`p1tc1_small_CC01`**, **`p1tc1_small_ccOne`**, `p1tc1_small_CC`: the property is small on the
  covering families; with the part `P1tcCC10` it gives `P1ccOne`, hence `P1g10CCZero`;
* witnesses: `p1tc1_CC10_self`, `p1tc1_transition_CC_witness`, `p1tc1_exists_fam_CC`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The type of the partner -/

section CType

variable {C C' : NTChart chain3 ntCentre3} {κ κ' : p1Conf3} {r r' : ℝ} (hR : P1coRad C κ r)
  (hR' : P1coRad C' κ' r') {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
  (q : p1coO C r) (q' : p1coO C' r')

/-- In type `01` the points `z_k, z_i, z_j` lie on one component. -/
lemma p1tc1_01_same {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2) {i j : Fin 5}
    (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    P1crsSame (p1CDom01 a h0 h) i j := by
  change p1cdZ01 (nodeSa_c a) i ∈ connectedComponent (p1cdZ01 (nodeSa_c a) j)
  rw [p1crs_z01 _ hi, p1crs_z01 _ hj]
  exact inr_mem_connectedComponent _ _

/-- **Isomorphisms keep `a₂ ≠ 0` for the points with `a₁ = 0`**, for all labellings of the
corners. -/
theorem p1tc1_CC_type {s s' : Fin 3} (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0)
    (f : (p1CObjF hR hβ q (p1cdTau s)).dom.Iso (p1CObjF hR' hβ' q' (p1cdTau s')).dom) :
    q'.1.1.2 ≠ 0 := by
  intro h₂'
  obtain ⟨v, -, hv⟩ := p1crs_exists_third (show s' + 1 ≠ s' by fin_cases s' <;> decide)
  refine p1crs_C_not_same (p1crs_objN2 hR' hβ' q' h₂') hv (P1crsSame.iso f ?_)
  have key : ∀ X : NodalSurface 5, X = p1CDom01 _ h₂ (p1co_half₂ q) →
      P1crsSame (X.forgetMarked (p1cdLab (p1cdTau s))) s' v := by
    rintro _ rfl
    exact p1tc1_01_same h₂ (p1co_half₂ q) (p1crsLab_mem s s') (p1crsLab_mem s v)
  exact key _ (p1CObj_dom_01 hR hβ q h₁ h₂)

/-- **Two corners do not meet over `a₁ = 0`, `a₂ ≠ 0`.** -/
theorem p1tc1_CC_corner {s s' : Fin 3} (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0)
    (h₁' : q'.1.1.1 = 0) (h₂' : q'.1.1.2 ≠ 0)
    (f : (p1CObjF hR hβ q (p1cdTau s)).dom.Iso (p1CObjF hR' hβ' q' (p1cdTau s')).dom) :
    s = s' := by
  by_contra hss
  have key : ∀ (X Y : NodalSurface 5), X = p1CDom01 _ h₂ (p1co_half₂ q) →
      Y = p1CDom01 _ h₂' (p1co_half₂ q') →
      (X.forgetMarked (p1cdLab (p1cdTau s))).Iso
        (Y.forgetMarked (p1cdLab (p1cdTau s'))) → False := by
    rintro _ _ rfl rfl g
    exact p1crs_core01 hss g
  exact key _ _ (p1CObj_dom_01 hR hβ q h₁ h₂) (p1CObj_dom_01 hR' hβ' q' h₁' h₂') f

end CType

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

set_option hygiene false in
local notation "ECC" => parDom (ℂ × ℂ) (ntEuSc D.CC)

/-! ## 2. The two parts of the points with one node -/

/-- **The local form at the overlap points of two corner charts with `a₁ = 0`, `a₂ ≠ 0`.** -/
def P1tcCC01 (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')), (p1ccPr D s j q).1 = 0 →
    (p1ccPr D s j q).2 ≠ 0 → P1g2LocAt D (.C s j) (.C s' j') q

/-- **The local form at the overlap points of two corner charts with `a₁ ≠ 0`, `a₂ = 0`.** -/
def P1tcCC10 (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : Prop :=
  ∀ q ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')), q ∉ p1g2V D (.C s j) →
    (p1ccPr D s j q).1 ≠ 0 → (p1ccPr D s j q).2 = 0 → P1g2LocAt D (.C s j) (.C s' j') q

variable {D}

/-- **`P1ccOne` from its two parts.** -/
theorem p1tc1_ccOne {s : Fin 3} {j : Fin nC} {s' : Fin 3} {j' : Fin nC}
    (h01 : P1tcCC01 D s j s' j') (h10 : P1tcCC10 D s j s' j') : P1ccOne D s j s' j' :=
  fun q hq hV h => h.elim (fun h => h01 q hq h.1 h.2) fun h => h10 q hq hV h.1 h.2

/-- **Witness for `P1tcCC10`**: it holds for a chart and itself. -/
theorem p1tc1_CC10_self (s : Fin 3) (j : Fin nC) : P1tcCC10 D s j s j :=
  fun q hq hV h₁ h₂ => p1cc_one_self s j q hq hV (Or.inr ⟨h₁, h₂⟩)

/-! ## 3. The data of the transition -/

/-- **The data of the transition from `C_{s,j}` to `C_{s',j'}` near `y₀`** (`a₁ = 0`, `a₂ ≠ 0`),
with image `y₀'` (`a₁′ = 0`, `a₂′ ≠ 0`): `x(q)` is the glued section of `q` at the node of the two
ghost spheres (`src`), `x₀'` that of `y₀'` (`sec`), `e`, `f` are the automorphisms of the two
spheres (`rel`), `(P, K, X)` is the lift, and `Q = ((a₁′, a₂′), ξ′)` is the ambient map with
`a₁′ = P₁`, `c(a₂′) = K` and glued section `X` (`map`). -/
structure P1tc1AmbCC (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) (y₀ y₀' : ECC 0)
    (x : ECC 0 → (p1ccE1 D.CC) 0) (x₀' : (p1ccE1 D.CC) 0) (e f : p1Conf3)
    (N₂ : Set ((p1ccE1 D.CC) 0)) (V : Set (ECC 0)) (P : ECC 0 → ℂ × P1tcW) (K : ECC 0 → ℂ)
    (X : ECC 0 → (p1ccE1 D.CC) 0) (W : Set (ECC 0)) (Q : ECC 0 → ECC 0) : Prop where
  rel : P1tc1Rel0 (p1csA1_isStdNeck D.CC) (p1ccD1 D.CC) (p1csA1_isStdNeck D.CC) (p1ccD1 D.CC)
    (D.κC s j) (D.κC s' j') (x y₀) x₀' e f
  sec : p1ccEt1 D.CC x₀' = p1tcGs y₀'.1.2 (ntocEta D.CC y₀'.2)
  lift : P1tc1Lift (S := ECC) (p1csA1_isStdNeck D.CC) (p1ccD1 D.CC) (p1csA1_isStdNeck D.CC)
    (p1ccD1 D.CC) (p1csA1_glueCharts D.CC)
    (p1n_sigDisc_of_one (p1csA1_isStdNeck D.CC) (p1cc_s0A1 D.hC1)) isCutoff_stdCutoff
    (p1tcMC (p1cdTau s')) (D.κC s j) (D.κC s' j') N₂ (fun q => q.1.1) x
    (fun q => p1tcMC (p1cdTau s) (sdnl_cZ q.1.2)) y₀ x₀' e f (sdnl_cZ y₀'.1.2) V P K X
  map : P1tc1MapC D.CC (D.rC s' j') y₀' y₀ V P K X W Q
  src : ∀ q ∈ V, q.1.2 ≠ 0 ∧ p1ccEt1 D.CC (x q) = p1tcGs q.1.2 (ntocEta D.CC q.2)

variable {s s' : Fin 3} {j j' : Fin nC} {R R' : p1Conf3 → ℝ}

theorem p1tc1_exists_CC (H : P1tc1RadD D R R') (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j))
    (y₀ : (p1g2Psi D (.C s j)).O) (y₀' : (p1g2Psi D (.C s' j')).O) (h₁ : y₀.down.1.1.1 = 0)
    (h₂ : y₀.down.1.1.2 ≠ 0) (h₂' : y₀'.down.1.1.2 ≠ 0)
    (hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.C s j)).obj y₀).1
      ((p1g2Psi D (.C s' j')).obj y₀').1)) :
    y₀'.down.1.1.1 = 0 ∧ ∃ x x₀' e f N₂ V P K X W Q,
      P1tc1AmbCC s j s' j' y₀.down.1 y₀'.down.1 x x₀' e f N₂ V P K X W Q := by
  obtain ⟨κw, Dw, hW⟩ := H.wt
  obtain ⟨h₁', x, x₀', e, f, N₂, V, P, K, X, W, Q, h1, h2, h3, h4, h5⟩ :=
    p1tc1_amb_CC (C := D.CC) H.sig D.hC1 D.hL H.wt_lt hW H.radC (p1cdTau s) (p1cdTau s')
      (c := D.κC s j) (c' := D.κC s' j') (r' := D.rC s' j')
      (q₀ := y₀.down.1) (q₀' := y₀'.down.1) h₁ (p1tc1_a2 s j y₀ h₂)
      (lt_of_lt_of_le (p1co_lt (p1cuPt y₀.down)) (hrC s j)) y₀'.down.2 h₂'
      (lt_of_lt_of_le (p1co_lt (p1cuPt y₀'.down)) (hrC s' j')) (p1tc1_nf_psiC s j y₀ h₂)
      (p1tc1_nf_psiC s' j' y₀' h₂') hiso
  exact ⟨h₁', x, x₀', e, f, N₂, V, P, K, X, W, Q, h1, h2, h3, h4, h5⟩

variable {y₀ y₀' : ECC 0} {x : ECC 0 → (p1ccE1 D.CC) 0} {x₀' : (p1ccE1 D.CC) 0} {e f : p1Conf3}
  {N₂ : Set ((p1ccE1 D.CC) 0)} {V : Set (ECC 0)} {P : ECC 0 → ℂ × P1tcW} {K : ECC 0 → ℂ}
  {X : ECC 0 → (p1ccE1 D.CC) 0} {W : Set (ECC 0)} {Q : ECC 0 → ECC 0}

theorem P1tc1AmbCC.iso (H : P1tc1AmbCC s j s' j' y₀ y₀' x x₀' e f N₂ V P K X W Q)
    (y : (p1g2Psi D (.C s j)).O) (y' : (p1g2Psi D (.C s' j')).O) (hy : y.down.1 ∈ W)
    (h : y'.down.1 = Q y.down.1) :
    Nonempty (StableMap.Iso ((p1g2Psi D (.C s j)).obj y).1
      ((p1g2Psi D (.C s' j')).obj y').1) := by
  obtain ⟨h₂, hx⟩ := H.src _ (H.map.sub hy)
  have hn := p1tc1_nf_psiC s' j' y' (by rw [h]; exact H.map.snd_ne _ hy)
  rw [h] at hn
  exact P1tc1MapC.iso H.lift H.map hy
    ((p1tc1_nf_psiC s j y h₂).congr rfl (congrArg (p1NPre p1NLoc) hx.symm)
      (congrArg (p1tcMC (p1cdTau s)) (sdnl_cZ_eq h₂).symm)) hn

/-- **The transition `C_{s,j} → C_{s',j'}` is the ambient map `Q`** on the domain `W` of the
data. -/
theorem P1tc1AmbCC.tau (H : P1tc1AmbCC s j s' j' y₀ y₀' x x₀' e f N₂ V P K X W Q)
    {y : (p1g2Psi D (.C s j)).O} (hy : y.down.1 ∈ W) :
    y ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) ∧
      (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) y).down.1 = Q y.down.1 := by
  have := p1g2_hG D (.C s' j')
  set y' : (p1g2Psi D (.C s' j')).O := ULift.up ⟨_, H.map.mem_O _ hy⟩ with hy'
  have hiso := H.iso y y' hy rfl
  obtain ⟨g⟩ := id hiso
  refine ⟨⟨y', hiso⟩, ?_⟩
  have h : y' = p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) y := p1nstTau_eq_of_iso g
  rw [← h]

theorem P1tc1AmbCC.isoLift {q₀ : (p1g2Psi D (.C s j)).O} (q₀' : (p1g2Psi D (.C s' j')).O)
    (H : P1tc1AmbCC s j s' j' q₀.down.1 y₀' x x₀' e f N₂ V P K X W Q) :
    P1nlIsoLift (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) q₀ := by
  refine ⟨{q | q.down.1 ∈ W}, H.map.isOpen.preimage
    (continuous_subtype_val.comp continuous_uliftDown), H.map.mem, p1tc1Gm q₀'.down Q, ?_,
    fun q hq => H.iso q _ hq (p1tc1Gm_val (H.map.mem_O _ hq))⟩
  exact p1tc1Gm_smooth (by simp) (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos)
    (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s' j'))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s' j').pos) q₀'.down H.map.isOpen H.map.smooth
    H.map.mem_O

/-! ## 4. The transitions -/

/-- **The transition `C_{s,j} → C_{s',j'}` near a point with `a₁ = 0`, `a₂ ≠ 0`**: the image has
`a₁′ = 0`, `a₂′ ≠ 0`, and there are data `P1tc1AmbCC` on an open set `W` containing the point, on
which the transition is the ambient map `Q`. -/
theorem p1tc1_transition_CC (H : P1tc1RadD D R R') (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j))
    {y₀ : (p1g2Psi D (.C s j)).O}
    (hy₀ : y₀ ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j'))) (h₁ : y₀.down.1.1.1 = 0)
    (h₂ : y₀.down.1.1.2 ≠ 0) :
    ∃ y₀' : (p1g2Psi D (.C s' j')).O, y₀'.down.1.1.1 = 0 ∧ y₀'.down.1.1.2 ≠ 0 ∧
      ∃ x x₀' e f N₂ V P K X W Q,
        P1tc1AmbCC s j s' j' y₀.down.1 y₀'.down.1 x x₀' e f N₂ V P K X W Q ∧
        ∀ y : (p1g2Psi D (.C s j)).O, y.down.1 ∈ W →
          y ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) ∧
          (p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) y).down.1 = Q y.down.1 := by
  obtain ⟨y₀', ⟨g⟩⟩ := hy₀
  have h₂' : y₀'.down.1.1.2 ≠ 0 := p1tc1_CC_type (D.hRC s j) (D.hRC s' j') isCutoff_stdCutoff
    isCutoff_stdCutoff (p1cuPt y₀.down) (p1cuPt y₀'.down) h₁ h₂ g.φ
  obtain ⟨h₁', x, x₀', e, f, N₂, V, P, K, X, W, Q, A⟩ :=
    p1tc1_exists_CC H hrC y₀ y₀' h₁ h₂ h₂' ⟨g⟩
  exact ⟨y₀', h₁', h₂', x, x₀', e, f, N₂, V, P, K, X, W, Q, A, fun y hy => A.tau hy⟩

/-- **The transitions between the corner charts at the points with `a₁ = 0`, `a₂ ≠ 0`.** -/
theorem p1tc1_CC01 (H : P1tc1RadD D R R') (hrC : ∀ s j, D.rC s j ≤ R' (D.κC s j))
    (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : P1tcCC01 D s j s' j' := by
  intro q hq h₁ h₂
  have := p1g2_hG D (.C s j)
  have := p1g2_hG D (.C s' j')
  obtain ⟨y, hy, ⟨g⟩⟩ : ∃ y : (p1g2Psi D (.C s' j')).O,
      p1nstTau (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) q = y ∧
        Nonempty (StableMap.Iso ((p1g2Psi D (.C s j)).obj q).1
          ((p1g2Psi D (.C s' j')).obj y).1) := ⟨_, rfl, p1nstTau_iso hq⟩
  have h₂' : y.down.1.1.2 ≠ 0 := p1tc1_CC_type (D.hRC s j) (D.hRC s' j') isCutoff_stdCutoff
    isCutoff_stdCutoff (p1cuPt q.down) (p1cuPt y.down) h₁ h₂ g.φ
  obtain ⟨h₁', _, _, _, _, _, _, _, _, _, _, _, A⟩ := p1tc1_exists_CC H hrC q y h₁ h₂ h₂' ⟨g⟩
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, B⟩ :=
    p1tc1_exists_CC H hrC y q h₁' h₂' h₂ ⟨g.symm⟩
  have h := B.isoLift q
  rw [← hy] at h
  exact p1nl_scLocAt_of_isoLift (A.isoLift y) h

variable (D) in
/-- **Witness for `p1tc1_transition_CC`**: `C_{s,j}` has a point with `a₁ = 0`, `a₂ ≠ 0`, namely
`((0, a₂), 0)` for small `a₂`, in its overlap with itself. -/
theorem p1tc1_transition_CC_witness (s : Fin 3) (j : Fin nC) :
    ∃ q₀ : (p1g2Psi D (.C s j)).O, q₀ ∈ p1nstV (p1g2Psi D (.C s j)) (p1g2Psi D (.C s j)) ∧
      q₀.down.1.1.1 = 0 ∧ q₀.down.1.1.2 ≠ 0 := by
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min (ntSpA1_pos D.CC) (p1cuRho_pos D.CC))
  have hn : ‖((0 : ℂ), (t : ℂ))‖ = t := by
    rw [Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      max_eq_right ht0.le]
  refine ⟨ULift.up ⟨(((0 : ℂ), (t : ℂ)), 0), (p1cuO_mem_iff D.CC isCutoff_stdCutoff).2
    ⟨?_, map_zero _, ?_, ?_⟩⟩, ⟨_, ⟨StableMap.Iso.refl _⟩⟩, rfl, ?_⟩
  · exact lt_of_eq_of_lt hn (ht.trans_le (min_le_left _ _))
  · exact lt_of_eq_of_lt norm_zero (D.hRC s j).pos
  · exact lt_of_eq_of_lt hn (ht.trans_le (min_le_right _ _))
  · exact Complex.ofReal_ne_zero.2 ht0.ne'

end Zero

/-! ## 5. The property on the covering families -/

/-- **The transitions between the corner charts at the points with `a₁ = 0`, `a₂ ≠ 0` are small**,
for all pairs of corner charts. -/
theorem p1tc1_small_CC01 : P1faSmall fun F => ∀ s j s' j', P1tcCC01 F.D s j s' j' :=
  p1tc1_small_rad.mono fun _ ⟨_, _, H, _, hC⟩ => p1tc1_CC01 H hC

/-- **`P1ccOne` is small if its part at the points with `a₁ ≠ 0`, `a₂ = 0` is.** -/
theorem p1tc1_small_ccOne
    (h10 : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j') :
    P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1ccOne F.D s j s' j' :=
  (p1tc1_small_CC01.and h10).mono fun _ ⟨h1, h2⟩ s j s' j' h =>
    p1tc1_ccOne (h1 s j s' j') (h2 s j s' j' h)

/-- **`P1g10CCZero` is small if the part at the points with `a₁ ≠ 0`, `a₂ = 0` is.** -/
theorem p1tc1_small_CC
    (h10 : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j') :
    P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j' :=
  p1cc_small_CC (p1tc1_small_ccOne h10)

/-- **Families with this property exist below all sizes.** -/
theorem p1tc1_exists_fam_CC (ρ : P1faSize) : ∃ F : P1FinFam, P1faFit ρ F ∧
    ∀ s j s' j', P1tcCC01 F.D s j s' j' :=
  p1tc1_small_CC01.exists_fit ρ

end GWMemoir
