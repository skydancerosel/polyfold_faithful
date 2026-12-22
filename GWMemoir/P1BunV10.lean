import GWMemoir.P1BunV9
import GWMemoir.P1BunY12
import GWMemoir.P1Prop31

/-!
# The bundle transitions between nodal charts at the glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15),
Theorem 1.10 (p. 16), Lemma 3.17 (pp. 72–74).

At a point `x` of a nodal chart all of whose gluing parameters are `≠ 0` the stable map is
`M_c ∘ G ∘ Θ` with `c` the triple of the chart, `Θ` a holomorphic diffeomorphism of `S²` and `G` in
the hemispheres of the identity.  The two fibre maps of `P1BunV8` for `χ = Θ`, `p = c` therefore
exist at `x`, and at every point of another nodal chart with an isomorphic stable map; their
composition is the pull-back of `(0,1)`-forms near `x`.  No condition on the size of the gluing
parameters is used.

* `P1bvgNearAt`, **`p1bvg_near_N`**, **`p1bvg_near_T`**, **`p1bvg_near_C`**: the common `χ`, `p`;
* `P1bvgNCne`, `P1bvgCNne`, `P1bvgTTne`, `P1bvgTCne`, `P1bvgCTne`, `P1bvgCCne`: the parts of the
  fields of `P1byHalves` at the glued points (for `NN` this is `P1byNNne`);
* **`p1bvg_NNne`**, …, **`p1bvg_CCne`**: they hold under `P1bvgHemi`;
* `P1bvgHalvesNe`, **`p1bvg_small_halvesNe`**: all of them hold on families with small sizes;
* `P1bvgHalvesZ`, **`p1bvg_halves_of_zero`**: `P1byHalves` from the points with a gluing parameter
  `= 0`; **`p1bvg_small_loc`**: then `P1Bz8LocW` holds on families with small sizes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **A stable map near `M_p ∘ χ`** for a holomorphic `χ`, with an adapted atlas. -/
def P1bvgNearAt {d : ℝ} (α : StableMap omS2 3 3 d) : Prop :=
  ∃ χ : S2D, P1BvgHol χ ∧ ∃ (p : p1Conf3) (A' : SectionAtlas (E := E2) sphere3 ncMU),
    DiscsInCharts A' ∧ P1bvgNear χ p A' α

section All

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "ΨB" => p1gbΨ D In h322
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "ΦT" => p1bcTFam D.CT
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
set_option hygiene false in
local notation "RR" => p1byReal (NF := NF) (TF := TF) CF In h322 hrN hrT hrC

/-! ## 1. The common `χ`, `p` -/

include NF hrN in
/-- **The glued points of `N_{s,j}`.** -/
theorem p1bvg_near_N (H : P1bvgHemi D) {s : Fin 3} {j : Fin nN} (x : (ΨB (.N s j)).O)
    (ha0 : x.down.1.1 ≠ 0) : P1bvgNearAt (p1bz7Ob D (.N s j) x) := by
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_N NF In h322 s j (hrN s j) ha0 NF.hs0
    (p1bv_small_N (NF := NF) x.down.2)
  obtain ⟨A', h1, h2⟩ := K₀.exists_near (H.N s j _ ((mem_p1NO _ _ _ _ _ _ _ _ _).1 x.down.2).2.2)
  exact ⟨_, p1bu1_holo_Th s _, _, A', h1, h2⟩

include TF hrT in
/-- **The glued points of `T_j`.** -/
theorem p1bvg_near_T (H : P1bvgHemi D) {j : Fin nT} (x : (ΨB (.T j)).O)
    (ha0 : p1bvTa In h322 j x ≠ 0) : P1bvgNearAt (p1bz7Ob D (.T j) x) := by
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_T TF In h322 j (hrT j) ha0 D.hT1
    ((norm_le_pi_norm x.down.1.1.2 p1nbJ).trans_lt (p1bv_mem_T x).1)
  obtain ⟨A', h1, h2⟩ := K₀.exists_near (H.T j _ (p1bv_mem_T x).2.2)
  exact ⟨_, p1bvg_hol_T In h322 ha0, _, A', h1, h2⟩

include CF hrC in
/-- **The glued points of `C_{s,j}`.** -/
theorem p1bvg_near_C (H : P1bvgHemi D) {s : Fin 3} {j : Fin nC} (x : (ΨB (.C s j)).O)
    (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1bvgNearAt (p1bz7Ob D (.C s j) x) := by
  obtain ⟨E₀, F₀, An₀, K₀⟩ := p1bvg_pt_C CF In h322 hrC s j h1 h2 (p1bvC_isUnit _)
    (p1bv_holo_aut _)
  obtain ⟨A', h3, h4⟩ := K₀.exists_near (H.C s j _ (p1co_lt (p1cuPt x.down)) _)
  exact ⟨_, p1bvThC_holo _ ⟨h1, p1co_half₁ (p1cuPt x.down)⟩ _, _, A', h3, h4⟩

/-! ## 2. The points of the other chart -/

/-- **On the overlap the image of a glued point is glued.** -/
theorem p1bvg_gl_tau {i i' : P1GIdx nN nT nC} (hi : i ≠ .sm) {x : (p1g2Psi D i).O}
    (hx : x ∈ p1bz8V D i i') (hg : P1p12Gl D i x) : P1p12Gl D i' (p1bz8Tau D i i' x) :=
  p1pq_gl_of_iso D hi (p1nstTau_iso hx).some.symm hg

/-! ## 3. The statements -/

/-- **The part of `P1byHalves.NC` at the points with `a ≠ 0`.** -/
def P1bvgNCne : Prop :=
  ∀ s j s' j', ∀ x : (ΨB (.N s j)).O, p1btZ D In h322 (.N s j) x → x.down.1.1 ≠ 0 →
    x ∈ p1bz8V D (.N s j) (.C s' j') →
    P1byHalf (ΦN) (ΦC) (p1bz8Tau D (.N s j) (.C s' j')) (p1bz8V D (.N s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .N s j) (j := .C s' j') y y' t) x

/-- **The part of `P1byHalves.CN` at the points with `a₁ ≠ 0`, `a₂ ≠ 0`.** -/
def P1bvgCNne : Prop :=
  ∀ s j s' j', ∀ x : (ΨB (.C s' j')).O, p1btZ D In h322 (.C s' j') x → x.down.1.1.1 ≠ 0 →
    x.down.1.1.2 ≠ 0 → x ∈ p1bz8V D (.C s' j') (.N s j) →
    P1byHalf (ΦC) (ΦN) (p1bz8Tau D (.C s' j') (.N s j)) (p1bz8V D (.C s' j') (.N s j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s' j') (j := .N s j) y y' t) x

/-- **The part of `P1byHalves.TT` at the points with `a ≠ 0`.** -/
def P1bvgTTne : Prop :=
  ∀ j j', j ≠ j' → ∀ x : (ΨB (.T j)).O, p1btZ D In h322 (.T j) x → p1bvTa In h322 j x ≠ 0 →
    x ∈ p1bz8V D (.T j) (.T j') →
    P1byHalf (ΦT) (ΦT) (p1bz8Tau D (.T j) (.T j')) (p1bz8V D (.T j) (.T j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .T j) (j := .T j') y y' t) x

/-- **The part of `P1byHalves.TC` at the points with `a ≠ 0`.** -/
def P1bvgTCne : Prop :=
  ∀ j s j', ∀ x : (ΨB (.T j)).O, p1btZ D In h322 (.T j) x → p1bvTa In h322 j x ≠ 0 →
    x ∈ p1bz8V D (.T j) (.C s j') →
    P1byHalf (ΦT) (ΦC) (p1bz8Tau D (.T j) (.C s j')) (p1bz8V D (.T j) (.C s j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .T j) (j := .C s j') y y' t) x

/-- **The part of `P1byHalves.CT` at the points with `a₁ ≠ 0`, `a₂ ≠ 0`.** -/
def P1bvgCTne : Prop :=
  ∀ j s j', ∀ x : (ΨB (.C s j')).O, p1btZ D In h322 (.C s j') x → x.down.1.1.1 ≠ 0 →
    x.down.1.1.2 ≠ 0 → x ∈ p1bz8V D (.C s j') (.T j) →
    P1byHalf (ΦC) (ΦT) (p1bz8Tau D (.C s j') (.T j)) (p1bz8V D (.C s j') (.T j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j') (j := .T j) y y' t) x

/-- **The part of `P1byHalves.CC` at the points with `a₁ ≠ 0`, `a₂ ≠ 0`.** -/
def P1bvgCCne : Prop :=
  ∀ s j s' j', P1g2CLt s j s' j' ∨ P1g2CLt s' j' s j → ∀ x : (ΨB (.C s j)).O,
    p1btZ D In h322 (.C s j) x → x.down.1.1.1 ≠ 0 → x.down.1.1.2 ≠ 0 →
    x ∈ p1bz8V D (.C s j) (.C s' j') →
    P1byHalf (ΦC) (ΦC) (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j) (j := .C s' j') y y' t) x

/-! ## 4. The proofs -/

variable {In h322} (H : P1bvgHemi D)

/-- The isomorphism of the stable maps of `x` and `τ(x)`. -/
lemma p1bvg_iso_tau {i i' : P1GIdx nN nT nC} {x : (ΨB i).O} (hx : x ∈ p1bz8V D i i') :
    Nonempty ((p1bz7Ob D i x).Iso (p1bz7Ob D i' (p1bz8Tau D i i' x))) := p1nstTau_iso hx

include H in
/-- **`N–N` at the glued points.** -/
theorem p1bvg_NNne : P1byNNne (NF := NF) In h322 hrN := by
  intro s j j' hjj x _ ha hx
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_N In h322 hrN H x ha
  have hg := p1bvg_gl_tau (i' := .N s j') (by simp) hx ha
  obtain ⟨f⟩ := p1bvg_iso_tau (In := In) (h322 := h322) hx
  exact p1bvg_half
    (p1bvg_amb_of (S' := p1bz8V D (.N s j) (.N s j')) (p1bvg_hON D s j) _ (p1bvg_hON D s j') _
      (p1bvg_tau_smooth In h322 (by simpa using hjj) hx)) hx
    (fun y v => (p1bz12N NF In h322 s j (hrN s j) y).ex v)
    (fun y hy => p1bvg_iso_tau (In := In) (h322 := h322) hy)
    (p1bvg_loc_N NF In h322 s j (hrN s j) hχ p hA' ha hn).1
    (p1bvg_loc_N NF In h322 s j' (hrN s j') hχ p hA' hg (hn.iso f)).2

include H in
/-- **`N–C` at the glued points.** -/
theorem p1bvg_NCne : P1bvgNCne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC := by
  intro s j s' j' x _ ha hx
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_N In h322 hrN H x ha
  have hg : (p1bz8Tau D (.N s j) (.C s' j') x).down.1.1.1 ≠ 0 ∧
      (p1bz8Tau D (.N s j) (.C s' j') x).down.1.1.2 ≠ 0 :=
    p1bvg_gl_tau (i' := .C s' j') (by simp) hx ha
  obtain ⟨f⟩ := p1bvg_iso_tau (In := In) (h322 := h322) hx
  exact p1bvg_half
    (p1bvg_amb_of (S' := p1bz8V D (.N s j) (.C s' j')) (p1bvg_hON D s j) _
      (p1bvg_hOC D s' j') _ (p1bvg_tau_smooth In h322 (by simp) hx)) hx
    (fun y v => P1Bz7Real.ex (RR) (.N s j) y v)
    (fun y hy => p1bvg_iso_tau (In := In) (h322 := h322) hy)
    (p1bvg_loc_N NF In h322 s j (hrN s j) hχ p hA' ha hn).1
    (p1bvg_loc_C CF In h322 hrC s' j' hχ p hA'
      (x := p1bz8Tau D (.N s j) (.C s' j') x) hg.1 hg.2
      (Rp := fun y v ζ => P1Bz7Real.Rep (RR) (.C s' j') y v ζ)
      (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) (hn.iso f)).2

include H in
/-- **`C–N` at the glued points.** -/
theorem p1bvg_CNne : P1bvgCNne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC := by
  intro s j s' j' x _ h1 h2 hx
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_C CF In h322 hrC H x h1 h2
  have hg := p1bvg_gl_tau (i' := .N s j) (by simp) hx ⟨h1, h2⟩
  obtain ⟨f⟩ := p1bvg_iso_tau (In := In) (h322 := h322) hx
  exact p1bvg_half
    (p1bvg_amb_of (S' := p1bz8V D (.C s' j') (.N s j)) (p1bvg_hOC D s' j') _
      (p1bvg_hON D s j) _ (p1bvg_tau_smooth In h322 (by simp) hx)) hx
    (fun y v => P1Bz7Real.ex (RR) (.C s' j') y v)
    (fun y hy => p1bvg_iso_tau (In := In) (h322 := h322) hy)
    (p1bvg_loc_C CF In h322 hrC s' j' hχ p hA' h1 h2
      (Rp := fun y v ζ => P1Bz7Real.Rep (RR) (.C s' j') y v ζ)
      (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) hn).1
    (p1bvg_loc_N NF In h322 s j (hrN s j) hχ p hA' hg (hn.iso f)).2

include H in
/-- **`T–T` at the glued points.** -/
theorem p1bvg_TTne : P1bvgTTne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC := by
  intro j j' hjj x _ ha hx
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_T (TF := TF) In h322 hrT H x ha
  have hg := p1bvg_gl_tau (i' := .T j') (by simp) hx ha
  obtain ⟨f⟩ := p1bvg_iso_tau (In := In) (h322 := h322) hx
  exact p1bvg_half
    (p1bvg_amb_of (S' := p1bz8V D (.T j) (.T j')) (p1bvg_hOT D j) _
      (p1bvg_hOT D j') _ (p1bvg_tau_smooth In h322 (by simpa using hjj) hx)) hx
    (fun y v => P1Bz7Real.ex (RR) (.T j) y v)
    (fun y hy => p1bvg_iso_tau (In := In) (h322 := h322) hy)
    (p1bvg_loc_T TF In h322 j (hrT j) hχ p hA' ha hn).1
    (p1bvg_loc_T TF In h322 j' (hrT j') hχ p hA' hg (hn.iso f)).2

include H in
/-- **`T–C` at the glued points.** -/
theorem p1bvg_TCne : P1bvgTCne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC := by
  intro j s j' x _ ha hx
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_T (TF := TF) In h322 hrT H x ha
  have hg : (p1bz8Tau D (.T j) (.C s j') x).down.1.1.1 ≠ 0 ∧
      (p1bz8Tau D (.T j) (.C s j') x).down.1.1.2 ≠ 0 :=
    p1bvg_gl_tau (i' := .C s j') (by simp) hx ha
  obtain ⟨f⟩ := p1bvg_iso_tau (In := In) (h322 := h322) hx
  exact p1bvg_half
    (p1bvg_amb_of (S' := p1bz8V D (.T j) (.C s j')) (p1bvg_hOT D j) _
      (p1bvg_hOC D s j') _ (p1bvg_tau_smooth In h322 (by simp) hx)) hx
    (fun y v => P1Bz7Real.ex (RR) (.T j) y v)
    (fun y hy => p1bvg_iso_tau (In := In) (h322 := h322) hy)
    (p1bvg_loc_T TF In h322 j (hrT j) hχ p hA' ha hn).1
    (p1bvg_loc_C CF In h322 hrC s j' hχ p hA'
      (x := p1bz8Tau D (.T j) (.C s j') x) hg.1 hg.2
      (Rp := fun y v ζ => P1Bz7Real.Rep (RR) (.C s j') y v ζ)
      (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) (hn.iso f)).2

include H in
/-- **`C–T` at the glued points.** -/
theorem p1bvg_CTne : P1bvgCTne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC := by
  intro j s j' x _ h1 h2 hx
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_C CF In h322 hrC H x h1 h2
  have hg := p1bvg_gl_tau (i' := .T j) (by simp) hx ⟨h1, h2⟩
  obtain ⟨f⟩ := p1bvg_iso_tau (In := In) (h322 := h322) hx
  exact p1bvg_half
    (p1bvg_amb_of (S' := p1bz8V D (.C s j') (.T j)) (p1bvg_hOC D s j') _
      (p1bvg_hOT D j) _ (p1bvg_tau_smooth In h322 (by simp) hx)) hx
    (fun y v => P1Bz7Real.ex (RR) (.C s j') y v)
    (fun y hy => p1bvg_iso_tau (In := In) (h322 := h322) hy)
    (p1bvg_loc_C CF In h322 hrC s j' hχ p hA' h1 h2
      (Rp := fun y v ζ => P1Bz7Real.Rep (RR) (.C s j') y v ζ)
      (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) hn).1
    (p1bvg_loc_T TF In h322 j (hrT j) hχ p hA' hg (hn.iso f)).2

/-- Two corner charts compared by the order are different. -/
lemma p1bvg_ne_of_lt {s : Fin 3} {j : Fin nC} {s' : Fin 3} {j' : Fin nC}
    (h : P1g2CLt s j s' j' ∨ P1g2CLt s' j' s j) :
    (P1GIdx.C s j : P1GIdx nN nT nC) ≠ .C s' j' := by
  intro e
  injection e with e1 e2
  subst e1 e2
  simp [P1g2CLt] at h

include H in
/-- **`C–C` at the glued points.** -/
theorem p1bvg_CCne : P1bvgCCne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC := by
  intro s j s' j' hlt x _ h1 h2 hx
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_C CF In h322 hrC H x h1 h2
  have hg : (p1bz8Tau D (.C s j) (.C s' j') x).down.1.1.1 ≠ 0 ∧
      (p1bz8Tau D (.C s j) (.C s' j') x).down.1.1.2 ≠ 0 :=
    p1bvg_gl_tau (i' := .C s' j') (by simp) hx ⟨h1, h2⟩
  obtain ⟨f⟩ := p1bvg_iso_tau (In := In) (h322 := h322) hx
  exact p1bvg_half
    (p1bvg_amb_of (S' := p1bz8V D (.C s j) (.C s' j')) (p1bvg_hOC D s j) _
      (p1bvg_hOC D s' j') _ (p1bvg_tau_smooth In h322 (p1bvg_ne_of_lt hlt) hx)) hx
    (fun y v => P1Bz7Real.ex (RR) (.C s j) y v)
    (fun y hy => p1bvg_iso_tau (In := In) (h322 := h322) hy)
    (p1bvg_loc_C CF In h322 hrC s j hχ p hA' h1 h2
      (Rp := fun y v ζ => P1Bz7Real.Rep (RR) (.C s j) y v ζ)
      (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) hn).1
    (p1bvg_loc_C CF In h322 hrC s' j' hχ p hA'
      (x := p1bz8Tau D (.C s j) (.C s' j') x) hg.1 hg.2
      (Rp := fun y v ζ => P1Bz7Real.Rep (RR) (.C s' j') y v ζ)
      (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) (hn.iso f)).2

/-! ## 5. All pairs -/

variable (In h322)

/-- **The one-sided local pull-backs of forms at the glued points**, for all pairs of nodal
charts. -/
structure P1bvgHalvesNe : Prop where
  NN : P1byNNne (NF := NF) In h322 hrN
  NC : P1bvgNCne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
  CN : P1bvgCNne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
  TT : P1bvgTTne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
  TC : P1bvgTCne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
  CT : P1bvgCTne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC
  CC : P1bvgCCne (NF := NF) (TF := TF) CF In h322 hrN hrT hrC

/-- **All pairs under `P1bvgHemi`.** -/
theorem p1bvg_halvesNe (H : P1bvgHemi D) :
    P1bvgHalvesNe (NF := NF) (TF := TF) CF In h322 hrN hrT hrC :=
  ⟨p1bvg_NNne hrN H, p1bvg_NCne CF hrN hrT hrC H, p1bvg_CNne CF hrN hrT hrC H,
    p1bvg_TTne CF hrN hrT hrC H, p1bvg_TCne CF hrN hrT hrC H, p1bvg_CTne CF hrN hrT hrC H,
    p1bvg_CCne CF hrN hrT hrC H⟩

set_option hygiene false in
local notation "ZB" => p1btZ D In h322

/-- **The fields of `P1byHalves` at the points with a gluing parameter `= 0`.** -/
structure P1bvgHalvesZ : Prop where
  NN : ∀ s j j', j ≠ j' → ∀ x, ZB (.N s j) x → x.down.1.1 = 0 →
    x ∈ p1bz8V D (.N s j) (.N s j') →
    P1byHalf (ΦN) (ΦN) (p1bz8Tau D (.N s j) (.N s j')) (p1bz8V D (.N s j) (.N s j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .N s j) (j := .N s j') y y' t) x
  NC : ∀ s j s' j', ∀ x, ZB (.N s j) x → x.down.1.1 = 0 →
    x ∈ p1bz8V D (.N s j) (.C s' j') →
    P1byHalf (ΦN) (ΦC) (p1bz8Tau D (.N s j) (.C s' j')) (p1bz8V D (.N s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .N s j) (j := .C s' j') y y' t) x
  CN : ∀ s j s' j', ∀ x, ZB (.C s' j') x → (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) →
    x ∈ p1bz8V D (.C s' j') (.N s j) →
    P1byHalf (ΦC) (ΦN) (p1bz8Tau D (.C s' j') (.N s j)) (p1bz8V D (.C s' j') (.N s j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s' j') (j := .N s j) y y' t) x
  TT : ∀ j j', j ≠ j' → ∀ x, ZB (.T j) x → p1bvTa In h322 j x = 0 →
    x ∈ p1bz8V D (.T j) (.T j') →
    P1byHalf (ΦT) (ΦT) (p1bz8Tau D (.T j) (.T j')) (p1bz8V D (.T j) (.T j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .T j) (j := .T j') y y' t) x
  TC : ∀ j s j', ∀ x, ZB (.T j) x → p1bvTa In h322 j x = 0 →
    x ∈ p1bz8V D (.T j) (.C s j') →
    P1byHalf (ΦT) (ΦC) (p1bz8Tau D (.T j) (.C s j')) (p1bz8V D (.T j) (.C s j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .T j) (j := .C s j') y y' t) x
  CT : ∀ j s j', ∀ x, ZB (.C s j') x → (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) →
    x ∈ p1bz8V D (.C s j') (.T j) →
    P1byHalf (ΦC) (ΦT) (p1bz8Tau D (.C s j') (.T j)) (p1bz8V D (.C s j') (.T j))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j') (j := .T j) y y' t) x
  CC : ∀ s j s' j', P1g2CLt s j s' j' ∨ P1g2CLt s' j' s j → ∀ x, ZB (.C s j) x →
    (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) → x ∈ p1bz8V D (.C s j) (.C s' j') →
    P1byHalf (ΦC) (ΦC) (p1bz8Tau D (.C s j) (.C s' j')) (p1bz8V D (.C s j) (.C s' j'))
      (fun y y' t => P1Bz7Real.Geo (RR) (i := .C s j) (j := .C s' j') y y' t) x

/-- **`P1byHalves` from the points with a gluing parameter `= 0`.** -/
theorem p1bvg_halves_of_zero (Hz : P1bvgHalvesZ (NF := NF) (TF := TF) CF In h322 hrN hrT hrC)
    (Hn : P1bvgHalvesNe (NF := NF) (TF := TF) CF In h322 hrN hrT hrC) :
    P1byHalves (hzN := p1bz6_zeros In h322 hrN) (hzT := p1bwT_zeros In h322 hrT)
      (hzC := p1bw13_zeros CF In h322 hrC) (RR) where
  NN s j j' hjj x hz hx := by
    by_cases ha : x.down.1.1 = 0
    · exact Hz.NN s j j' hjj x hz ha hx
    · exact Hn.NN s j j' hjj x hz ha hx
  NC s j s' j' x hz hx := by
    by_cases ha : x.down.1.1 = 0
    · exact Hz.NC s j s' j' x hz ha hx
    · exact Hn.NC s j s' j' x hz ha hx
  CN s j s' j' x hz hx := by
    by_cases ha : x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0
    · exact Hz.CN s j s' j' x hz ha hx
    · exact Hn.CN s j s' j' x hz (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h)) hx
  TT j j' hjj x hz hx := by
    by_cases ha : p1bvTa In h322 j x = 0
    · exact Hz.TT j j' hjj x hz ha hx
    · exact Hn.TT j j' hjj x hz ha hx
  TC j s j' x hz hx := by
    by_cases ha : p1bvTa In h322 j x = 0
    · exact Hz.TC j s j' x hz ha hx
    · exact Hn.TC j s j' x hz ha hx
  CT j s j' x hz hx := by
    by_cases ha : x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0
    · exact Hz.CT j s j' x hz ha hx
    · exact Hn.CT j s j' x hz (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h)) hx
  CC s j s' j' hlt x hz hx := by
    by_cases ha : x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0
    · exact Hz.CC s j s' j' hlt x hz ha hx
    · exact Hn.CC s j s' j' hlt x hz (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h)) hx

end All

/-! ## 6. The families -/

/-- **All pairs at the glued points, on families with small sizes.** -/
theorem p1bvg_small_halvesNe : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bvgHalvesNe (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC :=
  p1bvg_small_hemi.mono fun F H In h322 => p1bvg_halvesNe F.CF In h322 F.hrN F.hrT F.hrC H

/-- **`P1Bz8LocW` on families with small sizes**, from the points with a gluing parameter `= 0`. -/
theorem p1bvg_small_loc : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
    (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
    P1bvgHalvesZ (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC →
      P1Bz8LocW F.CF In h322 F.hrN F.hrT F.hrC (p1byReal F.CF In h322 F.hrN F.hrT F.hrC) :=
  p1bvg_small_halvesNe.mono fun F H In h322 Hz =>
    p1by_loc_of_halves (p1bvg_halves_of_zero F.CF In h322 F.hrN F.hrT F.hrC Hz (H In h322))

end GWMemoir
