import GWMemoir.P1OrjL7
import GWMemoir.P1Ori43
import GWMemoir.P1Prop12

/-!
# The bundles of the nodal charts near the smooth glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8 and 1.11
(pp. 14–16), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`; the book, §2.6.

* `P1ollAt`: near `x` the bundle `K_i → O_i` is the model bundle at a smooth centre, with the
  section, the evaluations and the structure `ζ ↦ -ζ ∘ j` corresponding;
* `p1oll_at_N`, `p1oll_at_T`, `p1oll_at_C`, **`p1oll_at`**: this holds at every smooth glued point
  of `N_{s,j}` and `T_j`, and at every smooth point of `C_{s,j}` with both gluing parameters `≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Charts

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "BB" => p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC)
local notation "GG" => p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC)
local notation "RR" => p1byReal CF In h322 hrN hrT hrC

/-- **`ζ ↦ -ζ ∘ j` on the fibres of the bundle `K_i → O_i`.** -/
def p1ollJB (i : P1GIdx nN nT nC) (y : (p1gbΨ D In h322 i).O) (v : ((BB i).p) ⁻¹' {y}) :
    ((BB i).p) ⁻¹' {y} :=
  ((BB i).fiber y).symm (-(p1ohJA CF In h322 hrN hrT hrC i y ((BB i).fiber y v)))

/-- **The bundle of the chart `i` near `x` is the model bundle at a smooth centre.** -/
def P1ollAt (i : P1GIdx nN nT nC) (x : (p1gbΨ D In h322 i).O) : Prop :=
  P1ollIso ((BB i).B) (fun y => (BB i).lift y (GG i y)) (fun z y => p1olEvS (p1bz7Ob D i y) z)
    (p1ollJB CF In h322 hrN hrT hrC i) x

/-- `J_i(x)` represents `ζ ↦ ζ ∘ j`. -/
theorem p1oll_cxA (i : P1GIdx nN nT nC) (y : (p1gbΨ D In h322 i).O) (v : (BB i).rep.L y)
    (ζ : Form E2 (p1bz7Ob D i y).dom) (h : P1Bz7Real.Rep RR i y v ζ) :
    P1Bz7Real.Rep RR i y (p1ohJA CF In h322 hrN hrT hrC i y v)
      fun q => (ζ q).comp ((p1bz7Ob D i y).dom.j.J q) := by
  have h1 := p1bz13Real_cx CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC) i y v ζ h
  rw [p1by1_J CF In h322 hrN hrT hrC] at h1
  exact h1

variable (H : P1bvgHemi D)
  (HC : ∀ i (q : (p1g2Psi D i).O), i ≠ .sm → P1p12Gl D i q →
    ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi D i) q)

include H HC in
/-- **The smooth glued points of `N_{s,j}`.** -/
theorem p1oll_at_N {s : Fin 3} {j : Fin nN} {x : (p1gbΨ D In h322 (.N s j)).O}
    (ha : x.down.1.1 ≠ 0) (hs : x ∈ (p1g2Psi D (.N s j)).P.smoothSet) :
    P1ollAt CF In h322 hrN hrT hrC (.N s j) x := by
  have hn₀ := p1bvg_near_N (NF := NF) In h322 hrN H x ha
  obtain ⟨C, R, hR, hδ, hC, hRr, W, τ, σ, hxW, hτ, hrep⟩ := p1oll_smooth_centre
    (Φ := p1g2Psi D (.N s j)) (HC (.N s j) x (by simp) ha) hs hn₀ D.CT.h0 D.CT.hmono D.CT.hδ0
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := hn₀
  have hL := p1bvg_loc_N NF In h322 s j (hrN s j) hχ p hA' ha hn
  refine p1oll_chart (p1bt7HN D s j) (p1bt7N0 D s j) (p1gb10DB NF s j) hχ hR hδ hC hRr hxW hτ
    hrep (P1Bz7Real.ex RR (.N s j)) (P1Bz7Real.uniq RR (.N s j))
    (p1oll_sec_N NF In h322 s j (hrN s j) p A' ha hn) hL.1 hL.2 (P1Bz7Real.sec RR (.N s j))
    (J := fun y v => p1ohJA CF In h322 hrN hrT hrC (.N s j) y v)
    (p1oll_cxA CF In h322 hrN hrT hrC (.N s j)) (fun _ => rfl) (fun _ => rfl) ?_
  rintro y k v hv
  obtain rfl : v = (BB (.N s j)).fiber y k := Subtype.ext (ULift.ext _ _ hv)
  rfl

include H HC in
/-- **The smooth glued points of `T_j`.** -/
theorem p1oll_at_T {j : Fin nT} {x : (p1gbΨ D In h322 (.T j)).O}
    (ha : p1bvTa In h322 j x ≠ 0) (hs : x ∈ (p1g2Psi D (.T j)).P.smoothSet) :
    P1ollAt CF In h322 hrN hrT hrC (.T j) x := by
  have hn₀ := p1bvg_near_T (TF := TF) In h322 hrT H x ha
  obtain ⟨C, R, hR, hδ, hC, hRr, W, τ, σ, hxW, hτ, hrep⟩ := p1oll_smooth_centre
    (Φ := p1g2Psi D (.T j)) (HC (.T j) x (by simp) ha) hs hn₀ D.CT.h0 D.CT.hmono D.CT.hδ0
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := hn₀
  have hL := p1bvg_loc_T TF In h322 j (hrT j) hχ p hA' ha hn
  refine p1oll_chart (p1bt7HT D j) (p1bt7T0 D j) (p1bcTDBj TF j) hχ hR hδ hC hRr hxW hτ
    hrep (P1Bz7Real.ex RR (.T j)) (P1Bz7Real.uniq RR (.T j))
    (p1oll_sec_T TF In h322 j (hrT j) p A' ha hn) hL.1 hL.2 (P1Bz7Real.sec RR (.T j))
    (J := fun y v => p1ohJA CF In h322 hrN hrT hrC (.T j) y v)
    (p1oll_cxA CF In h322 hrN hrT hrC (.T j)) (fun _ => rfl) (fun _ => rfl) ?_
  rintro y k v hv
  obtain rfl : v = (BB (.T j)).fiber y k := Subtype.ext (ULift.ext _ _ hv)
  rfl

include H HC in
/-- **The smooth points of `C_{s,j}` with both gluing parameters `≠ 0`.** -/
theorem p1oll_at_C {s : Fin 3} {j : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
    (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    (hs : x ∈ (p1g2Psi D (.C s j)).P.smoothSet) :
    P1ollAt CF In h322 hrN hrT hrC (.C s j) x := by
  have hn₀ := p1bvg_near_C CF In h322 hrC H x h1 h2
  obtain ⟨C, R, hR, hδ, hC, hRr, W, τ, σ, hxW, hτ, hrep⟩ := p1oll_smooth_centre
    (Φ := p1g2Psi D (.C s j)) (HC (.C s j) x (by simp) ⟨h1, h2⟩) hs hn₀ D.CT.h0 D.CT.hmono D.CT.hδ0
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := hn₀
  have hL := p1bvg_loc_C CF In h322 hrC s j hχ p hA' h1 h2
    (Rp := fun y v ζ => P1Bz7Real.Rep RR (.C s j) y v ζ)
    (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) hn
  refine p1oll_chart (p1bt7HC D s j) (p1bt7C0 D s j) (p1bcCDBj CF s j) hχ hR hδ hC hRr hxW hτ
    hrep (P1Bz7Real.ex RR (.C s j)) (P1Bz7Real.uniq RR (.C s j))
    (p1oll_sec_C CF In h322 hrC s j p A' h1 h2 hn) hL.1 hL.2 (P1Bz7Real.sec RR (.C s j))
    (J := fun y v => p1ohJA CF In h322 hrN hrT hrC (.C s j) y v)
    (p1oll_cxA CF In h322 hrN hrT hrC (.C s j)) (fun _ => rfl) (fun _ => rfl) ?_
  rintro y k v hv
  obtain rfl : v = (BB (.C s j)).fiber y k := Subtype.ext (ULift.ext _ _ hv)
  rfl

include H HC in
/-- **The bundle of every nodal chart near its smooth glued points** is the model bundle at a
smooth centre, with the section, the evaluations and `ζ ↦ -ζ ∘ j`. -/
theorem p1oll_at : ∀ (i : P1GIdx nN nT nC) (x : (p1gbΨ D In h322 i).O), i ≠ .sm →
    x ∈ p1ohGlue D i → x ∈ (p1g2Psi D i).P.smoothSet → P1ollAt CF In h322 hrN hrT hrC i x
  | .sm, _, hi, _, _ => absurd rfl hi
  | .N _ _, _, _, hg, hs => p1oll_at_N CF In h322 hrN hrT hrC H HC hg hs
  | .T _, _, _, hg, hs => p1oll_at_T CF In h322 hrN hrT hrC H HC (hg p1nbJ) hs
  | .C _ _, _, _, hg, hs => p1oll_at_C CF In h322 hrN hrT hrC H HC hg.1 hg.2 hs

end Charts

end GWMemoir
