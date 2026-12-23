import GWMemoir.P1Zb9
import GWMemoir.P1CornerUnif
import GWMemoir.P1Hi16

/-!
# Small families with a chart at a prescribed centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Proposition 3.12.

From a family `X` one obtains families with the same smooth chart whose only further charts are

* `p1kgYN`: one chart with one node, of centre `c`, at each main component;
* `p1kgYT`: one chart at a triple point, of centre `(l, κ, c)`;
* `p1kgYC`: one chart on the chain, of centre `c`, at each main component.

`p1kg_exists_YN`, `p1kg_exists_YT`, `p1kg_exists_YC`: for every centre and every size `σ` they
exist with the conditions `P1zbAdm σ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable (X : P1zbFam)

/-! ## 1. The families -/

/-- **One chart with one node** at each main component, all with the centre `c`. -/
def p1kgYN (c : p1Conf3) (r ε : ℝ)
    (hR : P1NFRad X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN c r)
    (hS : P1NPSig X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN r)
    (hE : P1esNRad X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN c r ε)
    (hd : 2 * ε + 2 * ε ≤ dist (p1Pt c 0) (p1Pt c 2)) (hr : r ≤ p1zbRN) : P1zbFam where
  toP1zfPack := ⟨1, 0, 0, { X.E with
    cN := fun _ _ => c
    rN := fun _ _ => r
    hRN := fun _ _ => hR
    hSN := fun _ _ => hS
    εN := ε
    εT := ε
    hEN := fun _ _ => hE
    hdNN := fun _ _ => hd
    hdNT := fun _ _ => hd
    lT := Fin.elim0
    ΛT := Fin.elim0
    hΛT := Fin.rec0
    κT := Fin.elim0
    cT := Fin.elim0
    rT := Fin.elim0
    ρT := Fin.elim0
    hRT := Fin.rec0
    hST := Fin.rec0
    hΛo := Fin.rec0
    hκT := Fin.rec0
    hρT := Fin.rec0
    hET := Fin.rec0
    κC := fun _ => Fin.elim0
    rC := fun _ => Fin.elim0
    hRC := fun _ => Fin.rec0
    hDC := fun _ => Fin.rec0 }, rfl, rfl, rfl⟩
  hN := fun _ _ => hr
  hT := Fin.rec0
  hC := fun _ => Fin.rec0
  hΛ := Fin.rec0

/-- **One chart at a triple point** with the centre `(l, κ, c)`, the parameters in the disc of
radius `t` about `κ`. -/
def p1kgYT (l κ : ℂ) (c : p1Conf3) (t r ε : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hΛ : ball κ t ⊆ {k | P1TripLam l k})
    (hR : P1NFRad (p1nb_isStdNeck X.E.CT) X.E.CT.δ X.E.CT.h0 X.E.CT.hmono (p1nb_dense X.E.CT) c r)
    (hS : P1NSGSig (p1nb_isStdNeck X.E.CT) X.E.CT.δ X.E.CT.h0 X.E.CT.hmono (p1nb_dense X.E.CT)
      p1nsgD r)
    (hE : P1esTRad (p1nb_isStdNeck X.E.CT) X.E.CT.δ X.E.CT.h0 X.E.CT.hmono (p1nb_dense X.E.CT)
      c r ε) (hr : r ≤ p1zbRT) : P1zbFam where
  toP1zfPack := ⟨0, 1, 0, { X.E with
    cN := fun _ => Fin.elim0
    rN := fun _ => Fin.elim0
    hRN := fun _ => Fin.rec0
    hSN := fun _ => Fin.rec0
    hEN := fun _ => Fin.rec0
    hdNN := fun _ => Fin.rec0
    hdNT := fun _ => Fin.rec0
    εT := ε
    lT := fun _ => l
    ΛT := fun _ => ball κ t
    hΛT := fun _ => hΛ
    κT := fun _ => κ
    cT := fun _ => c
    rT := fun _ => r
    ρT := fun _ => 1
    hRT := fun _ => hR
    hST := fun _ => hS
    hΛo := fun _ => isOpen_ball
    hκT := fun _ => mem_ball_self ht
    hρT := fun _ => one_pos
    hET := fun _ => hE
    κC := fun _ => Fin.elim0
    rC := fun _ => Fin.elim0
    hRC := fun _ => Fin.rec0
    hDC := fun _ => Fin.rec0 }, rfl, rfl, rfl⟩
  hN := fun _ => Fin.rec0
  hT := fun _ => hr
  hC := fun _ => Fin.rec0
  hΛ := fun _ k hk => by
    have h : dist k κ < t := hk
    rw [dist_eq_norm] at h
    exact h.trans_le ht1

/-- **One chart on the chain** at each main component, all with the centre `c`. -/
def p1kgYC (c : p1Conf3) (r : ℝ) (hR : P1coRad (p1gCC X.E.CC₀ X.E.CT) c r)
    (hD : P1csgRad (p1gCC X.E.CC₀ X.E.CT) r) (hr : r ≤ p1zbRC) : P1zbFam where
  toP1zfPack := ⟨0, 0, 1, { X.E with
    cN := fun _ => Fin.elim0
    rN := fun _ => Fin.elim0
    hRN := fun _ => Fin.rec0
    hSN := fun _ => Fin.rec0
    hEN := fun _ => Fin.rec0
    hdNN := fun _ => Fin.rec0
    hdNT := fun _ => Fin.rec0
    lT := Fin.elim0
    ΛT := Fin.elim0
    hΛT := Fin.rec0
    κT := Fin.elim0
    cT := Fin.elim0
    rT := Fin.elim0
    ρT := Fin.elim0
    hRT := Fin.rec0
    hST := Fin.rec0
    hΛo := Fin.rec0
    hκT := Fin.rec0
    hρT := Fin.rec0
    hET := Fin.rec0
    κC := fun _ _ => c
    rC := fun _ _ => r
    hRC := fun _ _ => hR
    hDC := fun _ _ => hD }, rfl, rfl, rfl⟩
  hN := fun _ => Fin.rec0
  hT := Fin.rec0
  hC := fun _ _ => hr
  hΛ := Fin.rec0

/-! ## 2. They exist below every size -/

variable (σ : P1zbSz)

theorem p1kg_exists_YN (c : p1Conf3) : ∃ (r ε : ℝ) (_ : 0 < r) (hR : _) (hS : _) (hE : _) (hd : _)
    (hr : _), P1zbAdm σ (p1kgYN X c r ε hR hS hE hd hr) := by
  have hs1 : ∀ j, 1 ≤ (ntA2 p1mob8CN).s0 j := fun j => (X.E.h1 j).ge
  have hs0 : ∀ j, 0 ≤ (ntA2 p1mob8CN).s0 j := fun j => zero_le_one.trans (hs1 j)
  have h02 : 0 < dist (p1Pt c 0) (p1Pt c 2) := p1zbDist_pos c
  have h10 : 0 < dist (p1Pt c 1) (p1Pt c 0) := dist_pos.2 fun h => by
    have := p1Pt_injective c h
    exact absurd this (by decide)
  set ε : ℝ := min (dist (p1Pt c 0) (p1Pt c 2) / 4) (dist (p1Pt c 1) (p1Pt c 0) / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN hs1
    X.E.CT.hδ0 (X.E.CT.hδ 0) c
  obtain ⟨r₁, hr₁, hS₁⟩ := p1np_exists_sigRad X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN hs0
  obtain ⟨r₂, hr₂, hE₂⟩ := p1es_exists_nRad X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN hs0 c hε0
  set r : ℝ := min (min r₀ (min r₁ r₂)) (min p1zbRN (σ.N c)) with hrd
  have hr : 0 < r := lt_min (lt_min hR₀.pos (lt_min hr₁ hr₂)) (lt_min p1zbRN_pos (σ.hN c))
  have h1 : r ≤ min r₀ (min r₁ r₂) := min_le_left _ _
  have h2 : r ≤ min p1zbRN (σ.N c) := min_le_right _ _
  refine ⟨r, ε, hr, hR₀.mono hr (h1.trans (min_le_left _ _)),
    hS₁.mono (h1.trans ((min_le_right _ _).trans (min_le_left _ _))),
    hE₂.mono (h1.trans ((min_le_right _ _).trans (min_le_right _ _))), ?_,
    h2.trans (min_le_left _ _), ⟨fun _ _ => h2.trans (min_le_right _ _), Fin.rec0,
      fun _ => Fin.rec0⟩, fun _ _ => ?_⟩
  · have : ε ≤ dist (p1Pt c 0) (p1Pt c 2) / 4 := min_le_left _ _
    linarith
  · have : ε ≤ dist (p1Pt c 1) (p1Pt c 0) / 2 := min_le_right _ _
    change ε < dist (p1Pt c 1) (p1Pt c 0)
    linarith

theorem p1kg_exists_YT {l κ : ℂ} (hl : P1TripLam l κ) (c : p1Conf3) :
    ∃ (t r ε : ℝ) (_ : 0 < r) (ht : 0 < t) (ht1 : _) (hΛ : _) (hR : _) (hS : _) (hE : _) (hr : _),
      P1zbAdm σ (p1kgYT X l κ c t r ε ht ht1 hΛ hR hS hE hr) := by
  have hs1 : ∀ j, 1 ≤ (ntA2 X.E.CT).s0 j := fun j => (X.E.hT1 j).ge
  obtain ⟨t₀, ht₀, hb⟩ := Metric.isOpen_iff.1 (p1p15_isOpen_lam l) κ hl
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck X.E.CT) X.E.CT.δ X.E.CT.h0
    X.E.CT.hmono (p1nb_dense X.E.CT) hs1 X.E.CT.hδ0 (X.E.CT.hδ 0) c
  obtain ⟨r₂, hr₂, hE₂⟩ := p1es_exists_tRad (p1nb_isStdNeck X.E.CT) X.E.CT.δ X.E.CT.h0
    X.E.CT.hmono (p1nb_dense X.E.CT) hs1 c one_pos
  set r : ℝ := min (min r₁ r₂) (min p1zbRT (σ.T c)) with hrd
  have hr : 0 < r := lt_min (lt_min hR₁.pos hr₂) (lt_min p1zbRT_pos (σ.hT c))
  have h1 : r ≤ min r₁ r₂ := min_le_left _ _
  have h2 : r ≤ min p1zbRT (σ.T c) := min_le_right _ _
  exact ⟨min t₀ 1, r, 1, hr, lt_min ht₀ one_pos, min_le_right _ _,
    (ball_subset_ball (min_le_left _ _)).trans hb,
    hR₁.rad.mono hr (h1.trans (min_le_left _ _)),
    p1es_sgSig_mono hS₁ (h1.trans (min_le_left _ _)),
    hE₂.mono (h1.trans (min_le_right _ _)), h2.trans (min_le_left _ _),
    ⟨fun _ => Fin.rec0, fun _ => h2.trans (min_le_right _ _), fun _ => Fin.rec0⟩, fun _ => Fin.rec0⟩

theorem p1kg_exists_YC (c : p1Conf3) : ∃ (r : ℝ) (_ : 0 < r) (hR : _) (hD : _) (hr : _),
    P1zbAdm σ (p1kgYC X c r hR hD hr) := by
  obtain ⟨r₁, hR₁⟩ := p1co_exists_rad (p1gCC X.E.CC₀ X.E.CT) X.E.hL c
  obtain ⟨r₂, hD₂⟩ := p1csg_exists_P1csgRad (p1gCC X.E.CC₀ X.E.CT)
    (by obtain ⟨e, h⟩ := p1hiBase0.C_hσ; exact p1corner_stab e h)
  set r : ℝ := min (min r₁ r₂) (min p1zbRC (σ.C c)) with hrd
  have hr : 0 < r := lt_min (lt_min hR₁.pos hD₂.1) (lt_min p1zbRC_pos (σ.hC c))
  have h1 : r ≤ min r₁ r₂ := min_le_left _ _
  have h2 : r ≤ min p1zbRC (σ.C c) := min_le_right _ _
  exact ⟨r, hr, hR₁.mono hr (h1.trans (min_le_left _ _)),
    P1csgRad.mono' _ hD₂ hr (h1.trans (min_le_right _ _)), h2.trans (min_le_left _ _),
    ⟨fun _ => Fin.rec0, Fin.rec0, fun _ _ => h2.trans (min_le_right _ _)⟩, fun _ => Fin.rec0⟩

end GWMemoir
