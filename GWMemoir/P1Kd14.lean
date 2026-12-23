import GWMemoir.P1Kd13
import GWMemoir.P1Ka4

/-!
# Charts on the chain near `a₁ ≠ 0 = a₂` and charts at nodal centres: the forms and the radii

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.55 (pp. 57–60) and §2.6.

* `p1kd14_far_C`: the interface at bounded height for a chart on the chain, for given tree charts;
* **`P1kdRn`**, `P1kdRn.mono`, `P1kdRn.pair`, **`p1kd14_exists_rad`**: the bound of the radius for
  the fibre maps between charts on the chain and charts at nodal centres; it holds for all small
  radii;
* `p1kd14_out_C`, `p1kd14_int_C`: the forms of a chart on the chain near `a₁ ≠ 0`, read near the
  second node;
* `p1kd14_out_N`, `p1kd14_int_N`: the same for a chart at a nodal centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. The interface at bounded height on the chain -/

section Far

variable {CT : NTChart sphTree2 ntCentre2} {CC₀ : NTChart chain3 ntCentre3}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA CT.δ CT.h0 CT.hmono}

/-- **The tree charts as a family without nodal charts.** -/
def p1kd14D (hle : P1NBLe CT) (hE : P1TripObjE0 CT) (hEc : P1TripEc CT)
    (hT1 : ∀ j, (ntA2 CT).s0 j = 1) (hC1 : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1)
    (hL : (p1gCC CC₀ CT).L = p1NLoc) (hG : GlueCharts A) (hσ : P1NSigDisc A)
    (h1 : ∀ j, A.s0 j = 1) (hD : P1NDense hA CT.δ CT.h0 CT.hmono) : P1GData2 0 0 0 :=
  let D₀ := (p1gb14_exists_fit 0 0 0).choose
  { As := D₀.As, hAs := D₀.hAs, hcov := D₀.hcov, GS := D₀.GS, δs := D₀.δs, h0s := D₀.h0s,
    hmonos := D₀.hmonos, hδs := D₀.hδs, CT := CT, hle := hle, hE := hE, hEc := hEc, hT1 := hT1,
    A := A, hA := hA, hDN := hD, hG := hG, hσ := hσ, h1 := h1, cN := fun _ j => j.elim0,
    rN := fun _ j => j.elim0, hRN := fun _ j => j.elim0,
    hSN := fun _ j => j.elim0, lT := fun j => j.elim0, ΛT := fun j => j.elim0,
    hΛT := fun j => j.elim0, κT := fun j => j.elim0, cT := fun j => j.elim0, rT := fun j => j.elim0,
    ρT := fun j => j.elim0, hRT := fun j => j.elim0, hST := fun j => j.elim0,
    hΛo := fun j => j.elim0, hκT := fun j => j.elim0, hρT := fun j => j.elim0,
    CC₀ := CC₀, hC1 := hC1, hL := hL, κC := fun _ j => j.elim0, rC := fun _ j => j.elim0,
    hRC := fun _ j => j.elim0, hDC := fun _ j => j.elim0, εN := 1 / 4, εT := 1 / 4,
    hEN := fun _ j => j.elim0, hET := fun j => j.elim0, hdNN := fun _ j => j.elim0,
    hdNT := fun _ j => j.elim0 }

/-- **The interface at bounded height for a chart on the chain** at `a₁ ≠ 0`. -/
theorem p1kd14_far_C (hle : P1NBLe CT) (hE : P1TripObjE0 CT) (hEc : P1TripEc CT)
    (hT1 : ∀ j, (ntA2 CT).s0 j = 1) (hC1 : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1)
    (hL : (p1gCC CC₀ CT).L = p1NLoc) (hG : GlueCharts A) (hσ : P1NSigDisc A)
    (h1 : ∀ j, A.s0 j = 1) (hD : P1NDense hA CT.δ CT.h0 CT.hmono)
    (C₁ : NTChart sphTree2 ntCentre2) {As : SectionAtlas (E := E2) sphere3 ncMU}
    (hAs : DiscsInCharts As) (GS : GlueData As)
    {q₀ : (parDom (ℂ × ℂ) (ntEuSc (p1gCC CC₀ CT))) 0} (ha₁ : q₀.1.1 ∈ t4kΛ) {r : ℝ}
    (hr0 : 0 < r) (hr : P1brcRadC (p1gCC CC₀ CT) As q₀.1.1 q₀.2 r) {H : ℝ} (hH : H < 1) :
    P1brcFar (V := ℂ × ℂ) (W := ntEuSc (p1gCC CC₀ CT)) (X := chain3.X)
      (p1brcCh C₁ CT.hδ0 CT.hmono CT.hδ) hAs (ntFib (p1gCC CC₀ CT))
      (fun F w => IsFormRep (A := (p1gCC CC₀ CT).ntAtlas) (δ := (p1gCC CC₀ CT).δ)
        (h0 := (p1gCC CC₀ CT).h0) (hmono := (p1gCC CC₀ CT).hmono) F w.1)
      (fun F => IsAntiOff jStd chain3.X ntCentre3.fold F) (p1brcWC (p1gCC CC₀ CT))
      (p1brcFC (p1gCC CC₀ CT)) q₀ H :=
  p1brc_far_C (p1kd14D (CC₀ := CC₀) hle hE hEc hT1 hC1 hL hG hσ h1 hD) C₁ hAs GS p1Std ha₁ hr0 hr hH

end Far

/-! ## 2. The bound of the radius -/

section Rad

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)

/-- **The bound of the radius for the fibre maps**, for one atlas `As` of the glued sphere and one
bound `rb` of the gluing parameter: for the sections at a nodal centre, and for the sections on the
chain at the second node and glued at both nodes. -/
structure P1kdRnOf (As : SectionAtlas (E := E2) sphere3 ncMU) (rb r : ℝ) : Prop where
  nodal : ∀ x : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0, ‖x‖ < r →
    P1bwtRad hA C.δ C.h0 C.hmono hD As x rb ∧ ∀ᶠ y in 𝓝 x, P1bxSmN C.δ C.h0 C.hmono hA hD y
  second : ∀ ξ : (ntEuSc C) 0, ‖ξ‖ < r →
    P1bwtRad (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C) As (p1ccPB h1 ξ) rb ∧
      ∀ᶠ y in 𝓝 (p1ccPB h1 ξ), P1bxSmN C.δ C.h0 C.hmono (p1csA2_isStdNeck C) (p1ccD2 C) y
  glued : ∀ ξ : (ntEuSc C) 0, ‖ξ‖ < r → ∀ a₁ ∈ t4kΛ, ‖a₁‖ < ntSpA1 C → P1brcRadC C As a₁ ξ rb

/-- **The bound of the radius for the fibre maps** between a chart on the chain and a chart at a
nodal centre. -/
def P1kdRn (r : ℝ) : Prop := ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ),
  DiscsInCharts As ∧ 0 < rb ∧ P1kdRnOf C h1 hA hD As rb r

variable {C h1 hA hD}

lemma P1kdRnOf.mono {As : SectionAtlas (E := E2) sphere3 ncMU} {rb r r' : ℝ}
    (h : P1kdRnOf C h1 hA hD As rb r) (hr : r' ≤ r) : P1kdRnOf C h1 hA hD As rb r' where
  nodal x hx := h.nodal x (hx.trans_le hr)
  second x hx := h.second x (hx.trans_le hr)
  glued x hx := h.glued x (hx.trans_le hr)

lemma P1kdRn.mono {r r' : ℝ} (h : P1kdRn C h1 hA hD r) (hr : r' ≤ r) : P1kdRn C h1 hA hD r' := by
  obtain ⟨As, rb, k1, k2, k3⟩ := h
  exact ⟨As, rb, k1, k2, k3.mono hr⟩

/-- Two radii have the same atlas and the same bound. -/
lemma P1kdRn.pair {r r' : ℝ} (h : P1kdRn C h1 hA hD r) (h' : P1kdRn C h1 hA hD r') :
    ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ), DiscsInCharts As ∧ 0 < rb ∧
      P1kdRnOf C h1 hA hD As rb r ∧ P1kdRnOf C h1 hA hD As rb r' := by
  rcases le_total r r' with hr | hr
  · obtain ⟨As, rb, h1, h2, h3⟩ := h'
    exact ⟨As, rb, h1, h2, h3.mono hr, h3⟩
  · obtain ⟨As, rb, h1, h2, h3⟩ := h
    exact ⟨As, rb, h1, h2, h3, h3.mono hr⟩

/-- **The bound holds for all small radii.** -/
theorem p1kd14_exists_rad (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hG : GlueCharts A)
    (hs1 : ∀ j, A.s0 j = 1) : ∃ r > 0, P1kdRn C h1 hA hD r := by
  obtain ⟨As, hAs, hd⟩ := p1brc14_exists_atlas
  obtain ⟨rb, hrb, hrb8, r₁, hr₁, H₁⟩ := p1brc16_rad_C C h1 hσ hd
  obtain ⟨r₂, hr₂, H₂⟩ := p1brc16_rad_N hA C.δ C.h0 C.hmono hD hG hs1 hd
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, As, rb, hAs, hrb, fun x hx => ?_, fun ξ hξ => ?_,
    fun ξ hξ => ?_⟩
  · have h := H₂ x (hx.trans_le (min_le_right _ _))
    exact ⟨p1brc16_rad_mono hrb8 h.1, h.2⟩
  · exact (H₁ ξ (hξ.trans_le (min_le_left _ _))).1
  · exact (H₁ ξ (hξ.trans_le (min_le_left _ _))).2

end Rad

/-! ## 3. The forms on the chain near the second node -/

section FormsC

lemma P1hnOut.two {m m' : Fin 3 → S22} (e : m = m') {hm : P1NMarkAdm m} {c : S22 → p1Conf3}
    {V : S22 → S2} {d : ℝ} {α : StableMap omS2 3 3 d} {Ψ : Form E2 twoSpheres}
    {ζ : Form E2 α.dom} (H : P1hnOut (p1NDomM m hm) c V α Ψ ζ) :
    ∃ hm' : P1NMarkAdm m', P1hnOut (p1NDomM m' hm') c V α Ψ ζ := by subst e; exact ⟨hm, H⟩

lemma P1hnOut.one {m m' : Fin 3 → S2} (e : m = m') {hm : Injective m} {c : S2 → p1Conf3}
    {V : S2 → S2} {d : ℝ} {α : StableMap omS2 3 3 d} {Ψ : Form E2 sphere3}
    {ζ : Form E2 α.dom} (H : P1hnOut (p1nmSph m hm) c V α Ψ ζ) :
    ∃ hm' : Injective m', P1hnOut (p1nmSph m' hm') c V α Ψ ζ := by subst e; exact ⟨hm, H⟩

lemma P1hnInt.two {m m' : Fin 3 → S22} (e : m = m') {hm : P1NMarkAdm m} {c : S22 → p1Conf3}
    {V : S22 → S2} {d : ℝ} {α : StableMap omS2 3 3 d} {Ψ : Form E2 twoSpheres}
    {ζ : Form E2 α.dom} (H : P1hnInt (p1NDomM m hm) c V α Ψ ζ) :
    ∃ hm' : P1NMarkAdm m', P1hnInt (p1NDomM m' hm') c V α Ψ ζ := by subst e; exact ⟨hm, H⟩

lemma P1hnInt.one {m m' : Fin 3 → S2} (e : m = m') {hm : Injective m} {c : S2 → p1Conf3}
    {V : S2 → S2} {d : ℝ} {α : StableMap omS2 3 3 d} {Ψ : Form E2 sphere3}
    {ζ : Form E2 α.dom} (H : P1hnInt (p1nmSph m hm) c V α Ψ ζ) :
    ∃ hm' : Injective m', P1hnInt (p1nmSph m' hm') c V α Ψ ζ := by subst e; exact ⟨hm, H⟩

/-- The marked points over `a₂ = 0`. -/
lemma p1kd14_markZ (τ : Equiv.Perm (Fin 3)) (c : ℂ) :
    (fun i => p1cdZ10 c (p1cdLab τ i)) = fun i => p1ncZ (τ i) := funext fun i => by
  rw [p1cdLab_apply]
  generalize τ i = j
  fin_cases j <;> rfl

/-- The marked points over `a₂ ≠ 0`. -/
lemma p1kd14_markQ (τ : Equiv.Perm (Fin 3)) (c a : ℂ) :
    (fun i => p1cdW c (nodeSa_c a) (p1cdLab τ i)) = fun i => p1ncQ a (τ i) := funext fun i => by
  rw [p1cdLab_apply, p1cdW, p1cdV_lab]
  obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c a)
  generalize τ i = j
  fin_cases j
  · exact p1
  · exact p2
  · exact nodeSa_chi_symm_one

variable {C : NTChart chain3 ntCentre3} {A : P1hdTw chain3.X} {ρ : ℝ} (hA : P1hhFlat A ρ)
  {τ : Equiv.Perm (Fin 3)} (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0) {w : (ntFib C) 0} {d : ℝ}
  {α : StableMap omS2 3 3 d} {ζ : Form E2 α.dom}

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The forms on the chain near `a₁ ≠ 0`** as forms near the second node. -/
theorem p1kd14_out_C (h₁ : q.1.1 ≠ 0) (ht : Real.exp (-Real.pi * glLength q.1.1) ≤ ρ)
    (H : P1kdOut C A τ q.1 (ntKEta C q.2) w α ζ) :
    ∃ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F ∧ repC F w.1 ∧
      P1kdNo (p1hwT10 hA q.1.1) τ q.1.2 (p1brcWC C q) (p1brcFC C q F) α ζ := by
  rw [p1hwT10_eq hA ht]
  by_cases h₂ : q.1.2 = 0
  · obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := H.t10 h₁ h₂
    exact ⟨F, F1, F2, fun _ => F3.two (p1kd14_markZ τ _), fun h => absurd h₂ h⟩
  · obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := H.t11 h₁ h₂
    exact ⟨F, F1, F2, fun h => absurd h h₂, fun _ => F3.one (p1kd14_markQ τ _ _)⟩

/-- The converse, along every isomorphism. -/
theorem p1kd14_int_C (h₁ : q.1.1 ≠ 0) (ht : Real.exp (-Real.pi * glLength q.1.1) ≤ ρ)
    {F : Form E2 chain3.X} (hF : repC F w.1)
    (H : P1kdNi (p1hwT10 hA q.1.1) τ q.1.2 (p1brcWC C q) (p1brcFC C q F) α ζ) :
    P1kdInt C A τ q.1 (ntKEta C q.2) w α ζ := by
  rw [p1hwT10_eq hA ht] at H
  refine ⟨fun h => absurd h h₁, fun h => absurd h h₁, fun _ h₂ => ?_, fun _ h₂ => ?_⟩
  · obtain ⟨hz, F3⟩ := H.zero h₂
    obtain ⟨hz', F4⟩ := F3.two (p1kd14_markZ τ (nodeSa_c q.1.1)).symm
    exact ⟨hz', F, hF, F4⟩
  · obtain ⟨hz, F3⟩ := H.ne h₂
    obtain ⟨hz', F4⟩ := F3.one (p1kd14_markQ τ (nodeSa_c q.1.1) q.1.2).symm
    exact ⟨hz', F, hF, F4⟩

end FormsC

/-! ## 4. The forms at a nodal centre -/

section FormsN

variable {C : NTChart sphTree2 ntCentre2} {T : P1hdTw twoSpheres} {l : Fin 3 → Fin 3} {a : ℂ}
  {η : Section E2 twoSpheres} {w : (ntFib C) 0} {d : ℝ} {α : StableMap omS2 3 3 d}
  {ζ : Form E2 α.dom}

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

lemma p1kd14_out_N (H : P1kaOut C T l a η w α ζ) : ∃ F : Form E2 twoSpheres,
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
      repC (F : Form E2 sphTree2.X) w.1 ∧ P1kdNo T l a (p1bxPre η) (p1bucOm η F) α ζ := by
  by_cases h : a = 0
  · obtain ⟨hz, F, F1, F2, F3⟩ := H.zero h
    exact ⟨F, F1, F2, fun _ => ⟨hz, F3⟩, fun h' => absurd h h'⟩
  · obtain ⟨hz, F, F1, F2, F3⟩ := H.ne h
    exact ⟨F, F1, F2, fun h' => absurd h' h, fun _ => ⟨hz, F3⟩⟩

lemma p1kd14_int_N {F : Form E2 twoSpheres} (hF : repC (F : Form E2 sphTree2.X) w.1)
    (H : P1kdNi T l a (p1bxPre η) (p1bucOm η F) α ζ) : P1kaInt C T l a η w α ζ :=
  ⟨fun h => let ⟨hz, k⟩ := H.zero h; ⟨hz, F, hF, k⟩,
    fun h => let ⟨hz, k⟩ := H.ne h; ⟨hz, F, hF, k⟩⟩

end FormsN

end GWMemoir
