import GWMemoir.P1Kx5
import GWMemoir.P1Kw19
import GWMemoir.P1Kw23

/-!
# The memoir's bundle charts at a triple point: the family, and a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`, over the stable maps
with one node and three marked points on the ghost sphere (type `T`).

* `P1kxTIdx`, `p1kxεT`: the data of a memoir's bundle chart of type `T` and a bound of its radii;
  **`p1kxTIdx_exists`**: every normalized smooth centre has such data;
* `P1kxTRad`, `p1kxFamT`: the charts with radii up to the bound; **`p1kxFamT_over`**: every one is
  strongly compatible with the bundle family of `W`; `p1kxFamT_good`, `p1kxFamT_loc`: the conditions
  on the forms and the comparison of any two such charts;
* `P1kxRpJ`, **`p1kxRpJ_iff`**, **`p1kxT_push`**: for the target `(S², J)` the images of the bundle
  charts for the pulled back data are the memoir's bundle charts for `J`;
* **`p1kxT_J`**: for all data in terms of `J` the family contains these charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B}

/-! ## 1. The family of the charts of type `T` -/

/-- **The data of a memoir's bundle chart at a smooth map at a triple point.**  The condition
`P1kxNd` says that `u` lies in the chart `D` over `W`; every normalized smooth centre is in one of
these charts (`GWMemoir.p1kxTIdx_exists`). -/
structure P1kxTIdx (B : P1hiBase) (Q : P1hiExt B) : Type where
  D : P1hgDat
  h : P1hiTok B D
  hc : P1hiTc B D.r D.t
  hq : Q.QT D
  hR : P1kbTb B D.r
  X : P1kwG
  L : LocalAddition E2 S2
  u : twoSpheres.S → S2
  Θ : twoSpheres.S → E2 →L[ℝ] E2
  ψ : OpenPartialHomeomorph S2 E2
  hC : P1kjCen L u Θ ψ
  y₀ : (ntEuSc B.CT) 0
  S : ℝ
  hN : P1kxNd (B := B) X u ψ y₀ S D

/-- **A bound of the radii** of the memoir's bundle charts at a smooth map at a triple point. -/
def p1kxεT (j : P1kxTIdx B Q) : ℝ := min (p1kxT_loc j.h j.hc j.hq j.hR j.hC j.hN).choose (1 / 2)

/-- The bound of the radii is positive. -/
theorem p1kxεT_pos (j : P1kxTIdx B Q) : 0 < p1kxεT j :=
  lt_min (p1kxT_loc j.h j.hc j.hq j.hR j.hC j.hN).choose_spec.1 one_half_pos

/-- The radii `t`, `r`, `s` of a chart, up to the bound `p1kxεT`. -/
structure P1kxTRad (j : P1kxTIdx B Q) (t r s : ℝ) : Prop where
  ht : 0 < t
  hr : 0 < r
  hs : 0 < s
  ht' : t ≤ p1kxεT j
  hr' : r ≤ p1kxεT j
  hs' : s ≤ p1kxεT j

/-- **The charts exist.** -/
theorem p1kxT_ex (j : P1kxTIdx B Q) {t r s : ℝ} (hρ : P1kxTRad j t r s) :
    ∃ Y, P1kxChartT Q j.h j.hc j.X j.L j.u j.Θ j.ψ j.y₀ j.S t r s Y :=
  ((p1kxT_loc j.h j.hc j.hq j.hR j.hC j.hN).choose_spec.2 t r s (hρ.ht'.trans (min_le_left _ _))
    (hρ.hr'.trans (min_le_left _ _)) (hρ.hs'.trans (min_le_left _ _))).1 hρ.ht hρ.hr hρ.hs

/-- The memoir's bundle charts of type `T`: for all data and radii a chart with the property
`P1kxChartT`. -/
def p1kxFamT (j : P1kxTIdx B Q) {t r s : ℝ} (hρ : P1kxTRad j t r s) :
    Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ := (p1kxT_ex j hρ).choose

theorem p1kxFamT_spec (j : P1kxTIdx B Q) {t r s : ℝ} (hρ : P1kxTRad j t r s) :
    P1kxChartT Q j.h j.hc j.X j.L j.u j.Θ j.ψ j.y₀ j.S t r s (p1kxFamT j hρ) :=
  (p1kxT_ex j hρ).choose_spec

/-- **Every bundle chart of type `T` with radii up to the bound is strongly compatible with
`W`.** -/
theorem p1kxT_over (j : P1kxTIdx B Q) {t r s : ℝ} (ht : t ≤ p1kxεT j) (hr : r ≤ p1kxεT j)
    (hs : s ≤ p1kxεT j) {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kxChartT Q j.h j.hc j.X j.L j.u j.Θ j.ψ j.y₀ j.S t r s Y) : P1kwOver B Q Y :=
  ⟨k.sub, ((p1kxT_loc j.h j.hc j.hq j.hR j.hC j.hN).choose_spec.2 t r s
    (ht.trans (min_le_left _ _)) (hr.trans (min_le_left _ _)) (hs.trans (min_le_left _ _))).2 _ k⟩

/-- **Every chart of the family is strongly compatible with `W`.** -/
theorem p1kxFamT_over (j : P1kxTIdx B Q) {t r s : ℝ} (hρ : P1kxTRad j t r s) :
    P1kwOver B Q (p1kxFamT j hρ) :=
  p1kxT_over j hρ.ht' hρ.hr' hρ.hs' (p1kxFamT_spec j hρ)

/-- Every vector represents a form, which determines it. -/
theorem p1kxFamT_good (j : P1kxTIdx B Q) {t r s : ℝ} (hρ : P1kxTRad j t r s) :
    (p1kxFamT j hρ).2.toB.Good := (p1kxFamT_over j hρ).good

/-- **Two charts of the family are comparable, with forms**, for any two centres. -/
theorem p1kxFamT_loc (hQ : P1kdEx Q) (j j' : P1kxTIdx B Q) {t r s t' r' s' : ℝ}
    (hρ : P1kxTRad j t r s) (hρ' : P1kxTRad j' t' r' s') :
    P1zbLoc (p1kxFamT j hρ).2.toB (p1kxFamT j' hρ').2.toB :=
  (p1kxFamT_over j hρ).loc hQ (p1kxFamT_over j' hρ')

/-- **Every normalized smooth map at a triple point is the centre of charts of the family**, for
every modulus `κ₀`, every local addition, chart at the nodal value and frame with `P1kjCen`, and
every `Γ`. -/
theorem p1kxTIdx_exists (hQ : P1kdEx Q) (X : P1kwG) {L : LocalAddition E2 S2}
    {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2} {ψ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCen L u Θ ψ) (hcu : Continuous u) {l κ₀ : ℂ} (hl : P1TripLam l κ₀) {w₀ w₁ : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁) :
    ∃ j : P1kxTIdx B Q, j.D.l = l ∧ j.D.κ₀ = κ₀ ∧ j.X = X ∧ j.L = L ∧ j.u = u ∧ j.Θ = Θ ∧
      j.ψ = ψ := by
  obtain ⟨D, h, hc, hq, y₀, S, el, ek, N⟩ := p1kxNd_exists B Q X hC hcu hl hu
  exact ⟨⟨D, h, hc, hq, hQ.eT D hq, X, L, u, Θ, ψ, hC, y₀, S, N⟩, el, ek, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. The forms for a compatible `J` -/

section RpJ

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)
  (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (X : P1kwGJ J) (T : P1hdTw twoSpheres)
  (χ : OpenPartialHomeomorph S2 E2) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) (S : ℝ)
  (m : Fin 3 → S22) (Qs : Fin 3 → S2)

/-- **The forms of the memoir's bundle chart for `J` at a smooth map with one node**, with the
marked points `m` over `a = 0` and `Qs` over `a ≠ 0`: the vector `w` over `a` represents the form
`Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ` on the stable map `⊕_a V`, where `u = ψ ∘ u₀`, the form `ξ = dψ ∘ ξ₀` along
`u` has the fibre coordinate `w`, and the glueings are those of the chart `χ` at the nodal value. -/
structure P1kxRpJ (a : ℂ) (V : twoSpheres.S → S2) (w : (ntFib C) 0) {d : ℝ}
    (β : StableMap omS2 3 3 d) (ζ : Form E2 β.dom) : Prop where
  anti : ∀ y, ζ y ∈ β.dom.antiLinearForms J (β.u y) y
  zero : a = 0 → ∃ (hz : P1NMarkAdm m) (F ξ : Form E2 twoSpheres), P1kwFull F ∧
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (F : Form E2 sphTree2.X) w.1 ∧ P1kwXi C hA hD T (U.pc χ) y₀ S F ξ ∧
      P1kwOutJ (p1NDomM _ hz) X (fun z => U.ψ (p1kwU C hA hD T y₀ z)) V β
        (U.Df (p1kwU C hA hD T y₀) ξ) ζ
  ne : a ≠ 0 → ∃ (hQ : Injective Qs) (F ξ : Form E2 twoSpheres)
    (Ξ : Form E2 sphere3), P1kwFull F ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (F : Form E2 sphTree2.X) w.1 ∧ P1kwXi C hA hD T (U.pc χ) y₀ S F ξ ∧
      P1kwHatJ J χ a (fun z => U.ψ (p1kwU C hA hD T y₀ z)) (U.Df (p1kwU C hA hD T y₀) ξ) Ξ ∧
        P1kwOutJ (p1nmSph _ hQ) X (p1kjGl χ stdCutoff a fun z => U.ψ (p1kwU C hA hD T y₀ z))
          (p1kjGl χ stdCutoff a V) β Ξ ζ

/-- **The forms of the memoir's bundle chart for `J` are the forms `dψ ∘ ζ`** for the forms `ζ` of
the bundle chart for `jStd` with the pulled back data. -/
theorem p1kxRpJ_iff {a : ℂ} (ha : ‖a‖ < 1 / 2) (V : twoSpheres.S → S2) (w : (ntFib C) 0)
    (α : StableMap omS2 3 3 p1zfd) (ζ : Form E2 α.dom) :
    P1kxRpJ U C hA hD X T χ y₀ S m Qs a (fun z => U.ψ (V z)) w (p1hqPush U hJ α)
      (p1ksPost U hJ α ζ) ↔
      P1kxRp C hA hD (X.pull U) T (U.pc χ) y₀ S m Qs a V w α ζ := by
  have eG : ∀ W : twoSpheres.S → S2, p1kjGl χ stdCutoff a (fun z => U.ψ (W z)) =
      fun y => U.ψ (p1kjGl (U.pc χ) stdCutoff a W y) := fun W =>
    funext fun y => (U.pc_gl χ _ a W y).symm
  constructor
  · intro h
    refine ⟨fun y => (p1ksPost_anti U hJ α ζ y).1 (h.anti y), fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hz, F, ξ, h1, h2, h3, h4⟩ := h.zero h0
      exact ⟨hz, F, ξ, h1, h2, h3, (p1kwOutJ_iff U hJ (p1NDomM _ hz) X _ V α ξ ζ).1 h4⟩
    · obtain ⟨hQ, F, ξ, Ξ', h1, h2, h3, h4, h5⟩ := h.ne h0
      obtain ⟨Ξ, rfl⟩ := U.Df_surj (Y := sphere3)
        (p1kjGl (U.pc χ) stdCutoff a (p1kwU C hA hD T y₀)) Ξ'
      rw [eG, eG] at h5
      exact ⟨hQ, F, ξ, Ξ, h1, h2, h3, (U.hat_iff χ ⟨h0, ha⟩ _ ξ Ξ).1 h4,
        (p1kwOutJ_iff U hJ (p1nmSph _ hQ) X _ _ α Ξ ζ).1 h5⟩
  · intro h
    refine ⟨fun y => (p1ksPost_anti U hJ α ζ y).2 (h.anti y), fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hz, F, ξ, h1, h2, h3, h4⟩ := h.zero h0
      exact ⟨hz, F, ξ, h1, h2, h3, (p1kwOutJ_iff U hJ (p1NDomM _ hz) X _ V α ξ ζ).2 h4⟩
    · obtain ⟨hQ, F, ξ, Ξ, h1, h2, h3, h4, h5⟩ := h.ne h0
      refine ⟨hQ, F, ξ, _, h1, h2, h3, (U.hat_iff χ ⟨h0, ha⟩ _ ξ Ξ).2 h4, ?_⟩
      rw [eG, eG]
      exact (p1kwOutJ_iff U hJ (p1nmSph _ hQ) X _ _ α Ξ ζ).2 h5

end RpJ

/-! ## 3. The bundle charts for a compatible `J` -/

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-- **The memoir's bundle chart for `J` at the smooth map `ψ ∘ u` at a triple point**: the image of
the chart for the pulled back data has the forms `Γ(⊕_a ψu, ⊕_a ψV) ⊕̂_a (dψ ∘ ξ)` along the maps
`⊕_a ψV`, `V = exp_u(Θη)`, glued in the chart `χ`, with the modulus `κ₀ + λ`. -/
theorem p1kxT_push {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (hq : Q.QT D)
    (X : P1kwGJ J) (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
    (Θ : twoSpheres.S → E2 →L[ℝ] E2) (χ : OpenPartialHomeomorph S2 E2)
    (y₀ : (p1NEuSc (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)) 0) (S : ℝ)
    {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hlt : t ≤ D.t) (hle : r ≤ D.r)
    (τ : p1kxOU B (D.cut ht hr hs) → (p1hiFam (Q := Q) (.T D h hc hq)).O) (hτ : Injective τ)
    (k : (p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr hs hlt hle τ hτ).toB.K)
    (ζ : Form E2 (((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr hs hlt hle τ
      hτ).toB.push U hJ).ob ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr hs hlt
        hle τ hτ).toB.p k)).dom) :
    ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr hs hlt hle τ hτ).toB.push U
      hJ).Rep k ζ ↔
    P1kxRpJ U B.CT (p1nb_isStdNeck B.CT) (p1nb_dense B.CT) X D.A χ y₀ S
      (p1kbZ D.l (D.κ₀ + (p1bgP (p1bcTFam B.CT) k).down.1.1.1))
      (p1kbQ (p1kjJT B (p1bgP (p1bcTFam B.CT) k)) D.l
        (D.κ₀ + (p1bgP (p1bcTFam B.CT) k).down.1.1.1))
      (p1kjJT B (p1bgP (p1bcTFam B.CT) k)) (fun z => L.ex ⟨U.ψ (u z), p1jcD U.ψ (u z)
        (Θ z (p1kjET B (p1bgP (p1bcTFam B.CT) k) z))⟩) (p1bz8Vec k).1.down
      (((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr hs hlt hle τ hτ).toB.push U
        hJ).ob ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr hs hlt hle τ
          hτ).toB.p k)) ζ := by
  obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr
    hs hlt hle τ hτ).toB.ob ((p1kxTBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S ht hr hs hlt
      hle τ hτ).toB.p k))).surjective ζ
  have ha : ‖p1kjJT B (p1bgP (p1bcTFam B.CT) k)‖ < 1 / 2 := p1hy_half (p1bgP (p1bcTFam B.CT) k).down
  have e : (fun z => L.ex ⟨U.ψ (u z), p1jcD U.ψ (u z)
      (Θ z (p1kjET B (p1bgP (p1bcTFam B.CT) k) z))⟩) =
      fun z => U.ψ (p1kjM (U.pullL L) u Θ (p1kjET B (p1bgP (p1bcTFam B.CT) k)) z) :=
    funext fun z => (U.pullL_ex L _ _).symm
  rw [e]
  exact (P1zbB.push_rep U hJ _ k ξ).trans
    (p1kxRpJ_iff U hJ B.CT _ _ X D.A χ y₀ S _ _ ha _ _ _ ξ).symm

/-- **The bundle charts at the smooth maps at a triple point for data in terms of `J`**: the local
addition, the frame, the chart `χ` at the nodal value, the trivialisation `Γ`, complex linear for
`J`, the modulus `κ₀`, and the centre `ψ ∘ u`, where `u` is normalized. -/
theorem p1kxT_J (hQ : P1kdEx Q) (X : P1kwGJ J) {L : LocalAddition E2 S2}
    {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCen L (fun z => U.ψ (u z)) (fun z => (p1jcD U.ψ (u z)).comp (Θ z)) χ)
    (hcu : Continuous u) {l κ₀ : ℂ} (hl : P1TripLam l κ₀) {w₀ w₁ : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁) :
    ∃ (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (y₀ : (ntEuSc B.CT) 0) (S : ℝ),
      D.l = l ∧ D.κ₀ = κ₀ ∧ ∃ ε > 0, ∀ t r s, 0 < t → 0 < r → 0 < s → t ≤ ε → r ≤ ε → s ≤ ε →
        ∃ (j : P1kxTIdx B Q) (hρ : P1kxTRad j t r s),
          P1kxChartT Q h hc (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S t r s (p1kxFamT j hρ) := by
  obtain ⟨⟨D, h, hc, hq, hR, X', L', u', Θ', ψ', hC', y₀, S, hN⟩, el, ek, h2, h3, h4, h5, h6⟩ :=
    p1kxTIdx_exists hQ (X.pull U) (U.cen hC) hcu hl hu
  dsimp only at el ek h2 h3 h4 h5 h6
  subst h2 h3 h4 h5 h6
  let j : P1kxTIdx B Q := ⟨D, h, hc, hq, hR, _, _, _, _, _, hC', y₀, S, hN⟩
  exact ⟨D, h, hc, y₀, S, el, ek, p1kxεT j, p1kxεT_pos j, fun t r s ht hr hs ht' hr' hs' =>
    ⟨j, ⟨ht, hr, hs, ht', hr', hs'⟩, p1kxFamT_spec j _⟩⟩

end GWMemoir
