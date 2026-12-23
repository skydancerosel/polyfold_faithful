import GWMemoir.P1Kw15
import GWMemoir.P1Kj12
import GWMemoir.P1Kd18

/-!
# The memoir's bundle and the bundle over `W` at one point of a chart with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9).

* `P1kwRd.uniq`: the reading of a form on the two sides is unique;
* `P1kwGp.dom`: the pairs `(⊕_a u, ⊕_a V)` lie in the domain of `Γ`;
* `P1kwNpt`: the comparison at one point: maps `U`, `U'` of the fibres in both directions which are
  the change of the representing vectors, existence and uniqueness;
* **`p1kwNpt_of`**: it follows from the statements of `GWMemoir.p1kw_maps`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Uniq

variable {T : P1hdTw twoSpheres} {l : Fin 3 → Fin 3} {a : ℂ} {η : Section E2 twoSpheres} {d : ℝ}
  {α : StableMap omS2 3 3 d} (haut : ∀ g g' : α.Iso α, g = g')

include haut in
/-- Isomorphisms onto an object without automorphisms are unique. -/
lemma p1kw_iso_uniq {Y : NodalSurface 3} (φ φ' : Y.Iso α.dom)
    (h : ∀ y, α.u (φ.φ y) = α.u (φ'.φ y)) : φ = φ' := by
  let k : α.Iso α := ⟨φ.symm.trans φ', fun x => by
    refine (h (φ.φ.symm x)).symm.trans ?_
    exact congrArg α.u (φ.φ.apply_symm_apply x)⟩
  have e := haut k (StableMap.Iso.refl α)
  refine NodalSurface.Iso.ext fun y => ?_
  have e2 : k.φ.φ (φ.φ y) = φ.φ y := by rw [e]; rfl
  have e3 : k.φ.φ (φ.φ y) = φ'.φ y := congrArg φ'.φ (φ.φ.symm_apply_apply y)
  exact e2.symm.trans e3

include haut in
/-- **The reading of a form is unique.** -/
lemma P1kwRd.uniq {ζ : Form E2 α.dom} {ΩP ΩM ΩP' ΩM' : Form E2 sphere3}
    (h : P1kwRd T l a η α ζ ΩP ΩM) (h' : P1kwRd T l a η α ζ ΩP' ΩM') : ΩP = ΩP' ∧ ΩM = ΩM' := by
  have inj : ∀ {c : p1Conf3} {q : S2} {L L' : E2 →L[ℝ] E2},
      ((p1MobAut c).d q).comp L = ((p1MobAut c).d q).comp L' → L = L' := fun {c q L L'} e =>
    ContinuousLinearMap.ext fun v => p1kw_d_inj c q (congrArg (fun T : E2 →L[ℝ] E2 => T v) e)
  by_cases h0 : a = 0
  · obtain ⟨hz, φ, k1, k2⟩ := h.zero h0
    obtain ⟨_, φ', k1', k2'⟩ := h'.zero h0
    obtain rfl := p1kw_iso_uniq haut φ φ' fun y => (k1 y).trans (k1' y).symm
    exact ⟨funext fun z => inj ((k2 (Sum.inl z)).symm.trans (k2' (Sum.inl z))),
      funext fun z => inj ((k2 (Sum.inr z)).symm.trans (k2' (Sum.inr z)))⟩
  · obtain ⟨hz, φ, k1, k2⟩ := h.ne h0
    obtain ⟨_, φ', k1', k2'⟩ := h'.ne h0
    obtain rfl := p1kw_iso_uniq haut φ φ' fun y => (k1 y).trans (k1' y).symm
    have e : ΩP = ΩP' := funext fun z => inj ((k2 z).symm.trans (k2' z))
    exact ⟨e, by rw [h.conj h0, h'.conj h0, e]⟩

end Uniq

section Dom

variable {C : NTChart sphTree2 ntCentre2}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {X : P1kwG} {T : P1hdTw twoSpheres}
  {ψ : OpenPartialHomeomorph S2 E2} {y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {S ε : ℝ} {a : ℂ}
  {x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} (G : P1kwGp C hA hD X T ψ y₀ S ε a x₁ x₂)
  (hx : P1kwCx C hA hD T ψ y₀ a x₁) {V : twoSpheres.S → S2} (hy : P1kwCy C hA hD T ψ a V x₂)

include G hx hy in
/-- **The pairs `(⊕_a u, ⊕_a V)` lie in the domain of `Γ`.** -/
lemma P1kwGp.dom : (a = 0 → ∀ z, (p1kwU C hA hD T y₀ z, V z) ∈ X.D) ∧
    (a ≠ 0 → ∀ y : S2, (p1kjGl ψ stdCutoff a (p1kwU C hA hD T y₀) y,
      p1kjGl ψ stdCutoff a V y) ∈ X.D) := by
  refine ⟨fun h0 z => ?_, fun h0 y => ?_⟩
  · rw [← hx.1 h0 z, ← hy.1 h0 z]
    rcases z with z | z
    · have k := G.dP z (Or.inl h0)
      rwa [p1buc6_mfar (Or.inl h0), p1buc6_mfar (Or.inl h0)] at k
    · have k := G.dM z (Or.inl h0)
      rwa [p1buc6_mfar' G.half (p1bxPre_inr_source _ z) (Or.inl h0),
        p1buc6_mfar' G.half (p1bxPre_inr_source _ z) (Or.inl h0)] at k
  · have ha : a ∈ t4kΛ := ⟨h0, G.half⟩
    rw [← hx.2 h0 y, ← hy.2 h0 y]
    by_cases hz : y ∈ p1bxWp a
    · have k := G.dP y hz
      rwa [p1buc6_Pm1 h0, p1buc6_Pm1 h0, ← G.tP h0 y hz] at k
    · have hz0 : zyB a y = 0 := by
        by_contra h
        exact hz (Or.inr h)
      have hw : t4kI a y ∈ p1bxWm a := Or.inr (by rw [t4kI_invol ha, hz0]; exact zero_ne_one)
      have k := G.dM _ hw
      rwa [p1buc6_Mm1 h0, p1buc6_Mm1 h0, ← G.tM h0 _ hw, t4kI_invol ha] at k

end Dom

section Pt

variable {B : P1hiBase} {D : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r) (X : P1kwG)
  (ψ : OpenPartialHomeomorph S2 E2)
  (y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0) (S : ℝ)

/-- The points of the chart over `W` of type `N`. -/
abbrev p1kwOO (B : P1hiBase) (D : P1hfDat) :=
  p1hfO (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) (p1nb_glueCharts B.CN)
    (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff D

/-- The relation of the memoir's bundle on an object of the chart over `W`. -/
abbrev p1kwRpN (a : ℂ) (V : twoSpheres.S → S2) (y : p1kwOO B D) (w : (ntFib B.CN) 0)
    (ζ : Form E2 (p1hfObj h y).dom) : Prop :=
  P1kwRp B.CN (p1nb_isStdNeck B.CN) (p1nb_dense B.CN) X D.A ψ y₀ S (p1ncLN D.lab) a V w
    (p1hfObj h y) ζ

/-- **The comparison at one point** of the chart: the memoir's bundle over `(a, V)` and the fibre of
the bundle over `W` at `y`. -/
structure P1kwNpt (a : ℂ) (V : twoSpheres.S → S2) (y : p1kwOO B D)
    (U U' : (ntFib B.CN) 0 →L[ℝ] (ntFib B.CN) 0) : Prop where
  direct : ∀ (w : (ntFib B.CN) 0) (v : P1htL hc.fit y) (ζ : Form E2 (p1hfObj h y).dom),
    p1kwRpN h X ψ y₀ S a V y w ζ → p1htRd hc.fit y v = p1b3Rho B.CN (fun _ => a) 0 (U w) →
      (p1htAt hc.fit h y).Rep v ζ
  reverse : ∀ (v : P1htL hc.fit y) (ζ : Form E2 (p1hfObj h y).dom), (p1htAt hc.fit h y).Rep v ζ →
    p1kwRpN h X ψ y₀ S a V y (p1b3Rho B.CN (fun _ => a) 0 (U' (p1htRd hc.fit y v))) ζ
  ex : ∀ w : (ntFib B.CN) 0, ∃ ζ, p1kwRpN h X ψ y₀ S a V y w ζ
  inj : ∀ (w w' : (ntFib B.CN) 0) ζ, p1b3Rho B.CN (fun _ => a) 0 w = w →
    p1b3Rho B.CN (fun _ => a) 0 w' = w' → p1kwRpN h X ψ y₀ S a V y w ζ →
      p1kwRpN h X ψ y₀ S a V y w' ζ → w = w'

local notation "hA" => p1nb_isStdNeck B.CN
local notation "hD" => p1nb_dense B.CN
local notation "ηA" => p1NEta (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
local notation "repC" => IsFormRep (A := B.CN.ntAtlas) (δ := B.CN.δ) (h0 := B.CN.h0)
  (hmono := B.CN.hmono)

variable {h hc X ψ y₀ S} {ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (H : P1kwSt B.CN (p1nb_isStdNeck B.CN) (p1nb_dense B.CN) X D.A ψ y₀ S ε f f')

include H in
/-- **The comparison at one point**, from the statements of `GWMemoir.p1kw_maps`. -/
theorem p1kwNpt_of (y : p1kwOO B D)
    {x₁ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0}
    (G : P1kwGp B.CN hA hD X D.A ψ y₀ S ε y.1.1 x₁ y.1.2) (hlt : ‖y.1.1‖ < ntSpA1 B.CN)
    (hx : P1kwCx B.CN hA hD D.A ψ y₀ y.1.1 x₁) {V : twoSpheres.S → S2}
    (hy : P1kwCy B.CN hA hD D.A ψ y.1.1 V y.1.2) {U U' : (ntFib B.CN) 0 →L[ℝ] (ntFib B.CN) 0}
    (h₁ : ∀ (w : (ntFib B.CN) 0) (ΩP ΩM : Form E2 sphere3),
      P1kwMem B.CN hA hD X D.A ψ y₀ S y.1.1 x₁ y.1.2 w ΩP ΩM →
      (y.1.1 ≠ 0 → ΩM = zwPull (t4kI y.1.1) ΩP) →
      ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) (U w).1 ∧
        p1bxWP y.1.1 (ηA y.1.2) F' = ΩP ∧ p1bxWM y.1.1 (ηA y.1.2) F' = ΩM)
    (h₂ : ∀ (w : (ntFib B.CN) 0) (F' : Form E2 twoSpheres) (ΩP ΩM : Form E2 sphere3),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (F' : Form E2 sphTree2.X) →
      repC (F' : Form E2 sphTree2.X) w.1 → p1bxWP y.1.1 (ηA y.1.2) F' = ΩP →
      p1bxWM y.1.1 (ηA y.1.2) F' = ΩM → (y.1.1 ≠ 0 → ΩM = zwPull (t4kI y.1.1) ΩP) →
      (∀ z ∈ p1bxWp y.1.1, ΩP z ∈
        sphere3.antiLinearForms jStd (p1bucPm y.1.1 (p1bxPre (ηA y.1.2)) z) z) →
      (∀ z ∈ p1bxWm y.1.1, ΩM z ∈
        sphere3.antiLinearForms jStd (p1bucMm y.1.1 (p1bxPre (ηA y.1.2)) z) z) →
      P1kwMem B.CN hA hD X D.A ψ y₀ S y.1.1 x₁ y.1.2 (p1b3Rho B.CN (fun _ => y.1.1) 0 (U' w))
        ΩP ΩM) :
    P1kwNpt h hc X ψ y₀ S y.1.1 V y U U' := by
  have haut : ∀ g g' : (p1hfObj h y).Iso (p1hfObj h y), g = g' := fun g g' =>
    (p1hf_aut h y g).trans (p1hf_aut h y g').symm
  refine ⟨fun w v ζ hζ hv => ?_, fun v ζ hζ => ?_, fun w => ?_, fun w w' ζ e e' hζ hζ' => ?_⟩
  · obtain ⟨ΩP, ΩM, k1, k2⟩ := hζ.mem G hx hy
    obtain ⟨F', k3, k4, k5⟩ := h₁ w ΩP ΩM k2 k1.conj
    exact p1ka3_in hc.fit h y (U w) v ζ hv ⟨hζ.anti, p1kw_own_in G.half haut k3 k1 k4 k5⟩
  · obtain ⟨m1, m2⟩ := p1ka3_out hc.fit h y v ζ hζ
    obtain ⟨F, ΩP, ΩM, k1, k2, k3, k4, k5⟩ := p1kw_own_out G.half m2
    obtain ⟨k6, k7⟩ := k5.anti G.half m1
    exact p1kw_rp_of G hx hy m1 k5 (h₂ _ F ΩP ΩM k1 k2 k3 k4 k5.conj k6 k7)
  · obtain ⟨ζ₀, hζ₀⟩ := (p1htAt hc.fit h y).ex 0
    obtain ⟨-, m2⟩ := p1ka3_out hc.fit h y 0 ζ₀ hζ₀
    obtain ⟨d1, d2⟩ := G.dom hx hy
    by_cases h0 : y.1.1 = 0
    · obtain ⟨hz, F, -, -, φ, hφ, -⟩ := m2.zero h0
      exact p1kw_rp_exists_zero H h0 w (d1 h0) hz φ fun z => (hφ z).trans (hy.1 h0 z)
    · obtain ⟨hz, F, -, -, φ, hφ, -⟩ := m2.ne h0
      exact p1kw_rp_exists_ne H h0 G.half (G.len h0) w (d2 h0) hz φ fun z =>
        (hφ z).trans (hy.2 h0 z)
  · obtain ⟨ΩP, ΩM, k1, k2⟩ := hζ.mem G hx hy
    obtain ⟨ΩP', ΩM', k1', k2'⟩ := hζ'.mem G hx hy
    obtain ⟨rfl, rfl⟩ := k1.uniq haut k1'
    exact k2.inj H G B.N_s0 hlt k2' e e'

end Pt

end GWMemoir
