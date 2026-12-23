import GWMemoir.P1Kx1

/-!
# The memoir's bundle and the bundle over `W` at one point of a chart at a triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9),
for one node and three marked points on the ghost sphere, with the modulus `κ`.

* `P1kxTpt`: the comparison at one point `(κ, a, V)`: maps `U`, `U'` of the fibres in both
  directions which are the change of the representing vectors, existence and uniqueness;
* **`p1kxTpt_of`**: it follows from the statements of `GWMemoir.p1kw_maps`, in which the modulus
  does not occur.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (X : P1kwG)
  (ψ : OpenPartialHomeomorph S2 E2)
  (y₀ : (p1NEuSc (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)) 0) (S : ℝ)

/-- The points of the chart over `W` of type `T`. -/
abbrev p1kxOT (B : P1hiBase) (D : P1hgDat) := p1hgO B.CT isCutoff_stdCutoff D

/-- The relation of the memoir's bundle on an object of the chart over `W`: the marked points are
those of the modulus `κ`. -/
abbrev p1kxRpT (a κ : ℂ) (V : twoSpheres.S → S2) (y : p1kxOT B D) (w : (ntFib B.CT) 0)
    (ζ : Form E2 (p1hyOb B.T_hle B.T_hE h y).dom) : Prop :=
  P1kxRp B.CT (p1nb_isStdNeck B.CT) (p1nb_dense B.CT) X D.A ψ y₀ S (p1kbZ D.l κ) (p1kbQ a D.l κ)
    a V w (p1hyOb B.T_hle B.T_hE h y) ζ

/-- **The comparison at one point** of the chart: the memoir's bundle over `(κ, a, V)` and the fibre
of the bundle over `W` at `y`. -/
structure P1kxTpt (a κ : ℂ) (V : twoSpheres.S → S2) (y : p1kxOT B D)
    (U U' : (ntFib B.CT) 0 →L[ℝ] (ntFib B.CT) 0) : Prop where
  direct : ∀ (w : (ntFib B.CT) 0) (v : p1fLU (p1bcTFam B.CT) y.1.1)
    (ζ : Form E2 (p1hyOb B.T_hle B.T_hE h y).dom), p1kxRpT h X ψ y₀ S a κ V y w ζ →
      v.1.down = p1b3Rho B.CT (fun _ => a) 0 (U w) →
        (p1hyAt hc.fit B.T_hle B.T_hE h y).Rep v ζ
  reverse : ∀ (v : p1fLU (p1bcTFam B.CT) y.1.1) (ζ : Form E2 (p1hyOb B.T_hle B.T_hE h y).dom),
    (p1hyAt hc.fit B.T_hle B.T_hE h y).Rep v ζ →
      p1kxRpT h X ψ y₀ S a κ V y (p1b3Rho B.CT (fun _ => a) 0 (U' v.1.down)) ζ
  ex : ∀ w : (ntFib B.CT) 0, ∃ ζ, p1kxRpT h X ψ y₀ S a κ V y w ζ
  inj : ∀ (w w' : (ntFib B.CT) 0) ζ, p1b3Rho B.CT (fun _ => a) 0 w = w →
    p1b3Rho B.CT (fun _ => a) 0 w' = w' → p1kxRpT h X ψ y₀ S a κ V y w ζ →
      p1kxRpT h X ψ y₀ S a κ V y w' ζ → w = w'

local notation "hA" => p1nb_isStdNeck B.CT
local notation "hD" => p1nb_dense B.CT
local notation "ηA" => p1NEta (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)
local notation "repC" => IsFormRep (A := B.CT.ntAtlas) (δ := B.CT.δ) (h0 := B.CT.h0)
  (hmono := B.CT.hmono)
local notation "𝐉" y:max => p1ttJ B.CT B.T_hle (Subtype.val y)

/-- The section of a point in the two notations. -/
lemma p1kx_eta (y : p1kxOT B D) : ηA (𝐉 y).2 = ntKEta B.CT y.1.2 := p1bw_kEta B.CT B.T_hle y.1.2

variable {h hc X ψ y₀ S} {ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (H : P1kwSt B.CT (p1nb_isStdNeck B.CT) (p1nb_dense B.CT) X D.A ψ y₀ S ε f f')

include H in
/-- **The comparison at one point**, from the statements of `GWMemoir.p1kw_maps`. -/
theorem p1kxTpt_of (y : p1kxOT B D)
    {x₁ : (p1NEuSc (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)) 0}
    (G : P1kwGp B.CT hA hD X D.A ψ y₀ S ε (𝐉 y).1 x₁ (𝐉 y).2) (hlt : ‖(𝐉 y).1‖ < ntSpA1 B.CT)
    (hx : P1kwCx B.CT hA hD D.A ψ y₀ (𝐉 y).1 x₁) {V : twoSpheres.S → S2}
    (hy : P1kwCy B.CT hA hD D.A ψ (𝐉 y).1 V (𝐉 y).2)
    {U U' : (ntFib B.CT) 0 →L[ℝ] (ntFib B.CT) 0}
    (h₁ : ∀ (w : (ntFib B.CT) 0) (ΩP ΩM : Form E2 sphere3),
      P1kwMem B.CT hA hD X D.A ψ y₀ S (𝐉 y).1 x₁ (𝐉 y).2 w ΩP ΩM →
      ((𝐉 y).1 ≠ 0 → ΩM = zwPull (t4kI (𝐉 y).1) ΩP) →
      ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) (U w).1 ∧
        p1bxWP (𝐉 y).1 (ηA (𝐉 y).2) F' = ΩP ∧ p1bxWM (𝐉 y).1 (ηA (𝐉 y).2) F' = ΩM)
    (h₂ : ∀ (w : (ntFib B.CT) 0) (F' : Form E2 twoSpheres) (ΩP ΩM : Form E2 sphere3),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (F' : Form E2 sphTree2.X) →
      repC (F' : Form E2 sphTree2.X) w.1 → p1bxWP (𝐉 y).1 (ηA (𝐉 y).2) F' = ΩP →
      p1bxWM (𝐉 y).1 (ηA (𝐉 y).2) F' = ΩM → ((𝐉 y).1 ≠ 0 → ΩM = zwPull (t4kI (𝐉 y).1) ΩP) →
      (∀ z ∈ p1bxWp (𝐉 y).1, ΩP z ∈
        sphere3.antiLinearForms jStd (p1bucPm (𝐉 y).1 (p1bxPre (ηA (𝐉 y).2)) z) z) →
      (∀ z ∈ p1bxWm (𝐉 y).1, ΩM z ∈
        sphere3.antiLinearForms jStd (p1bucMm (𝐉 y).1 (p1bxPre (ηA (𝐉 y).2)) z) z) →
      P1kwMem B.CT hA hD X D.A ψ y₀ S (𝐉 y).1 x₁ (𝐉 y).2
        (p1b3Rho B.CT (fun _ => (𝐉 y).1) 0 (U' w)) ΩP ΩM) :
    P1kxTpt h hc X ψ y₀ S (𝐉 y).1 (p1kbK D y.1) V y U U' := by
  have haut : ∀ g g' : (p1hyOb B.T_hle B.T_hE h y).Iso (p1hyOb B.T_hle B.T_hE h y), g = g' :=
    fun g g' => (p1hg_aut h _ g).trans (p1hg_aut h _ g').symm
  have he := p1kx_eta y
  refine ⟨fun w v ζ hζ hv => ?_, fun v ζ hζ => ?_, fun w => ?_, fun w w' ζ e e' hζ hζ' => ?_⟩
  · obtain ⟨ΩP, ΩM, k1, k2⟩ := hζ.mem G hx hy
    obtain ⟨F', k3, k4, k5⟩ := h₁ w ΩP ΩM k2 k1.conj
    have k6 := p1kx_own_in G.half haut k3 k1 k4 k5
    rw [he] at k6
    exact p1kb5_in hc.fit B.T_hle B.T_hE h y (U w) v ζ hv ⟨hζ.anti, k6⟩
  · obtain ⟨m1, m2⟩ := p1kb5_out hc.fit B.T_hle B.T_hE h y v ζ hζ
    rw [← he] at m2
    obtain ⟨F, ΩP, ΩM, k1, k2, k3, k4, k5⟩ := p1kx_own_out G.half m2
    obtain ⟨k6, k7⟩ := k5.anti G.half m1
    exact p1kx_rp_of G hx hy m1 k5 (h₂ _ F ΩP ΩM k1 k2 k3 k4 k5.conj k6 k7)
  · obtain ⟨ζ₀, hζ₀⟩ := (p1hyAt hc.fit B.T_hle B.T_hE h y).ex 0
    obtain ⟨-, m2⟩ := p1kb5_out hc.fit B.T_hle B.T_hE h y 0 ζ₀ hζ₀
    rw [← he] at m2
    obtain ⟨d1, d2⟩ := G.dom hx hy
    by_cases h0 : (𝐉 y).1 = 0
    · obtain ⟨hz, F, -, -, φ, hφ, -⟩ := m2.zero h0
      exact p1kx_rp_exists_zero H h0 w (d1 h0) hz φ fun z => (hφ z).trans (hy.1 h0 z)
    · obtain ⟨hz, F, -, -, φ, hφ, -⟩ := m2.ne h0
      exact p1kx_rp_exists_ne H h0 G.half (G.len h0) w (d2 h0) hz φ fun z =>
        (hφ z).trans (hy.2 h0 z)
  · obtain ⟨ΩP, ΩM, k1, k2⟩ := hζ.mem G hx hy
    obtain ⟨ΩP', ΩM', k1', k2'⟩ := hζ'.mem G hx hy
    obtain ⟨rfl, rfl⟩ := k1.uniq haut k1'
    exact k2.inj H G B.T_s0 hlt k2' e e'

end GWMemoir
