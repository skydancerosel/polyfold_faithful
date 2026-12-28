import SFT.Compactness.FloorForms

/-!
# Subsequences of sequences with forms at the special points

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.  The data at the nodal points and at the marked points pass to subsequences.

* `SpecialForm.comp`, **`NodeForms.comp`**, **`MarkedFormsStd.comp`**, **`MarkedDiscs.comp`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N M : ℕ} {Y : ℕ → NodalSurface M}

theorem SpecialForm.comp {D : GluedSeq Y} {Φ : Q → RN N} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {x : D.X.S} {χ : OpenPartialHomeomorph D.X.S ℂ} {ζ : ℕ → ℂ → D.X.S}
    {κ : EndKind H} {S C μ : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q} (h : SpecialForm D Φ a u σ a₀ u₀ x χ ζ κ S C μ c m q c₀ m₀ q₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SpecialForm (D.comp hφ) Φ (fun n => a (φ n)) (fun n => u (φ n)) (fun n => σ (φ n)) a₀ u₀ x χ (fun n => ζ (φ n)) κ S C μ (fun n => c (φ n)) (fun n => m (φ n)) (fun n => q (φ n)) c₀ m₀ q₀ where
  near := hφ.tendsto_atTop.eventually h.near
  lim := h.lim
  shift := h.shift.comp hφ.tendsto_atTop
  angle := h.angle.comp hφ.tendsto_atTop
  point := h.point.comp hφ.tendsto_atTop

variable {D : GluedSeq Y} {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {Φ : Q → RN N} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {rate : EndKind H → ℝ}

theorem NodeForms.comp {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q} (h : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    NodeForms (D.comp hφ) (fun n => B (φ n)) Φ (fun n => σ (φ n)) a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀ := by
  have h0 : ∀ y, (∀ n, (D.c (φ n)).at' y = 0) → ∀ n, (D.c n).at' y = 0 := fun y h1 => (h.par y).resolve_right fun h2 => h2 _ (h1 0)
  have h1 : ∀ y, (∀ n, (D.c (φ n)).at' y ≠ 0) → ∀ n, (D.c n).at' y ≠ 0 := fun y h1 => (h.par y).resolve_left fun h2 => h1 0 (h2 _)
  exact {
    par := fun y => (h.par y).imp (fun h2 n => h2 _) fun h2 n => h2 _
    form := fun y => by
      obtain ⟨S, C, c, m, q, h2⟩ := h.form y
      exact ⟨S, C, _, _, _, h2.comp hφ⟩
    kind := h.kind
    angle_eq := h.angle_eq
    angle := h.angle
    point := h.point
    shift := fun y h2 => (h.shift y (h2.imp_left (h1 y))).comp hφ.tendsto_atTop
    dir := fun y h2 => (h.dir y (h1 y h2)).comp hφ.tendsto_atTop
    node := fun y h2 h3 => hφ.tendsto_atTop.eventually (h.node y (h0 y h2) h3)
    iface := fun y h2 P b h3 => hφ.tendsto_atTop.eventually (h.iface y (h0 y h2) P b h3)
    angleNum := fun y h2 P h3 => by
      obtain ⟨r, h4, h5⟩ := h.angleNum y (h0 y h2) P h3
      exact ⟨fun n => r (φ n), h4.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually h5⟩ }

theorem MarkedFormsStd.comp {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κ : Fin M → EndKind H} {c₀ m₀ : Fin M → ℝ} {q₀ : Fin M → Q} (h : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κ c₀ m₀ q₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MarkedFormsStd (D.comp hφ) (fun n => B (φ n)) Φ (fun n => σ (φ n)) a₀ u₀ rate χ κ c₀ m₀ q₀ where
  form i := by
    obtain ⟨S, C, c, m, q, h2⟩ := h.form i
    exact ⟨S, C, _, _, _, h2.comp hφ⟩
  smooth i h2 := hφ.tendsto_atTop.eventually (h.smooth i h2)
  punct i P b h2 := hφ.tendsto_atTop.eventually (h.punct i P b h2)

theorem MarkedDiscs.comp {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} (h : MarkedDiscs D χ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : MarkedDiscs (D.comp hφ) χ where
  disc := h.disc
  disjoint := h.disjoint
  struct i n := h.struct i (φ n)

end SFT.Compactness
