import SFT.Orientation.TransportExists
import SFT.Orientation.BreakFredholm

/-!
# The data of the filler at the points near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.7 (the filled section).

* **`ChartTriv.exists_fillData_near`**: there is a neighbourhood `W'` of the centre such that for every face chart with domain in `W'` the operators `D(f̂ - s_v)(v)` at the points `y` with coordinates `v` near `0`, with positive gluing parameters, are Fredholm operators and have data of the filler with the projections of the chart at `y`. The size of `v` does not depend on `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation
open Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}

set_option maxHeartbeats 1600000 in
/-- **The data of the filler exist at all points near a face.** The coordinates `v` are small and in `rayPts`, so the gluing parameters are positive. -/
theorem exists_fillData_near (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hL : LinkNear C) :
    ∃ W' ⊆ W, IsOpen W' ∧ kcen T.i.X 𝒜 h ∈ W' ∧ ∀ {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V'), 𝒰 ⊆ W' → Nonempty (BuildingNecks C f (trU Fch.r)) →
      ∀ᶠ v in 𝓝[rayPts (trU Fch.r)] (0 : (KSrc T.i.X 𝒜 h) 1), ∀ {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N), projK (C.inv (T.pt y).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v →
        (dShift f Fch.r Fch.𝓜 v).IsFredholm ∧ ∃ d : FillData (dShift f Fch.r Fch.𝓜 v), d.p = (faceData Fch hV hy hys hyN).param.dr ∧ d.q = (faceData Fch hV hy hys hyN).param.dq := by
  obtain ⟨W₁, w1, w2, w3, w4⟩ := hf.exists_isFredholm_kcen hB
  obtain ⟨W₃, u1, u2, u3, u4⟩ := exists_fillData_face (T := T) hf hL
  refine ⟨W₁ ∩ W₃, inter_subset_left.trans w1, w2.inter u2, ⟨w3, u3⟩, fun {𝒱₀ 𝒰} Fch hV h𝒰 h𝔅 => ?_⟩
  obtain ⟨𝔅⟩ := h𝔅
  have hrel := (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have h1 := w4 (trU Fch.r) hrel (zero_mem_trU Fch) fun v hv => (h𝒰 (Fch.dom_sub hv)).1
  filter_upwards [𝔅.eventually_isFredholm h1] with v hv y hy hys hyN hz
  have ez : (faceData Fch hV hy hys hyN).z = v := faceData_z Fch hV hy hys hyN hz
  obtain ⟨-, h3, d, hp, hq⟩ := u4 Fch hV (h𝒰.trans inter_subset_right) hy hys hyN (by rw [ez]; exact hv)
  have key : ∀ A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0,
      scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z = A →
      A.IsFredholm ∧ ∃ d : FillData A, d.p = (faceData Fch hV hy hys hyN).param.dr ∧ d.q = (faceData Fch hV hy hys hyN).param.dq := by
    rintro _ rfl
    exact ⟨h3, d, hp, hq⟩
  exact key _ (dShift_eq Fch hV hy hys hyN hz f)

end ChartTriv

end SFT
