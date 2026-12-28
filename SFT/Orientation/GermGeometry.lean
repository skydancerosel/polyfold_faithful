import SFT.Orientation.GermChart
import SFT.Orientation.CentreDeco
import SFT.Orientation.NeckFreeFloors

/-!
# The orbit data at all punctures in the chart at a floor germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`𝔠 : GermChart T 𝔉 hv hu M d d'` is a chart at a building which is joined from `v` and `u`, with the choices which are made once. The floors have no nodes, so its orbit data are orbit data for the system of all punctures.

* `GermChart.orb_uses_all`: they use the frames `𝔉`.
* `GermChart.orb_marked`: the coordinates at the punctures are adapted to the markers of `𝔠.e₀`.
* `GermChart.orb_orbit`: the orbits of the building are the ones of the orbit data.
* `GermChart.top_pos`: the building has at least two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface ChartData Building SFT.Orientation Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- Adapted coordinates stay adapted for an equal system. -/
theorem OrbitData.Marked.ofEq {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {W W' : EndSystem X} (e : W' = W) {𝒪' : OrbitData W' J a u} {ray : X.S → E2} (h : 𝒪'.Marked ray) : (𝒪'.ofEq e).Marked ray := by
  subst e; exact h

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

namespace GermChart

variable (𝔠 : GermChart T 𝔉 hv hu M d d')

/-- **The orbit data at all punctures use the frames `𝔉`.** -/
theorem orb_uses_all : (haveI := 𝔠.noNode; 𝔠.𝒪.ofEq (endSystem_free_eq T.i.X)).Uses 𝔉 0 :=
  haveI := 𝔠.noNode
  OrbitData.ofEq_uses (endSystem_free_eq T.i.X) 𝔠.uses

/-- **The coordinates at all punctures are adapted to the markers** of the decoration `e₀`. -/
theorem orb_marked : (haveI := 𝔠.noNode; 𝔠.𝒪.ofEq (endSystem_free_eq T.i.X)).Marked 𝔠.e₀.ray :=
  haveI := 𝔠.noNode
  OrbitData.Marked.ofEq (endSystem_free_eq T.i.X) 𝔠.marked

/-- **The orbits of the building** are the orbits of the orbit data. -/
theorem orb_orbit (y : (endSystem δ T.i.X.hB).Γ) : T.i.X.B.orbit y.1 = some ((haveI := 𝔠.noNode; 𝔠.𝒪.ofEq (endSystem_free_eq T.i.X)).at_ y) :=
  orbit_at 𝔠.level 𝔉 _ y

/-- The building has at least two floors. -/
theorem top_pos (𝔠 : GermChart T 𝔉 hv hu M d d') : 0 < T.i.X.B.top := 𝔠.top ▸ one_pos

end GermChart

end SFT
