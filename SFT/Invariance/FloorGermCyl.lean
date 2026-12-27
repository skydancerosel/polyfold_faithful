import SFT.Invariance.FloorGluing
import SFT.Orientation.KeptPoints
import SFT.Orientation.CentredChart
import SFT.Orientation.PointContinuous

/-!
# The trivial cylinders at a germ whose parts are the floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6 and 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 11.1 and 18.4.

Let `x` lie over `join M`, with the floors `v` (below) and `u` (above) which have no component which is a trivial cylinder (`IsFloorGerm`). The trivial cylinders of `join M` are those which are added at the free ends, and at the interface each of them meets a component of `v` or of `u`. So the buildings near `x` with one floor contain no trivial cylinder.

* `ChartTriv.tendsto_pt`, `exists_triv_area_tendsto`: the parameter of an object in a trivialization is continuous at the centre.
* **`IsFloorGerm.cylSeparated_bld`**, **`IsFloorGerm.cylSeparated`**: the trivial cylinders are separated, for the building over `x` and for every chart centred at `x`.
* `IsFloorGerm.exists_triv`: a chart centred at `x` with this property and with the conditions on the domains, the areas and the levels.
* **`IsFloorGerm.eventually_cyl_eq_empty`**: near the centre of such a chart, a chart centred at a glued building with positive gluing parameters has no trivial cylinders.
* `CentreSetup.nonempty_iso_pt`: the building at `y`, compared with its parameter in a chart centred at another object.
* **`IsFloorGerm.eventually_cyl_eq_empty_obj`**: the same for all smooth objects `y` near `x` with one floor and without nodes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

section Triv

variable {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- The parameter of an object is continuous at the centre of the trivialization. -/
theorem ChartTriv.tendsto_pt {x : a.S.A.Obj} (T : ChartTriv a x) : Tendsto (fun y => (T.pt y).1) (𝓝 x) (𝓝 (T.pt x).1) := by
  have h1 : ContinuousAt T.ψ x := T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem)
  exact (continuous_subtype_val.comp continuous_uliftDown).continuousAt.comp h1

variable (a) in
/-- A chart centred at `x` with constant areas of the parts near the centre, and the parameters near `x` tend to the centre. -/
theorem exists_triv_area_tendsto (x : a.S.A.Obj) : ∃ T : ChartTriv a x, (T.pt x).1 = T.i.X.center ∧ T.i.X.AreaNear ∧ Tendsto (fun y => (T.pt y).1) (𝓝 x) (𝓝 T.i.X.center) := by
  obtain ⟨T, h0, hA⟩ := exists_triv_area_at a x
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) h0
  have ht := T.tendsto_pt
  rw [hc] at ht
  exact ⟨T, hc, hA, ht⟩

end Triv

variable {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
  {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G} {bv bu : 𝒥}

namespace IsFloorGerm

/-- **The trivial cylinders of the building over `x` are separated.** -/
theorem cylSeparated_bld (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) : (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.CylSeparated :=
  hg.iso.some.symm.cylSeparated (cylSeparated_join hv hu hg.nv hg.nu M)

/-- **The trivial cylinders at the centre of every chart centred at `x` are separated.** -/
theorem cylSeparated (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (T₀ : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hc : (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T₀.i.X.center) : T₀.i.X.B.CylSeparated := by
  have key : ∀ (p : T₀.i.X.Sp 0) (hp : p ∈ T₀.i.X.O), p = T₀.i.X.center → Nonempty (Building.Iso (bld T₀.i.X.hB) (T₀.i.X.glued p hp)) := by
    rintro p hp rfl
    exact ⟨T₀.i.X.exists_isoCenter.choose⟩
  obtain ⟨f⟩ := key _ (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).2 hc
  obtain ⟨g⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans (buildingClass_bld T T.mem).symm)
  exact (f.trans g).cylSeparated hg.cylSeparated_bld

/-- **A chart centred at `x`** with separated trivial cylinders and with the conditions on the domains, the areas, the parametrizations of the orbits and the levels. -/
theorem exists_triv (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) {bp : orbits H → Q} (hb : IsBase H bp) (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    ∃ T₀ : ChartTriv R (R.S.A.X.PObj.levelVal 1 x), (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T₀.i.X.center ∧ T₀.i.X.B.CylSeparated ∧ (∀ c, IsSplit (T₀.i.X.𝓕.S.G c).𝔡) ∧ T₀.i.X.AreaNear ∧
      (∀ z P, T₀.i.X.B.orbit z = some P → T₀.i.X.L.γ z 0 = bp P) ∧ (∀ m, T₀.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) ∧ (endSystem δ T₀.i.X.hB).IsSmoothCylMap J.Jtilde T₀.i.X.B.a T₀.i.X.B.u := by
  obtain ⟨T₀, -, hc, ⟨ρ, hN⟩, h1, h2, h3, h4⟩ := exists_triv_centre_smooth R hb hx
  exact ⟨T₀, hc, hg.cylSeparated T₀ hc, hN.split, h1, h2, h3, h4⟩

/-- **No trivial cylinders at the glued buildings.** For all `p` near the centre of a chart `X' = T₀.i.X` centred at `x`, with all gluing parameters `r_l ≠ 0`, and every chart `X₁` whose centre is isomorphic to `Ψ'(p)`: the hypothesis `hc` of `eventually_nearFaceCon` and of `CentreSetup.NearFaceCon` holds. -/
theorem eventually_cyl_eq_empty (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (T₀ : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hc : (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T₀.i.X.center) (hA : T₀.i.X.AreaNear) :
    ∀ᶠ p in 𝓝 T₀.i.X.center, (∀ l, p.1.1 l ≠ 0) → ∀ {hp : p ∈ T₀.i.X.O} {X₁ : ChartData δ}, Building.Iso (X₁.glued X₁.center X₁.center_mem) (T₀.i.X.glued p hp) → X₁.floorLev.cyl = ∅ := by
  filter_upwards [hA] with p h1 hr hp X₁ Φ
  exact floorLev_cyl_eq_empty hp (X₁.exists_isoCenter.choose.trans Φ) (hg.cylSeparated T₀ hc) hr (h1 hp)

/-- The building at the centre of `S`, compared with the parameter of `y` in another trivialization. -/
theorem _root_.SFT.CentreSetup.nonempty_iso_pt {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {x₀ y : R.S.A.Obj} {hy : y ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hy) (T₀ : ChartTriv R x₀) (hyV : y ∈ T₀.V) :
    Nonempty (Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T₀.i.X.glued (T₀.pt y).1 (T₀.pt y).2)) := by
  have key : ∀ (p : S.T.i.X.Sp 0) (hp : p ∈ S.T.i.X.O), p = S.T.i.X.center → Nonempty (Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (S.T.i.X.glued p hp)) := by
    rintro p hp rfl
    exact ⟨.refl _⟩
  obtain ⟨f⟩ := key _ (S.T.pt y).2 S.centred
  obtain ⟨g⟩ := buildingClass_eq.1 ((buildingClass_bld S.T S.T.mem).trans (buildingClass_bld T₀ hyV).symm)
  exact ⟨f.trans g⟩

/-- **No trivial cylinders at the objects with one floor near `x`**: this holds for all smooth objects `y` near `x` and all `S : CentreSetup` at `y`. No condition on the gluing parameters is needed, since `y` has one floor. -/
theorem eventually_cyl_eq_empty_obj (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ (hy : y ∈ R.S.A.X.PObj.smoothSet) (S : CentreSetup R 𝔉 bp hy), S.T.i.X.floorLev.cyl = ∅ := by
  obtain ⟨T₀, hc, hA, ht⟩ := exists_triv_area_tendsto R (R.S.A.X.PObj.levelVal 1 x)
  have h1 := ht.eventually (hg.eventually_cyl_eq_empty T₀ hc hA)
  have h2 : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), y ∈ T₀.V := T₀.iso.base.isOpen_source.mem_nhds T₀.mem
  refine (h1.and h2).mono fun y h hy S => ?_
  have h3 : T₀.ψ y ∈ T₀.i.X.unbroken := (mem_floorSet_iff_unbroken T₀ h.2).1 (S.mem_floorSet S.T.mem)
  obtain ⟨f⟩ := S.nonempty_iso_pt T₀ h.2
  exact h.1 h3.1 f

end IsFloorGerm

end SFT
