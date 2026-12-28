import SFT.Invariance.UnionPathStart
import SFT.Invariance.FacePathGerm

/-!
# The germ of the variations at the objects of the path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3 and §13.5.

`F` is a system of compatible charts at a building with one floor and at parts of it, and `g` is the germ of its variations. For a smooth variation `u₀` the variations `u ↦ g(u₀ + u)` are a germ at the object `g(u₀)`, with the parts `g_k(u₀ + u)`.

* `UnionSetup.partShift`: this germ, compatible with the section.
* `UnionSetup.pathLvl`, `UnionSetup.pathLvlb`: the objects of the path are smooth; they are objects on the level 1.
* **`UnionSetup.PathSections.related`**: at every time `q` the linearizations of `f + S_q` and of `f + S_{k,q}` are related along this germ.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15 StrongRetr

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒦 : Type}

namespace UnionSetup

section Shift

variable {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U)

include G in
/-- The tangent vectors along `u ↦ g(u₀ + u)` are reduced: there are no interfaces. -/
theorem reduced_shift {u₀ : F.X.Var 0} (v : F.X.Var 0) (k : ℕ) (W : ScBanach) (T' : ScIso F.X.Sp ((ScBanach.const (Fin k → ℝ)).prod W))
    (hT' : {p : F.X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} = T' 0 ⁻¹' quadrant k W 0) (z : F.X.Sp 0) : scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 v ∈ minimalSubspaceWith T' z := by
  have h0 : IsEmpty (Fin F.B.top) := by rw [F.top]; infer_instance
  exact mem_minimalSubspaceWith_of_neg_mem T' hT' (fun m => h0.elim m) (fun m => h0.elim m) z

variable {u₀ : F.X.Var 0} (hu : u₀ ∈ U) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : 𝒦 → a.S.A.X.PObj.Level 1} (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
include hu hx hxb

/-- For `u = 0` the restrictions are vectors over the parts. -/
theorem n_fib_shift (k : 𝒦) (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x'}) : ∃ w' : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (xb' k)}, (((F.germ G).cb k) w'.1).2 = (F.germ G).n k u₀ ((F.germ G).c w.1).2 := by
  obtain ⟨hp, f, hf⟩ := restrictsToPart_germ G k hu
  obtain ⟨w', h1, -⟩ := hf ⟨w.1, (show a.S.A.P w.1 = _ from w.2).trans hx⟩
  exact ⟨⟨w'.1, (show a.S.A.P w'.1 = _ from w'.2).trans (hxb k).symm⟩, h1⟩

omit hxb in
/-- The restrictions to the parts are together injective. -/
theorem inj_shift (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x'}) (hb : ∀ k, (F.germ G).n k u₀ ((F.germ G).c w.1).2 = 0) : w = 0 := by
  have key : ∀ y, y = (F.germ G).pt u₀ → ∀ w : a.S.A.P ⁻¹' {y}, (∀ k, (F.germ G).n k u₀ ((F.germ G).c w.1).2 = 0) → w = 0 := by
    rintro _ rfl w hb
    exact eq_zero_of_coveringParts (𝔤 := F.germ G) (Tb := F.Tb) (y' := fun k => (F.germ G).ptb k u₀) (pt_mem G hu) w (fun z => Exists.elim (F.exists_mem_partSet z) fun k h => ⟨k, _, h, restrictsToPart_germ G k hu⟩) (fun k => ((F.germ G).cb k).φ.symm_mapsTo ((F.germ G).maps_gb k hu)) hb
  exact key _ hx w hb

/-- **The germ of the variations at `x' = g(u₀)`, compatible with the section.** -/
def partShift (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (h₀ : u₀ ∈ F.X.Var.smooth) : PartGerm a.S.A a.F x' xb' fun _ : Empty => ScBanach.const ℝ :=
  (F.germ G).partShift hu h₀ hx hxb (fun v k W T' hT' => reduced_shift G v k W T' hT' _) (n_fib_shift G hu hx hxb) (fun k _ hv => germ_n_f G ha hF k hv) (fun w hb _ => inj_shift G hu hx w hb)

end Shift

/-! ## The objects of the path -/

section Path

variable {F : UnionSetup a x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U)

theorem pathPt_mem_smooth (q : Fin 1 → ℝ) : pathPt G γ q ∈ a.S.A.X.PObj.smoothSet := by
  have h1 := (F.germ G).maps_g (γ.u_mem (q 0))
  refine (a.S.A.X.PObj.mem_smoothSet_iff F.T.chart.isChart (F.T.chart.φ.symm_mapsTo h1)).2 ?_
  have h2 : F.T.chart.φ (F.T.chart.φ.symm (F.X.var (γ.u (q 0)))) = F.X.var (γ.u (q 0)) := F.T.chart.φ.apply_symm_apply h1
  change F.T.chart.φ (F.T.chart.φ.symm (F.X.var (γ.u (q 0)))) ∈ F.X.Sp.smooth
  rw [h2]
  exact G.smooth_g.mem_smooth (γ.u_mem (q 0)) (γ.u_smooth F.smooth_center _)

theorem pathPtb_mem_smooth (k : 𝒦) (q : Fin 1 → ℝ) : pathPtb G γ k q ∈ a.S.A.X.PObj.smoothSet := by
  have h1 := (F.germ G).maps_gb k (γ.u_mem (q 0))
  refine (a.S.A.X.PObj.mem_smoothSet_iff (F.Tb k).chart.isChart ((F.Tb k).chart.φ.symm_mapsTo h1)).2 ?_
  have h2 : (F.Tb k).chart.φ ((F.Tb k).chart.φ.symm (F.gb k (γ.u (q 0)))) = F.gb k (γ.u (q 0)) := (F.Tb k).chart.φ.apply_symm_apply h1
  change (F.Tb k).chart.φ ((F.Tb k).chart.φ.symm (F.gb k (γ.u (q 0)))) ∈ (F.Xb k).Sp.smooth
  rw [h2]
  exact (G.smooth_gb k).mem_smooth (γ.u_mem (q 0)) (γ.u_smooth F.smooth_center _)

/-- The objects of the path, on the level 1. -/
def pathLvl (q : Fin 1 → ℝ) : a.S.A.X.PObj.Level 1 := ⟨pathPt G γ q, smoothSet_subset_levelSet 1 (pathPt_mem_smooth G γ q)⟩

/-- The parts of the objects of the path, on the level 1. -/
def pathLvlb (k : 𝒦) (q : Fin 1 → ℝ) : a.S.A.X.PObj.Level 1 := ⟨pathPtb G γ k q, smoothSet_subset_levelSet 1 (pathPtb_mem_smooth G γ k q)⟩

end Path

/-! ## The linearizations along the path -/

variable {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} {G : F.GermDom U} {γ : F.X.OpenPath U} {Φ : F.Forms U}
variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]
variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F)

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
/-- **The linearizations along the path are related** along the germ at the object of the path. -/
theorem PathSections.related (s : PathSections G γ Φ) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt (γ.u (q 0))) {xb' : Fin 3 → a.S.A.X.PObj.Level 1} (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k (γ.u (q 0)))
    (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) ∈ a.S.A.X.PObj.smoothSet)
    (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S q)) (a.S.A.X.PObj.levelVal 1 x')) (hzb : ∀ k, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) q)) (a.S.A.X.PObj.levelVal 1 (xb' k)))
    {L : a.S.A.X.PObj.tangentFiber x' →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x'}} {Lb : ∀ k, a.S.A.X.PObj.tangentFiber (xb' k) →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (xb' k)}}
    (hL : Polyfold.SBLocalization.Reads ((partShift G (γ.u_mem (q 0)) hx hxb ha hf.isScSmooth.1 (γ.u_smooth F.smooth_center _)).point hys) L (((partShift G (γ.u_mem (q 0)) hx hxb ha hf.isScSmooth.1 (γ.u_smooth F.smooth_center _)).point hys).stabT hf (s.hS.pullbackSlice q) hz))
    (hLb : ∀ k, Polyfold.SBLocalization.Reads ((partShift G (γ.u_mem (q 0)) hx hxb ha hf.isScSmooth.1 (γ.u_smooth F.smooth_center _)).pointb hyb k) (Lb k) (((partShift G (γ.u_mem (q 0)) hx hxb ha hf.isScSmooth.1 (γ.u_smooth F.smooth_center _)).pointb hyb k).stabT hf ((s.hSb k).pullbackSlice q) (hzb k))) :
    (partShift G (γ.u_mem (q 0)) hx hxb ha hf.isScSmooth.1 (γ.u_smooth F.smooth_center _)).toVarGerm.Related L Lb := by
  refine PartGerm.related_of_res _ hys hyb hL hLb fun v k => ?_
  refine PartGerm.res_stabT _ hys hyb hf (s.hS.pullbackSlice q) hz (fun k => (s.hSb k).pullbackSlice q) hzb ?_ v k
  have h1 : Tendsto (fun u : F.X.Var 0 => γ.u (q 0) + u) (𝓝 0) (𝓝 (γ.u (q 0))) := by
    have h2 : Continuous fun u : F.X.Var 0 => γ.u (q 0) + u := continuous_const.add continuous_id
    have h3 := h2.tendsto 0
    rwa [add_zero] at h3
  exact h1.eventually (s.res_prin ha hf.isScSmooth.1 hq)

end UnionSetup

end SFT
