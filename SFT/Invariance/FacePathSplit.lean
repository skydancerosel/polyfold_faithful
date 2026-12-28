import SFT.Invariance.FacePathCond
import SFT.Invariance.FaceForm
import SFT.Invariance.FibreColumns
import SFT.Invariance.PathReadSub
import SFT.Invariance.StabColumns

/-!
# The maps of the germ along a path, in the charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

For the germ at a point `γ(q)` of the path, `Dg`, `Dg_b`, the restriction of the forms and the values on the trivial cylinders are written between the spaces of the charts at `γ(q)` and at its parts.

* **`FaceSetup.res_opQ`**, `val_opQ`: the linearization with a section of `PathSections` restricts to those of the parts, and its values on the trivial cylinders are the unperturbed ones.
* `coe_dgbQ`, `coe_resQ`, `coe_valQ`, `outQ_apply`: the values of these maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

/-- The point `γ(q)`, on the level `1`. -/
def ptL (q : Fin 1 → ℝ) : a.S.A.X.PObj.Level 1 := ⟨pathPt G γ Λ q, smoothSet_subset_levelSet 1 (pathPt_mem_smooth G Λ γ q)⟩

/-- The part `b` of the point `γ(q)`, on the level `1`. -/
def ptbL (q : Fin 1 → ℝ) (b : 𝒥) : a.S.A.X.PObj.Level 1 := ⟨pathPtb G γ Λ b q, smoothSet_subset_levelSet 1 (pathPtb_mem_smooth G Λ γ b q)⟩

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]

/-- The data at `γ`. -/
abbrev PathD (hf : a.S.A.B.IsScFredholmSection a.F) := PathData hf F.T.chart F.T.isChart_chart (pathPt G γ Λ) fun q => F.T.chart_source.symm.subset (pathPt_mem G γ Λ q)

/-- The data at the part `γ_b`. -/
abbrev PathDb (hf : a.S.A.B.IsScFredholmSection a.F) (b : 𝒥) := PathData hf (F.Tb b).chart (F.Tb b).isChart_chart (pathPtb G γ Λ b) fun q => (F.Tb b).chart_source.symm.subset (pathPtb_mem G γ Λ b q)

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition]
  {G γ Λ} (s : PathSections G γ Λ) (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (h0 : F.CylHol)

variable (G γ) in
/-- The germ at `γ(q)`. -/
def germQ (q : Fin 1 → ℝ) : PartGerm a.S.A a.F (ptL G γ Λ q) (ptbL G γ Λ q) fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι := pathGerm G Λ γ hP ha hf.isScSmooth.1 hΛ q rfl fun _ => rfl

variable (G γ Λ) in
theorem hysQ (q : Fin 1 → ℝ) : a.S.A.X.PObj.levelVal 1 (ptL G γ Λ q) ∈ a.S.A.X.PObj.smoothSet := pathPt_mem_smooth G Λ γ q

variable (G γ Λ) in
theorem hybQ (q : Fin 1 → ℝ) (b : 𝒥) : a.S.A.X.PObj.levelVal 1 (ptbL G γ Λ q b) ∈ a.S.A.X.PObj.smoothSet := pathPtb_mem_smooth G Λ γ b q

variable (G γ Λ) in
/-- The chart point at `γ(q)`. -/
abbrev cpt (q : Fin 1 → ℝ) : ChartPoint a.S.A.B (pathPt G γ Λ q) := chartPtOf F.T.chart F.T.isChart_chart (F.T.chart_source.symm.subset (pathPt_mem G γ Λ q)) (pathPt_mem_smooth G Λ γ q)

variable (G γ Λ) in
/-- The chart point at the part of `γ(q)`. -/
abbrev cptb (q : Fin 1 → ℝ) (b : 𝒥) : ChartPoint a.S.A.B (pathPtb G γ Λ b q) := chartPtOf (F.Tb b).chart (F.Tb b).isChart_chart ((F.Tb b).chart_source.symm.subset (pathPtb_mem G γ Λ b q)) (pathPtb_mem_smooth G Λ γ b q)

/-- `g`, with values in the space of the chart. -/
def gT (F : FaceSetup a x 𝒥) (u : F.X.Var 0) : F.T.chart.φ.model.E 0 := F.X.var u

/-- `g_b`, with values in the space of the chart. -/
def gTb (F : FaceSetup a x 𝒥) (b : 𝒥) (u : F.X.Var 0) : (F.Tb b).chart.φ.model.E 0 := F.gb b u

/-- The restriction, between the spaces of the charts. -/
def resT (F : FaceSetup a x 𝒥) (b : 𝒥) : F.T.chart.F 0 →ₗ[ℝ] (F.Tb b).chart.F 0 := (F.resb b 0 : F.X.Fm 0 →ₗ[ℝ] (F.Xb b).Fm 0)

/-- The values over the cylinders, on the space of the chart. -/
def valT (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) (z : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) : F.T.chart.F 0 →ₗ[ℝ] (valSp ι) 0 := (Λ z : F.X.Fm 0 →ₗ[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

include s hP ha in
theorem eventually_n (D : PathD G γ Λ hf) {Db : ∀ b, PathDb G γ Λ hf b} (hD : D.S = s.S) (hDb : ∀ b, (Db b).S = s.Sb b) (q : Icc (0 : Fin 1 → ℝ) 1) : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), ∀ b,
    F.resT b (F.T.chart.principal (Polyfold.pullbackSlice D.S q) (F.gT (γ.u ((q : Fin 1 → ℝ) 0) + u))) = (F.Tb b).chart.principal (Polyfold.pullbackSlice (Db b).S q) (F.gTb b (γ.u ((q : Fin 1 → ℝ) 0) + u)) := by
  have h1 : Tendsto (fun u : F.X.Var 0 => γ.u ((q : Fin 1 → ℝ) 0) + u) (𝓝 0) (𝓝 (γ.u ((q : Fin 1 → ℝ) 0))) := (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
  filter_upwards [h1.eventually (s.res_principal hP ha hf.isScSmooth.1 q.2)] with u hu b
  rw [hD, hDb b]; exact hu b

include s ha in
theorem eventually_nY (hV : F.VanishCond Λ) (h0 : F.CylHol) (D : PathD G γ Λ hf) (hD : D.S = s.S) (q : Icc (0 : Fin 1 → ℝ) 1) : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), ∀ z,
    valT Λ z (F.T.chart.principal (Polyfold.pullbackSlice D.S q) (F.gT (γ.u ((q : Fin 1 → ℝ) 0) + u))) = 0 := by
  have h1 : Tendsto (fun u : F.X.Var 0 => γ.u ((q : Fin 1 → ℝ) 0) + u) (𝓝 0) (𝓝 (γ.u ((q : Fin 1 → ℝ) 0))) := (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
  filter_upwards [h1.eventually (s.val_principal ha hf.isScSmooth.1 hV h0 q.2)] with u hu z
  rw [hD]; exact hu z

/-! ## 1. The maps of the germ, in the charts -/

section Maps

attribute [local irreducible] ChartTriv.chart

variable (G γ) (q : Fin 1 → ℝ)

theorem point_germQ : (germQ G γ hP ha hf hΛ q).point (hysQ G γ Λ q) = cpt G γ Λ q := by exact rfl

theorem pointb_germQ (b : 𝒥) : (germQ G γ hP ha hf hΛ q).pointb (hybQ G γ Λ q) b = cptb G γ Λ q b := by exact rfl

/-- `Dg`. -/
def dgQ : F.X.Var 0 →L[ℝ] ↥(cpt G γ Λ q).T := (germQ G γ hP ha hf hΛ q).dg (hysQ G γ Λ q)

/-- `Dg_b`. -/
def dgbQ (b : 𝒥) : F.X.Var 0 →L[ℝ] ↥(cptb G γ Λ q b).T := (germQ G γ hP ha hf hΛ q).dgb (hybQ G γ Λ q) b

/-- The restriction of the forms. -/
def resQ (b : 𝒥) : ↥(cpt G γ Λ q).K →L[ℝ] ↥(cptb G γ Λ q b).K := (germQ G γ hP ha hf hΛ q).res (hysQ G γ Λ q) (hybQ G γ Λ q) b

/-- The values over the cylinders. -/
def valQ (z : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) : ↥(cpt G γ Λ q).K →L[ℝ] (valSp ι) 0 := (germQ G γ hP ha hf hΛ q).val (hysQ G γ Λ q) z

theorem coe_dgQ_raw (w : F.X.Var 0) : (dgQ G γ hP ha hf hΛ q w).1 = scDeriv {u | γ.u (q 0) + u ∈ (F.germ G Λ).U} (fun u => (F.germ G Λ).g (γ.u (q 0) + u)) 0 w := by exact rfl

theorem coe_dgbQ_raw (b : 𝒥) (w : F.X.Var 0) : (dgbQ G γ hP ha hf hΛ q b w).1 = scDeriv {u | γ.u (q 0) + u ∈ (F.germ G Λ).U} (fun u => (F.germ G Λ).gb b (γ.u (q 0) + u)) 0 w := by exact rfl

variable (D : PathD G γ Λ hf) {Db : ∀ b, PathDb G γ Λ hf b}

include s in
/-- **The operator restricts to those of the parts.** -/
theorem res_opQ (hD : D.S = s.S) (hDb : ∀ b, (Db b).S = s.Sb b) (q : Icc (0 : Fin 1 → ℝ) 1) (w : F.X.Var 0) (b : 𝒥) :
    resQ G γ hP ha hf hΛ q b ((D.op (hysQ G γ Λ) q).1 (dgQ G γ hP ha hf hΛ q w)) = ((Db b).op (fun q => hybQ G γ Λ q b) q).1 (dgbQ G γ hP ha hf hΛ q b w) :=
  (germQ G γ hP ha hf hΛ (q : Fin 1 → ℝ)).res_stabT (hysQ G γ Λ q) (hybQ G γ Λ q) hf (D.isStab.isScPlusSection q) (D.isStab.zero q) (fun b => (Db b).isStab.isScPlusSection q) (fun b => (Db b).isStab.zero q) (eventually_n s hP ha hf D hD hDb q) w b

include s in
/-- **The values on the trivial cylinders** are the unperturbed ones. -/
theorem val_opQ (hV : F.VanishCond Λ) (h0 : F.CylHol) (hD : D.S = s.S) (q : Icc (0 : Fin 1 → ℝ) 1) (w : F.X.Var 0) (z) :
    valQ G γ hP ha hf hΛ q z ((D.op (hysQ G γ Λ) q).1 (dgQ G γ hP ha hf hΛ q w)) = (germQ G γ hP ha hf hΛ (q : Fin 1 → ℝ)).dY a.F z w :=
  (germQ G γ hP ha hf hΛ (q : Fin 1 → ℝ)).val_stabT (hysQ G γ Λ q) hf (D.isStab.isScPlusSection q) (D.isStab.zero q) (eventually_nY s ha hf hV h0 D hD q) w z

end Maps

section Values

variable (q : Fin 1 → ℝ)

theorem coe_dgbQ (b : 𝒥) (w : F.X.Var 0) : ((dgbQ G γ hP ha hf hΛ q b w).1 : (F.Xb b).Sp 0) = dpsi G γ b q (dgQ G γ hP ha hf hΛ q w).1 := by
  refine (coe_dgbQ_raw G γ hP ha hf hΛ q b w).trans (Eq.trans ?_ (congrArg (dpsi G γ b q) (coe_dgQ_raw G γ hP ha hf hΛ q w)).symm)
  exact deriv_gb_eq G γ b q w

theorem coe_resQ (b : 𝒥) (k : ↥(cpt G γ Λ q).K) : ((resQ G γ hP ha hf hΛ q b k).1 : (F.Xb b).Fm 0) = F.resb b 0 k.1 := rfl

theorem coe_valQ (z) (k : ↥(cpt G γ Λ q).K) : valQ G γ hP ha hf hΛ q z k = Λ z k.1 := rfl

variable (G γ Λ) in
/-- The linear form `-r`. -/
def outQ : ↥(cpt G γ Λ q).T →L[ℝ] ℝ := ContinuousLinearMap.comp (show F.T.chart.φ.model.E 0 →L[ℝ] ℝ from F.outL) (cpt G γ Λ q).T.subtypeL

theorem outQ_apply (t : ↥(cpt G γ Λ q).T) : outQ G γ Λ q t = F.outL t.1 := rfl

end Values

end FaceSetup

end SFT
