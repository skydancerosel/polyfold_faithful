import SFT.Invariance.UnionPathSections

/-!
# The linearizations at the start of the path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* `PartGerm.related_of_res`: operators whose representations in the charts restrict to each other are related along the germ.
* `ChartTriv.stabT_eq_of_formSection`, **`UnionSetup.PathSections.stabT_b_zero`**: at `q = 0` the linearization of `∂̄_J̃ + S_{k,q}` at the part `k` is the given operator.
* **`UnionSetup.PathSections.stabT_zero`**: the same at the building, if the given operators restrict to each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold StrongRetr

universe u

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1}

/-! ## 1. Related operators -/

section Abstract

open Linearization15

/-- **Operators whose representations in the charts restrict to each other are related along the germ.** -/
theorem _root_.Polyfold.SBLocalization.PartGerm.related_of_res {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet)
    (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}}
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : Polyfold.SBLocalization.Reads (𝔤.point hx) L S) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Polyfold.SBLocalization.Reads (𝔤.pointb hxb b) (Lb b) (Sb b)) (h : ∀ v b, 𝔤.res hx hxb b (S (𝔤.dg hx v)) = Sb b (𝔤.dgb hxb b v)) :
    𝔤.toVarGerm.Related L Lb := fun v α hα b β hβ =>
  (congrArg (𝔤.n b 0) (hS α (𝔤.dg hx v) hα.symm).symm).trans ((congrArg Subtype.val (h v b)).trans (hSb b β (𝔤.dgb hxb b v) hβ.symm))

/-- **If the linearizations at the parts are given operators, then so is the linearization at the object**, for operators which restrict to each other, if all tangent vectors are derivatives of variations. -/
theorem _root_.Polyfold.SBLocalization.PartGerm.stabT_eq_of_parts {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} [IsEmpty Y] {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet)
    (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hf : A.B.IsScFredholmSection f) {S : A.Obj → A.W} (hS : A.B.IsScPlusSection S) (hz : IsZeroAt A.P (sectionAdd A.P f S) (A.X.PObj.levelVal 1 x)) {Sb : B → A.Obj → A.W} (hSb : ∀ b, A.B.IsScPlusSection (Sb b))
    (hzb : ∀ b, IsZeroAt A.P (sectionAdd A.P f (Sb b)) (A.X.PObj.levelVal 1 (xb b))) (hn : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, 𝔤.n b u (𝔤.c.principal S (𝔤.g u)) = (𝔤.cb b).principal (Sb b) (𝔤.gb b u)) (honto : Surjective (𝔤.dg hx))
    {S₁ : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} {Sb₁ : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hr : ∀ v b, 𝔤.res hx hxb b (S₁ (𝔤.dg hx v)) = Sb₁ b (𝔤.dgb hxb b v)) (hb : ∀ b, (𝔤.pointb hxb b).stabT hf (hSb b) (hzb b) = Sb₁ b) :
    (𝔤.point hx).stabT hf hS hz = S₁ := by
  refine ContinuousLinearMap.ext fun t => ?_
  obtain ⟨v, rfl⟩ := honto t
  refine sub_eq_zero.1 (𝔤.res_val_injective hx hxb _ (funext fun b => ?_) (funext fun y => isEmptyElim y))
  refine (map_sub (𝔤.res hx hxb b) _ _).trans (sub_eq_zero.2 ?_)
  rw [𝔤.res_stabT hx hxb hf hS hz hSb hzb hn v b, hr v b, hb b]

end Abstract

namespace ChartTriv

variable {x : a.S.A.X.PObj.Level 1} {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) {Pr : RN T.i.X.N → Cx (RN T.i.X.N) →L[ℝ] Cx (RN T.i.X.N)} (hP : IsCxProj J.Jtilde T.i.X.L.emb Pr)

/-- The projection onto the fibre is the identity on the vectors over the point. -/
theorem proj_of_mem_K (hy : a.S.A.X.PObj.levelVal 1 x ∈ T.chart.φ.source) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (k : ↥(chartPtOf T.chart T.isChart_chart hy hys).K) : T.proj hP (T.chart.φ (a.S.A.X.PObj.levelVal 1 x)) k.1 = k.1 := by
  obtain ⟨w, hw⟩ := exists_fiberLin_of_mem (chartPtOf T.chart T.isChart_chart hy hys) k
  have h1 := T.chart_snd_mem (T.chart_source.subset hy) w
  have h2 : (show T.i.X.Fm 0 from (T.chart w.1).2) = k.1 := hw
  rw [h2] at h1
  exact T.proj_of_mem hP (T.pt _).2 h1

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
/-- **The linearization of `f + S`** for such a section `S`: it is the operator which is the derivative of `f - N` along a map `g` whose derivative is onto. -/
theorem stabT_eq_of_formSection (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F) (hy : a.S.A.X.PObj.levelVal 1 x ∈ T.chart.φ.source) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U)
    {g : V 0 → T.i.X.Sp 0} (hg : IsScSmooth (E := V) (F := T.i.X.Sp) U g) (hgO : MapsTo g U T.chart.φ.model.O) (hg0 : g 0 = T.chart.φ (a.S.A.X.PObj.levelVal 1 x)) {N : V 0 → T.i.X.Fm 0} (hN : IsScSmooth (E := V) (F := T.i.X.Fm) U fun u => T.prin a.F (g u) - N u)
    {S : a.S.A.Obj → a.S.A.W} (hS : a.S.A.B.IsScPlusSection S) (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S) (a.S.A.X.PObj.levelVal 1 x)) (hSN : ∀ᶠ u in 𝓝 (0 : V 0), T.prin S (g u) = -(T.proj hP (g u) (T.prin a.F (g 0) + (N u - N 0))))
    {S₁ : ↥(chartPtOf T.chart T.isChart_chart hy hys).T →L[ℝ] ↥(chartPtOf T.chart T.isChart_chart hy hys).K} (hs : ∀ t : ↥(chartPtOf T.chart T.isChart_chart hy hys).T, ∃ v, scDeriv (E := V) (F := T.i.X.Sp) U g 0 v = t.1)
    (h1 : ∀ v (hv : scDeriv (E := V) (F := T.i.X.Sp) U g 0 v ∈ (chartPtOf T.chart T.isChart_chart hy hys).T), scDeriv (E := V) (F := T.i.X.Fm) U (fun u => T.prin a.F (g u) - N u) 0 v = (show T.i.X.Fm 0 from (S₁ ⟨_, hv⟩).1)) :
    (chartPtOf T.chart T.isChart_chart hy hys).stabT hf hS hz = S₁ := by
  refine ContinuousLinearMap.ext fun t => ?_
  obtain ⟨t, ht⟩ := t
  obtain ⟨v, hv⟩ := hs ⟨t, ht⟩
  obtain rfl : _ = t := hv
  have h2 := T.stabT_formSection hP ha hf hy hys hU h0 hg hgO hg0 hN hS hz hSN v ht ((congrArg (T.proj hP (g 0)) (h1 v ht)).trans ((congrArg (fun w => T.proj hP w (show T.i.X.Fm 0 from (S₁ ⟨_, ht⟩).1)) hg0).trans ((T.proj_of_mem_K hP hy hys (S₁ ⟨_, ht⟩)).trans (h1 v ht).symm)))
  exact Subtype.ext (h2.trans (h1 v ht))

end ChartTriv

namespace UnionSetup

variable {x : a.S.A.X.PObj.Level 1} {F : UnionSetup a x (Fin 3)} {U : Set (F.X.Var 0)} {G : F.GermDom U} {γ : F.X.OpenPath U} {Φ : F.Forms U}
variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]
variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F) (hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet)

/-! ## 2. The linearizations at the start of the path -/

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
include ha in
/-- **At the start of the path the linearization at the part is the given operator.** -/
theorem PathSections.stabT_b_zero (s : PathSections G γ Φ) {k : Fin 3} {Sb : ↥(F.cptb hyb k).T →L[ℝ] ↥(F.cptb hyb k).K} (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) 0)) (a.S.A.X.PObj.levelVal 1 (F.xb k)))
    (h1 : IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U (fun u => (F.Tb k).prin a.F (F.gb k u) - (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k u))))
    (h2 : ∀ v (hv : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 v ∈ (F.cptb hyb k).T), scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U (fun u => (F.Tb k).prin a.F (F.gb k u) - (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k u))) 0 v = (show (F.Xb k).Fm 0 from (Sb ⟨_, hv⟩).1)) :
    (F.cptb hyb k).stabT hf ((s.hSb k).pullbackSlice 0) hz = Sb := by
  have h0 : γ.u ((0 : Fin 1 → ℝ) 0) = 0 := γ.u_zero le_rfl
  have h3 := s.eventually_prin_b k (q := 0) ⟨le_rfl, zero_le_one⟩
  simp only [preb, h0] at h3
  exact (F.Tb k).stabT_eq_of_formSection (F.isCxProj_b k) ha hf _ (hyb k) G.isOpen G.zero_mem (G.smooth_gb k) ((F.germ G).maps_gb k) ((F.germ G).gb_zero k) (N := fun u => (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k u))) h1 ((s.hSb k).pullbackSlice 0) hz h3 (fun t => (dgb_surjective_union G ha hf.isScSmooth.1 (hyb := hyb) k t).imp fun v hv => congrArg Subtype.val hv) h2

set_option maxHeartbeats 1600000 in
-- the charts are those of the trivializations
include ha in
/-- **At the start of the path the linearization at the building is the given operator**, if this holds at the parts and the operators restrict to each other. -/
theorem PathSections.stabT_zero (s : PathSections G γ Φ) {S : ↥((partGerm G ha hf.isScSmooth.1).point hys).T →L[ℝ] ↥((partGerm G ha hf.isScSmooth.1).point hys).K} {Sb : ∀ k, ↥((partGerm G ha hf.isScSmooth.1).pointb hyb k).T →L[ℝ] ↥((partGerm G ha hf.isScSmooth.1).pointb hyb k).K}
    (hr : ∀ v k, (partGerm G ha hf.isScSmooth.1).res hys hyb k (S ((partGerm G ha hf.isScSmooth.1).dg hys v)) = Sb k ((partGerm G ha hf.isScSmooth.1).dgb hyb k v))
    (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice s.S 0)) (a.S.A.X.PObj.levelVal 1 x)) (hzb : ∀ k, IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice (s.Sb k) 0)) (a.S.A.X.PObj.levelVal 1 (F.xb k)))
    (hb : ∀ k, ((partGerm G ha hf.isScSmooth.1).pointb hyb k).stabT hf ((s.hSb k).pullbackSlice 0) (hzb k) = Sb k) : ((partGerm G ha hf.isScSmooth.1).point hys).stabT hf (s.hS.pullbackSlice 0) hz = S := by
  have h0 : γ.u ((0 : Fin 1 → ℝ) 0) = 0 := γ.u_zero le_rfl
  have h3 := s.res_prin ha hf.isScSmooth.1 (q := 0) ⟨le_rfl, zero_le_one⟩
  rw [h0] at h3
  exact (partGerm G ha hf.isScSmooth.1).stabT_eq_of_parts hys hyb hf (s.hS.pullbackSlice 0) hz (fun k => (s.hSb k).pullbackSlice 0) hzb h3 (dg_surjective_union G ha hf.isScSmooth.1) hr hb

end UnionSetup

end SFT
