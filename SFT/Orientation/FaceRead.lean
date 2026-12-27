import SFT.Orientation.FaceStab
import SFT.Orientation.PathIndep
import SFT.Orientation.BuildingStab

/-!
# The readings of the orientations at the objects near a building

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 6.2.1, Proposition 6.6.3 and Lemma 6.6.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

Let `y` be a smooth object near the centre of a chart, with the parameter `kcen + v`. The operator `D(f̂ - s_v)(v)` of the filled section minus the sc⁺-section through its value at `v` reads the orientations of `(∂̄_J̃, y)`. Along a path `γ` of such objects the linearizations of `∂̄_J̃ + S_q` at `γ(q)`, with the sections `S_q` through the values
of the filled section, correspond to these operators, and so do the stabilizations.

* `ChartTriv.FaceReads`: the reading of the orientations at `y`, with the data of a filler. `ChartTriv.faceReads_dShift`: the operator `D(f̂ - s_v)(v)` gives one.
* **`ChartTriv.IsFaceSec.fibre_stabT`**: the linearization of `∂̄_J̃ + S` at `y`.
* **`ChartTriv.exists_facePathData`**: the data along a path.
* `ChartTriv.totAt`, **`ChartTriv.totAt_good`**, **`ChartTriv.read_totAt`**: the stabilizations `(A φ_q, π Dg_q)` and their readings. `continuous_totAt_c`, `totAt_π`: the dependence on `q`.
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

section Abstract

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {x : X}

/-- **The orientation read by `(a, b)` at an operator of `Lin (f, x)`** which corresponds exactly to `T`. -/
theorem Reads.conjOr_toChartOr {f : X → Y} {hf : B.IsScFredholmSection f} {c : StrongBundleChart PX P} {hc : B.IsChart c} {hx : x ∈ c.φ.source} {hs : x ∈ PX.smoothSet} {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
    {a : ↥(chartPtOf c hc hx hs).T ≃L[ℝ] E₀} {b : ↥(chartPtOf c hc hx hs).K ≃L[ℝ] F₀} {T : FredholmOp E₀ F₀} (hR : Reads (chartPtOf c hc hx hs) hf a b T) (hsec : B.HasScPlusSectionsThrough) {L : FredholmOp ↥(chartPtOf c hc hx hs).T ↥(chartPtOf c hc hx hs).K} (hL : L.1 ∈ (chartPtOf c hc hx hs).linSet f)
    (e : ∀ v, T.1 (a v) = b (L.1 v)) (o : Orientation.Or T) : conjOr a b e (show Orientation.Or L from (chartPtOf c hc hx hs).orEquivRay hf hL (toChartOr hf hs c hc hx (hR.toOrx hs hsec o))) = o := by
  have h1 : hR.toOrx hs hsec o = (chartPtOf c hc hx hs).orTransfer (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hs) hf hs (toChartOr hf hs c hc hx (hR.toOrx hs hsec o)) := by
    have h2 := ChartPoint.orTransfer_trans (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hs) (chartPtOf c hc hx hs) (chartPtOf (orChart B x) (isChart_orChart x) (mem_orChart x) hs) hf hs
    rw [ChartPoint.orTransfer_self] at h2
    exact (congrArg (fun g => g (hR.toOrx hs hsec o)) h2).symm
  have h3 := (hR.toOrx_eq_iff hs hsec o _ hL).1 h1
  exact (glue_eq_conjOr _ e _).symm.trans h3

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')

/-! ## 1. The operators at one point -/

section Point

variable {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N) {v : (KSrc T.i.X 𝒜 h) 1} (hv : projK (C.inv (T.pt y).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v)

include hv in
/-- The parameter of `y` in the coordinates centred at the centre of the chart. -/
theorem faceData_z : (faceData Fch hV hy hys hyN).z = v := by
  refine (KSrc T.i.X 𝒜 h).toBase_injective 1 ?_
  rw [FaceData.toBase_z]
  change projK (C.inv (T.pt y).1) - kcen T.i.X 𝒜 h = _
  rw [hv, add_sub_cancel_left]

include hv in
theorem dShift_eq (f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) :
    scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z = dShift f Fch.r Fch.𝓜 v := by
  change scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) _ (fun u => f (kcen T.i.X 𝒜 h + u) - Fch.𝓜.shiftSec Fch.r (kcen T.i.X 𝒜 h) (f (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV hy hys hyN).z)) u) (faceData Fch hV hy hys hyN).z = _
  rw [faceData_z Fch hV hy hys hyN hv]
  rfl

/-- **`(b, a)` reads the orientations of `(∂̄_J̃, y)` at the restriction of the operator `A`**, where `d` are the data of the filler for `A` with the projections of the retract at `y`. -/
def FaceReads (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hA : A.IsFredholm) (d : FillData A)
    (hp : d.p = (faceData Fch hV hy hys hyN).param.dr) (hq : d.q = (faceData Fch hV hy hys hyN).param.dq) : Prop :=
  Reads (T.centrePt hy hys) hF.2 ((faceData Fch hV hy hys hyN).param.tan.trans ((faceData Fch hV hy hys hyN).param.domEq d hp)) ((faceData Fch hV hy hys hyN).param.fibre.trans ((faceData Fch hV hy hys hyN).param.codEq d hq)) (d.resOp hA)

variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W)

include hf hW in
theorem smooth_filled : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) Fch.r.U f :=
  hf.smooth.of_subset Fch.r.isScDomain fun q hq => by
    obtain ⟨-, G, -, e⟩ := Fch.r.relOpen
    exact ⟨hW (Fch.dom_sub hq), (e.subset hq).2⟩

include hf hW in
/-- The section through the value of the filled section at a smooth parameter is an sc⁺-section. -/
theorem isScPlus_face : IsScPlus (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U (Fch.𝓜.shiftSec Fch.r (faceData Fch hV hy hys hyN).c (f ((faceData Fch hV hy hys hyN).c + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV hy hys hyN).z))) :=
  Fch.𝓜.isScPlus_shiftSec Fch.r kcen_mem_smooth kcen_add_mem Fch.hrO ((smooth_filled Fch hf hW).mem_smooth (by rw [FaceData.add_z]; exact Fch.r.retract_subset (faceData Fch hV hy hys hyN).P_mem) (by rw [FaceData.add_z]; exact (faceData Fch hV hy hys hyN).P_smooth))

include ha hf hW hv in
theorem faceReads_dShift (hA : (dShift f Fch.r Fch.𝓜 v).IsFredholm) (d : FillData (dShift f Fch.r Fch.𝓜 v)) (hp : d.p = (faceData Fch hV hy hys hyN).param.dr) (hq : d.q = (faceData Fch hV hy hys hyN).param.dq) : FaceReads Fch hV hy hys hyN hF hA d hp hq := by
  have key : ∀ A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0, scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z = A →
      ∀ (hA : A.IsFredholm) (d : FillData A) (hp : d.p = (faceData Fch hV hy hys hyN).param.dr) (hq : d.q = (faceData Fch hV hy hys hyN).param.dq), FaceReads Fch hV hy hys hyN hF hA d hp hq := by
    rintro _ rfl hA d hp hq
    exact reads_face Fch hV hy hys hyN ha hF hf hW (isScPlus_face Fch hV hy hys hyN hf hW) hA d hp hq
  exact key _ (dShift_eq Fch hV hy hys hyN hv f) hA d hp hq

/-- The section `S` is `-B(w) Γ(u) f̂(P)` near `y`. -/
def IsFaceSec (S : a.S.A.Obj → a.S.A.W) (f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (y : a.S.A.Obj) : Prop :=
  ∀ᶠ y' in 𝓝 y, y' ∈ T.chart.φ.source ∧ T.chart.principal S (T.chart.φ y') = -(Fc.B (T.chart.φ y') (Fch.𝓜.gam (projK (C.inv (T.chart.φ y'))) (f (projK (C.inv (T.pt y).1)))))

theorem IsFaceSec.eventually {S : a.S.A.Obj → a.S.A.W} {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hS : IsFaceSec Fch S f y) :
    ∀ᶠ u in 𝓝 (faceData Fch hV hy hys hyN).P, u ∈ Fch.r.retract → (faceData Fch hV hy hys hyN).A u ((T.centrePt hy hys).c.principal S ((faceData Fch hV hy hys hyN).g u)) = -Fch.𝓜.gam u (f (faceData Fch hV hy hys hyN).P) := by
  have hP := (faceData Fch hV hy hys hyN).P_mem
  have hgP : C.fwd (inclK (faceData Fch hV hy hys hyN).P) = T.chart.φ y := (faceData Fch hV hy hys hyN).g_P
  have hO : ∀ u ∈ Fch.r.retract, C.fwd (inclK u) ∈ T.chart.φ.model.O := (faceData Fch hV hy hys hyN).maps_g
  have hg : ContinuousOn (fun u => C.fwd (inclK u)) Fch.r.retract :=
    ((Fch.smooth_g.isSc1.isSc0.continuousOn_base).mono Fch.r.retract_subset).congr fun u hu => congrArg (fun q => C.fwd (inclK q)) (Fch.r.apply_eq_self_of_mem_retract hu).symm
  have h1 : ContinuousWithinAt (fun u => T.chart.φ.symm (C.fwd (inclK u))) Fch.r.retract (faceData Fch hV hy hys hyN).P := (T.chart.φ.continuousOn_invFun.comp hg hO) _ hP
  have h2 : T.chart.φ.symm (C.fwd (inclK (faceData Fch hV hy hys hyN).P)) = y := by rw [hgP]; exact T.chart.φ.symm_apply_apply (T.chart_source.symm.subset hy)
  have h3 : Tendsto (fun u => T.chart.φ.symm (C.fwd (inclK u))) (𝓝[Fch.r.retract] (faceData Fch hV hy hys hyN).P) (𝓝 y) := by
    have := h1.tendsto; rwa [h2] at this
  refine eventually_nhdsWithin_iff.1 ((h3.eventually hS).and self_mem_nhdsWithin |>.mono ?_)
  rintro u ⟨⟨-, h4⟩, hu⟩
  rw [T.chart.φ.apply_symm_apply (hO u hu)] at h4
  have h5 := Fch.inv_g u hu
  rw [h5] at h4
  change Fc.A (C.fwd (inclK u)) (T.chart.principal S (C.fwd (inclK u))) = -Fch.𝓜.gam u (f (projK (C.inv (T.pt y).1)))
  rw [h4]
  have h6 : Fch.𝓜.gam u (f (projK (C.inv (T.pt y).1))) ∈ Fch.𝓜.fib ⟨u, Fch.hrO hu⟩ := by
    have h7 := Fch.𝓜.gam_mem (Fch.𝓜.mem_U (Fch.hrO hu)) (f (projK (C.inv (T.pt y).1)))
    have h8 : (⟨Fch.𝓜.base u, Fch.𝓜.base_mem (Fch.𝓜.mem_U (Fch.hrO hu))⟩ : Fch.O) = ⟨u, Fch.hrO hu⟩ := Subtype.ext (Fch.𝓜.base_eq (Fch.hrO hu))
    rw [h8, Fch.𝓜.base_eq (Fch.hrO hu)] at h7
    exact h7
  exact (map_neg _ _).trans (congrArg Neg.neg (Fch.B_mem u hu _ h6).2)

include ha hf hW hV hy hys hyN in
theorem IsFaceSec.isZeroAt {S : a.S.A.Obj → a.S.A.W} (hS : IsFaceSec Fch S f y) (hSs : IsSection a.S.A.P S) (hFs : IsSection a.S.A.P a.F) : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S) y :=
  (faceData Fch hV hy hys hyN).isZeroAt_add hFs (fun _ hu => filled_eq_principal Fch ha hFs hf hW hV hu) hSs ((hS.eventually Fch hV hy hys hyN).self_of_nhds (faceData Fch hV hy hys hyN).P_mem)

include ha hf hW hv in
/-- **The linearization of `∂̄_J̃ + S` at `y` corresponds to the operator `D(f̂ - s_y)(v)`.** -/
theorem IsFaceSec.fibre_stabT {S : a.S.A.Obj → a.S.A.W} (hS : IsFaceSec Fch S f y) (hSs : a.S.A.B.IsScPlusSection S) (hz : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F S) y) (q : (KSrc T.i.X 𝒜 h) 0) :
    (faceData Fch hV hy hys hyN).param.A ((KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV hy hys hyN).param.cen) ((T.centrePt hy hys).stabT hF.2 hSs hz ⟨(faceData Fch hV hy hys hyN).param.Dg q, (faceData Fch hV hy hys hyN).param.Dg_mem q⟩ : (T.centrePt hy hys).c.F 0) = dShift f Fch.r Fch.𝓜 v ((faceData Fch hV hy hys hyN).param.dr q) := by
  have h1 := (faceData Fch hV hy hys hyN).fibre_stabT hF.2 (smooth_filled Fch hf hW) (fun _ hu => filled_eq_principal Fch ha hF.1.1.1 hf hW hV hu) (isScPlus_face Fch hV hy hys hyN hf hW) hSs (hS.eventually Fch hV hy hys hyN) hz q
  exact h1.trans (congrArg (fun A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 => A ((faceData Fch hV hy hys hyN).param.dr q)) (dShift_eq Fch hV hy hys hyN hv f))

end Point

/-! ## 2. The stabilizations along a path -/

section Path

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]

variable {γ : (Fin 1 → ℝ) → a.S.A.Obj} {v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1} (hγV : ∀ q, γ q ∈ T.V) (hγN : ∀ q, (T.pt (γ q)).1 ∈ Fch.N) (hγs : ∀ q, γ q ∈ a.S.A.X.PObj.smoothSet)
  (hv : ∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q))

include hγN hv in
theorem path_mem_U (q : Fin 1 → ℝ) : kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q) ∈ Fch.r.retract := by rw [← hv]; exact (Fch.g_inv _ ⟨(T.pt (γ q)).2, hγN q⟩).1

variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W)

include hγV in
theorem path_source (q : Fin 1 → ℝ) : γ q ∈ T.chart.φ.source := T.chart_source.symm.subset (hγV q)

include ha hf hW hγN hV hv hγs in
/-- **The data along the path `γ`** with the sections `S_q` through the values of the filled section. -/
theorem exists_facePathData (hX : a.S.A.X.PObj.IsTame) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ)
    (hvs : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) :
    ∃ D : PathData hft.toIsScFredholmSection T.chart T.isChart_chart γ (path_source hγV), ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, IsFaceSec Fch (Polyfold.pullbackSlice D.S q) f (γ q) := by
  have hγc : Continuous γ := continuousOn_univ.1 hγ.continuousOn
  have hU := isScDomain_univ (rnSc 1)
  have he : IsScSmooth (E := rnSc 1) (F := (mapBundle 𝒜 h).sp 2 le_rfl) univ fun q => f (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q)) :=
    IsScSmooth.comp hU Fch.r.isScDomain (smooth_filled Fch hf hW) ((isScSmooth_const_of_mem_smooth hU kcen_mem_smooth).add hU hvs) fun q _ => Fch.r.retract_subset (path_mem_U Fch hγN hv q)
  obtain ⟨S, hS, hp⟩ := exists_faceSection Fch hbump hft.isScSmooth.1 hγc hγV hγN he
  have hSq : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsFaceSec Fch (Polyfold.pullbackSlice S q) f (γ q) := by
    obtain ⟨U, hUo, hKU, hUp⟩ := mem_nhdsSet_iff_exists.1 hp
    refine ((hγc.tendsto_nhdsSet (mapsTo_image γ _)).eventually (hUo.mem_nhdsSet.2 hKU)).mono fun q hq => ?_
    filter_upwards [hUo.mem_nhds hq] with y hyU
    have hy := hUp hyU
    refine ⟨hy.1, ?_⟩
    rw [hv q]; exact hy.2 q
  obtain ⟨D, rfl⟩ := exists_pathData_of_section hX hbump hft T.isChart_chart hγ (path_source hγV) hS (hSq.mono fun q hq => hq.isZeroAt Fch hV (hγV q) (hγs q) (hγN q) ha hf hW (hS.1.pullbackSlice q) hft.isScSmooth.1)
  exact ⟨D, fun q hq => hSq.self_of_nhdsSet q hq⟩

section Tot

variable {f' : a.S.A.Obj → a.S.A.W} {hf' : a.S.A.B.IsScFredholmSection f'} (D : PathData hf' T.chart T.isChart_chart γ (path_source hγV)) {m : ℕ} (j : Fin m → Fin D.k)

/-- The stabilization `(A φ_q, π Dg_q)` at the parameter `q` of the path. -/
def totAt {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : T.i.X.Sp 0 →L[ℝ] K) (q : Icc (0 : Fin 1 → ℝ) 1) : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) (Fin m → ℝ) K :=
  (faceData Fch hV (hγV q) (hγs q) (hγN q)).param.totStab (p := T.centrePt (hγV q) (hγs q)) (D.phiSub hγs j q) π

include hv in
/-- `(A φ_q)(μ)` is continuous in `q`. -/
theorem continuous_totAt_c (hγc : Continuous γ) (hvc : Continuous v) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : T.i.X.Sp 0 →L[ℝ] K) (μ : Fin m → ℝ) :
    Continuous fun q => (totAt Fch hV hγV hγN hγs D j π q).c μ := by
  have h1 := (faceData Fch hV (hγV 0) (hγs 0) (hγN 0)).smooth_A.zero.isSc1.isSc0.continuousOn_base
  have h2 : Continuous fun q : Icc (0 : Fin 1 → ℝ) 1 => ((kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q), (show T.i.X.Fm 0 from (D.phiSub hγs j q μ).1)) : (KSrc T.i.X 𝒜 h) 0 × T.i.X.Fm 0) :=
    (continuous_const.add (((KSrc T.i.X 𝒜 h).toBase 1).continuous.comp (hvc.comp continuous_subtype_val))).prodMk (D.continuous_phiSub hγs hγc j μ)
  have h3 := h1.comp_continuous h2 fun q => ⟨Fch.r.retract_subset (path_mem_U Fch hγN hv q), mem_univ _⟩
  refine h3.congr fun q => ?_
  have h4 : kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV (hγV q) (hγs q) (hγN q)).z := by rw [faceData_z Fch hV (hγV q) (hγs q) (hγN q) (hv q)]
  have h5 : Fch.r (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q)) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV (hγV q) (hγs q) (hγN q)).z := (Fch.r.apply_eq_self_of_mem_retract (path_mem_U Fch hγN hv q)).trans h4
  exact congrArg (fun P' => Fc.A (C.fwd (inclK P')) (show T.i.X.Fm 0 from (D.phiSub hγs j q μ).1)) h5

include hv in
theorem totAt_π {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : T.i.X.Sp 0 →L[ℝ] K) (q : Icc (0 : Fin 1 → ℝ) 1) :
    (totAt Fch hV hγV hγN hγs D j π q).π = π.comp (scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (fun u => C.fwd (inclK (kcen T.i.X 𝒜 h + trRetr Fch.r kcen_mem_smooth kcen_add_mem u))) (v q)) := by
  have h1 : (totAt Fch hV hγV hγN hγs D j π q).π = π.comp (scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (fun u => C.fwd (inclK (kcen T.i.X 𝒜 h + trRetr Fch.r kcen_mem_smooth kcen_add_mem u))) (faceData Fch hV (hγV q) (hγs q) (hγN q)).z) := rfl
  rw [h1, faceData_z Fch hV (hγV q) (hγs q) (hγN q) (hv q)]

end Tot

section Read

variable (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (D : PathData hF.2 T.chart T.isChart_chart γ (path_source hγV)) {m : ℕ} (j : Fin m → Fin D.k) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : T.i.X.Sp 0 →L[ℝ] K)
  {q : Icc (0 : Fin 1 → ℝ) 1} (hS : IsFaceSec Fch (Polyfold.pullbackSlice D.S q) f (γ q)) {L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL : L.1 = dShift f Fch.r Fch.𝓜 (v q))

include ha hf hW hv hS hL in
theorem op_dShift (w : (KSrc T.i.X 𝒜 h) 0) :
    (faceData Fch hV (hγV q) (hγs q) (hγN q)).param.A ((KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV (hγV q) (hγs q) (hγN q)).param.cen) ((D.op hγs q).1 ⟨(faceData Fch hV (hγV q) (hγs q) (hγN q)).param.Dg w, (faceData Fch hV (hγV q) (hγs q) (hγN q)).param.Dg_mem w⟩).1 = L.1 ((faceData Fch hV (hγV q) (hγs q) (hγN q)).param.dr w) := by
  exact (hS.fibre_stabT Fch hV (hγV q) (hγs q) (hγN q) (hv q) ha hF hf hW (D.isStab.isScPlusSection q) (D.isStab.zero q) w).trans
    (congrArg (fun A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 => A ((faceData Fch hV (hγV q) (hγs q) (hγN q)).param.dr w)) hL.symm)

variable (d : FillData L.1) (hp : d.p = (faceData Fch hV (hγV q) (hγs q) (hγN q)).param.dr) (hq : d.q = (faceData Fch hV (hγV q) (hγs q) (hγN q)).param.dq)

include ha hf hW hv hS hL d hp hq in
/-- **If `(φ_q, π)` stabilizes the linearization at `γ(q)`, then `(A φ_q, π Dg_q)` stabilizes `D(f̂ - s_v)(v)`.** -/
theorem totAt_good (hg : (D.stabSub hγs j π q).Good (D.op hγs q)) : (totAt Fch hV hγV hγN hγs D j π q).Good L :=
  ((faceData Fch hV (hγV q) (hγs q) (hγN q)).param.totStab_good L.2 d hp hq (D.phiSub hγs j q) π (T := D.op hγs q) (op_dShift Fch hV hγV hγN hγs hv ha hf hW hF D hS hL) hg).2

include ha hf hW hv hS hL in
/-- **The reading by `(A φ_q, π Dg_q)`** of an orientation `o` is the reading by `(φ_q, π)` of the orientation of `(∂̄_J̃, γ(q))` which corresponds to it. -/
theorem read_totAt (hsec : a.S.A.B.HasScPlusSectionsThrough) (hR : FaceReads Fch hV (hγV q) (hγs q) (hγN q) hF L.2 d hp hq) (hg : (D.stabSub hγs j π q).Good (D.op hγs q)) (h' : (totAt Fch hV hγV hγN hγs D j π q).Good L) (o : Orientation.Or L) :
    Stab.read h' o = Stab.read hg (D.orAt hγs q (toChartOr hF.2 (hγs q) T.chart T.isChart_chart (path_source hγV q) (Reads.toOrx hR (hγs q) hsec (d.orn L.2 o)))) := by
  refine (faceData Fch hV (hγV q) (hγs q) (hγN q)).param.read_totStab L.2 d hp hq (D.phiSub hγs j q) π (T := D.op hγs q) (op_dShift Fch hV hγV hγN hγs hv ha hf hW hF D hS hL) hg h' o _ ?_
  exact Reads.conjOr_toChartOr hR hsec (L := D.op hγs q) (IsStabKernels.mem_linSet D.isStab hF.2 (fun q => hγs q) q) _ _

end Read

end Path

end ChartTriv

end SFT
