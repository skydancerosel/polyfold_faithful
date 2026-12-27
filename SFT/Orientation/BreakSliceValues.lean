import SFT.Orientation.BreakNeckVelocity
import SFT.Orientation.VariationsFaceTan
import SFT.Orientation.FloorGluingLevels
import SFT.Orientation.PointCross
import SFT.Orientation.GluedLineLimit
import SFT.Orientation.RelatedIso

/-!
# The values of a glued section in the chart centred at the glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2, Lectures 11.1, 11.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `T` be a chart centred at a building with several floors and `y` a building with one floor near the centre, with `r_l ≠ 0`. A direction `w` in the parameters of `T` which changes neither the gluing parameters nor the domain gives a field `Ẇ` on the glued surface, the derivative of the glued maps, and a direction at `y` in the chart centred at `y`.

* **`CentreSetup.exists_curve_fix`**: the line in the direction `w` is the image of a curve in the chart centred at `y`.
* **`CentreSetup.NearFaceCon.value_fix`**: an element of the chart centred at `y` which satisfies the constraints, has the level `0` and is related to the direction at `y` has no variation of the domain, and its values are those of `Ẇ`, at all points of the glued surface off the punctures, also on the necks.
* **`CentreSetup.NearFaceCon.symm_incl_fix`**: the same element before the points on the trivial cylinders are given up.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-! ## 1. The transition near the object -/

private theorem eventually_change_aux {σ : a.S.A.Mor} {y y' w : a.S.A.Obj} (h1 : a.S.A.X.src σ = y) (h2 : a.S.A.X.tgt σ = y') {T : ChartTriv a y} {T' : ChartTriv a w} (hy' : y' ∈ T'.V) {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O}
    {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ y) (T'.ψ y') (ChartTriv.morIso σ h1 h2 T.mem hy') = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) :
    ∀ᶠ φ in 𝓝 σ, (T'.pt (a.S.A.X.tgt φ)).1 = C.f (T.pt (a.S.A.X.src φ)).1 := by
  subst h1 h2
  exact ChartTriv.eventually_change' hy' C h

/-- A curve which agrees near `0` with a curve with constant domain also has a constant domain. -/
theorem _root_.SFT.Orientation.FixCurve.congr {X : ChartData δ} {c c' : ℝ → X.Sp 0} {w : (ZSp δ X.hB X.N) 0} (hc : FixCurve X c w) (h : c' =ᶠ[𝓝 0] c) : FixCurve X c' w where
  mem := by filter_upwards [hc.mem, h] with t h1 h2; rw [h2]; exact h1
  gl := by filter_upwards [hc.gl, h] with t h1 h2; rw [h2, h.self_of_nhds]; exact h1
  r := by filter_upwards [hc.r, h] with t h1 h2; rw [h2, h.self_of_nhds]; exact h1
  v := by filter_upwards [hc.v, h] with t h1 h2; rw [h2, h.self_of_nhds]; exact h1
  der := hc.der.congr_of_eventuallyEq (h.mono fun t ht => by change (c' t).1.2.2 = _; rw [ht])

namespace CentreSetup

variable {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (hI : S.IsIdOf hyT Φ₀)

include hI in
/-- **The map `f` of the transition is the change of the charts** at the objects near `y`. -/
theorem eventually_f_pt : ∀ᶠ z in 𝓝 y, C.f (S.T.pt z).1 = (T.pt z).1 := by
  have h1 := eventually_change_aux (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hyT C hI
  filter_upwards [(a.S.A.X.continuous_unit.tendsto y).eventually h1] with z hz
  rw [a.S.A.X.src_unit, a.S.A.X.tgt_unit] at hz
  exact hz.symm

/-- The parameter of `y` gives `y`. -/
theorem par_faceData : Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 (ChartTriv.faceData Fch hV hyT hy hyN).z) = (T.pt y).1 := by
  change C₁.fwd (inclK (Fch.r (kcen T.i.X 𝒜 h + _))) = _
  have h1 := (ChartTriv.faceData Fch hV hyT hy hyN).add_z
  rw [ChartTriv.faceData_c] at h1
  rw [h1, Fch.r.apply_eq_self_of_mem_retract (ChartTriv.faceData Fch hV hyT hy hyN).P_mem]
  exact (ChartTriv.faceData Fch hV hyT hy hyN).g_P

include hI in
set_option maxHeartbeats 800000 in
/-- **The line in the direction `w` is the image of a curve in the chart centred at `y`**, which is differentiable on the level `1`. -/
theorem exists_curve_fix (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) {w : (KSrc T.i.X 𝒜 h) 0} (hw : w ∈ (KSrc T.i.X 𝒜 h).smooth) :
    ∃ (γ : ℝ → S.T.i.X.Sp 1) (γ' : S.T.i.X.Sp 1), S.T.i.X.Sp.toBase 1 (γ 0) = S.T.i.X.center ∧ HasDerivAt γ γ' 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), S.T.i.X.Sp.toBase 1 (γ t) ∈ S.T.i.X.O) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), C.f (S.T.i.X.Sp.toBase 1 (γ t)) = Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 (ChartTriv.faceData Fch hV hyT hy hyN).z + t • w)) ∧
      S.T.i.X.Sp.toBase 1 γ' = (T.centrePt hyT hy).baseDeriv (S.T.centrePt S.T.mem hy) (scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z w) := by
  set z := (ChartTriv.faceData Fch hV hyT hy hyN).z with hz
  let pT := T.centrePt hyT hy
  let pS := S.T.centrePt S.T.mem hy
  have e0 : Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 z) = (T.pt y).1 := par_faceData Fch hV hyT hyN
  have hzU : (KSrc T.i.X 𝒜 h).toBase 1 z ∈ trU Fch.r := (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU
  have hO : ∀ u ∈ trU Fch.r, Fch.par u ∈ T.chart.φ.model.O := fun u hu => (ChartTriv.faceData Fch hV hyT hy hyN).maps_g _ (Fch.r.apply_mem_retract hu)
  have hc : ContinuousOn Fch.par (trU Fch.r) := Fch.smooth_par.isSc1.isSc0.continuousOn_base
  -- the domain
  obtain ⟨-, G₁, hG₁, e₁⟩ := (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  obtain ⟨-, G₂, hG₂, e₂⟩ := (pT.baseRet pS).relOpen
  have hpos : IsOpen {u : (KSrc T.i.X 𝒜 h) 0 | ∀ l, 0 < u.1.1 l} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const ((continuous_apply l).comp (continuous_fst.comp continuous_fst))
  have hP : IsOpen (trU Fch.r ∩ {u : (KSrc T.i.X 𝒜 h) 0 | ∀ l, 0 < u.1.1 l}) := by
    have e : trU Fch.r ∩ {u : (KSrc T.i.X 𝒜 h) 0 | ∀ l, 0 < u.1.1 l} = G₁ ∩ {u : (KSrc T.i.X 𝒜 h) 0 | ∀ l, 0 < u.1.1 l} := by
      ext u
      constructor
      · rintro ⟨a1, a2⟩
        have a3 : u ∈ G₁ ∩ kquad T.i.X 𝒜 h := e₁ ▸ a1
        exact ⟨a3.1, a2⟩
      · rintro ⟨a1, a2⟩
        have a3 : u ∈ G₁ ∩ kquad T.i.X 𝒜 h := ⟨a1, fun m => (a2 m).le⟩
        exact ⟨by rw [← e₁] at a3; exact a3, a2⟩
    rw [e]; exact hG₁.inter hpos
  let W : Set ((KSrc T.i.X 𝒜 h) 0) := (trU Fch.r ∩ {u : (KSrc T.i.X 𝒜 h) 0 | ∀ l, 0 < u.1.1 l}) ∩ Fch.par ⁻¹' G₂
  have hW : IsOpen W := (hc.mono inter_subset_left).isOpen_inter_preimage hP hG₂
  have hWU : ∀ u ∈ W, Fch.par u ∈ (pT.baseRet pS).U := fun u hu => by
    rw [e₂]; exact ⟨hu.2, r_nonneg (Fch.par_mem hu.1.1)⟩
  have hr' : ∀ u, (Fch.par u).1.1 = u.1.1 := fun u => by
    change (C₁.fwd (inclK (Fch.r (kcen T.i.X 𝒜 h + u)))).1.1 = _
    rw [Fch.eq_kfix]; exact zero_add _
  have hzW : (KSrc T.i.X 𝒜 h).toBase 1 z ∈ W := by
    refine ⟨⟨hzU, fun l => ?_⟩, ?_⟩
    · rw [← hr', e0]; exact lt_of_le_of_ne (r_nonneg (T.pt y).2 l) (hr l).symm
    · have h1 : (T.pt y).1 ∈ (pT.baseRet pS).U := by
        have h2 : pT.c.φ.model.E.toBase 1 pT.z ∈ (pT.baseRet pS).U := pT.z_mem_baseRet pS
        rw [ChartTriv.centrePt_z hyT hy] at h2; exact h2
      rw [e₂] at h1
      change Fch.par _ ∈ G₂
      rw [e0]; exact h1.1
  have hWd := (relOpen_univ' (V := KSrc T.i.X 𝒜 h) hW)
  have hWs : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) W Fch.par := Fch.smooth_par.of_subset hWd.isScDomain fun u hu => hu.1.1
  have hts : IsScSmooth (pT.baseRet pS).U (pT.c.φ.transition pS.c.φ ∘ pT.baseRet pS) := (pT.c.isChart.compatible pS.c.isChart (P := a.S.A.X.PObj)).1.comp_isScSmooth _ (pT.baseRet_retract pS)
  let g : (KSrc T.i.X 𝒜 h) 0 → S.T.i.X.Sp 0 := (pT.c.φ.transition pS.c.φ ∘ pT.baseRet pS) ∘ Fch.par
  have hg : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := S.T.i.X.Sp) W g := IsScSmooth.comp hWd.isScDomain (pT.baseRet pS).isScDomain hts hWs hWU
  -- the values of `g`
  have key : ∀ u ∈ W, ∃ y' ∈ S.T.V, y' = T.chart.φ.symm (Fch.par u) ∧ (T.pt y').1 = Fch.par u ∧ g u = (S.T.pt y').1 := fun u hu => by
    obtain ⟨y', a1, a2, a3⟩ := pT.exists_eq_of_mem_baseRet pS (hWU u hu)
    have a4 : r pT.c.R (Fch.par u) = Fch.par u := r_eq_self pT.c.isRetraction (pT.c.r_image ▸ hO u hu.1.1)
    rw [a4] at a3
    refine ⟨y', S.T.chart_source.subset a2, ?_, a3.symm, ?_⟩
    · rw [a3]; exact (T.chart.φ.symm_apply_apply a1).symm
    · change pT.c.φ.transition pS.c.φ (r pT.c.R (Fch.par u)) = _
      rw [a4, a3, pT.c.φ.transition_apply pS.c.φ a1]; rfl
  obtain ⟨γ, γ', g1, g2, g3, g4⟩ := exists_curve (F := S.T.i.X.Sp) hW hg hzW (ChartTriv.faceData Fch hV hyT hy hyN).z_smooth hw
  have hg0 : g ((KSrc T.i.X 𝒜 h).toBase 1 z) = S.T.i.X.center := by
    obtain ⟨y', -, a2, -, a4⟩ := key _ hzW
    have a5 : y' = y := by rw [a2, e0]; exact T.chart.φ.symm_apply_apply (T.chart_source.symm.subset hyT)
    rw [a4, a5]; exact S.centred
  -- the objects of the curve
  have hl : Tendsto (fun t : ℝ => (KSrc T.i.X 𝒜 h).toBase 1 z + t • w) (𝓝 0) (𝓝 ((KSrc T.i.X 𝒜 h).toBase 1 z)) := by
    have h1 : Continuous fun t : ℝ => (KSrc T.i.X 𝒜 h).toBase 1 z + t • w := continuous_const.add (continuous_id.smul continuous_const)
    have h2 := h1.tendsto 0
    rwa [zero_smul, add_zero] at h2
  have hy' : Tendsto (fun t : ℝ => T.chart.φ.symm (Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 z + t • w))) (𝓝 0) (𝓝 y) := by
    have h1 : ContinuousOn (fun u => T.chart.φ.symm (Fch.par u)) (trU Fch.r ∩ {u : (KSrc T.i.X 𝒜 h) 0 | ∀ l, 0 < u.1.1 l}) := T.chart.φ.continuousOn_invFun.comp (hc.mono inter_subset_left) fun u hu => hO u hu.1
    have h2 := (h1.continuousAt (hP.mem_nhds hzW.1)).tendsto.comp hl
    rw [e0] at h2
    rwa [show T.chart.φ.symm (T.pt y).1 = y from T.chart.φ.symm_apply_apply (T.chart_source.symm.subset hyT)] at h2
  refine ⟨γ, γ', g2.trans hg0, g3, ?_, ?_, g4.trans ?_⟩
  · filter_upwards [g1] with t ht
    obtain ⟨y', -, -, -, a4⟩ := key _ ht.1
    rw [ht.2, a4]; exact (S.T.pt y').2
  · filter_upwards [g1, hy'.eventually (eventually_f_pt hyT C hI)] with t ht h2
    obtain ⟨y', -, a2, a3, a4⟩ := key _ ht.1
    rw [ht.2, a4]
    rw [← a2] at h2
    exact h2.trans a3
  · have h1 := scDeriv_comp_apply hWd.isScDomain (pT.baseRet pS).isScDomain hts.isSc1 hWs.isSc1 hWU (x := z) hzW w
    have h2 : levelMap (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) Fch.par 1 z = pT.z := levelMap_eq_of_toBase_eq ((ChartTriv.centrePt_z hyT hy).trans e0.symm)
    refine h1.trans ((congrArg (fun q : pT.c.φ.model.E 1 => scDeriv (pT.baseRet pS).U (pT.c.φ.transition pS.c.φ ∘ pT.baseRet pS) q (scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) W Fch.par z w)) h2).trans (congrArg (pT.baseDeriv pS) ?_))
    exact congrArg (fun L : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (T.i.X.Sp) 0 => L w) (scDeriv_eq_of_eqOn_relOpen hWd hWs.isSc1 Fch.smooth_par.isSc1 subset_rfl (fun u hu => hu.1.1) (fun u _ => rfl) hzW)

/-! ## 2. The direction at the object -/

variable {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)

include hp in
/-- The derivative of the retraction does not change the derivative of the parametrization. -/
theorem scDeriv_par_dp (w : (KSrc T.i.X 𝒜 h) 0) : scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z (d.p w) = scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z w := by
  have hz := (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU
  have h1 : ∀ u, (ChartTriv.faceData Fch hV hyT hy hyN).param.gr u = Fch.par u := fun u => congrArg (fun q => C₁.fwd (inclK q)) ((ChartTriv.faceData Fch hV hyT hy hyN).add_rc u)
  have h2 := scDeriv_eq_of_eqOn_relOpen (ChartTriv.faceData Fch hV hyT hy hyN).param.relOpen (ChartTriv.faceData Fch hV hyT hy hyN).param.smooth_gr.isSc1 Fch.smooth_par.isSc1 subset_rfl subset_rfl (fun u _ => h1 u) hz
  have h3 : ∀ q, (ChartTriv.faceData Fch hV hyT hy hyN).param.Dg q = scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z q := fun q => congrArg (fun L : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (T.i.X.Sp) 0 => L q) h2
  rw [hp, ← h3, ← h3]
  exact (ChartTriv.faceData Fch hV hyT hy hyN).param.Dg_dr w

/-- **The direction at `y`** in the chart centred at `y`, which corresponds to the parameter `w` in the chart `T`. -/
abbrev sliceDir (w : (KSrc T.i.X 𝒜 h) 0) : S.Src 0 := Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan ⟨d.p w, ⟨w, rfl⟩⟩

theorem Dgc_sliceDir (w : (KSrc T.i.X 𝒜 h) 0) : S.Dgc (sliceDir (S := S) Fch hV hyT hyN d hp w) =
    (T.centrePt hyT hy).baseDeriv (S.T.centrePt S.T.mem hy) (scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z w) := by
  refine (Dgc_tan ((T.centrePt hyT hy).transferT (S.T.centrePt S.T.mem hy) ((faceTan Fch hV hyT hyN d hp).symm ⟨d.p w, ⟨w, rfl⟩⟩))).trans ?_
  exact congrArg ((T.centrePt hyT hy).baseDeriv (S.T.centrePt S.T.mem hy)) ((ChartTriv.spOf_faceTan Fch hV hyT hy hyN d hp ⟨d.p w, ⟨w, rfl⟩⟩).trans (scDeriv_par_dp Fch hV hyT hyN (hy := hy) d hp w))

/-- The direction at `y` depends linearly and continuously on `w`. -/
def sliceDirL : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] S.Src 0 := (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan : rangeS d.p →L[ℝ] S.Src 0) ∘L (d.p.codRestrict (rangeS d.p) fun w => ⟨w, rfl⟩)

theorem sliceDirL_apply (w : (KSrc T.i.X 𝒜 h) 0) : sliceDirL (S := S) Fch hV hyT hyN d hp w = sliceDir Fch hV hyT hyN d hp w := rfl

/-! ## 3. The velocity on the glued surface -/

section Vel

variable {X : ChartData δ}

/-- **`Ẇ` at a point is a continuous linear function of the direction.** -/
theorem exists_gVelL (p : X.Sp 0) {y : X.Srf.S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) : ∃ T : (ZSp δ X.hB X.N) 0 →L[ℝ] ℝ × (Fin X.N → ℝ), ∀ w, T w = gVel X p w (ChartData.pr p y) := by
  let F : X.Srf.S → ((ZSp δ X.hB X.N) 0 →L[ℝ] ℝ × (Fin X.N → ℝ)) := fun y => (cvT X.N).symm.toContinuousLinearMap ∘L derMap X.𝓕.𝔅 X.L p.1.2.2 y
  by_cases h : ∃ x, (gluePar p.1 y.1).at' x ≠ 0 ∧ y.2 ∈ (X.𝓕.𝔅.𝒟 y.1).disk x 1
  · refine ⟨weight X.β ((gluePar p.1 y.1).at' h.choose) ((X.𝓕.𝔅.𝒟 y.1).chart h.choose y.2) • F ⟨y.1, y.2⟩ + (1 - weight X.β ((gluePar p.1 y.1).at' h.choose) ((X.𝓕.𝔅.𝒟 y.1).chart h.choose y.2)) • F ⟨y.1, (X.𝓕.𝔅.𝒟 y.1).trans (gluePar p.1 y.1) h.choose y.2⟩, fun w => ?_⟩
    rw [gVel_pr w hy, preVec, dif_pos h]; rfl
  · refine ⟨F y, fun w => ?_⟩
    rw [gVel_pr w hy, preVec, dif_neg h]; rfl

end Vel

/-- **Punctures correspond to punctures**, for all points of the domain of the glued surface. -/
theorem punct_of_dom {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)
    {x : (NodedSurface.sigma X'.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) {y : S.T.i.X.Srf.S} (hy : C.glIso.φ y = Perturbation.Change.toGl X' p₀' x) : x ∈ X'.B.punct ↔ y ∈ S.T.i.X.B.punct := by
  have hN := S.T.i.X.nodalPts_eq_empty
  have := S.top; have := S.node; have := S.iface
  obtain ⟨c', q⟩ := x
  obtain ⟨c, y₀⟩ := y
  have hem := Perturbation.Change.isEmpty_nodesB hN c
  obtain rfl : C.D.e c = c' := congrArg Sigma.fst hy
  have h1 : (C.pcIso c).φ y₀ = _ := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) hy
  have h2 : (surfZero (F := S.T.i.X.𝓕.T.F c) (Perturbation.Change.parO_centerB S.T.i.X c)).symm.φ y₀ = (S.T.i.X.𝓕.T.F c).𝒟.proj ((S.T.i.X.𝓕.T.F c).c .exponential (S.T.i.X.𝓕.parO S.T.i.X.center c)) y₀ :=
    (congrArg (surfZero (F := S.T.i.X.𝓕.T.F c) (Perturbation.Change.parO_centerB S.T.i.X c)).φ.symm (surfZero_proj (F := S.T.i.X.𝓕.T.F c) (Perturbation.Change.parO_centerB S.T.i.X c) y₀)).symm.trans ((surfZero (F := S.T.i.X.𝓕.T.F c) (Perturbation.Change.parO_centerB S.T.i.X c)).φ.symm_apply_apply _)
  have h3 : C.S.ψ.φ (S.T.i.X.𝓕.T.pr (S.T.i.X.𝓕.parO S.T.i.X.center) c y₀) = X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) q :=
    (C.D.eq c _).trans (congrArg (Sigma.mk (β := fun c' => (X'.glPieces p₀' c').S) (C.D.e c)) ((congrArg (C.D.χ c).φ h2).symm.trans h1))
  exact C.S.punct c y₀ (mem_dom_of_not_mem fun z => isEmptyElim (nodeOf z)) _ q (Perturbation.Change.mem_dom_of_multi hp' (x := ⟨C.D.e c, q⟩) hx) h3

/-- The points off the discs which are not punctures are off the discs of the necks. -/
theorem corr_mem {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀) (p : S.Corr C) :
    p.1.1 ∉ (endSystem δ X'.hB).pts ∧ p.1.1 ∈ MultiDisks.core X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) ∧ p.1.1 ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) := by
  have hu : ∀ n, p.1.1.2 ∉ (X'.𝓕.𝔅.𝒟 p.1.1.1).cdisk n 1 := fun n hn => p.2.1 (mem_union.2 (by rw [← X'.𝓕.discs p.1.1.1]; exact ⟨n, hn⟩))
  refine ⟨fun hz => ?_, fun n _ => hu n, (Perturbation.Change.glueAt_offDiscs p.2.1 p.2.2.1 hp').1⟩
  rcases (mem_pts_iff X'.hB).1 hz with h1 | h1
  · exact p.2.2.1 h1
  · exact hu ⟨p.1.1.2, mem_nodalPts_sigma.1 h1⟩ ((X'.𝓕.𝔅.𝒟 p.1.1.1).self_mem_cdisk _ zero_le_one)

include hI in
set_option maxHeartbeats 1600000 in
/-- **The velocity at a point near a building with several floors**, for the directions without a change of the domain, at all points of the glued surface off the punctures. -/
theorem exists_velocity_slice [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S] (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) {w : (KSrc T.i.X 𝒜 h) 0} (hw : IsEq w) :
    ∃ (r : ℝ) (η : S.T.i.X.Srf.S → E2), SmoothVectorField η ∧ (∀ x ∈ S.T.i.X.B.special, η x = 0) ∧
      IsDbar S.T.i.X.Srf.j η ((Complex.I / 2) • (S.T.i.X.𝓕.domainVar.A (S.var N (sliceDir (S := S) Fch hV hyT hyN d hp w)).1 - C.glVar.A 0)).val ∧
      ∀ x ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1), x ∉ (endSystem δ T.i.X.hB).pts → ∀ z, C.glIso.φ z = Perturbation.Change.toGl T.i.X (T.pt y).1 x →
        cvT T.i.X.N (gVel T.i.X (T.pt y).1 (velL Fch (ChartTriv.faceData Fch hV hyT hy hyN).z w) (ChartData.pr (T.pt y).1 x)) =
          S.cvG C z (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) z (S.var N (sliceDir (S := S) Fch hV hyT hyN d hp w)).2 + tanField (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u η z) + (r, 0) := by
  have := S.top; have := S.node; have := S.iface
  set v := (ChartTriv.faceData Fch hV hyT hy hyN).z with hv
  have hvU : (KSrc T.i.X 𝒜 h).toBase 1 v ∈ trU Fch.r := (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU
  have hvp : Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v) = (T.pt y).1 := par_faceData Fch hV hyT hyN
  let I₀ : Type := {p : T.i.X.Srf.S × S.T.i.X.Srf.S // p.1 ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1) ∧ p.1 ∉ (endSystem δ T.i.X.hB).pts ∧ C.glIso.φ p.2 = Perturbation.Change.toGl T.i.X (T.pt y).1 p.1}
  have hoff : ∀ p : I₀, p.1.2 ∉ S.T.i.X.B.punct := fun p hz => p.2.2.1 ((mem_pts_iff T.i.X.hB).2 (Or.inl ((punct_of_dom C p.2.1 p.2.2.2).2 hz)))
  have hoff' : ∀ p : I₀, p.1.2 ∉ (endSystem δ S.T.i.X.hB).pts := fun p hz => by
    rcases (mem_pts_iff S.T.i.X.hB).1 hz with h1 | h1
    · exact hoff p h1
    · rw [S.T.i.X.nodalPts_eq_empty] at h1; exact h1
  choose G hG using fun p : I₀ => exists_gVelL (T.pt y).1 p.2.1
  let Dir : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] S.Src 0 := sliceDirL (S := S) Fch hV hyT hyN d hp
  obtain ⟨Y, i, -, -, -, -, hi⟩ := exists_kernelSpace (G := KSrc T.i.X 𝒜 h) (eqL T.i.X 𝒜 h)
  obtain ⟨u, rfl⟩ : w ∈ range (i 0) := (hi 0 w).2 ((isEq_iff w).1 hw)
  let B : S.T.i.X.𝓕.DefPar →ₗ[ℝ] Omega01 S.T.i.X.Srf.j := (Complex.I / 2) • (S.T.i.X.𝓕.domainVar.A : _ →ₗ[ℝ] Omega01 S.T.i.X.Srf.j)
  let c : I₀ → (S.T.i.X.Srf.S → E2) →ₗ[ℝ] ℝ × RN T.i.X.N := fun p => (S.cvG C p.1.2 : _ →ₗ[ℝ] ℝ × RN T.i.X.N) ∘ₗ (S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) p.1.2 : E2 →ₗ[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)) ∘ₗ LinearMap.proj p.1.2
  let s : I₀ → ℝ →ₗ[ℝ] ℝ × RN T.i.X.N := fun _ => LinearMap.inl ℝ ℝ (RN T.i.X.N)
  let dd : I₀ → Y 0 →L[ℝ] ℝ × RN T.i.X.N := fun p => ((cvT T.i.X.N : (ℝ × (Fin T.i.X.N → ℝ)) →L[ℝ] ℝ × RN T.i.X.N) ∘L G p ∘L velL Fch v -
    S.cvG C p.1.2 ∘L fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) p.1.2 ∘L (ContinuousLinearMap.snd ℝ S.T.i.X.𝓕.DefPar _) ∘L S.var N ∘L Dir) ∘L i 0
  let vv : Y 0 →L[ℝ] S.T.i.X.𝓕.DefPar := (ContinuousLinearMap.fst ℝ S.T.i.X.𝓕.DefPar _) ∘L S.var N ∘L Dir ∘L i 0
  have key : ∀ (A B' C' D' : ℝ × RN T.i.X.N), A - B' = C' + D' ↔ A = B' + C' + D' := fun A B' C' D' => by rw [sub_eq_iff_eq_add', add_assoc]
  obtain ⟨r, η, ⟨k1, k2, k3⟩, k4⟩ := exists_vel_of_dense (Z₀ := S.T.i.X.B.special) S.T.i.X.finite_marked S.T.i.X.holFields_marked B c s dd vv (Y.dense_smooth 0) (fun u hu => by
    have hq : i 0 u ∈ (KSrc T.i.X 𝒜 h).smooth := i.map_smooth hu
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, (KSrc T.i.X 𝒜 h).toBase 1 w₁ = i 0 u := (KSrc T.i.X 𝒜 h).mem_smooth_iff.1 hq 1
    have hE : IsEq ((KSrc T.i.X 𝒜 h).toBase 1 w₁) := by rw [hw₁]; exact (isEq_iff _).2 ((hi 0 _).1 ⟨u, rfl⟩)
    obtain ⟨γ, γ', a1, a2, a3, a4, a5⟩ := exists_curve_fix Fch hV hyT hyN C hI hr hq
    have a5' : S.T.i.X.Sp.toBase 1 γ' = S.Dgc (Dir (i 0 u)) := a5.trans (Dgc_sliceDir Fch hV hyT hyN d hp _).symm
    have b0 : ∀ t : ℝ, (KSrc T.i.X 𝒜 h).toBase 1 v + t • i 0 u = ptL v w₁ t := fun t => by rw [← hw₁]; rfl
    have a4' : (fun t => C.f (S.T.i.X.Sp.toBase 1 (γ t))) =ᶠ[𝓝 0] fun t => Fch.par (ptL v w₁ t) := by filter_upwards [a4] with t ht; rw [ht, b0]
    have b1 := (Fch.fixCurve hvU hE).congr a4'
    have b2 := (hasDerivAt_scDeriv Fch.smooth_par.isSc1 hvU w₁ (line_mem Fch hvU hE)).congr_of_eventuallyEq a4'
    obtain ⟨r, η, k1, k2, k3, k4⟩ := C.exists_velocity_fix S.T.i.X.nodalPts_eq_empty hr S.top_eq a1 a2 a3 b2 b1
    rw [a5', (hN _).1] at k3
    refine ⟨r, η, ⟨k1, k2, ?_⟩, fun p => (key _ _ _ _).2 ?_⟩
    · rw [map_zero, sub_zero] at k3; exact k3
    have h1 := k4 p.1.1 p.2.1 p.2.2.1 p.1.2 (hoff p) p.2.2.2
    have h2 : Perturbation.Change.velVal S.T.i.X (S.T.i.X.Sp.toBase 1 γ') η p.1.2 = cvT S.T.i.X.N (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) p.1.2 (S.var N (Dir (i 0 u))).2 + tanField (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u η p.1.2) := by
      rw [a5']; exact velVal_eq (hN _) η (hoff' p)
    rw [h2] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · change cvT T.i.X.N (G p (velL Fch v (i 0 u))) = _
      rw [hG p, ← hw₁]; rfl
    refine Eq.trans ?_ (congrArg (· + ((r, 0) : ℝ × RN T.i.X.N)) (map_add (S.cvG C p.1.2) _ _))
    exact Prod.ext rfl (add_zero _).symm) u
  refine ⟨r, η, k1, k2, ?_, fun x hx hxp z hz => ?_⟩
  · rw [map_zero, sub_zero]; exact k3
  · let p : I₀ := ⟨(x, z), hx, hxp, hz⟩
    have h1 := (key _ _ _ _).1 (k4 p)
    refine Eq.trans ?_ (h1.trans (congrArg (· + ((r, 0) : ℝ × RN T.i.X.N)) (map_add (S.cvG C z) _ _).symm))
    exact congrArg (cvT T.i.X.N) (hG p _).symm

/-! ## 4. The values of the related element -/

variable {j : Fin (T.i.X.B.top + 1)} {hc : S.T.i.X.floorLev.cyl = ∅} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt) V}
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁}

include hI in
set_option maxHeartbeats 1600000 in
/-- **The values of the related element.** Let `w` be a direction in the parameters of the chart `T` without a change of the domain, and let `ξ` satisfy the constraints, have the level `0` at the anchors of the floor `j` of `X'` and be related to the direction at `y` which corresponds to `w`. Then the variation of the domain
of `ξ` is `0`, and at all points of the glued surface off the punctures, also on the necks, the value of `ξ` is the derivative `Ẇ` of the glued maps in the direction `w`. -/
theorem NearFaceCon.value_fix (hF : S.NearFaceCon C hc j) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) {w : (KSrc T.i.X 𝒜 h) 0} (hw : IsEq w)
    {ξ : X₁} (hq : S.RelDir C hc j N 𝒱 c (sliceDir Fch hV hyT hyN d hp w) ξ) (hl : (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl ξ).2 = 0) :
    (c.incl ξ).1 = 0 ∧ ∀ x ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1), x ∉ (endSystem δ T.i.X.hB).pts → ∀ z, C.glIso.φ z = Perturbation.Change.toGl T.i.X (T.pt y).1 x →
      S.cvG C z (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) z (c.incl ξ).2) =
        cvT T.i.X.N (gVel T.i.X (T.pt y).1 (velL Fch (ChartTriv.faceData Fch hV hyT hy hyN).z w) (ChartData.pr (T.pt y).1 x)) := by
  have := S.top; have := S.node; have := S.iface
  obtain ⟨r, η, k1, k2, k3, k4⟩ := exists_velocity_slice Fch hV hyT hyN C hI d hp hr hN hw
  let q := sliceDir (S := S) Fch hV hyT hyN d hp w
  let ζ : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ) := fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) y (S.var N q).2 + tanField (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u η y
  have hvU : (KSrc T.i.X 𝒜 h).toBase 1 (ChartTriv.faceData Fch hV hyT hy hyN).z ∈ trU Fch.r := (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU
  have ht : S.dtrG C (S.Dgc q) = scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z w :=
    (dtrG_face Fch hV hyT hyN d hp C hI _).trans (scDeriv_par_dp Fch hV hyT hyN (hy := hy) d hp w)
  have hr0 : (S.dtrG C (S.Dgc q)).1.1 = 0 := by rw [ht, Fch.scDeriv_par_r hvU]; exact hw.r
  have hsh : ∀ i, T.i.X.shDer (T.pt y).1.1.1 i (S.dtrG C (S.Dgc q)).1.1 = 0 := fun i => by rw [hr0, map_zero]
  -- the values off the discs
  have k5 : ∀ p : S.Corr C, T.i.X.glDer (T.pt y).1 p.1.1 (S.dtrG C (S.Dgc q)) = S.cvG C p.1.2 (ζ p.1.2) + (r, 0) := fun p => by
    obtain ⟨hpt, hco, hdo⟩ := corr_mem C p
    refine Eq.trans ?_ (k4 p.1.1 hdo hpt p.1.2 p.2.2.2)
    rw [gVel_core _ hco, ChartData.glDer, hsh, ht]
    refine (add_zero _).trans ?_
    exact ((cvT T.i.X.N).apply_symm_apply _).symm
  have hno := S.notMem_glLevels_cyl C hc j
  have hlv : ∀ i, (S.glLevels C hc j).lvl ζ i = -r := fun i => by rw [(S.anchorsFrom_glLevels C hc j i).lvl_eq q (ξ := ζ) k5, hsh, zero_sub]
  have hW0 : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special := S.T.i.X.pts_subset_specialPts
  have hK : ∀ p, (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p ∉ (S.glLevels C hc j).cyl → (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).L p (ζ ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p) - ((S.glLevels C hc j).lvl ζ ((S.glLevels C hc j).fl ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p)), 0)) = 0 := fun p hp => by
    obtain ⟨z, hz, b1, b2⟩ := S.conFrom_glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j p hp
    have k6 := special_off (X := T.i.X) (c := z.1) (v := z.2) (Or.inl hz)
    let c : S.Corr C := ⟨(z, (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p), k6.1, k6.2, b1⟩
    have hoff := Corr.notMem_pts S C c
    obtain ⟨v, hv⟩ := exists_aP S.𝒜 (S.T.i.X.B.u ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p)) (ζ ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p))
    have e3 : S.𝒜.aP (emC S.T.i.X.L (S.T.i.X.B.u ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p))) (ζ ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p)) = ζ ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p) :=
      (map_add _ _ _).trans (congrArg₂ (· + ·) (aP_fullEv S.𝒜 S.h (le_refl 2) 0 S.D₀ (S.var N q).2 hoff) (aP_tanField S.h hoff))
    rw [e3] at hv
    have h2 := S.der_eq_zero C hr q c hz (k5 c) (congrArg Prod.snd hv)
    have hv2 := congrArg Prod.snd hv
    have h6 := b2 ((ζ ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p)).1 - (S.glLevels C hc j).lvl ζ ((S.glLevels C hc j).fl ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt p))) v h2
    refine (congrArg ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).L p) ?_).trans h6
    exact Prod.ext rfl ((sub_zero _).trans hv2)
  -- the element with these values
  obtain ⟨w₁, b1, b2, b3, b4, b5⟩ := exists_related_con_on (𝓁 := S.glLevels C hc j) (𝓁' := S.glLevels C hc j) (D₀ := S.D₀) (𝒦 := S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j) (𝒱₁ := 𝒱) (𝒱₂ := S.T.i.X.𝓕.domainVar) rfl subset_rfl S.𝒪.hasOrbitEnds
    (hW0.trans subset_union_left) pts_subset_marked hW0 hF.trans (S.var N q) 0 k1 k2 (by rw [map_zero] at k3 ⊢; exact k3) (ξ := ζ) (fun _ _ => rfl) hK (fun p hp => absurd hp (hno _))
  have hcy : (S.glLevels C hc j).cyl = ∅ := eq_empty_of_forall_notMem hno
  have he : c.incl ξ = w₁ := IsRelated.eq (𝒦 := S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j) S.𝒪.hasOrbitEnds (hcy ▸ 𝒱.splitsOff_empty) rfl hF.hol hF.trans (c.e_incl ξ) b3 hl b4 hq b2.symm
  refine ⟨by rw [he, b1], fun x hx hxp z hz => ?_⟩
  have hz' : z ∉ (endSystem δ S.T.i.X.hB).pts := fun h => by
    rcases (mem_pts_iff S.T.i.X.hB).1 h with h1 | h1
    · exact hxp ((mem_pts_iff T.i.X.hB).2 (Or.inl ((punct_of_dom C hx hz).2 h1)))
    · rw [S.T.i.X.nodalPts_eq_empty] at h1; exact h1
  rw [he, b5 z hz' (hno z), hlv, k4 x hx hxp z hz, map_sub, S.cvG_shift]
  refine Prod.ext ?_ ?_
  · change _ - -r = _ + r; ring
  · change _ - (0 : RN T.i.X.N) = _ + 0; rw [sub_zero, add_zero]

variable {X₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂}
  {Θ : X₂ ≃L[ℝ] X₁} {Kc : NeckVars T.i.X.𝓕 (T.pt y).1 →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)}

include hI in
set_option maxHeartbeats 1600000 in
/-- **The related element in the variables of the glued surface**: for a direction without a change of the domain the constraints at the points on the trivial cylinders are also satisfied, so the element which corresponds to `ξ` before these points are given up has the variation `0` and the same section. -/
theorem NearFaceCon.symm_incl_fix (hF : S.NearFaceCon C hc j) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) {w : (KSrc T.i.X 𝒜 h) 0} (hw : IsEq w)
    (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
    {ξ : X₁} (hq : S.RelDir C hc j N 𝒱 c (sliceDir Fch hV hyT hyN d hp w) ξ) (hl : (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl ξ).2 = 0) :
    c'.incl (Θ.symm ξ) = (0, (c.incl ξ).2) := by
  have := S.top; have := S.node; have := S.iface
  obtain ⟨h1, h2⟩ := hF.value_fix Fch hV hyT hyN C hI d hp hr hN hw hq hl
  let q := sliceDir (S := S) Fch hV hyT hyN d hp w
  have hvU : (KSrc T.i.X 𝒜 h).toBase 1 (ChartTriv.faceData Fch hV hyT hy hyN).z ∈ trU Fch.r := (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU
  have ht : S.dtrG C (S.Dgc q) = scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z w :=
    (dtrG_face Fch hV hyT hyN d hp C hI _).trans (scDeriv_par_dp Fch hV hyT hyN (hy := hy) d hp w)
  have hr0 : (S.dtrG C (S.Dgc q)).1.1 = 0 := by rw [ht, Fch.scDeriv_par_r hvU]; exact hw.r
  have hsh : ∀ i, T.i.X.shDer (T.pt y).1.1.1 i (S.dtrG C (S.Dgc q)).1.1 = 0 := fun i => by rw [hr0, map_zero]
  have k5 : ∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) p.1.2 (c.incl ξ).2) = T.i.X.glDer (T.pt y).1 p.1.1 (S.dtrG C (S.Dgc q)) + (0, 0) := fun p => by
    obtain ⟨hpt, hco, hdo⟩ := corr_mem C p
    rw [h2 p.1.1 hdo hpt p.1.2 p.2.2.2, gVel_core _ hco, ChartData.glDer, hsh, ht]
    refine ((cvT T.i.X.N).apply_symm_apply _).trans ?_
    exact ((add_zero _).trans (add_zero _)).symm
  have k6 := S.glFree_con C T.i.X.cylF_subset hr S.D₀ q k5
  have k7 : (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).con 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl ξ).2 = 0 := c.e_incl ξ
  obtain ⟨x, hx⟩ : ∃ x, c'.incl x = (0, (c.incl ξ).2) := ⟨_, c'.incl_snd (Prod.ext k6 k7)⟩
  have h3 : Θ x = ξ := c.incl_injective (by rw [hΘ, hx]; exact Prod.ext ((map_zero _).trans h1.symm) ((congrArg ((c.incl ξ).2 + ·) (map_zero Kc)).trans (add_zero _)))
  rw [← h3, Θ.symm_apply_apply, hx, h3]

end CentreSetup

end SFT
