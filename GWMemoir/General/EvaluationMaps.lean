import GWMemoir.General.GoodUniformizer
import GWMemoir.P1Ev

/-!
# The evaluation maps at the marked points (Memoir Theorems 1.8, 1.12)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (Theorem 1.8: the evaluation
maps `ev_i : Z → Q` are sc-smooth) and §3.1; J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, Definition 16.1.8 (sc-smooth maps of polyfolds).

Let `D` be good data centred at `α = (S, j, M, D, u)`, `M = {z₁, …, z_m}`.  The marked points lie outside
the discs at the nodal points, so the map of `α_q`, `q = (a, v, η)`, has at the marked point `z_i` of
`S_a` the value `exp_{u(z_i)}(η(z_i))`, for every gluing parameter `a`.

* `isScSmoothMap_of_clm`: on the M-polyfold of a retract `O ⊆ W`, the composition of a bounded linear
  map `T : W₀ → F` into a finite-dimensional space with a `C^∞` map of an open set of `F` into a manifold
  is sc-smooth.
* `GoodData.fam_marked`, **`GoodData.fam_u_marked`**: `α_q` has the value `exp_{u(z_i)}(η(z_i))` at `z_i`.
* `GoodData.markedCLM`: `(a, v, η) ↦ (η(z₁), …, η(z_m))`, a bounded linear map.
* **`GoodData.isScSmoothMap_ev`**: `q ↦ ev(α_q)` is sc-smooth on every good uniformizing family;
  `GoodData.ev_smul`: it is invariant under `G`.
* **`evaluation_scSmooth`**: the hypothesis `Evaluation_ScSmooth` of `GWMemoir.Evaluation` holds for the
  uniformizer construction of the good uniformizing families, so that `gwEv` is the sc-smooth map
  `ev = (ev₁, …, ev_m) : Z → Q^m`; **`evMap`** is this map of polyfolds, `toFun_evMap` its values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Maps through a finite-dimensional space -/

section Clm

variable {W : ScBanach} {C : Set (W 0)} {O : Set (W 0)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)

/-- A bounded linear map of the lowest level into a finite-dimensional space is an sc-operator. -/
def clmOp (T : W 0 →L[ℝ] V) : ScOperator W (ScBanach.const V) where
  lvl k := T.comp (W.toBase k)
  incl_comm _ _ := rfl

lemma clmOp_zero (T : W 0 →L[ℝ] V) (x : W 0) : (clmOp T) 0 x = T x := rfl

/-- **`x ↦ g(T x)` is sc-smooth** on the M-polyfold of a retract `O`, for a bounded linear map `T` into a
finite-dimensional space `V` and a map `g : V → M` of class `C^∞` on an open set which contains `T(O)`. -/
theorem isScSmoothMap_of_clm (hO : IsScRetract W C O) (o₀ : O) (T : W 0 →L[ℝ] V) {g : V → M}
    {U : Set V} (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, V) I ∞ g U) (hT : ∀ x ∈ O, T x ∈ U) :
    (saUPolyR hO o₀).IsScSmoothMap (manifoldMPolyfold I M h) fun x => h.symm (g (T x.down.1)) := by
  classical
  have hval : Continuous fun x : ULift.{1} O => T x.down.1 :=
    T.continuous.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hcont : Continuous fun x : ULift.{1} O => g (T x.down.1) :=
    hg.continuousOn.comp_continuous hval fun x => hT _ x.down.2
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (h.symm.continuous.comp hcont).continuousOn fun y _ => ?_
  set e := chartAt H (g (T y.down.1)) with he
  set φ := saURetractChart hO o₀ with hφ
  set ψ := manifoldChart I h e with hψ
  -- the open set of `V` on which `g` is read in the chart
  set S : Set V := U ∩ g ⁻¹' e.source with hS
  have hSo : IsOpen S := hg.continuousOn.isOpen_inter_preimage hU e.open_source
  have hread : ContDiffOn ℝ ∞ (fun v => e.extend I (g v)) S := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (I.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas H _)))).comp
        (hg.mono inter_subset_left) fun v hv => hv.2
  set Y : Set (ULift.{1} O) := {x | T x.down.1 ∈ S} with hY
  have hYo : IsOpen Y := hSo.preimage hval
  have hsymm : ∀ z (hz : z ∈ O), φ.symm z = ULift.up ⟨z, hz⟩ := fun z hz => by
    change (if h : z ∈ O then ULift.up.{1} (⟨z, h⟩ : O) else ULift.up o₀) = _
    rw [dif_pos hz]
  have himg : φ '' Y = O ∩ T ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.down.2, hx⟩
    · rintro ⟨hz, hzS⟩; exact ⟨ULift.up ⟨z, hz⟩, hzS, rfl⟩
  refine ⟨φ, ψ, Y, MPolyfold.isChart_of_mem _ (mem_singleton _), ?_, hYo,
    ⟨hT _ y.down.2, mem_chart_source H _⟩, fun x _ => ⟨mem_univ _, mem_univ _⟩, fun x hx => ?_, ?_⟩
  · exact isChart_manifoldChart h (IsManifold.subset_maximalAtlas (chart_mem_atlas H _))
  · change h (h.symm _) ∈ e.source
    rw [h.apply_symm_apply]; exact hx.2
  rw [himg]
  have h1 : IsScSmoothRetractMap W C (O ∩ T ⁻¹' S) (ScBanach.const V) univ S ((clmOp T) 0) :=
    ((clmOp T).isScSmoothRetractMap hO (mapsTo_univ _ _)).restrict hO |>.mono_target
      fun z hz => hz.2
  have hSr : IsScRetract (ScBanach.const V) univ S := IsRelOpenInQuadrant.isScRetract
    ⟨isPartialQuadrant_univ _, S, hSo, (inter_univ _).symm⟩
  have h2 : IsScSmoothRetractMap (ScBanach.const V) univ S (ScBanach.const F) univ
      (e.extend I).target (fun v => e.extend I (g v)) :=
    isScSmoothRetractMap_const_of_contDiffOn hSo hread fun v hv =>
      (e.extend I).map_source (by rw [e.extend_source]; exact hv.2)
  have hread' : ∀ z ∈ O ∩ T ⁻¹' S, ((fun v => e.extend I (g v)) ∘ (clmOp T) 0) z =
      (ψ ∘ (fun x : ULift.{1} O => h.symm (g (T x.down.1))) ∘ φ.symm) z := by
    rintro z ⟨hz, -⟩
    change e.extend I (g (T z)) = e.extend I (h (h.symm (g (T (φ.symm z).down.1))))
    rw [hsymm z hz, h.apply_symm_apply]
  refine IsScSmoothRetractMap.mono_target ((h2.comp h1 hSr).congr hread') ?_
  intro z hz
  rw [← hread' z hz]
  exact (h2.comp h1 hSr).mapsTo hz

end Clm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-! ## 2. The exponential map on the fibres -/

/-- The inclusion `v ↦ (q, v)` of a fibre into `TQ` is smooth. -/
lemma contMDiff_fibreIncl (q : Q) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun v : E => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) := by
  intro v
  rw [ModelWithCorners.tangent, Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  simp only [TangentBundle.trivializationAt_apply]
  exact (ContinuousLinearMap.contMDiff _).contMDiffAt

/-- A map into `M^m` is of class `C^∞` on an open set when its components are. -/
lemma contMDiffOn_powModel {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}
    {f : V → Fin m → Q} (hf : ∀ i, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x => f x i) U) :
    ContMDiffOn 𝓘(ℝ, V) (powModel E m) ∞ f U := by
  rw [contMDiffOn_iff]
  refine ⟨continuousOn_pi.2 fun i => (hf i).continuousOn, fun x y => ?_⟩
  refine contDiffOn_pi' fun i => ?_
  have hi := (contMDiffOn_iff.1 (hf i)).2 x (y i)
  refine (hi.mono ?_).congr fun z _ => rfl
  rintro z ⟨hz1, hz2, hz3⟩
  refine ⟨hz1, hz2, ?_⟩
  have hz3' : f ((extChartAt 𝓘(ℝ, V) x).symm z) ∈
      (chartAt (ModelPi fun _ : Fin m => E) y).source := by
    rw [← extChartAt_source (I := powModel E m)]; exact hz3
  rw [piChartedSpace_chartAt] at hz3'
  change f ((extChartAt 𝓘(ℝ, V) x).symm z) i ∈ (extChartAt 𝓘(ℝ, E) (y i)).source
  rw [extChartAt_source]
  exact hz3' i (mem_univ i)

namespace GoodData

variable {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-! ## 3. The values at the marked points -/

/-- **`(a, v, η) ↦ (η(z₁), …, η(z_m))`**, a bounded linear map on the space of the parameters. -/
def markedCLM : D.ParSp 0 →L[ℝ] (Fin m → E) :=
  ContinuousLinearMap.pi fun i =>
    { toFun := fun p => (D.secOf p (α.dom.marked i) : E)
      map_add' := fun p q => by
        change (D.centre.sec (D.incE (p.2.2 + q.2.2)) _ : E) = _
        rw [map_add, map_add]; rfl
      map_smul' := fun c p => by
        change (D.centre.sec (D.incE (c • p.2.2)) _ : E) = _
        rw [map_smul, map_smul]; rfl
      cont := (D.centre.continuous_sec (α.dom.marked i)).comp
        (D.incE.continuous.comp (continuous_snd.comp continuous_snd)) }

lemma markedCLM_apply (p : D.ParSp 0) (i : Fin m) :
    D.markedCLM p i = D.secOf p (α.dom.marked i) := rfl

/-- The product of the exponential maps at the points `u(z_i)`. -/
def markedExp (v : Fin m → E) : Fin m → Q := fun i => D.L.ex ⟨α.u (α.dom.marked i), v i⟩

/-- The set of the `v = (v_i)` with `(u(z_i), v_i) ∈ Õ`. -/
def markedDom : Set (Fin m → E) :=
  {v | ∀ i, (⟨α.u (α.dom.marked i), v i⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ D.L.O}

lemma isOpen_markedDom : IsOpen D.markedDom := by
  rw [markedDom, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => D.L.isOpen.preimage
    ((contMDiff_fibreIncl (α.u (α.dom.marked i))).continuous.comp (continuous_apply i))

/-- The product of the exponential maps is smooth. -/
lemma contMDiffOn_markedExp :
    ContMDiffOn 𝓘(ℝ, Fin m → E) (powModel E m) ∞ D.markedExp D.markedDom :=
  contMDiffOn_powModel fun i => D.L.smooth.comp
    ((contMDiff_fibreIncl (α.u (α.dom.marked i))).comp
      (ContinuousLinearMap.proj i : (Fin m → E) →L[ℝ] E).contMDiff).contMDiffOn fun _ hv => hv i

variable {D} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- The marked points of `α_q` are the classes of the marked points of `α`. -/
lemma fam_marked (q : D.params o hβ) (i : Fin m) :
    (fam hT q).dom.marked i = pr hT q (α.dom.marked i) := rfl

/-- **The value of `α_q`, `q = (a, v, η)`, at the marked point `z_i` is `exp_{u(z_i)}(η(z_i))`.** -/
theorem fam_u_marked (q : D.params o hβ) (i : Fin m) :
    (fam hT q).u ((fam hT q).dom.marked i) = D.markedExp (D.markedCLM q.1) i :=
  SmallDiskStructure.gluedMap_expMap_core hβ (small_secOf q) fun x _ hx =>
    SmallDiskStructure.marked_not_mem x i (SmallDiskStructure.disk_subset_cdisk _ _ hx)

lemma markedCLM_mem (q : D.params o hβ) : D.markedCLM q.1 ∈ D.markedDom := fun i =>
  inDomain_secOf q (α.dom.marked i)

variable [T2Space Q] [CompactSpace Q] {hT} (V : D.UniformizingDomain o hβ hT)

/-- **The evaluation at the marked points is sc-smooth on a good uniformizing family.** -/
theorem isScSmoothMap_ev : V.polyfold.IsScSmoothMap (powMPolyfold E Q m) fun x =>
    ULift.up fun i => (fam hT (UniformizingDomain.par x)).u
      ((fam hT (UniformizingDomain.par x)).dom.marked i) := by
  refine (isScSmoothMap_of_clm (I := powModel E m) (M := Fin m → Q) Homeomorph.ulift V.isScRetract
    ⟨0, V.zero_mem_dom⟩ D.markedCLM D.isOpen_markedDom D.contMDiffOn_markedExp
    fun p hp => markedCLM_mem ⟨p, hp.1⟩).congr fun x _ => ?_
  exact congrArg ULift.up (funext fun i => (fam_u_marked hT (UniformizingDomain.par x) i).symm)

/-- **It is invariant under `G`.** -/
theorem ev_smul (g : V.Grp) (x : V.Space) (i : Fin m) :
    (fam hT (UniformizingDomain.par (g • x))).u
        ((fam hT (UniformizingDomain.par (g • x))).dom.marked i) =
      (fam hT (UniformizingDomain.par x)).u ((fam hT (UniformizingDomain.par x)).dom.marked i) := by
  have h := (famIso hT g.down (rfl : g.down • UniformizingDomain.par x = _)).comm
    ((fam hT (UniformizingDomain.par x)).dom.marked i)
  rw [(famIso hT g.down rfl).φ.marked i] at h
  exact h

end GoodData

/-! ## 4. The map of polyfolds -/

section Map

variable [T2Space Q] [CompactSpace Q]

variable (om m δ) in
/-- The label of the category of stable maps: an object is a stable map with a name. -/
abbrev stableMapsLabel : StableMapLabel om m 3 (δ 0) (stableMaps om m δ) :=
  namedLabel (N := StableMapName om m δ) le_rfl

/-- **The evaluation at the marked points is sc-smooth on every uniformizer** of the uniformizer
construction. -/
theorem isScSmoothMap_ev_of_mem {a : (stableMaps om m δ).Obj} {Ψ : (stableMaps om m δ).Uniformizer}
    (h : Ψ ∈ (goodUniformizers om m δ).F a) : Ψ.P.IsScSmoothMap (powMPolyfold E Q m)
      fun x => ULift.up (evObj (stableMapsLabel om m δ) (Ψ.obj x)) := by
  obtain ⟨-, α, D, -, o, β, hβ, hT, V, rfl⟩ := h
  exact GoodData.isScSmoothMap_ev V

variable {CS : CSPred (goodUniformizers om m δ)}
  {h310 : (goodUniformizers om m δ).HasClassUniformizers}
  {H : Theorem_3_13 (goodUniformizers om m δ) CS} {hCS : CSClosed (goodUniformizers om m δ) CS}
  {hPF : PointFinite (goodUniformizers om m δ)}
  {h322 : Theorem_3_22 (goodUniformizers om m δ) (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc (goodUniformizers om m δ) (gwTransitionData H hCS hPF) h310}

/-- **Memoir Theorem 1.8 for the evaluation maps**, on the good uniformizing families: the hypothesis
`Evaluation_ScSmooth` of `GWMemoir.Evaluation` holds.  With it `gwEv` is the sc-smooth map
`ev = (ev₁, …, ev_m) : Z → Q^m`. -/
theorem evaluation_scSmooth :
    Evaluation_ScSmooth E Q h310 H hCS hPF h322 h16 (stableMapsLabel om m δ) := by
  rintro ⟨⟨Ψ, hΨ⟩, a, h⟩
  exact isScSmoothMap_ev_of_mem h

variable {hTF : ∀ α, ∀ Ψ ∈ (goodUniformizers om m δ).F α, ∀ y : Ψ.P.SmoothLevel,
    IsTangentFaithfulAt Ψ y}
  {hLF : ∀ α, ∀ Ψ ∈ (goodUniformizers om m δ).F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb}

open GCT.VectorBundle.StrongPolyfoldBundleConstruction in
/-- **The evaluation maps `ev = (ev₁, …, ev_m) : Z → Q^m` as an sc-smooth map of polyfolds**, for every
strong bundle over the polyfold `Z` of the good uniformizing families.  Any map from `Z` in Theorem 1.12
starts from this polyfold. -/
def evMap (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    PolyfoldClass.ScMap (gwBundle hTF hLF Fb h339 c).polyfold (powClass E Q m) :=
  gwEv evaluation_scSmooth c

open GCT.VectorBundle.StrongPolyfoldBundleConstruction in
/-- **The value of `ev` at the class of a stable map `(S, j, M, D, u)`** is `(u(z₁), …, u(z_m))`. -/
theorem toFun_evMap (c : (ofProposition_3_39 Fb h339).BundleCoveringFamily) (a : (stableMaps om m δ).Obj) (i : Fin m) :
    ((evMap (hTF := hTF) (hLF := hLF) c).toFun ((stableMaps om m δ).toGroupoidStr.π a)).down i =
      a.1.u (a.1.dom.marked i) := rfl

end Map

end GWMemoir.General
