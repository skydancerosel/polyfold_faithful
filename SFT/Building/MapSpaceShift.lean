import SFT.Building.MapSpaceGroup

/-!
# The action of `ℝ^{k+1}` on the space of maps, evaluations and anchors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1, for a building with floors `0, …, k`.

* **`zShift`**: `(c₀, …, c_k) ∗ ũ = ũ + (c_i, 0)` on the floor `i`; `mapOf_zShift`, `angleOf_zShift`, `zShift_zero`, `zShift_add`;
  **`isScSmooth_zShift`**: the action is sc-smooth in `(c, ũ)`; `zShift_comm`: it commutes with the automorphisms.
* **`isScSmooth_mapOf`**: the evaluation at a point which is not a puncture is sc-smooth.
* `Anchors`: a finite non-empty set `Υ_i` on every floor; `anchorLevel`: the averages `ℓ_i` of the `ℝ`-component over `Υ_i`;
  `isScSmooth_anchorLevel`, `anchorLevel_zShift`.
* **`anchorRetr_spec`**: `κ_ℓ(ũ) = (-ℓ(ũ)) ∗ ũ` is an sc-smooth retraction onto the slice `ℓ = 0`, and `κ_ℓ ∘ κ_ℓ' = κ_ℓ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-- A smooth function on a finite-dimensional space after an sc-smooth map. -/
theorem isScSmooth_smooth_comp {G : ScBanach} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : G 0 → V}
    (hf : IsScSmooth (E := G) (F := ScBanach.const V) univ f) {g : V → W} (hg : ContDiff ℝ ∞ g) :
    IsScSmooth (E := G) (F := ScBanach.const W) univ fun x => g (f x) := by
  have h1 : IsScSmooth (E := ScBanach.const V) (F := ScBanach.const W) univ g :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hg.contDiffOn
  exact IsScSmooth.comp (isScDomain_univ G) (isScDomain_univ _) h1 hf (mapsTo_univ _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The shift of the parameters -/

section Params

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀)

/-- The floor of a point, as an index of `ℝ^{k+1}`. -/
def flo (x : (NodedSurface.sigma Y).S) : Fin (B.top + 1) := ⟨B.floor x, Nat.lt_succ_of_le (hB.floor_le x)⟩

/-- **The shift of the parameters**: the constant at a puncture on the floor `i` changes by `c i`. -/
def shiftPar (c : Fin (B.top + 1) → ℝ) (m : NPar B) : NPar B :=
  (fun z => ((m.1 z).1 + c (flo hB z.1.1), (m.1 z).2.1 + c (flo hB z.1.2), (m.1 z).2.2),
    fun z => ((m.2 z).1 + c (flo hB z.1), (m.2 z).2))

theorem cst_shiftPar (c : Fin (B.top + 1) → ℝ) (m : NPar B) : ∀ a : PEnd B, a.cst (shiftPar hB c m) = a.cst m + c (flo hB a.pt)
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

theorem phase_shiftPar (c : Fin (B.top + 1) → ℝ) (m : NPar B) : ∀ a : PEnd B, a.phase (shiftPar hB c m) = a.phase m
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

/-- The cut-off of the end `a`. -/
def endCut (𝔅 : BuildingDisks B) (a : PEnd B) (x : (NodedSurface.sigma Y).S) : ℝ :=
  open Classical in
  if x ∈ (𝔅.chart a.pt).source ∧ 𝔅.chart a.pt x ≠ 0 ∧ ‖𝔅.chart a.pt x‖ < 1 then β (radius (𝔅.chart a.pt x)) else 0

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N)

/-- `(c_i, 0) - Σ_a χ_a (c_{i(a)}, 0)` at a point of the floor `i`; zero at the punctures. -/
def shiftCorr [Fintype (FreePunct B)] (N : ℕ) (x : (NodedSurface.sigma Y).S) : (Fin (B.top + 1) → ℝ) →L[ℝ] ℝ × RN N :=
  open Classical in
  if x ∈ B.punct then 0 else (ContinuousLinearMap.inl ℝ ℝ (RN N)).comp (ContinuousLinearMap.proj (flo hB x)) -
    ∑ a : PEnd B, endCut 𝔅 a x • (ContinuousLinearMap.inl ℝ ℝ (RN N)).comp (ContinuousLinearMap.proj (flo hB a.pt))

variable [Fintype (FreePunct B)]

theorem stdMap_shiftPar (c : Fin (B.top + 1) → ℝ) (m : NPar B) (x : (NodedSurface.sigma Y).S) :
    stdMap 𝔅 L (shiftPar hB c m) x = stdMap 𝔅 L m x + ∑ a : PEnd B, endCut 𝔅 a x • ((c (flo hB a.pt), 0) : ℝ × RN N) := by
  rw [stdMap, stdMap, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [endPart, endPart, endTerm, endTerm, endCut, cst_shiftPar, phase_shiftPar]
  split_ifs with h
  · rw [← smul_add, Prod.mk_add_mk, add_zero, add_assoc]
  · rw [zero_smul, add_zero]

theorem shiftCorr_apply {x : (NodedSurface.sigma Y).S} (hx : x ∉ B.punct) (c : Fin (B.top + 1) → ℝ) (m : NPar B) :
    shiftCorr hB 𝔅 N x c = (c (flo hB x), 0) - (stdMap 𝔅 L (shiftPar hB c m) x - stdMap 𝔅 L m x) := by
  rw [stdMap_shiftPar, add_sub_cancel_left, shiftCorr, if_neg hx, _root_.sub_apply, sum_apply]
  refine congrArg₂ (· - ·) (by simp) (Finset.sum_congr rfl fun a _ => ?_)
  rw [_root_.smul_apply]; simp

theorem flo_near (x : (NodedSurface.sigma Y).S) : ∀ᶠ y in 𝓝 x, flo hB y = flo hB x :=
  ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const x).mono fun _ hy => Fin.ext hy

include L in
theorem shiftCorr_near_punct (a : PEnd B) : ∀ᶠ y in 𝓝 a.pt, shiftCorr hB 𝔅 N y = 0 := by
  obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) a.pt).exists_polar_mem (hB.eventually_punct a.pt)
  have h1 := (chart_hol (𝔅 := 𝔅) a.pt).eventually_of_polar (p := fun y => shiftCorr hB 𝔅 N y = 0) ⟨max s 1, fun p hp => by
    obtain ⟨h1, -, h3⟩ := (hs p ((le_max_left _ _).trans hp)).2
    have hp1 : 1 ≤ p.1 := (le_max_right _ _).trans hp
    ext1 c
    rw [shiftCorr_apply hB 𝔅 L h1 c 0, stdMap_polar hB _ a (by linarith), stdMap_polar hB _ a (by linarith), cst_shiftPar, phase_shiftPar,
      Real.smoothTransition.one_of_one_le hp1, one_smul, one_smul, show flo hB _ = flo hB a.pt from Fin.ext h3]
    refine Prod.ext ?_ ?_
    · simp [stdVal]
    · simp [stdVal]⟩
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with y hy
  by_cases h : y = a.pt
  · rw [h, shiftCorr, if_pos a.pt_mem]
  · exact hy h

include L in
theorem shiftCorr_near_node {x : (NodedSurface.sigma Y).S} (hx : x ∉ B.punct) (hn : x ∈ (NodedSurface.sigma Y).nodalPts) :
    ∀ᶠ y in 𝓝 x, shiftCorr hB 𝔅 N y = (ContinuousLinearMap.inl ℝ ℝ (RN N)).comp (ContinuousLinearMap.proj (flo hB x)) := by
  filter_upwards [stdMap_near_node (𝔅 := 𝔅) (L := L) hB hx hn, flo_near hB x, hB.eventually_nhds hx] with y h1 h2 h3
  ext1 c
  rw [shiftCorr_apply hB 𝔅 L h3.1 c 0, h1, h1, h2]; simp

end Params

/-! ## 2. The action of `ℝ^{k+1}` -/

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

include L in
theorem exists_shiftOp : haveI := hB.fintypeFree
    ∃ T : ScOperator (ScBanach.const (Fin (B.top + 1) → ℝ)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)),
      ∀ m (c : Fin (B.top + 1) → ℝ) y, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) m y (T m c) = shiftCorr hB 𝔅 N y c := by
  let _ := hB.fintypeFree
  have hpt : ∀ x ∈ B.punct, shiftCorr hB 𝔅 N x = 0 := fun x hx => if_pos hx
  refine EndSystem.exists_constOp _ (by norm_num) (fun y => shiftCorr hB 𝔅 N y) (fun c x => ?_) (fun x hx => ?_) hpt fun x y hxy => ?_
  · by_cases hx : x ∈ B.punct
    · obtain ⟨a, rfl⟩ := PEnd.exists_pt hx
      refine (contMDiffAt_const (c := (0 : ℝ × RN N))).congr_of_eventuallyEq ?_
      filter_upwards [shiftCorr_near_punct hB 𝔅 L a] with y hy
      rw [hy, _root_.zero_apply]
    · have h1 : ∀ m : NPar B, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) ∞ (stdMap 𝔅 L m) x := fun m =>
        ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (f := fun y => (m, y)) x
          (contMDiffAt_stdMap (𝔅 := 𝔅) (L := L) hB (q := (m, x)) hx) (contMDiffAt_const.prodMk contMDiffAt_id)
      refine ((contMDiffAt_const (c := ((c (flo hB x), 0) : ℝ × RN N))).sub ((h1 (shiftPar hB c 0)).sub (h1 0))).congr_of_eventuallyEq ?_
      filter_upwards [flo_near hB x, hB.eventually_nhds hx] with y h2 h3
      rw [shiftCorr_apply hB 𝔅 L h3.1 c 0, h2]
  · by_cases hx' : x ∈ B.punct
    · obtain ⟨a, rfl⟩ := PEnd.exists_pt hx'
      rw [hpt _ hx']; exact shiftCorr_near_punct hB 𝔅 L a
    · have h1 := shiftCorr_near_node (N := N) hB 𝔅 L hx' (((mem_pts_iff hB).1 hx).resolve_left hx')
      rw [h1.self_of_nhds]; exact h1
  · have hx : x ∉ B.punct := hxy.2 x (Sym2.mem_mk_left _ _)
    have hy : y ∉ B.punct := hxy.2 y (Sym2.mem_mk_right _ _)
    rw [(shiftCorr_near_node (N := N) hB 𝔅 L hx ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩).self_of_nhds,
      (shiftCorr_near_node (N := N) hB 𝔅 L hy ⟨_, hxy.1, Sym2.mem_mk_right _ _⟩).self_of_nhds,
      show flo hB x = flo hB y from Fin.ext (notMem_punct_of_node hB hxy.1 hx).2]

/-- **The action of `ℝ^{k+1}` on the space of maps**: `(c₀, …, c_k) ∗ ũ` is `ũ + (c_i, 0)` on the floor `i`. -/
def zShift (c : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 :=
  haveI := hB.fintypeFree
  ZSp.mk (shiftPar hB c (ZSp.par v)) (ZSp.rest v + (exists_shiftOp 𝔅 L hB).choose 0 c)

theorem mapOf_zShift (c : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) {x : (NodedSurface.sigma Y).S} (hx : x ∉ B.punct) :
    mapOf δ 𝔅 L hB (zShift 𝔅 L hB c v) x = mapOf δ 𝔅 L hB v x + (c (flo hB x), 0) := by
  let _ := hB.fintypeFree
  rw [mapOf_eq, mapOf_eq, zShift, ZSp.par_mk, ZSp.rest_mk, map_add, (exists_shiftOp 𝔅 L hB).choose_spec 0 c x,
    shiftCorr_apply hB 𝔅 L hx c (ZSp.par v)]
  abel

/-- The angles do not change. -/
theorem angleOf_zShift (c : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) :
    angleOf δ 𝔅 hB (zShift 𝔅 L hB c v) = angleOf δ 𝔅 hB v := by
  funext z z'
  ext w
  exact (mem_angleOf _).trans (mem_angleOf _).symm

theorem zShift_zero (v : (ZSp δ hB N) 0) : zShift 𝔅 L hB 0 v = v := by
  refine ZSp.ext ?_ ?_
  · rw [zShift, ZSp.par_mk]
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_) <;> simp [shiftPar]
  · rw [zShift, ZSp.rest_mk, map_zero, add_zero]

theorem zShift_add (c c' : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) :
    zShift 𝔅 L hB (c + c') v = zShift 𝔅 L hB c (zShift 𝔅 L hB c' v) := by
  refine ZSp.ext ?_ ?_
  · simp only [zShift, ZSp.par_mk]
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · simp only [shiftPar, Pi.add_apply]
      exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
    · simp only [shiftPar, Pi.add_apply]
      exact Prod.ext (by ring) rfl
  · simp only [zShift, ZSp.rest_mk]
    rw [map_add]; abel

/-- **The action is sc-smooth** as a map of `(c, v)`. -/
theorem isScSmooth_zShift : IsScSmooth (E := (ScBanach.const (Fin (B.top + 1) → ℝ)).prod (ZSp δ hB N)) (F := ZSp δ hB N) univ
    fun p => zShift 𝔅 L hB p.1 p.2 := by
  let _ := hB.fintypeFree
  set V := Fin (B.top + 1) → ℝ
  set K := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)
  have hu := isScDomain_univ ((ScBanach.const V).prod (ZSp δ hB N))
  have hc : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := ScBanach.const V) univ fun p => p.1 :=
    (ScBanach.prodFstOp (ScBanach.const V) (ZSp δ hB N)).isScSmooth hu
  have hv : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := ZSp δ hB N) univ fun p => p.2 :=
    (ScBanach.prodSndOp (ScBanach.const V) (ZSp δ hB N)).isScSmooth hu
  have h1 : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := ScBanach.const (NPar B)) univ fun p => ZSp.par p.2 :=
    IsScSmooth.comp hu (isScDomain_univ _) ((ScBanach.prodFstOp (ScBanach.const (NPar B)) K).isScSmooth (isScDomain_univ _)) hv
      (mapsTo_univ _ _)
  have h2 : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := K) univ fun p => ZSp.rest p.2 :=
    IsScSmooth.comp hu (isScDomain_univ _) ((ScBanach.prodSndOp (ScBanach.const (NPar B)) K).isScSmooth (isScDomain_univ _)) hv
      (mapsTo_univ _ _)
  have h3 : ContDiff ℝ ∞ fun c : V => shiftPar hB c (0 : NPar B) := by
    refine (contDiff_pi.2 fun z => ?_).prodMk (contDiff_pi.2 fun z => ?_)
    · exact (contDiff_const.add (contDiff_apply _ _ _)).prodMk ((contDiff_const.add (contDiff_apply _ _ _)).prodMk contDiff_const)
    · exact (contDiff_const.add (contDiff_apply _ _ _)).prodMk contDiff_const
  have h4 : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := ScBanach.const (NPar B)) univ
      fun p => shiftPar hB p.1 (0 : NPar B) :=
    isScSmooth_smooth_comp hc h3
  have h5 : ∀ (c : V) (m : NPar B), shiftPar hB c m = m + shiftPar hB c 0 := fun c m => by
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [shiftPar]
    · refine Prod.ext ?_ ?_ <;> simp [shiftPar]
  have h6 : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := ScBanach.const (NPar B)) univ
      fun p => shiftPar hB p.1 (ZSp.par p.2) := by
    simp only [h5 _ (ZSp.par _)]; exact h1.add hu h4
  exact IsScSmooth.scPair hu h6
    (h2.add hu (IsScSmooth.comp hu (isScDomain_univ _) ((exists_shiftOp 𝔅 L hB).choose.isScSmooth (isScDomain_univ _)) hc (mapsTo_univ _ _)))

/-- **The actions of the automorphisms and of `ℝ^{k+1}` commute**, for every sc-smooth lift `Θ` of `g ∗ ũ = ũ ∘ g⁻¹`. -/
theorem zShift_comm {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)} (h : CombIso e B B) {Θ : (ZSp δ hB N) 0 → (ZSp δ hB N) 0}
    (hΘ : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ Θ) (hp : ∀ v, IsPullOf e 𝔅 𝔅 L L (Θ v) v) (c : Fin (B.top + 1) → ℝ)
    (v : (ZSp δ hB N) 0) : Θ (zShift 𝔅 L hB c v) = zShift 𝔅 L hB c (Θ v) := by
  have h1 : Continuous fun c : Fin (B.top + 1) → ℝ => zShift 𝔅 L hB c v :=
    (continuous_of_isScSmooth (isScSmooth_zShift 𝔅 L hB)).comp (Continuous.prodMk_left v)
  have h2 : Continuous fun c : Fin (B.top + 1) → ℝ => zShift 𝔅 L hB c (Θ v) :=
    (continuous_of_isScSmooth (isScSmooth_zShift 𝔅 L hB)).comp (Continuous.prodMk_left (Θ v))
  refine congrFun (lift_unique (𝔅 := 𝔅) (L := L) hB ((continuous_of_isScSmooth hΘ).comp h1) h2 (fun c => ⟨fun x hx => ?_, fun z z' => ?_⟩)
    (z₀ := 0) (by simp only [comp_apply, zShift_zero])) c
  · have hx' : e.φ x ∉ B.punct := fun h3 => hx ((h.mem_punct x).2 h3)
    rw [comp_apply, (hp _).1 x hx, mapOf_zShift 𝔅 L hB c v hx', mapOf_zShift 𝔅 L hB c (Θ v) hx, (hp v).1 x hx,
      show flo hB (e.φ x) = flo hB x from Fin.ext (h.floor x).symm]
  · rw [comp_apply, (hp _).2 z z', angleOf_zShift, angleOf_zShift, (hp v).2 z z']

/-! ## 3. Evaluation and anchors -/

/-- **Evaluation at a point off the punctures is sc-smooth.** -/
theorem isScSmooth_mapOf {x : (NodedSurface.sigma Y).S} (hx : x ∉ B.punct) :
    IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (ℝ × RN N)) univ fun v => mapOf δ 𝔅 L hB v x := by
  let _ := hB.fintypeFree
  set K := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)
  have hu := isScDomain_univ (ZSp δ hB N)
  have h1 : ContDiff ℝ ∞ fun m : NPar B => stdMap 𝔅 L m x := contMDiff_iff_contDiff.1 fun m =>
    ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (f := fun m => (m, x)) m
      (contMDiffAt_stdMap (𝔅 := 𝔅) (L := L) hB (q := (m, x)) hx) (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (ℝ × RN N)) univ fun v => stdMap 𝔅 L (ZSp.par v) x :=
    isScSmooth_smooth_comp (f := ZSp.par) ((ScBanach.prodFstOp (ScBanach.const (NPar B)) K).isScSmooth hu) h1
  have h3 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (ℝ × RN N)) univ
      fun v => (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 x (ZSp.rest v) :=
    IsScSmooth.comp hu (isScDomain_univ _) (EndSystem.isScSmooth_ev x (isScDomain_univ _))
      ((ScBanach.prodSndOp (ScBanach.const (NPar B)) K).isScSmooth hu) (mapsTo_univ _ _)
  simp only [mapOf_eq]
  exact h3.add hu h2

variable (B) in
/-- **Anchor sets**: on every floor a non-empty finite set of points which are not punctures. -/
structure Anchors where
  Υ : Fin (B.top + 1) → Finset (NodedSurface.sigma Y).S
  nonempty : ∀ i, (Υ i).Nonempty
  floor : ∀ i, ∀ x ∈ Υ i, B.floor x = i
  off : ∀ i, ∀ x ∈ Υ i, x ∉ B.punct

/-- The averages `ℓ_i(ũ)` of the `ℝ`-component over the anchor sets. -/
def anchorLevel (A : Anchors B) (v : (ZSp δ hB N) 0) (i : Fin (B.top + 1)) : ℝ :=
  ((A.Υ i).card : ℝ)⁻¹ * ∑ x ∈ A.Υ i, (mapOf δ 𝔅 L hB v x).1

theorem isScSmooth_anchorLevel (A : Anchors B) :
    IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (Fin (B.top + 1) → ℝ)) univ (anchorLevel 𝔅 L hB A) := by
  classical
  have hu := isScDomain_univ (ZSp δ hB N)
  let T : ∀ i : Fin (B.top + 1), (ℝ × RN N) →L[ℝ] (Fin (B.top + 1) → ℝ) := fun i =>
    ((A.Υ i).card : ℝ)⁻¹ • (ContinuousLinearMap.single ℝ (fun _ => ℝ) i).comp (ContinuousLinearMap.fst ℝ ℝ (RN N))
  have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (Fin (B.top + 1) → ℝ)) univ
      fun v => ∑ i, ∑ x ∈ A.Υ i, T i (mapOf δ 𝔅 L hB v x) :=
    IsScSmooth.finsetSum hu Finset.univ fun i _ => IsScSmooth.finsetSum hu (A.Υ i) fun x hx =>
      isScSmooth_smooth_comp (isScSmooth_mapOf 𝔅 L hB (A.off i x hx)) (T i).contDiff
  refine (congrArg (IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (Fin (B.top + 1) → ℝ)) univ) (funext fun v => ?_)).mp h1
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Finset.sum_apply, anchorLevel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [T]
  · intro i _ hij
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [T, hij.symm]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `ℓ(c ∗ ũ) = ℓ(ũ) + c`. -/
theorem anchorLevel_zShift (A : Anchors B) (c : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) :
    anchorLevel 𝔅 L hB A (zShift 𝔅 L hB c v) = anchorLevel 𝔅 L hB A v + c := by
  funext i
  have h0 : ((A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A.nonempty i))
  have h1 : ∀ x ∈ A.Υ i, (mapOf δ 𝔅 L hB (zShift 𝔅 L hB c v) x).1 = (mapOf δ 𝔅 L hB v x).1 + c i := fun x hx => by
    rw [mapOf_zShift 𝔅 L hB c v (A.off i x hx), show flo hB x = i from Fin.ext (A.floor i x hx)]; rfl
  rw [Pi.add_apply, anchorLevel, anchorLevel, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ h0]

/-- `ℓ(ũ ∘ e) = ℓ(ũ)` if `e` maps every anchor set onto itself. -/
theorem anchorLevel_pull (A : Anchors B) {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)}
    (he : ∀ i, e.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i) {v v' : (ZSp δ hB N) 0} (h : IsPullOf e 𝔅 𝔅 L L v' v) :
    anchorLevel 𝔅 L hB A v' = anchorLevel 𝔅 L hB A v := by
  funext i
  rw [anchorLevel, anchorLevel]
  refine congrArg _ (Finset.sum_nbij e.φ (fun x hx => ?_) e.injective.injOn (fun x hx => ?_) fun x hx => ?_)
  · exact Finset.mem_coe.1 ((he i).subset ⟨x, hx, rfl⟩)
  · exact (he i).symm.subset hx
  · rw [h.1 x (A.off i x hx)]

/-- `κ_ℓ(ũ) = (-ℓ(ũ)) ∗ ũ`. -/
def anchorRetr (A : Anchors B) (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 := zShift 𝔅 L hB (-anchorLevel 𝔅 L hB A v) v

/-- **The slice `ℓ = 0`**: `κ_ℓ` is an sc-smooth retraction onto `{ℓ = 0}`, constant on the orbits of `ℝ^{k+1}`; for another
anchor set `κ_ℓ ∘ κ_ℓ' = κ_ℓ`, so the slices for different anchor sets are identified by sc-smooth maps. -/
theorem anchorRetr_spec (A : Anchors B) :
    IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ (anchorRetr 𝔅 L hB A) ∧
      (∀ v, anchorLevel 𝔅 L hB A (anchorRetr 𝔅 L hB A v) = 0) ∧
      (∀ v, anchorLevel 𝔅 L hB A v = 0 → anchorRetr 𝔅 L hB A v = v) ∧
      (∀ c v, anchorRetr 𝔅 L hB A (zShift 𝔅 L hB c v) = anchorRetr 𝔅 L hB A v) ∧
      ∀ (A' : Anchors B) v, anchorRetr 𝔅 L hB A (anchorRetr 𝔅 L hB A' v) = anchorRetr 𝔅 L hB A v := by
  have h4 : ∀ c v, anchorRetr 𝔅 L hB A (zShift 𝔅 L hB c v) = anchorRetr 𝔅 L hB A v := fun c v => by
    rw [anchorRetr, anchorRetr, anchorLevel_zShift, ← zShift_add]
    congr 1; abel
  refine ⟨?_, fun v => ?_, fun v hv => ?_, h4, fun A' v => h4 _ v⟩
  · have hu := isScDomain_univ (ZSp δ hB N)
    have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (Fin (B.top + 1) → ℝ)) univ fun v => -anchorLevel 𝔅 L hB A v :=
      isScSmooth_smooth_comp (isScSmooth_anchorLevel 𝔅 L hB A) contDiff_neg
    exact IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_zShift 𝔅 L hB) (IsScSmooth.scPair hu h1 (isScSmooth_id hu)) (mapsTo_univ _ _)
  · rw [anchorRetr, anchorLevel_zShift, add_neg_cancel]
  · rw [anchorRetr, hv, neg_zero, zShift_zero]

end SFT
