import SFT.Perturbation.LevelSmooth
import SFT.Building.ChartMovedPoints

/-!
# The maps of the buildings as families; anchors; the positions of the points given by constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Lecture 12.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13.

The condition `LevelSmoothOn` for functions of the maps `ũ` of the elements in a chart of the space of buildings.

* **`isFam_mapOf`**: `(ũ, t, x) ↦ ũ(θ_t(x))` is of class `C^{m+1}` on the level `m`, for a smooth family of maps `θ_t` into the complement of the punctures and nodal points.
* **`LevelSmoothOn.contDiffAt_levels`**: for a function `F` which satisfies `LevelSmoothOn`, `(t, b, ũ) ↦ F(b, ũ ∘ θ_t)` is of class `C^{m+1}` on `T × 𝔓 × (level m)`, for every `m`.
* `isFam_chart`: the parameters `(ã(p), v)` and the map `ũ` of the point `p` of a chart.
* **`levelSmoothOn_anchorLevel`**: the levels at the anchors.
* `BuildingFamily.MoveData.conF`, `levelSmoothOn_conF`: the equations of the constraints of a chart `X'` on the maps which belong to a chart `X`, as functions of `ũ` on a compact part of the core.
* **`BuildingFamily.MovedPoints.exists_levelSmooth`**, **`ChartData.exists_levelSmooth_points`**: the positions `x(p)` of the additional points of `X'`, on the elements near the centre of `X`, are
  `Ξ((ã(p), v), ũ)` with a function `Ξ` which satisfies `LevelSmoothOn`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The maps `ũ ∘ θ_t` -/

section Maps

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N)
  {S₁ : Type} [TopologicalSpace S₁] [ChartedSpace E2 S₁] {𝔓 : Type} [NormedAddCommGroup 𝔓] [NormedSpace ℝ 𝔓]

/-- **The maps `ũ ∘ θ` form families of class `C^{m+1}` on the level `m`.** -/
theorem isFam_mapOf (m : ℕ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set S₁} {b : P → 𝔓} {v : P → (ZSp δ hB N) m} {θ : P → S₁ → (NodedSurface.sigma Y).S} {p₀ : P}
    (hb : ContDiffAt ℝ (m + 1) b p₀) (hv : ContDiffAt ℝ (m + 1) v p₀)
    (hθ : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) (m + 1) (fun q : P × S₁ => θ q.1 q.2) (p₀, x))
    (h0 : ∀ x ∈ K, θ p₀ x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    IsFam K (m + 1) b (fun p x => mapOf δ 𝔅 L hB ((ZSp δ hB N).toBase m (v p)) (θ p x)) p₀ := by
  refine ⟨by rw [Nat.cast_add, Nat.cast_one]; exact hb, fun x hx => ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, (ZSp δ hB N) m) (m + 1) (fun q : P × S₁ => v q.1) (p₀, x) := ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (p₀, x) hv.contMDiffAt contMDiffAt_fst
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, (ZSp δ hB N) m).prod 𝓘(ℝ, E2)) (g := fun q : (ZSp δ hB N) m × (NodedSurface.sigma Y).S => mapOf δ 𝔅 L hB ((ZSp δ hB N).toBase m q.1) q.2)
    (f := fun q : P × S₁ => (v q.1, θ q.1 q.2)) (p₀, x) (contMDiffAt_mapOf hB 𝔅 L m (v₀ := v p₀) (h0 x hx)) (h1.prodMk (hθ x hx))

/-- **Regularity on every level, for all changes of the domain.** Let `θ_t : K → S`, `t ∈ T`, be a smooth family of maps into the complement of the punctures and nodal points.  If `F` satisfies
`LevelSmoothOn`, then `(t, b, ũ) ↦ F(b, ũ ∘ θ_t)` is of class `C^{m+1}` on `T × 𝔓 × (level m)`, for every `m`, at all points at which `(b, ũ ∘ θ_t)` lies in the domain of `F`. -/
theorem LevelSmoothOn.contDiffAt_levels {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace 𝔓] {K : Set S₁} {𝒰 : Set (𝔓 × (S₁ → ℝ × RN N))} {F : 𝔓 → (S₁ → ℝ × RN N) → V}
    (h : LevelSmoothOn K 𝒰 F) {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] {θ : T → S₁ → (NodedSurface.sigma Y).S} (m : ℕ) {y₀ : T × (𝔓 × (ZSp δ hB N) m)}
    (hθ : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : T × S₁ => θ q.1 q.2) (y₀.1, x)) (h0 : ∀ x ∈ K, θ y₀.1 x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts)
    (hm : (y₀.2.1, fun x => mapOf δ 𝔅 L hB ((ZSp δ hB N).toBase m y₀.2.2) (θ y₀.1 x)) ∈ 𝒰) :
    ContDiffAt ℝ (m + 1) (fun y : T × (𝔓 × (ZSp δ hB N) m) => F y.2.1 fun x => mapOf δ 𝔅 L hB ((ZSp δ hB N).toBase m y.2.2) (θ y.1 x)) y₀ := by
  have h1 := h.contDiffAt (Nat.le_add_left 1 m) (isFam_mapOf hB 𝔅 L m (K := K) (b := fun y : T × (𝔓 × (ZSp δ hB N) m) => y.2.1) (v := fun y => y.2.2) (θ := fun y => θ y.1) (p₀ := y₀)
    (contDiff_fst.comp contDiff_snd).contDiffAt (contDiff_snd.comp contDiff_snd).contDiffAt (fun x hx => ?_) h0) hm
  · rwa [Nat.cast_add, Nat.cast_one] at h1
  · exact ContMDiffAt.comp (I' := 𝓘(ℝ, T).prod 𝓘(ℝ, E2)) (g := fun q : T × S₁ => θ q.1 q.2) (f := fun q : (T × (𝔓 × (ZSp δ hB N) m)) × S₁ => (q.1.1, q.2)) (y₀, x)
      ((hθ x hx).of_le (by exact_mod_cast le_top))
      ((ContMDiffAt.comp (I' := 𝓘(ℝ, T × (𝔓 × (ZSp δ hB N) m))) (g := fun y : T × (𝔓 × (ZSp δ hB N) m) => y.1) (y₀, x) contDiffAt_fst.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd)

/-! ## 2. The levels at the anchors -/

/-- **The levels at the anchors**, as functions of `ũ` on a set which contains the anchors. -/
theorem levelSmoothOn_anchorLevel (A : Anchors B) {K : Set (NodedSurface.sigma Y).S} (hK : ∀ i, ∀ υ ∈ A.Υ i, υ ∈ K) :
    LevelSmoothOn (B := 𝔓) K univ (fun _ (u : (NodedSurface.sigma Y).S → ℝ × RN N) (i : Fin (B.top + 1)) => ((A.Υ i).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ i, (u υ).1) ∧
      ∀ v : (ZSp δ hB N) 0, anchorLevel 𝔅 L hB A v = fun i => ((A.Υ i).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ i, (mapOf δ 𝔅 L hB v υ).1 := by
  refine ⟨LevelSmoothOn.pi isDom_univ fun i => LevelSmoothOn.mul (levelSmoothOn_const _) (LevelSmoothOn.sum _ isDom_univ fun υ hυ => ?_), fun v => rfl⟩
  have h1 : LevelSmoothOn (B := 𝔓) (M := ℝ × RN N) K {q | q.1 ∈ univ} fun _ u => u υ := levelSmoothOn_eval isOpen_univ (x := fun _ => υ) (fun _ _ => contMDiffAt_const) fun _ _ => hK i υ hυ
  exact (h1.mono isDom_univ fun _ _ => mem_univ _).clm_comp (ContinuousLinearMap.fst ℝ ℝ (RN N))

end Maps

/-! ## 3. The points of a chart -/

section Chart

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  (𝓕 : BuildingFamily B P F₀) (L : BaseLoops B N)

/-- **The parameters `(ã(p), v)` and the maps `ũ`** of the points `p = (r, a, ũ, v)` of a chart. -/
theorem isFam_chart (m : ℕ) {K : Set (NodedSurface.sigma Y).S} (hK : ∀ x ∈ K, x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {p : (𝓕.PSp N hB) m} (hp : ((𝓕.PSp N hB).toBase m p).1 ∈ glueOpen hB) :
    IsFam K (m + 1) (fun p : (𝓕.PSp N hB) m => 𝓕.famPar ((𝓕.PSp N hB).toBase m p)) (fun p => mapOf δ 𝓕.𝔅 L hB ((𝓕.PSp N hB).toBase m p).1.2.2) p := by
  obtain ⟨V, U, D, h⟩ := 𝓕.exists_psp_parts N hB m
  have e : (fun p : (𝓕.PSp N hB) m => mapOf δ 𝓕.𝔅 L hB ((𝓕.PSp N hB).toBase m p).1.2.2) = fun p x => mapOf δ 𝓕.𝔅 L hB ((ZSp δ hB N).toBase m (V p)) x := funext fun p => by rw [(h p).1]
  rw [e]
  exact isFam_mapOf hB 𝓕.𝔅 L m (θ := fun _ x => x) (contDiffAt_pi.2 fun c => (𝓕.contDiffAt_famPar m hp c).of_le (by exact_mod_cast le_top)) V.contDiff.contDiffAt
    (fun x _ => contMDiffAt_snd) fun x hx => hK x hx

/-- **A function of `(ã(p), v)` and `ũ` which satisfies `LevelSmoothOn` is sc-smooth on the chart.** -/
theorem isScSmoothOn_chart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K : Set (NodedSurface.sigma Y).S} (hK : ∀ x ∈ K, x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts)
    {𝒰 : Set ((∀ c, (𝓕.S.G c).Param) × ((NodedSurface.sigma Y).S → ℝ × RN N))} {F : (∀ c, (𝓕.S.G c).Param) → ((NodedSurface.sigma Y).S → ℝ × RN N) → V} (h : LevelSmoothOn K 𝒰 F)
    {U : Set ((𝓕.PSp N hB) 0)} (hU : IsScDomain (𝓕.PSp N hB) U) (hg : ∀ p ∈ U, p.1 ∈ glueOpen hB) (hm : ∀ p ∈ U, (𝓕.famPar p, mapOf δ 𝓕.𝔅 L hB p.1.2.2) ∈ 𝒰) :
    IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const V) U fun p => F (𝓕.famPar p) (mapOf δ 𝓕.𝔅 L hB p.1.2.2) :=
  h.isScSmooth hU (fun l _ hz => isFam_chart 𝓕 L l hK (hg _ hz)) hm

end Chart

/-! ## 4. The glued maps on the core -/

section Core

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ → ℝ}

/-- For small gluing constants the interpolated map near a point which is not nodal is the given map. -/
theorem eventually_preVec_eq (hβ : IsCutoff β) {Z : Type*} [TopologicalSpace Z] {C : Z → PlumbingPar X} {q : Z → X.S} {z₀ : Z} (hC : ∀ x, ContinuousAt (fun z => (C z).at' x) z₀)
    (h0 : ∀ x, (C z₀).at' x = 0) (hq : ContinuousAt q z₀) (hn : q z₀ ∉ nodalPts X) : ∀ᶠ z in 𝓝 z₀, ∀ V : X.S → F, preVec 𝒟 (C z) β V (q z) = V (q z) := by
  have hne : ∀ x, q z₀ ∈ 𝒟.cdisk x 1 → 𝒟.chart x (q z₀) ≠ 0 := fun x hx h0 => hn (by
    have h3 : q z₀ = x.1 := (𝒟.chart x).injOn hx.1 (self_mem_cdisk (𝒟 := 𝒟) x zero_le_one).1 (h0.trans (𝒟.zero x).symm)
    exact h3 ▸ x.2)
  have hfin := (finite_nodalPts X).to_subtype
  have key : ∀ x, ∀ᶠ z in 𝓝 z₀, (C z).at' x ≠ 0 → q z ∈ 𝒟.disk x 1 → radius (𝒟.chart x (q z)) ≤ radius ((C z).at' x) / 2 - 1 := fun x => by
    by_cases h3 : q z₀ ∈ 𝒟.cdisk x 1
    · have h4 : ContinuousAt (fun z => radius (𝒟.chart x (q z))) z₀ :=
        ContinuousAt.comp (g := radius) (contDiffAt_radius (hne x h3)).continuousAt (((contMDiffAt_chart h3.1).continuousAt).comp hq)
      have h5 : ∀ᶠ z in 𝓝 z₀, ‖(C z).at' x‖ < Real.exp (-2 * Real.pi * (2 * (radius (𝒟.chart x (q z₀)) + 1) + 2)) :=
        (hC x).norm.eventually (gt_mem_nhds (by beta_reduce; rw [h0, norm_zero]; exact Real.exp_pos _))
      filter_upwards [h4.eventually (gt_mem_nhds (lt_add_one _)), h5] with z a b c _
      have := radius_ge c b.le
      linarith
    · filter_upwards [hq.eventually ((isClosed_cdisk x le_rfl).isOpen_compl.mem_nhds h3)] with z a _ b
      exact absurd (disk_subset_cdisk _ _ b) a
  filter_upwards [eventually_all.2 key] with z hz V
  by_cases hx : ∃ x, (C z).at' x ≠ 0 ∧ q z ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    rw [preVec_of_mem h0 hx, weight_eq_one hβ (hz x h0 hx), sub_self, zero_smul, add_zero, one_smul]
  · exact preVec_of_notMem fun x h0 hp => hx ⟨x, h0, hp⟩

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}

/-- **Near an element without gluing the glued map is `ũ`, up to the shift of the floor**, at the points near a point which is neither a puncture nor a nodal point. -/
theorem eventually_repVal_eq (hβ : IsCutoff β) {Z : Type*} [TopologicalSpace Z] {x : Z → (GSp δ hB N) 0} {z₀ : Z} {v₀ : (ZSp δ hB N) 0} (hx : ContinuousAt x z₀) (h0 : x z₀ = (0, 0, v₀))
    {c : I} {q : Z → (Y c).S} (hq : ContinuousAt q z₀) (hn : (⟨c, q z₀⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {f : Fin (B.top + 1)}
    (hf : (f : ℕ) = B.floor ⟨c, q z₀⟩) :
    ∀ᶠ z in 𝓝 z₀, tShift (-gluedShift (x z).1 f) (repVal 𝔅 L β (x z) ⟨c, q z⟩) = mapOf δ 𝔅 L hB (x z).2.2 ⟨c, q z⟩ := by
  have hg : GlueReg (hB := hB) (x z₀) := by
    rw [h0]; exact .of_mem (mem_glueDom_zero (a := 0) (fun e => (norm_zero (E := ℂ)).trans_lt (by norm_num)) v₀)
  have hC : ∀ y : nodalPts (Y c), ContinuousAt (fun z => (gluePar (x z) c).at' y) z₀ := fun y => by
    have h1 : ContinuousAt (fun z => glPar (x z) s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) z₀ :=
      ContinuousAt.comp (g := fun x : (GSp δ hB N) 0 => glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) (contDiffAt_glPar hB 0 (x := x z₀) hg.mem _).continuousAt hx
    refine (contDiff_gluingConst.continuous.continuousAt.comp h1).congr ?_
    filter_upwards [hx.eventually hg.eventually] with z a using (a.at_eq c y).symm
  have hC0 : ∀ y : nodalPts (Y c), (gluePar (x z₀) c).at' y = 0 := fun y => by
    rw [hg.at_eq, h0, show glPar (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0) _ = 0 from glPar_zero v₀ _, gluingConst_zero]
  have hmk : ContinuousAt (fun z => (⟨c, q z⟩ : (NodedSurface.sigma Y).S)) z₀ := ContinuousAt.comp (continuous_sigmaMk (σ := fun c => (Y c).S)).continuousAt hq
  filter_upwards [eventually_preVec_eq (F := Tgt N) (𝒟 := 𝔅.𝒟 c) hβ hC hC0 hq fun h => hn (Or.inr (mem_nodalPts_sigma.2 h)),
    hmk.eventually (hB.eventually_nhds fun h => hn (Or.inl h))] with z a b
  change tShift _ (preVec (𝔅.𝒟 c) (gluePar (x z) c) β (fun p => shiftedMap 𝔅 L (x z) ⟨c, p⟩) (q z)) = _
  rw [a, shiftedMap_apply 𝔅 L _ b.1, show flo hB ⟨c, q z⟩ = f from Fin.ext (b.2.trans hf.symm)]
  exact Prod.ext (by simp only [tShift]; ring) rfl

end Core

/-! ## 5. The equations of the constraints -/

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}
  {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0} {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S) {A' : Anchors B'} {ℛ' : RN N' → RN N'}
  (K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ') (hP : ↑K'.pts ⊆ P') (Φ : ∀ υ : (NodedSurface.sigma Y').S, D.WSp (preC D.e υ) → (Y (preC D.e υ)).S)

/-- The parameters `((ã, v), ξ)` of the equations: the gluing parameters and complex structures, and the coordinates of the points. -/
abbrev ConPar (_D : MoveData S) (K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ') : Type := (∀ c, (𝓕.S.G c).Param) × (K'.pts → E2)

/-- The point `x_z` in the core. -/
def conPtAt (b : ConPar D K') (z : K'.pts) : (NodedSurface.sigma Y).S := ⟨_, D.pt K' hP b.2 z⟩

/-- The point `φ⁻¹(υ)`, `υ` an anchor of `Ψ'`, in the core. -/
def ancPtAt (b : ConPar D K') (υ : (NodedSurface.sigma Y').S) : (NodedSurface.sigma Y).S := ⟨_, Φ υ (b.1 _, D.xiOf K' b.2 _)⟩

/-- **The equations of the constraints of `Ψ'`** for the map `u` on the surface of `Ψ` and the points with the coordinates `ξ`; the level is the average of the first component over the points `φ⁻¹(υ)`. -/
def conF (b : ConPar D K') (u : (NodedSurface.sigma Y).S → ℝ × RN N) (z : K'.pts) : (K'.type z.1).tgt :=
  (K'.type z.1).eqn ((u (conPtAt D K' hP b z)).1, Θ (u (conPtAt D K' hP b z)).2) (((A'.Υ (flo hB' z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ (flo hB' z.1), (u (ancPtAt D K' Φ b υ)).1)

variable [∀ c, Fintype (markedPieces B' P' c).marks]

/-- The parameters for which the points lie in `K` and depend smoothly on the parameters. -/
def conReg (K : Set (NodedSurface.sigma Y).S) : Set (ConPar D K') :=
  interior {b | (∀ z, conPtAt D K' hP b z ∈ K ∧ b.2 z ∈ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).target) ∧
    ∀ i, ∀ υ ∈ A'.Υ i, ancPtAt D K' Φ b υ ∈ K ∧ ContMDiffAt 𝓘(ℝ, D.WSp (preC D.e υ)) 𝓘(ℝ, E2) ∞ (Φ υ) (b.1 _, D.xiOf K' b.2 _)}

/-- The domain of the equations. -/
def conDom (K : Set (NodedSurface.sigma Y).S) : Set (ConPar D K' × ((NodedSurface.sigma Y).S → ℝ × RN N)) :=
  {q | q.1 ∈ conReg D K' hP Φ K ∧ ∀ z, Θ (q.2 (conPtAt D K' hP q.1 z)).2 ∈ (K'.type z.1).C.ψ.source}

theorem contMDiffAt_conPtAt {K : Set (NodedSurface.sigma Y).S} {b : ConPar D K'} (hb : b ∈ conReg D K' hP Φ K) (z : K'.pts) :
    ContMDiffAt 𝓘(ℝ, ConPar D K') 𝓘(ℝ, E2) ∞ (fun b => conPtAt D K' hP b z) b := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (b.2 z) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞)).contMDiffAt ((chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).open_target.mem_nhds ((interior_subset hb).1 z).2)
  have h2 : ContMDiffAt 𝓘(ℝ, ConPar D K') 𝓘(ℝ, E2) ∞ (fun b : ConPar D K' => D.pt K' hP b.2 z) b :=
    ContMDiffAt.comp b (f := fun b : ConPar D K' => b.2 z) h1 (contDiff_pi.1 contDiff_snd z).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp (g := fun y : (Y (preC D.e z.1)).S => (⟨_, y⟩ : (NodedSurface.sigma Y).S)) b (contMDiff_sigmaMk' (k := ∞) _).contMDiffAt h2

theorem contDiff_xiOf (c : I) : ContDiff ℝ ∞ fun ξ : K'.pts → E2 => D.xiOf K' ξ c := contDiff_pi.2 fun i => by
  unfold MoveData.xiOf
  split_ifs with h
  · exact contDiff_apply ℝ E2 _
  · exact contDiff_const

theorem contDiff_wOf (c : I) : ContDiff ℝ ∞ fun b : ConPar D K' => ((b.1 c, D.xiOf K' b.2 c) : D.WSp c) :=
  (contDiff_pi.1 contDiff_fst c).prodMk ((contDiff_xiOf D K' c).comp contDiff_snd)

theorem contMDiffAt_ancPtAt {K : Set (NodedSurface.sigma Y).S} {b : ConPar D K'} (hb : b ∈ conReg D K' hP Φ K) {i : Fin (B'.top + 1)} {υ : (NodedSurface.sigma Y').S} (hυ : υ ∈ A'.Υ i) :
    ContMDiffAt 𝓘(ℝ, ConPar D K') 𝓘(ℝ, E2) ∞ (fun b => ancPtAt D K' Φ b υ) b := by
  have h2 := ContMDiffAt.comp b (f := fun b : ConPar D K' => ((b.1 _, D.xiOf K' b.2 _) : D.WSp (preC D.e υ))) ((interior_subset hb).2 i υ hυ).2 (contDiff_wOf D K' _).contDiffAt.contMDiffAt
  exact ContMDiffAt.comp (g := fun y : (Y (preC D.e υ)).S => (⟨_, y⟩ : (NodedSurface.sigma Y).S)) b (contMDiff_sigmaMk' (k := ∞) _).contMDiffAt h2

/-- **The equations of the constraints satisfy `LevelSmoothOn`.** -/
theorem levelSmoothOn_conF (hΘ : ContDiff ℝ ∞ Θ) (K : Set (NodedSurface.sigma Y).S) : LevelSmoothOn K (conDom D K' hP Φ K) (conF D K' hP Φ) := by
  have ho : IsOpen (conReg D K' hP Φ K) := isOpen_interior
  have e1 : ∀ z, LevelSmoothOn K {q : ConPar D K' × ((NodedSurface.sigma Y).S → ℝ × RN N) | q.1 ∈ conReg D K' hP Φ K} fun b u => u (conPtAt D K' hP b z) := fun z =>
    levelSmoothOn_eval ho (fun b hb => contMDiffAt_conPtAt D K' hP Φ hb z) fun b hb => ((interior_subset hb).1 z).1
  have e2 : ∀ i, ∀ υ ∈ A'.Υ i, LevelSmoothOn K {q : ConPar D K' × ((NodedSurface.sigma Y).S → ℝ × RN N) | q.1 ∈ conReg D K' hP Φ K} fun b u => u (ancPtAt D K' Φ b υ) := fun i υ hυ =>
    levelSmoothOn_eval ho (fun b hb => contMDiffAt_ancPtAt D K' hP Φ hb hυ) fun b hb => ((interior_subset hb).2 i υ hυ).1
  have hd : IsDom K (conDom D K' hP Φ K) := by
    have h1 := (isDom_par (K := K) (M := ℝ × RN N) ho).inter (IsDom.forall fun z =>
      (e1 z).preimage (((K'.type z.1).C.ψ.open_source).preimage (hΘ.continuous.comp continuous_snd)))
    exact ⟨fun hf h0 => (h1.isOpen hf ⟨h0.1, fun z => ⟨h0.1, h0.2 z⟩⟩).mono fun _ h => ⟨h.1, fun z => (h.2 z).2⟩,
      fun h0 he => have h2 := h1.congr ⟨h0.1, fun z => ⟨h0.1, h0.2 z⟩⟩ he; ⟨h2.1, fun z => (h2.2 z).2⟩⟩
  have hs : conDom D K' hP Φ K ⊆ {q | q.1 ∈ conReg D K' hP Φ K} := fun _ h => h.1
  refine LevelSmoothOn.pi hd fun z => ?_
  have h1 : LevelSmoothOn K (conDom D K' hP Φ K) fun b u => ((u (conPtAt D K' hP b z)).1, Θ (u (conPtAt D K' hP b z)).2) :=
    ((e1 z).mono hd hs).smooth_comp (g := fun w : ℝ × RN N => (w.1, Θ w.2)) fun _ _ _ => (contDiff_fst.prodMk (hΘ.comp contDiff_snd)).contDiffAt
  have h2 : LevelSmoothOn K (conDom D K' hP Φ K) fun b u => ((A'.Υ (flo hB' z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ (flo hB' z.1), (u (ancPtAt D K' Φ b υ)).1 :=
    LevelSmoothOn.mul ((levelSmoothOn_const _).mono hd fun _ _ => mem_univ _)
      (LevelSmoothOn.sum _ hd fun υ hυ => ((e2 _ υ hυ).mono hd hs).clm_comp (ContinuousLinearMap.fst ℝ ℝ (RN N)))
  exact (h1.prodMk h2).smooth_comp (g := fun q : (ℝ × RN N') × ℝ => (K'.type z.1).eqn q.1 q.2) fun b u h => (K'.type z.1).contDiffAt_eqn (h.2 z)

end SFT.Perturbation
