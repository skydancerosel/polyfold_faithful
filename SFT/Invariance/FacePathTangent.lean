import SFT.Hamiltonian.IndexFace
import SFT.Hamiltonian.FaceBlockBranches
import SFT.Invariance.GermShift

/-!
# The tangent space along the variations in a face

Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147); the degeneracy index and the reduced tangent space are those of Hofer–Wysocki–Zehnder, Polyfold and Fredholm Theory (2021). Let `g(u)` be the variations with `r = 0` of an object `x`, in a system of compatible charts, and `x' = g(u₀)` with `u₀` smooth, where the point `p₀ + (0, u₀)` lies in the retract.

* `FaceSetup.tangent_r_shift_iff`: the tangent vectors at `x'` with `r = 0` are the ones along the variations.
* **`FaceSetup.outL_eq_zero_iff_dg`**, `FaceSetup.not_isInwardVec`: the linear form `-r` is zero exactly on the range of `Dg`, and not positive on the inward vectors.
* `FaceSetup.dgb_eq_zero_of_dg`: the variations of the parts are determined to first order by `Dg`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

/-- **An inward vector does not decrease a coordinate which is `0` at the point and not negative on the quadrant.** -/
theorem nonneg_of_quadrant {F W : ScBanach} {k : ℕ} (T : ScIso F ((ScBanach.const (Fin k → ℝ)).prod W)) {C : Set (F 0)} (hC : C = T 0 ⁻¹' quadrant k W 0) {p v : F 0} (hp : p ∈ C) (hv : ∀ i, (T 0 p).1 i = 0 → 0 ≤ (T 0 v).1 i)
    (l : F 0 →ₗ[ℝ] ℝ) (hl : ∀ q ∈ C, 0 ≤ l q) (h0 : l p = 0) : 0 ≤ l v := by
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ (T 0 p).1 i + s * (T 0 v).1 i := by
    refine eventually_all.2 fun i => ?_
    have h2 : 0 ≤ (T 0 p).1 i := by rw [hC] at hp; exact hp i
    rcases h2.eq_or_lt with h3 | h3
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← h3, zero_add]
      exact mul_nonneg (le_of_lt hs) (hv i h3.symm)
    · have h4 : Tendsto (fun s : ℝ => (T 0 p).1 i + s * (T 0 v).1 i) (𝓝 0) (𝓝 ((T 0 p).1 i + 0 * (T 0 v).1 i)) := (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      rw [zero_mul, add_zero] at h4
      exact (h4.eventually (lt_mem_nhds h3)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨s, h2, hs⟩ := (h1.and self_mem_nhdsWithin).exists
  have h3 : p + s • v ∈ C := by
    rw [hC]
    intro i
    have h4 : (T 0 (p + s • v)).1 i = (T 0 p).1 i + s * (T 0 v).1 i := by rw [map_add, map_smul]; rfl
    exact (h2 i).trans h4.ge
  have h4 := hl _ h3
  rw [map_add, map_smul, h0, zero_add, smul_eq_mul] at h4
  exact nonneg_of_mul_nonneg_right h4 hs

/-- The sum of the coordinates. -/
def sumL (k : ℕ) : (Fin k → ℝ) →L[ℝ] ℝ := ∑ m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) m

theorem sumL_apply {k : ℕ} (r : Fin k → ℝ) : sumL k r = ∑ m, r m := by simp [sumL]

theorem sumL_eq_zero_iff {k : ℕ} (hk : k = 1) (r : Fin k → ℝ) : sumL k r = 0 ↔ r = 0 := by
  subst hk
  rw [sumL_apply, Fin.sum_univ_one]
  exact ⟨fun h => funext fun m => by rw [Subsingleton.elim m 0]; exact h, fun h => congrFun h _⟩

/-- The range of `Dg(0)` in terms of the values. -/
theorem exists_dg_eq_iff {A : SEP} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (t : ↥(𝔤.point hx).T) :
    (∃ v, 𝔤.dg hx v = t) ↔ ∃ v, scDeriv 𝔤.U 𝔤.g 0 v = t.1 := exists_congr fun _ => Subtype.ext_iff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hO : F.X.center + F.X.ins 0 u₀ ∈ F.X.O) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G Λ).pt u₀)

theorem ins_smooth {F : FaceSetup a x 𝒥} {u₀ : F.X.Var 0} (h₀ : u₀ ∈ F.X.Var.smooth) : F.X.ins 0 u₀ ∈ F.X.Sp.smooth := by
  refine ((F.X.Sp).mem_smooth_iff).2 fun m => ?_
  obtain ⟨y, hy⟩ := ((F.X.Var).mem_smooth_iff).1 h₀ m
  exact ⟨F.X.ins m y, (F.X.ins.toBase_comm m y).trans (congrArg (F.X.ins 0) hy)⟩

include hO in
theorem var_eq_add : F.X.var u₀ = F.X.center + F.X.ins 0 u₀ := F.X.retr.apply_eq_self_of_mem_retract hO

include hu hx in
theorem mem_source_shift : a.S.A.X.PObj.levelVal 1 x' ∈ F.T.chart.φ.source := hx ▸ F.T.chart.φ.symm_mapsTo ((F.germ G Λ).maps_g hu)

include hu hx hO in
/-- The point of the chart over `x' = g(u₀)`. -/
theorem chart_shift : F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x') = F.X.center + F.X.ins 0 u₀ := by
  rw [hx]
  exact (F.T.chart.φ.apply_symm_apply ((F.germ G Λ).maps_g hu)).trans (var_eq_add hO)

/-- The point of the chart over `x'`, on the level 1. -/
abbrev zAt (F : FaceSetup a x 𝒥) (x' : a.S.A.X.PObj.Level 1) : F.X.Sp 1 := levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x')

include hu hx hO in
theorem toBase_zAt : F.X.Sp.toBase 1 (F.zAt x') = F.X.center + F.X.ins 0 u₀ :=
  (a.S.A.X.PObj.toBase_levelLift F.T.chart.isChart (mem_source_shift G Λ hu hx) (levelVal_mem x')).trans (chart_shift G Λ hu hO hx)

include hu h₀ hO hx in
/-- **The derivative of the variation at `u₀`** is the derivative of the retraction in the directions with `r = 0`. -/
theorem scDeriv_var_shift (v : F.X.Var 0) : scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 v = scDeriv F.X.retr.U F.X.retr (F.zAt x') (F.X.ins 0 v) := by
  have hU'o : IsOpen {u | u₀ + u ∈ U} := G.isOpen.preimage (continuous_const.add continuous_id)
  have hz : (0 : F.X.Var 0) ∈ {u | u₀ + u ∈ U} := (congrArg (· ∈ U) (add_zero u₀)).mpr hu
  have hU := relOpen_univ' hU'o
  have h0 : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet {u | u₀ + u ∈ U} 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact hz
  have hs : F.X.center + F.X.ins 0 u₀ ∈ F.X.Sp.smooth := Submodule.add_mem _ (F.X.center_smooth F.smooth_center) (ins_smooth h₀)
  have h1 := scDeriv_add_const (V := F.X.Var) (F := F.X.Sp) hU'o hz hs (F.X.ins.isScSmooth hU.isScDomain) v
  have e1 : ∀ u, F.X.ins 0 u + (F.X.center + F.X.ins 0 u₀) = F.X.center + F.X.ins 0 (u₀ + u) := fun u => by rw [map_add]; abel
  have hm : MapsTo (fun u => F.X.ins 0 u + (F.X.center + F.X.ins 0 u₀)) {u | u₀ + u ∈ U} F.X.retr.U := fun u hu => (congrArg (· ∈ F.X.retr.U) (e1 u)).mpr (G.var hu)
  have h2 := scDeriv_comp_apply' hU F.X.retr.relOpen h1.1.isSc1 F.X.retr.isScSmooth.isSc1 hm h0 v
  have h3 : levelMap (fun u : F.X.Var 0 => F.X.ins 0 u + (F.X.center + F.X.ins 0 u₀)) 1 (0 : F.X.Var 1) = F.zAt x' := levelMap_eq_of_toBase_eq (by rw [toBase_zAt G Λ hu hO hx, map_zero, map_zero, zero_add])
  have h4 : (F.X.retr ∘ fun u : F.X.Var 0 => F.X.ins 0 u + (F.X.center + F.X.ins 0 u₀)) = fun u => F.X.var (u₀ + u) := funext fun u => congrArg F.X.retr (e1 u)
  rw [h3, h4, h1.2, F.X.ins.scDeriv_eq hU.isScDomain h0] at h2
  exact h2.symm

include hu hx hO in
/-- **The tangent vectors at `x' = g(u₀)` with `r = 0` are the ones along the variations.** -/
theorem tangent_r_shift_iff (h₀ : u₀ ∈ F.X.Var.smooth) (α : a.S.A.X.PObj.tangentFiber x') : F.rOp 0 (fiberCoord F.T.chart.isChart (mem_source_shift G Λ hu hx) α) = 0 ↔
    ∃ v : F.X.Var 0, scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 v = fiberCoord F.T.chart.isChart (mem_source_shift G Λ hu hx) α := by
  have hzR : F.X.Sp.toBase 1 (F.zAt x') ∈ F.X.retr.retract := by rw [toBase_zAt G Λ hu hO hx]; exact hO
  constructor
  · intro h
    set w : F.X.Sp 0 := fiberCoord F.T.chart.isChart (mem_source_shift G Λ hu hx) α with hw
    obtain ⟨ζ, hζ⟩ := mem_range_scDeriv_of_model F.T.chart F.X.retr (fun p hp => (F.T.mem_chart_O.1 hp).choose) (mem_source_shift G Λ hu hx) α
    have h1 : scDeriv F.X.retr.U F.X.retr (F.zAt x') w = w := by
      rw [hw, ← hζ]
      exact scDeriv_retr_idem F.X.retr hzR ζ
    refine ⟨(w.1.2, w.2), ?_⟩
    rw [scDeriv_var_shift G Λ hu h₀ hO hx]
    have h2 : F.X.ins 0 (w.1.2, w.2) = w := Prod.ext (Prod.ext h.symm rfl) rfl
    rw [h2, h1]
  · rintro ⟨v, hv⟩
    rw [← hv, scDeriv_var_shift G Λ hu h₀ hO hx]
    exact op_scDeriv_retr F.X.retr F.rOp (fun p _ => F.X.retr_r p) hzR _

include G hu h₀ in
/-- **The variations of the parts at `u₀` are determined to first order by the variation of the building.** -/
theorem deriv_gb_shift {v : F.X.Var 0} (h : scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 v = 0) (b : 𝒥) : scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) {u | u₀ + u ∈ U} (fun u => F.gb b (u₀ + u)) 0 v = 0 := by
  have hU'o : IsOpen {u | u₀ + u ∈ U} := G.isOpen.preimage (continuous_const.add continuous_id)
  have hz : (0 : F.X.Var 0) ∈ {u | u₀ + u ∈ U} := (congrArg (· ∈ U) (add_zero u₀)).mpr hu
  have hU := (relOpen_univ' hU'o).isScDomain
  have h0 : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet {u | u₀ + u ∈ U} 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact hz
  have hg : IsScSmooth (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) := IsScSmooth.comp (F := F.X.Var) (g := F.X.var) hU (relOpen_univ' G.isOpen).isScDomain G.smooth_g (isScSmooth_const_add hU'o h₀) fun _ h => h
  have h1 := scDeriv_comp hU (isScDomain_univ _) hg.isSc1 (F.𝔮 b).isScSmooth_res.isSc1 (mapsTo_univ _ _) h0
  have h2 : IsScSmooth (E := F.X.Var) (F := (F.Xb b).Sp) {u | u₀ + u ∈ U} ((F.𝔮 b).res ∘ fun u => F.X.var (u₀ + u)) := IsScSmooth.comp hU (isScDomain_univ _) (F.𝔮 b).isScSmooth_res hg (mapsTo_univ _ _)
  have h3 := scDeriv_comp hU (F.Xb b).retr.isScDomain h2.isSc1 (F.Xb b).retr.isScSmooth.isSc1 (fun u hu => (G.varb b hu).2) h0
  refine (congrArg (fun T : F.X.Var 0 →L[ℝ] (F.Xb b).Sp 0 => T v) h3).trans ?_
  refine (congrArg (scDeriv (F.Xb b).retr.U (F.Xb b).retr _) ((congrArg (fun T : F.X.Var 0 →L[ℝ] (F.Xb b).Sp 0 => T v) h1).trans ?_)).trans (map_zero _)
  exact (congrArg (scDeriv univ (F.𝔮 b).res _) h).trans (map_zero _)

/-! ## 3. The linear form `-r` -/

/-- **The linear form `-r`** on the space of the chart (the sum over the interfaces; there is one interface in the application). -/
def outL (F : FaceSetup a x 𝒥) : F.X.Sp 0 →L[ℝ] ℝ := -((sumL F.B.top).comp (F.rOp 0))

theorem outL_apply (p : F.X.Sp 0) : F.outL p = -sumL F.B.top (F.rOp 0 p) := rfl

theorem outL_eq_zero_iff (h1 : F.B.top = 1) (p : F.X.Sp 0) : F.outL p = 0 ↔ F.rOp 0 p = 0 := by
  rw [outL_apply, neg_eq_zero]
  exact sumL_eq_zero_iff h1 _

variable (h1 : F.B.top = 1) {xb' : 𝒥 → a.S.A.X.PObj.Level 1} (hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀)

include hO h1 h₀ in
theorem outL_eq_zero_iff_deriv {t : F.X.Sp 0} (ht : ∃ α : a.S.A.X.PObj.tangentFiber x', fiberCoord F.T.chart.isChart (mem_source_shift G Λ hu hx) α = t) :
    F.outL t = 0 ↔ ∃ v : F.X.Var 0, scDeriv (E := F.X.Var) (F := F.X.Sp) {u | u₀ + u ∈ U} (fun u => F.X.var (u₀ + u)) 0 v = t := by
  obtain ⟨α, rfl⟩ := ht
  exact (outL_eq_zero_iff h1 _).trans (tangent_r_shift_iff G Λ hu hO hx h₀ α)

/-- The vectors of the tangent space in the chart point of the shifted germ. -/
theorem exists_fiberCoord_shift (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (t : ↥((F.germShift G Λ hu h₀ hx hxb).point hys).T) :
    ∃ α : a.S.A.X.PObj.tangentFiber x', fiberCoord F.T.chart.isChart (mem_source_shift G Λ hu hx) α = t.1 := exists_chartVec_eq (A := a.S.A) (x := x') ((F.germShift G Λ hu h₀ hx hxb).point hys) rfl t

include hO h1 in
/-- **`-r` is zero exactly on the range of `Dg`**, at `x' = g(u₀)`. -/
theorem outL_eq_zero_iff_dg (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (t : ↥((F.germShift G Λ hu h₀ hx hxb).point hys).T) : F.outL t.1 = 0 ↔ ∃ v, (F.germShift G Λ hu h₀ hx hxb).dg hys v = t :=
  (outL_eq_zero_iff_deriv G Λ hu h₀ hO hx h1 (exists_fiberCoord_shift G Λ hu h₀ hx hxb hys t)).trans (exists_dg_eq_iff (F.germShift G Λ hu h₀ hx hxb) hys t).symm

/-- **The derivatives of the parts vanish where `Dg` does**, at `x' = g(u₀)`. -/
theorem dgb_eq_zero_of_dg (hys : a.S.A.X.PObj.levelVal 1 x' ∈ a.S.A.X.PObj.smoothSet) (hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (xb' b) ∈ a.S.A.X.PObj.smoothSet) (v : F.X.Var 0) (h : (F.germShift G Λ hu h₀ hx hxb).dg hys v = 0) (b : 𝒥) :
    (F.germShift G Λ hu h₀ hx hxb).dgb hyb b v = 0 := Subtype.ext (deriv_gb_shift G hu h₀ (congrArg Subtype.val h) b)

include G Λ hu hO hx in
/-- **`-r` is not positive on the inward vectors**, at `x' = g(u₀)`. -/
theorem not_isInwardVec (α : a.S.A.X.PObj.tangentFiber x') {t : F.X.Sp 0} (ht : t = chartVec F.T.chart.isChart α.1) (h : 0 < F.outL t) : ¬ a.S.A.X.PObj.IsInwardVec (a.S.A.X.PObj.levelVal 1 x') α.1 := by
  intro h2
  obtain ⟨n, W, T, hT⟩ := F.T.chart.φ.model.isPartialQuadrant
  let c : a.S.A.X.PObj.PresentedChart (a.S.A.X.PObj.levelVal 1 x') := ⟨F.T.chart.φ, F.T.chart.isChart, mem_source_shift G Λ hu hx, n, W, T, hT⟩
  have hc := chart_shift G Λ hu hO hx
  have h3 := (isInwardVec_iff c (congrArg _ α.2)).1 h2
  have h4 : ∀ m, 0 ≤ t.1.1 m := fun m => by
    refine nonneg_of_quadrant T (C := F.T.chart.φ.model.C) hT (p := F.T.chart.φ (a.S.A.X.PObj.levelVal 1 x')) (v := t) ?_ (fun i hi => ?_) ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin F.B.top => ℝ) m).comp (F.rOp 0 : F.X.Sp 0 →ₗ[ℝ] _)) (fun q hq => hq m) ?_
    · rw [hc]; exact fun m => (add_zero (0 : ℝ)).ge
    · rw [ht]; exact h3 i hi
    · rw [hc]; exact add_zero (0 : ℝ)
  have h5 : sumL F.B.top (F.rOp 0 t) = ∑ m, t.1.1 m := sumL_apply _
  rw [outL_apply, h5] at h
  linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => h4 m]

end FaceSetup

end SFT
