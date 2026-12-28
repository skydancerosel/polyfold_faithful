import SFT.Invariance.SphereKernel
import SFT.Invariance.SpherePairMap
import SFT.Invariance.SphereGermOperators
import SFT.Invariance.ChartPairSupports

/-!
# The variations which move the value on the marked sphere

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 12 and 18; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

Let `X` be a chart which is adapted to the marked sphere `C`, and let the map at the centre be constant on `C` with the value `q₀`. For `η ∈ T_{q₀} Q` the field which is `(0, η)` on `C` and `0` off `C` is the field of a variation of the centre.

* `ChartData.IsSphereChart.slideOp`: these variations as an operator; **`dVar_slide`**: the derivative of the variations in this direction.
* `scDeriv_rep_slide`: the derivative of the map which replaces the value on `C` is `0` in this direction.
* `evF_slide`: the derivative of the section in this direction is `0` on `C`.
* **`exists_operator_slide`**: if the multisection does not depend on the value on `C`, then every operator of the linearization is `0` in this direction.
* **`exists_eq_zero_on_sphere`**: a vector `L τ` which vanishes on `C` is the image under `L` of a tangent vector whose field is `0` on `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

omit [FiniteDimensional ℝ E] [T2Space Q] in
/-- A smooth map to a vector space in the chart at a point. -/
theorem exists_chart_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : Q → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (q₀ : Q) :
    ∃ (W : Set E) (ψ : E → Q), IsOpen W ∧ (0 : E) ∈ W ∧ ContDiffOn ℝ ∞ (fun ζ => e (ψ ζ)) W ∧ ContinuousAt ψ 0 ∧ ψ 0 = q₀ ∧ HasFDerivAt (fun ζ => e (ψ ζ)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q₀) 0 := by
  set c := extChartAt 𝓘(ℝ, E) q₀ with hc
  have hadd : Continuous fun ζ : E => c q₀ + ζ := continuous_const.add continuous_id
  refine ⟨(fun ζ => c q₀ + ζ) ⁻¹' c.target, fun ζ => c.symm (c q₀ + ζ), (isOpen_extChartAt_target q₀).preimage hadd, ?_, ?_, ?_, ?_, ?_⟩
  · change c q₀ + 0 ∈ c.target
    rw [add_zero]; exact mem_extChartAt_target q₀
  · have h1 := he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) q₀)
    have h2 := contMDiffOn_iff_contDiffOn.1 h1
    exact h2.comp ((contDiff_const.add contDiff_id).contDiffOn) fun ζ hζ => hζ
  · refine ContinuousAt.comp (g := c.symm) (f := fun ζ => c q₀ + ζ) ?_ hadd.continuousAt
    rw [add_zero]; exact continuousAt_extChartAt_symm q₀
  · change c.symm (c q₀ + 0) = q₀
    rw [add_zero]; exact extChartAt_to_inv q₀
  · have h1 := ((he q₀).mdifferentiableAt (by simp)).hasMFDerivAt.2
    have h2 : HasFDerivAt (fun w => e (c.symm w)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q₀) (c q₀) := by
      have h3 : HasFDerivWithinAt (F := V) (E := E) (fun w => e (c.symm w)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q₀) (range (𝓘(ℝ, E) : E → E)) (c q₀) := h1
      rw [show range (𝓘(ℝ, E) : E → E) = univ by simp] at h3
      exact hasFDerivWithinAt_univ.1 h3
    have h4 : HasFDerivAt (fun ζ : E => c q₀ + ζ) (ContinuousLinearMap.id ℝ E) 0 := (hasFDerivAt_id 0).const_add _
    have h5 : HasFDerivAt (fun w => e (c.symm w)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q₀) (c q₀ + 0) := by rw [add_zero]; exact h2
    exact h5.comp 0 h4

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

open Classical in
include hX in
theorem exists_slideOp₀ : ∃ T : ScOperator (ScBanach.const (RN X.N)) ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)), ∀ m (w : RN X.N) y, (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) m y (T m w) = if y ∈ X.sph then (0, w) else 0 := by
  have hC := hX.levelPart.free
  have h0 : ∀ x ∈ (endSystem δ X.hB).pts, x ∉ X.sph := fun x hx => hC.notMem_of_pts X.hB hx
  obtain ⟨T, hT⟩ := EndSystem.exists_constOp (endSystem δ X.hB) (Nat.le_succ 2) (fun y => if y ∈ X.sph then ContinuousLinearMap.inr ℝ ℝ (RN X.N) else 0)
    (fun v => (hC.contMDiff_ind ((0 : ℝ), v) 0).congr fun y => by split_ifs <;> rfl)
    (fun x hx => (hC.near_pts X.hB (ContinuousLinearMap.inr ℝ ℝ (RN X.N)) 0 hx).mono fun y hy => hy.trans (if_neg (h0 x hx)).symm)
    (fun x hx => if_neg (h0 x (Or.inl hx)))
    fun x y hxy => (if_neg (h0 x (Or.inr ⟨_, hxy, Sym2.mem_mk_left _ _⟩))).trans (if_neg (h0 y (Or.inr ⟨_, hxy, Sym2.mem_mk_right _ _⟩))).symm
  exact ⟨T, fun m w y => (hT m w y).trans (by split_ifs <;> rfl)⟩

/-- **The variation with the field `(0, w)` on the marked sphere** and `0` off it. -/
def slideOp : ScOperator (ScBanach.const (RN X.N)) X.Var where
  lvl m := ((0 : RN X.N →L[ℝ] (FloorNode X.B → ℂ)).prod ((0 : RN X.N →L[ℝ] NPar X.B).prod (hX.exists_slideOp₀.choose m))).prod (0 : RN X.N →L[ℝ] X.𝓕.DefPar)
  incl_comm m c := Prod.ext (Prod.ext rfl (Prod.ext rfl (hX.exists_slideOp₀.choose.incl_comm m c))) rfl

theorem slideOp_a (w : RN X.N) : (hX.slideOp 0 w).1.1 = 0 := rfl
theorem slideOp_par (w : RN X.N) : ZSp.par (hX.slideOp 0 w).1.2 = 0 := rfl
theorem slideOp_def (w : RN X.N) : (hX.slideOp 0 w).2 = 0 := rfl
open Classical in
theorem ev_slideOp (w : RN X.N) (y : X.Srf.S) : (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest (hX.slideOp 0 w).1.2) = if y ∈ X.sph then (0, w) else 0 := hX.exists_slideOp₀.choose_spec 0 w y

variable {q₀ : Q} (h₀ : ∀ y ∈ X.sph, mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y = (X.lam i, X.L.emb q₀))
include h₀

/-- The centre with the value `q` on the sphere. -/
theorem rep_center_eq (q : Q) : hX.rep q X.center = X.center + X.ins 0 (hX.slideOp 0 (X.L.emb q - X.L.emb q₀)) := by
  classical
  refine Prod.ext (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm ?_)) (add_zero _).symm
  change replL hX.levelPart X.𝓕.𝔅 X.L q X.v₀ = X.v₀ + (hX.slideOp 0 (X.L.emb q - X.L.emb q₀)).1.2
  refine Constraints.ext_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (add_zero _).symm fun y _ => ?_
  have h1 : X.v₀ + (hX.slideOp 0 (X.L.emb q - X.L.emb q₀)).1.2 = pert (ZSp.rest (hX.slideOp 0 (X.L.emb q - X.L.emb q₀)).1.2) X.v₀ := ZSp.ext (add_zero _) rfl
  rw [h1, mapOf_pert, hX.ev_slideOp]
  by_cases hy : y ∈ X.sph
  · rw [mapOf_replL_mem hX.levelPart X.𝓕.𝔅 X.L q _ hy, if_pos hy, h₀ y hy]
    exact Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
  · rw [mapOf_replL_notMem hX.levelPart X.𝓕.𝔅 X.L q _ hy, if_neg hy, add_zero]

/-- **For `q` near `q₀` the centre with the value `q` lies in the chart.** -/
theorem eventually_rep_center_mem : ∀ᶠ q in 𝓝 q₀, hX.rep q X.center ∈ X.O := by
  have hq : Continuous fun q => hX.rep q X.center := by
    rw [funext (hX.rep_center_eq h₀)]
    exact continuous_const.add ((X.ins 0).continuous.comp ((hX.slideOp 0).continuous.comp (X.L.embedding.continuous.sub continuous_const)))
  have hq0 : hX.rep q₀ X.center = X.center := by rw [hX.rep_center_eq h₀, sub_self, map_zero, map_zero, add_zero]
  have hO := ChartData.mem_O_iff.1 X.center_mem
  obtain ⟨W, hW, hWe⟩ := (isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB).2
  have h2 : Continuous fun q => (hX.rep q X.center).1.2.2 := continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hq))
  have e1 : ∀ᶠ q in 𝓝 q₀, hX.rep q X.center ∈ X.U := hq.continuousAt.eventually (X.isOpen_U.mem_nhds (by change hX.rep q₀ X.center ∈ X.U; rw [hq0]; exact hO.1.1))
  have e2 : ∀ᶠ q in 𝓝 q₀, (hX.rep q X.center).1 ∈ W := (continuous_fst.comp hq).continuousAt.eventually (hW.mem_nhds (by
    change (hX.rep q₀ X.center).1 ∈ W
    rw [hq0]; exact (hWe ▸ hO.1.2.1).1))
  have e3 : ∀ᶠ q in 𝓝 q₀, (hX.rep q X.center).1.2.2 ∈ X.K.dom X.L X.hB := h2.continuousAt.eventually ((Constraints.isOpen_dom (K := X.K) (L := X.L) (hB := X.hB)).mem_nhds (by change (hX.rep q₀ X.center).1.2.2 ∈ _; rw [hq0]; exact hO.1.2.2.1))
  filter_upwards [e1, e2, e3] with q h3 h4 h5
  refine ChartData.mem_O_iff.2 ⟨⟨h3, by rw [hWe]; exact ⟨h4, fun m => le_rfl⟩, h5, ?_, ?_⟩, ?_⟩
  · rw [hX.tgt_rep, hO.1.2.2.2.1]; rfl
  · refine Constraints.kap_eq_of_sat h5 (Constraints.sat_replL hX.levelPart q hX.pts_notMem ?_)
    have h6 := Constraints.sat_kap (K := X.K) (L := X.L) (hB := X.hB) hO.1.2.2.1
    rwa [hO.1.2.2.2.2] at h6
  · exact (anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q X.v₀).trans hO.2

/-- **The variations in the direction of `T_{q₀} Q`** on the marked sphere: along the family of the values `ψ(ζ)` near `q₀` the variation is `ρ_{ψ(ζ)}(p₀)`. -/
theorem exists_slideFamily (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : ∃ (W : Set E) (ψ : E → Q) (φ : E → X.Var 0), IsOpen W ∧ (0 : E) ∈ W ∧ IsScSmooth (E := ScBanach.const E) (F := X.Var) W φ ∧ φ 0 = 0 ∧ MapsTo φ W X.varDom ∧
    (∀ ζ ∈ W, X.var (φ ζ) = hX.rep (ψ ζ) X.center) ∧ (∀ ζ ∈ W, X.var (φ ζ) = X.center + X.ins 0 (φ ζ)) ∧
    ∀ η : E, scDeriv (E := ScBanach.const E) (F := X.Var) W φ 0 η = hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η) := by
  obtain ⟨W₀, ψ, hW₀, h0W₀, hsm, hc, hψ0, hd⟩ := exists_chart_family X.L.smooth q₀
  have h1 : ∀ᶠ ζ in 𝓝 (0 : E), hX.rep (ψ ζ) X.center ∈ X.O := by
    have h2 := hX.eventually_rep_center_mem h₀
    rw [← hψ0] at h2
    exact hc.eventually h2
  obtain ⟨W₁, hW₁, hW₁o, h0W₁⟩ := _root_.mem_nhds_iff.1 (inter_mem h1 (hW₀.mem_nhds h0W₀))
  let g : E → RN X.N := fun ζ => X.L.emb (ψ ζ) - X.L.emb q₀
  let φ : E → X.Var 0 := fun ζ => hX.slideOp 0 (g ζ)
  have hWd : IsScDomain (ScBanach.const E) W₁ := (relOpen_univ' (V := ScBanach.const E) hW₁o).isScDomain
  have hg : ContDiffOn ℝ ∞ g W₁ := (hsm.mono fun ζ hζ => (hW₁ hζ).2).sub contDiffOn_const
  have hgs : IsScSmooth (E := ScBanach.const E) (F := ScBanach.const (RN X.N)) W₁ g := IsScSmooth.of_contDiffOn_finiteDimensional hWd hg
  have hTs := hX.slideOp.isScSmooth (isScDomain_univ (ScBanach.const (RN X.N)))
  have hφ : IsScSmooth (E := ScBanach.const E) (F := X.Var) W₁ φ := IsScSmooth.comp hWd (isScDomain_univ _) hTs hgs (mapsTo_univ _ _)
  have hrep : ∀ ζ, hX.rep (ψ ζ) X.center = X.center + X.ins 0 (φ ζ) := fun ζ => hX.rep_center_eq h₀ (ψ ζ)
  have hO : ∀ ζ ∈ W₁, X.center + X.ins 0 (φ ζ) ∈ X.O := fun ζ hζ => hrep ζ ▸ (hW₁ hζ).1
  have hvar : ∀ ζ ∈ W₁, X.var (φ ζ) = X.center + X.ins 0 (φ ζ) := fun ζ hζ => X.retr.apply_eq_self_of_mem_retract (hO ζ hζ)
  refine ⟨W₁, ψ, φ, hW₁o, h0W₁, hφ, ?_, fun ζ hζ => X.retr.retract_subset (hO ζ hζ), fun ζ hζ => (hvar ζ hζ).trans (hrep ζ).symm, hvar, fun η => ?_⟩
  · change hX.slideOp 0 (X.L.emb (ψ 0) - X.L.emb q₀) = 0
    rw [hψ0, sub_self, map_zero]
  · have h01 : (0 : (ScBanach.const E) 1) ∈ (ScBanach.const E).lvlSet W₁ 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0W₁
    have h3 := scDeriv_comp_apply' (F := ScBanach.const E) (V := ScBanach.const (RN X.N)) (G := X.Var) (relOpen_univ' hW₁o) (relOpen_univ' isOpen_univ) hgs.isSc1 hTs.isSc1 (mapsTo_univ _ _) h01 η
    rw [hX.slideOp.scDeriv_eq (isScDomain_univ _) (by rw [ScBanach.mem_lvlSet]; exact mem_univ _)] at h3
    refine h3.symm.trans (congrArg (hX.slideOp 0) ?_)
    have h4 : HasFDerivAt g (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀) 0 := hd.sub_const _
    have h5 : HasDerivAt (fun t : ℝ => t • η) η 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const η
    have h6 : HasDerivAt (fun t : ℝ => g (t • η)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η) 0 := h4.comp_hasDerivAt_of_eq (0 : ℝ) h5 (zero_smul ℝ η).symm
    have h7 := hasDerivAt_sc_line (V := ScBanach.const E) (G := ScBanach.const (RN X.N)) hW₁o h0W₁ hgs (w := η) (((ScBanach.const E).mem_smooth_iff).2 fun m => ⟨η, ScBanach.const_toBase E m η⟩)
    exact h7.unique h6

/-- **The derivative of the variations** in the direction of `T_{q₀} Q` is the same field. -/
theorem dVar_slide (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (η : E) : X.dVar (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η)) = X.ins 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η)) := by
  obtain ⟨W, ψ, φ, hW, h0, hφ, hφ0, hm, -, h2, hd⟩ := hX.exists_slideFamily h₀ hs
  have hWd : IsScDomain (ScBanach.const E) W := (relOpen_univ' (V := ScBanach.const E) hW).isScDomain
  have h01 : (0 : (ScBanach.const E) 1) ∈ (ScBanach.const E).lvlSet W 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hv := X.isScSmooth_var hs
  have h3 := scDeriv_comp_apply' (F := ScBanach.const E) (V := X.Var) (G := X.Sp) (relOpen_univ' hW) (relOpen_univ' X.isOpen_varDom) hφ.isSc1 hv.isSc1 hm h01 η
  have h4 := scDeriv_comp_apply' (F := ScBanach.const E) (V := X.Var) (G := X.Sp) (relOpen_univ' hW) (relOpen_univ' isOpen_univ) hφ.isSc1 (X.ins.isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h01 η
  have hz : levelMap (E := ScBanach.const E) (F := X.Var) φ 1 0 = 0 := by
    refine X.Var.toBase_injective 1 ?_
    rw [hφ.isSc1.isSc0.toBase_levelMap h01, map_zero, map_zero, hφ0]
  rw [hd, hz] at h3 h4
  rw [X.ins.scDeriv_eq (isScDomain_univ _) (by rw [ScBanach.mem_lvlSet]; exact mem_univ _)] at h4
  have hi : IsScSmooth (E := ScBanach.const E) (F := X.Sp) W (fun ζ => X.ins 0 (φ ζ)) := IsScSmooth.comp hWd (isScDomain_univ _) (X.ins.isScSmooth (isScDomain_univ _)) hφ (mapsTo_univ _ _)
  refine h3.trans (Eq.trans ?_ h4.symm)
  refine Eq.trans ?_ (scDeriv_add_const (V := ScBanach.const E) (F := X.Sp) hW h0 (X.center_smooth hs) hi η).2
  refine scDeriv_congr hWd ?_ (fun ζ hζ => (h2 ζ hζ).trans (add_comm _ _)) h01 η
  exact (IsScSmooth.comp hWd (relOpen_univ' X.isOpen_varDom).isScDomain hv hφ hm).isSc1

/-- **The map which replaces the value on the sphere** has the derivative `0` in this direction. -/
theorem scDeriv_rep_slide (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (q : Q) {U : Set (X.Var 0)} (hU : IsOpen U) (h0U : (0 : X.Var 0) ∈ U) (hsub : U ⊆ X.varDom) (η : E) :
    scDeriv (E := X.Var) (F := X.Sp) U (fun u => hX.rep q (X.var u)) 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η)) = 0 := by
  obtain ⟨W₀, ψ, φ, hW₀, h0₀, hφ₀, hφ0, hm₀, h1, -, hd⟩ := hX.exists_slideFamily h₀ hs
  -- a neighbourhood on which the family lies in `U`
  have hc : ContinuousAt φ 0 := hφ₀.isSc1.isSc0.continuousOn_base.continuousAt (hW₀.mem_nhds h0₀)
  obtain ⟨W, hWs, hW, h0⟩ := _root_.mem_nhds_iff.1 (inter_mem (hW₀.mem_nhds h0₀) (hc.eventually_mem (by rw [hφ0]; exact hU.mem_nhds h0U)))
  have hWd : IsScDomain (ScBanach.const E) W := (relOpen_univ' (V := ScBanach.const E) hW).isScDomain
  have hφ : IsScSmooth (E := ScBanach.const E) (F := X.Var) W φ := hφ₀.of_subset hWd fun ζ hζ => (hWs hζ).1
  have hm : MapsTo φ W U := fun ζ hζ => (hWs hζ).2
  have h01 : (0 : (ScBanach.const E) 1) ∈ (ScBanach.const E).lvlSet W 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hUd := (relOpen_univ' hU).isScDomain
  have hv : IsScSmooth (E := X.Var) (F := X.Sp) U (fun u => hX.rep q (X.var u)) := IsScSmooth.comp hUd (isScDomain_univ _) (hX.isScSmooth_rep q) ((X.isScSmooth_var hs).of_subset hUd hsub) (mapsTo_univ _ _)
  have h3 := scDeriv_comp_apply' (F := ScBanach.const E) (V := X.Var) (G := X.Sp) (relOpen_univ' hW) (relOpen_univ' hU) hφ.isSc1 hv.isSc1 hm h01 η
  have hz : levelMap (E := ScBanach.const E) (F := X.Var) φ 1 0 = 0 := by
    refine X.Var.toBase_injective 1 ?_
    rw [hφ.isSc1.isSc0.toBase_levelMap h01, map_zero, map_zero, hφ0]
  have hdW : scDeriv (E := ScBanach.const E) (F := X.Var) W φ 0 = scDeriv (E := ScBanach.const E) (F := X.Var) W₀ φ 0 := scDeriv_shrink (V := ScBanach.const E) hW (fun ζ hζ => (hWs hζ).1) h0 hφ₀.isSc1
  rw [hz, hdW, hd] at h3
  refine h3.trans ?_
  have h4 : ∀ ζ ∈ W, ((fun u => hX.rep q (X.var u)) ∘ φ) ζ = hX.rep q X.center := fun ζ hζ => (congrArg (hX.rep q) (h1 ζ (hWs hζ).1)).trans (hX.rep_rep q (ψ ζ) X.center)
  exact congrArg (fun T : E →L[ℝ] X.Sp 0 => T η) (scDeriv_eq_zero_of_eqOn_const (E := ScBanach.const E) (F := X.Sp) (IsScSmooth.comp hWd hUd hv hφ hm).isSc1 hWd h4 h01)

omit h₀ in
include hX in
theorem isFreeSet : X.IsFreeSet X.sph := ⟨hX.levelPart.free.clopen, hX.levelPart.free.punct, hX.levelPart.free.nodal⟩

omit h₀ in
include hX in
/-- If the map at the centre is constant on the sphere, then its value is `(λ_i, q₀)`. -/
theorem center_of_const {r : ℝ} (ha : ∀ y ∈ X.sph, X.B.a y = r) (hu : ∀ y ∈ X.sph, X.B.u y = q₀) : X.lam i = r ∧ ∀ y ∈ X.sph, mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y = (X.lam i, X.L.emb q₀) := by
  have h2 : ((X.A.Υ i).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (X.A.nonempty i)).ne'
  have h1 : X.lam i = r := by
    refine (anchorLevel_center X.h₀ X.A i).trans ?_
    rw [anchorMean, Finset.sum_congr rfl fun x hx => ha x (hX.levelPart.anchor x hx), Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h2]
  refine ⟨h1, fun y hy => ?_⟩
  rw [X.h₀.1 y (hX.levelPart.free.punct y hy), ha y hy, hu y hy, h1]

/-- The field of the variation in the direction of `T_{q₀} Q`. -/
theorem fldV_slide (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (η : E) {y : X.Srf.S} (hy : y ∈ X.sph) : X.fldV (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η)) y = (cvT X.N).symm (0, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η) := by
  classical
  rw [fldV, hX.dVar_slide h₀ hs, fldA_eq]
  have h1 : fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par (X.ins 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η))).1.2.2) y = 0 := by
    change fldP X.𝓕.𝔅 X.L X.v₀ 0 y = 0
    simp only [fldP, map_zero]
  rw [h1, add_zero]
  exact congrArg (cvT X.N).symm ((hX.ev_slideOp _ y).trans (if_pos hy))

/-- **The derivative of the section** in the direction of `T_{q₀} Q` is `0` on the marked sphere. -/
theorem evF_slide [CompactSpace Q] (hl : ∀ m, (bld X.hB).IsLevel δ m) {r : ℝ} (ha : ∀ y ∈ X.sph, X.B.a y = r) (hu : ∀ y ∈ X.sph, X.B.u y = q₀) (hcr : ∀ y ∈ X.sph, (bld X.hB).crSection δ y = 0) (K : X.CRData) (𝒜 : Ambient J (emC X.L)) (η : E) {y : X.Srf.S} (hy : y ∈ X.sph) :
    evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η))) = 0 := by
  have hC := hX.isFreeSet
  have hs := ChartData.center_smooth_of_isLevel hl
  have hev : ∀ᶠ x in 𝓝 y, x ∈ X.sph := hC.clopen.isOpen.mem_nhds hy
  refine ContinuousLinearMap.ext fun v => (crdL X.N).injective ?_
  rw [evF_scDeriv_on hC K 𝒜 hl (hcr y hy) hy v]
  have hd0 : X.Srf.d (glW X X.center) y = 0 := by
    have h1 : glW X X.center =ᶠ[𝓝 y] fun _ => (r, emC X.L q₀) := hev.mono fun x hx => by
      rw [glW_center_eq (hC.punct x hx)]
      exact congrArg₂ (fun a u => (a, emC X.L u)) (ha x hx) (hu x hx)
    exact h1.mfderiv_eq.trans mfderiv_const
  set u := hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η) with hudef
  have hd1 : X.Srf.d (X.fldV u) y = 0 := by
    have h1 : X.fldV u =ᶠ[𝓝 y] fun _ => (cvT X.N).symm (0, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb q₀ η) := hev.mono fun x hx => hX.fldV_slide h₀ hs η hx
    exact h1.mfderiv_eq.trans mfderiv_const
  have h3 : X.defR 𝒜 y v = 0 := by
    rw [defR, hd0]; exact ContinuousLinearMap.ext fun _ => map_zero (𝒜.aK (glW X X.center y).2)
  have h4 : linV (X := X) 𝒜 (X.fldV u) y v = 0 := by
    rw [linV, hd0, hd1]; simp
  have h5 : linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (X.dVar u).1.2.2) y v + X.defR 𝒜 y v (X.dVar u).2 = 0 := by
    rw [h3]; exact (add_zero _).trans h4
  change upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (X.dVar u).1.2.2) y v + X.defR 𝒜 y v (X.dVar u).2)) = _
  rw [h5, smul_zero, map_zero]
  exact (map_zero (crdL X.N)).symm

end ChartData.IsSphereChart

/-! ## The operators of the linearization -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {i i' : CRChart δ fun _ => True} {j : Fin (i.X.B.top + 1)} (hX : i.X.IsSphereChart j) (P : ChartPair i i' i.X.sph) {R : CRRep δ} {x x' : R.S.A.X.PObj.Level 1}
  (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (t' : TrivAt R i' (R.S.A.X.PObj.levelVal 1 x'))

set_option maxHeartbeats 1000000 in
include t' in
/-- **Every operator of the linearization is `0` in the direction of `T_{q₀} Q` on the marked sphere**, if there is a map to a chart at another point whose derivative is `0` in this direction (`scDeriv_rep_slide`), and which carries the multisection of `Λ` to that of `Λ'`. -/
theorem exists_operator_slide (𝒜 : Ambient J (emC i.X.L)) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λ Λ' : FormSpace δ → ℚ≥0} (hP : P.Carries Λ Λ') (hd : Nonempty (LocalLinData R.S.A (pullΛ R Λ') x'))
    (ht : i.X.B.top = 0) (hl : ∀ m, (bld i.X.hB).IsLevel δ m) {r : ℝ} {q₀ : Q} (ha : ∀ y ∈ i.X.sph, i.X.B.a y = r) (hu : ∀ y ∈ i.X.sph, i.X.B.u y = q₀) (hcr : ∀ y ∈ i.X.sph, (bld i.X.hB).crSection δ y = 0)
    (hPm : ∀ {U : Set (i.X.Var 0)}, IsOpen U → (0 : i.X.Var 0) ∈ U → U ⊆ i.X.varDom → ∀ η : E, scDeriv (E := i.X.Var) (F := i'.X.Sp) U (fun u => P.m (i.X.var u)) 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ η)) = 0) :
    ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ η : E, ∃ α : R.S.A.X.PObj.tangentFiber x, t.coord α = i.X.ins 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ η)) ∧ L α = 0 := by
  intro L hL η
  have hs := ChartData.center_smooth_of_isLevel hl
  have hsec : IsSection R.S.A.P R.F := hf.1.1.1
  obtain ⟨-, h₀⟩ := hX.center_of_const ha hu
  set v := hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ η) with hv
  obtain ⟨Lb, -, h1⟩ := (P.germ t t' ht hs hR hsec).exists_operators_values hf (P.supports_germ t t' ht hs hR hsec hP) (fun _ => hd) L hL
  obtain ⟨α, hα, -, hb, hy⟩ := h1 v
  have h2 : t.coord α = i.X.dVar v := hα.trans (P.scDeriv_g t t' hs v)
  refine ⟨α, h2.trans (hX.dVar_slide h₀ hs η), ?_⟩
  refine (P.germ t t' ht hs hR hsec).inj _ (fun b => ?_) fun y => ?_
  · refine (hb b 0 ?_).trans ?_
    · refine (map_zero (fiberCoord ((P.germ t t' ht hs hR hsec).cb b).isChart ((P.germ t t' ht hs hR hsec).memb b))).trans ?_
      exact (hPm (P.isOpen_varSet t t') (P.zero_mem_varSet t t' hs) (fun _ hu => (P.varSet_subset t t' hu).1) η).symm
    · rw [map_zero, map_zero]
  · refine (hy y).trans ((P.dY_germ t t' ht hs hR hsec y v).trans ?_)
    exact hX.evF_slide h₀ hl ha hu hcr i.D 𝒜 η y.2

set_option maxHeartbeats 1000000 in
include t' in
/-- **The values of the operators of the linearization on the marked sphere** are the derivatives of the values of the section, if the vectors in the support of the multisection vanish on the marked sphere. -/
theorem evF_operator (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λ Λ' : FormSpace δ → ℚ≥0} (hP : P.Carries Λ Λ') (hd : Nonempty (LocalLinData R.S.A (pullΛ R Λ') x'))
    (ht : i.X.B.top = 0) (hs : i.X.v₀ ∈ (ZSp δ i.X.hB i.X.N).smooth) :
    ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ (v : i.X.Var 0) (τ : R.S.A.X.PObj.tangentFiber x), i.X.dVar v = t.coord τ → ∀ y ∈ i.X.sph,
      evF 0 y (show i.X.Fm 0 from t.toTriv.chart.fiberLin t.mem_source (L τ)) = evF 0 y (scDeriv (E := i.X.Var) (F := i.X.Fm) i.X.varDom (fun u => i.D.s (i.X.var u)) 0 v) := by
  intro L hL v τ hv y hy
  have hsec : IsSection R.S.A.P R.F := hf.1.1.1
  obtain ⟨Lb, -, h1⟩ := (P.germ t t' ht hs hR hsec).exists_operators_values hf (P.supports_germ t t' ht hs hR hsec hP) (fun _ => hd) L hL
  obtain ⟨α, hα, -, -, h2⟩ := h1 v
  have h3 : α = τ := fiberCoord_injective t.toTriv.chart.isChart t.mem_source ((hα.trans (P.scDeriv_g t t' hs v)).trans hv)
  subst h3
  exact (h2 ⟨y, hy⟩).trans (P.dY_germ t t' ht hs hR hsec ⟨y, hy⟩ v)

set_option maxHeartbeats 1000000 in
include t' in
/-- **The correction on the marked sphere.** If `w = L τ` for an operator `L` of the linearization and a tangent vector `τ`, and if `w` vanishes on the marked sphere, then `w = L τ'` for a tangent vector `τ'` whose field is `0` on the marked sphere. -/
theorem exists_eq_zero_on_sphere (𝒜 : Ambient J (emC i.X.L)) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λ Λ' : FormSpace δ → ℚ≥0} (hP : P.Carries Λ Λ') (hd : Nonempty (LocalLinData R.S.A (pullΛ R Λ') x'))
    (ht : i.X.B.top = 0) (hl : ∀ m, (bld i.X.hB).IsLevel δ m) {r : ℝ} {q₀ : Q} (ha : ∀ y ∈ i.X.sph, i.X.B.a y = r) (hu : ∀ y ∈ i.X.sph, i.X.B.u y = q₀) (hcr : ∀ y ∈ i.X.sph, (bld i.X.hB).crSection δ y = 0)
    (hPm : ∀ {U : Set (i.X.Var 0)}, IsOpen U → (0 : i.X.Var 0) ∈ U → U ⊆ i.X.varDom → ∀ η : E, scDeriv (E := i.X.Var) (F := i'.X.Sp) U (fun u => P.m (i.X.var u)) 0 (hX.slideOp 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ η)) = 0) :
    ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ τ : R.S.A.X.PObj.tangentFiber x, (∀ y ∈ i.X.sph, evF 0 y (show i.X.Fm 0 from t.toTriv.chart.fiberLin t.mem_source (L τ)) = 0) →
      ∃ τ' : R.S.A.X.PObj.tangentFiber x, L τ' = L τ ∧ ∀ y ∈ i.X.sph, (endSystem δ i.X.hB).ev (ℝ × RN i.X.N) (Nat.le_succ 2) 0 y (ZSp.rest (t.coord τ').1.2.2) = 0 := by
  classical
  intro L hL τ hτ
  have hs := ChartData.center_smooth_of_isLevel hl
  have hC := hX.isFreeSet
  obtain ⟨v, hv⟩ := t.exists_dVar_eq ht hs τ
  have h1 : ∀ y ∈ i.X.sph, ∀ e, evF 0 y (scDeriv (E := i.X.Var) (F := i.X.Fm) i.X.varDom (fun u => i.D.s (i.X.var u)) 0 v) e = 0 := fun y hy e => by
    rw [← evF_operator P t t' hR hf hP hd ht hs L hL v τ hv y hy, hτ y hy]; rfl
  have hconn : IsConnected i.X.sph := ⟨hX.marked.nonempty_mark.mono (mark_subset_sphereSet (α := bld i.X.hB)), hX.preconnected⟩
  obtain ⟨c, hc1, hc2, hc3⟩ := ChartData.exists_const_of_scDeriv_eq_zero hC hconn ha hu hl hcr i.D 𝒜 h1
  obtain ⟨a, ξ, rfl⟩ := 𝒜.exists_tv_of hc1
  have ha0 : a = 0 := hc3 j hX.levelPart.anchor
  subst ha0
  obtain ⟨α, hα, hα0⟩ := exists_operator_slide hX P t t' 𝒜 hR hf hP hd ht hl ha hu hcr hPm L hL ξ
  refine ⟨τ - α, by rw [map_sub, hα0, sub_zero], fun y hy => ?_⟩
  have e1 : fldP i.X.𝓕.𝔅 i.X.L i.X.v₀ (ZSp.par (i.X.dVar v).1.2.2) y = 0 := by
    have h2 : (fun m : NPar i.X.B => stdMap i.X.𝓕.𝔅 i.X.L m y) = fun _ => 0 := funext fun m => hX.levelPart.free.stdMap_eq_zero i.X.𝓕.𝔅 i.X.L m hy
    rw [fldP, h2]; simp
  have e2 : (cvT i.X.N).symm ((endSystem δ i.X.hB).ev (ℝ × RN i.X.N) (Nat.le_succ 2) 0 y (ZSp.rest (t.coord τ).1.2.2)) = Ambient.tv (emC i.X.L) q₀ 0 ξ := by
    rw [← hv, ← hc2 y hy, ChartData.fldV, fldA_eq, e1, add_zero]
  have e3 : (cvT i.X.N).symm ((0 : ℝ), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ ξ : RN i.X.N)) = Ambient.tv (emC i.X.L) q₀ 0 ξ := by
    refine Prod.ext rfl ?_
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin i.X.N → ℝ) (emC i.X.L) q₀ ((crdN i.X.N).toContinuousLinearMap ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ : E →L[ℝ] RN i.X.N)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, RN i.X.N)) q₀ (crdN i.X.N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt ((i.X.L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (fun T : E →L[ℝ] Fin i.X.N → ℝ => T ξ) h6.mfderiv).symm
  have e4 := (cvT i.X.N).symm.injective (e2.trans e3.symm)
  have e5 : (endSystem δ i.X.hB).ev (ℝ × RN i.X.N) (Nat.le_succ 2) 0 y (ZSp.rest (t.coord α).1.2.2) = ((0 : ℝ), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ ξ : RN i.X.N)) := by
    rw [hα]; exact (hX.ev_slideOp _ y).trans (if_pos hy)
  have e6 : t.coord (τ - α) = t.coord τ - t.coord α := map_sub (fiberCoord t.toTriv.chart.isChart t.mem_source) τ α
  rw [e6]
  refine (map_sub ((endSystem δ i.X.hB).ev (ℝ × RN i.X.N) (Nat.le_succ 2) 0 y) (ZSp.rest (t.coord τ).1.2.2) (ZSp.rest (t.coord α).1.2.2)).trans ?_
  rw [e4, e5]
  exact sub_self (((0 : ℝ), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN i.X.N) i.X.L.emb q₀ ξ : RN i.X.N)) : ℝ × RN i.X.N)

end SFT
