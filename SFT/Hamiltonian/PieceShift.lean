import SFT.Perturbation.ProductPositionPiece
import SFT.Perturbation.ProductPositionRestrDeriv

/-!
# The shifts of the pieces of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 9.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7 and §1.8.

Each piece of a floor of a building can be moved by its own constant in the `ℝ`-direction. In a chart the levels of the floors are fixed, so the constants `c_b` have to satisfy one linear condition for each floor.

* `zShOp`: the shift `c ↦ c ∗ v - v` as an sc-operator;
* `PieceSystem.shOp`: the variation `(a, ũ, v) = (0, w(c), 0)` of a building which adds the constant `c_b` to the `ℝ`-component on the piece `b` and does not change the map on the trivial cylinders;
* `PieceSystem.levelMean`: the change of the levels of the floors;
* **`PieceSystem.eventually_shift_mem`, `eventually_varb_kerSh`**: if the levels do not change, then the shift of the centre lies in the chart for small `c`, and all pieces remain at the centres of their charts;
* `PieceSystem.scDeriv_var_kerSh`, `scDeriv_varb_kerSh`: the derivatives of the variations along the shifts;
* **`PieceSystem.finrank_levelKer`**: the space of these shifts has the dimension `#pieces - #floors`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

/-! ## 1. The derivative along a space of finite dimension -/

/-- **If `g` is affine along the image of an sc-operator `s` on a space of finite dimension**, `g(s(c)) = a + T(c)` for small `c`, then `Dg(0) s(c) = T(c)`. -/
theorem scDeriv_of_affine {V F : ScBanach} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → F 0} (hg : IsScSmooth (E := V) (F := F) U g)
    (s : ScOperator (ScBanach.const C) V) (T : ScOperator (ScBanach.const C) F) {a : F 0} (ha : a ∈ F.smooth) (h : ∀ᶠ c : C in 𝓝 0, g (s 0 c) = a + T 0 c) (c : C) : scDeriv U g 0 (s 0 c) = T 0 c := by
  have hc : Continuous fun c : C => s 0 c := (s 0).continuous
  have h1 : ∀ᶠ c : C in 𝓝 0, s 0 c ∈ U := (hc.tendsto 0).eventually (hU.mem_nhds (by rw [show s 0 (0 : C) = 0 from map_zero (s 0)]; exact h0))
  obtain ⟨W, hW, hWo, h0W⟩ := _root_.eventually_nhds_iff.1 (h1.and h)
  have hWd : IsScDomain (ScBanach.const C) W := (relOpen_univ' (V := ScBanach.const C) hWo).isScDomain
  have h2 : IsScSmooth (E := ScBanach.const C) (F := V) W (s 0) := s.isScSmooth hWd
  have h0W' : (0 : (ScBanach.const C) 1) ∈ (ScBanach.const C).lvlSet W 1 := h0W
  have e1 := scDeriv_comp_apply' (F := ScBanach.const C) (V := V) (G := F) (relOpen_univ' (V := ScBanach.const C) hWo) (relOpen_univ' hU) h2.isSc1 hg.isSc1 (fun c hc => (hW c hc).1) h0W' c
  rw [levelMap_eq_of_toBase_eq (y := (0 : V 1)) (by rw [map_zero, map_zero, map_zero]), s.scDeriv_eq hWd h0W'] at e1
  have h3 : IsScSmooth (E := ScBanach.const C) (F := F) W (g ∘ fun c => s 0 c) := IsScSmooth.comp hWd (relOpen_univ' hU).isScDomain hg h2 fun c hc => (hW c hc).1
  have h4 := Polyfold.scDeriv_congr (E := ScBanach.const C) (F := F) hWd h3.isSc1 (f' := fun c => T 0 c + a) (fun c hc => (hW c hc).2.trans (add_comm _ _)) h0W'
  have h5 := (scDeriv_add_const (V := ScBanach.const C) (F := F) hWo h0W ha (g := T 0) (T.isScSmooth hWd) c).2
  refine e1.trans ((DFunLike.congr_fun h4 c).symm.trans (h5.trans ?_))
  exact DFunLike.congr_fun (T.scDeriv_eq hWd h0W') c

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The shift of the floors as an operator -/

section Shift

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The shift of the asymptotic constants is linear in `c`. -/
def shiftLin : (Fin (B.top + 1) → ℝ) →ₗ[ℝ] NPar B where
  toFun c := shiftPar hB c 0
  map_add' c c' := by
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_) <;> simp [shiftPar]
  map_smul' t c := by
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_) <;> simp [shiftPar]

/-- **The operator `c ↦ c ∗ v - v`**, which does not depend on `v`. -/
def zShOp : ScOperator (ScBanach.const (Fin (B.top + 1) → ℝ)) (ZSp δ hB N) :=
  haveI := hB.fintypeFree
  { lvl := fun m => (LinearMap.toContinuousLinearMap (shiftLin hB)).prod ((exists_shiftOp (δ := δ) 𝔅 L hB).choose m)
    incl_comm := fun m c => Prod.ext rfl ((exists_shiftOp (δ := δ) 𝔅 L hB).choose.incl_comm m c) }

theorem zShift_eq_add (c : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) : zShift 𝔅 L hB c v = v + zShOp 𝔅 L hB 0 c := by
  have := hB.fintypeFree
  refine ZSp.ext ?_ rfl
  change shiftPar hB c (ZSp.par v) = ZSp.par v + shiftPar hB c 0
  refine Prod.ext (funext fun z => Prod.ext ?_ (Prod.ext ?_ ?_)) (funext fun z => Prod.ext ?_ ?_) <;> simp [shiftPar]

end Shift

/-! ## 3. The shifts of the pieces -/

/-- All gluing parameters are `0` if `r = 0` and `a = 0`. -/
theorem pairGl_eq_zero {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {x : (GSp δ hB N) 0} (hr : ∀ m, x.1 m = 0) (ha : x.2.1 = 0) : ∀ j, pairGl x j = 0
  | .inl z => by
    change parGl (perOf B z.1.1) (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) = 0
    rw [hr]
    simp [parGl]
  | .inr e => congrFun ha e

namespace PieceSystem

variable [T2Space Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {𝒥 : Type} [Fintype 𝒥] (𝔓 : PieceSystem hB 𝒥)
  (𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b))

/-- The shift of the piece `b` in the space of its maps. -/
def pieceSh (b : 𝒥) : ScOperator (ScBanach.const (𝒥 → ℝ)) (ZSp δ (𝔓.hC b) N) :=
  (zShOp (𝔮 b).D'.𝓕.𝔅 (L.restr D.hL (𝔮 b).hR (𝔓.hC b)) (𝔓.hC b)).comp (ScOperator.ofConst (LinearMap.toContinuousLinearMap (LinearMap.pi fun _ => LinearMap.proj b)))

theorem add_pieceSh (b : 𝒥) (c : 𝒥 → ℝ) (v : (ZSp δ (𝔓.hC b) N) 0) : v + 𝔓.pieceSh 𝔮 b 0 c = zShift (𝔮 b).D'.𝓕.𝔅 (L.restr D.hL (𝔮 b).hR (𝔓.hC b)) (𝔓.hC b) (fun _ => c b) v := (zShift_eq_add _ _ _ _ _).symm

/-- **The shift of the pieces by the constants `c_b`** in the space of the maps of the building. -/
def shOp : ScOperator (ScBanach.const (𝒥 → ℝ)) (ZSp δ hB N) where
  lvl m := ∑ b, ((𝔮 b).agree.extZ (𝔓.hC b) hB (𝔮 b).hR N m).comp (𝔓.pieceSh 𝔮 b m)
  incl_comm m c := by
    rw [_root_.sum_apply, _root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (((𝔮 b).agree.extZ (𝔓.hC b) hB (𝔮 b).hR N).comp (𝔓.pieceSh 𝔮 b)).incl_comm m c

theorem shOp_apply (c : 𝒥 → ℝ) : 𝔓.shOp 𝔮 0 c = ∑ b, (𝔮 b).agree.extZ (𝔓.hC b) hB (𝔮 b).hR N 0 (𝔓.pieceSh 𝔮 b 0 c) := _root_.sum_apply _ _ _

/-- Off the pieces the map does not change. -/
theorem mapOf_add_shOp_off (v : (ZSp δ hB N) 0) (c : 𝒥 → ℝ) {x : (NodedSurface.sigma Y).S} (hx : ∀ b, x ∉ range (𝔓.e b)) : mapOf δ D.𝓕.𝔅 L hB (v + 𝔓.shOp 𝔮 0 c) x = mapOf δ D.𝓕.𝔅 L hB v x := by
  classical
  rw [shOp_apply]
  have key : ∀ s : Finset 𝒥, mapOf δ D.𝓕.𝔅 L hB (v + ∑ b ∈ s, (𝔮 b).agree.extZ (𝔓.hC b) hB (𝔮 b).hR N 0 (𝔓.pieceSh 𝔮 b 0 c)) x = mapOf δ D.𝓕.𝔅 L hB v x := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, add_comm (((𝔮 b).agree.extZ (𝔓.hC b) hB (𝔮 b).hR N 0) _), ← add_assoc, (𝔮 b).agree.mapOf_add_extZ_off (𝔓.hC b) hB (𝔮 b).hR _ _ _ _ (hx b), ih]
  exact key Finset.univ

/-- **The restriction to the piece `b`** is the shift by `c_b`. -/
theorem resZ_add_shOp (v : (ZSp δ hB N) 0) (c : 𝒥 → ℝ) (b : 𝒥) : (𝔮 b).hR.resZ (𝔓.hC b) hB 0 (v + 𝔓.shOp 𝔮 0 c) = zShift (𝔮 b).D'.𝓕.𝔅 (L.restr D.hL (𝔮 b).hR (𝔓.hC b)) (𝔓.hC b) (fun _ => c b) ((𝔮 b).hR.resZ (𝔓.hC b) hB 0 v) := by
  classical
  rw [shOp_apply, ← 𝔓.add_pieceSh 𝔮]
  have key : ∀ s : Finset 𝒥, (𝔮 b).hR.resZ (𝔓.hC b) hB 0 (v + ∑ b ∈ s, (𝔮 b).agree.extZ (𝔓.hC b) hB (𝔮 b).hR N 0 (𝔓.pieceSh 𝔮 b 0 c)) = (𝔮 b).hR.resZ (𝔓.hC b) hB 0 v + if b ∈ s then 𝔓.pieceSh 𝔮 b 0 c else 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero, if_neg (Finset.notMem_empty b), add_zero]
    | insert b' s hb ih =>
      rw [Finset.sum_insert hb, add_comm (((𝔮 b').agree.extZ (𝔓.hC b') hB (𝔮 b').hR N 0) _), ← add_assoc]
      by_cases h : b = b'
      · subst h
        rw [(𝔮 b).agree.resZ_add_extZ (𝔓.hC b) hB (𝔮 b).hR (𝔮 b).top, ih, if_neg hb, if_pos (Finset.mem_insert_self _ _), add_zero]
      · rw [(𝔮 b').agree.resZ_add_extZ_of_disjoint (𝔓.hC b') hB (𝔮 b').hR (𝔮 b).agree (𝔮 b).hR (𝔓.hC b) (𝔮 b).top (𝔓.disjoint_range h), ih]
        simp only [Finset.mem_insert, h, false_or]
  rw [key Finset.univ, if_pos (Finset.mem_univ b)]

/-- **On the piece `b` the `ℝ`-component changes by `c_b`.** -/
theorem mapOf_add_shOp (v : (ZSp δ hB N) 0) (c : 𝒥 → ℝ) (b : 𝒥) {y : (NodedSurface.sigma (𝔓.Y' b)).S} (hy : y ∉ (𝔓.C b).punct) : mapOf δ D.𝓕.𝔅 L hB (v + 𝔓.shOp 𝔮 0 c) (𝔓.e b y) = mapOf δ D.𝓕.𝔅 L hB v (𝔓.e b y) + (c b, 0) := by
  have h1 := (𝔮 b).hR.mapOf_resZ (𝔓.hC b) hB (𝔮 b).restr.disc (L.loopRestr D.hL (𝔮 b).hR (𝔓.hC b)) 0 (v + 𝔓.shOp 𝔮 0 c) hy
  have h2 := (𝔮 b).hR.mapOf_resZ (𝔓.hC b) hB (𝔮 b).restr.disc (L.loopRestr D.hL (𝔮 b).hR (𝔓.hC b)) 0 v hy
  rw [← h1, ← h2, 𝔓.resZ_add_shOp 𝔮, mapOf_zShift _ _ _ _ _ hy]

/-! ## 4. The levels of the floors -/

/-- **The change of the levels** `ℓ_i` of the floors by the shifts `c_b`: the mean over the anchors `Υ_i` of the constants of the pieces which contain them. -/
def levelMean : (𝒥 → ℝ) →ₗ[ℝ] (Fin (B.top + 1) → ℝ) :=
  open Classical in
  LinearMap.pi fun i => ((D.A.Υ i).card : ℝ)⁻¹ • ∑ x ∈ D.A.Υ i, ∑ b, if x ∈ range (𝔓.e b) then LinearMap.proj b else 0

theorem level_add_shOp (v : (ZSp δ hB N) 0) (c : 𝒥 → ℝ) : anchorLevel D.𝓕.𝔅 L hB D.A (v + 𝔓.shOp 𝔮 0 c) = anchorLevel D.𝓕.𝔅 L hB D.A v + 𝔓.levelMean (D := D) c := by
  classical
  funext i
  have h1 : ∀ x ∈ D.A.Υ i, (mapOf δ D.𝓕.𝔅 L hB (v + 𝔓.shOp 𝔮 0 c) x).1 = (mapOf δ D.𝓕.𝔅 L hB v x).1 + ∑ b, (if x ∈ range (𝔓.e b) then LinearMap.proj (R := ℝ) (φ := fun _ : 𝒥 => ℝ) b else 0) c := fun x hx => by
    obtain ⟨b, y, rfl⟩ := 𝔓.cover x (D.anchor_spec i x hx).1
    have hy : y ∉ (𝔓.C b).punct := fun h => (D.A.off i _ hx) (((𝔮 b).hR.punct y).2 h)
    rw [𝔓.mapOf_add_shOp 𝔮 v c b hy, Prod.fst_add, Finset.sum_eq_single b]
    · rw [if_pos (mem_range_self y)]; rfl
    · intro b' _ hb'
      rw [if_neg]; · rfl
      rintro ⟨y', h⟩
      exact hb' (𝔓.disj _ _ _ _ h)
    · exact fun h => absurd (Finset.mem_univ b) h
  rw [Pi.add_apply, anchorLevel, anchorLevel, Finset.sum_congr rfl h1, Finset.sum_add_distrib, mul_add]
  simp only [levelMean, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

/-! ## 5. The shifts in the chart -/

variable {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : ∀ b, (𝔮 b).D'.Dom hβ)

/-- **The shifts of the pieces as variations** `(a, ũ, v) = (0, w(c), 0)`. -/
def varSh : ScOperator (ScBanach.const (𝒥 → ℝ)) (D.chart S).Var where
  lvl m := ((0 : (𝒥 → ℝ) →L[ℝ] (FloorNode B → ℂ)).prod (𝔓.shOp 𝔮 m)).prod (0 : (𝒥 → ℝ) →L[ℝ] D.𝓕.DefPar)
  incl_comm m c := Prod.ext (Prod.ext rfl ((𝔓.shOp 𝔮).incl_comm m c)) rfl

theorem center_add_varSh (c : 𝒥 → ℝ) : (D.chart S).center + (D.chart S).ins 0 (𝔓.varSh 𝔮 S 0 c) = ((0, 0, D.v₀ + 𝔓.shOp 𝔮 0 c), 0) :=
  Prod.ext (Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)) (add_zero _)

/-- **A small shift which does not change the levels remains in the chart.** -/
theorem eventually_shift_mem : ∀ᶠ c : 𝒥 → ℝ in 𝓝 0, 𝔓.levelMean (D := D) c = 0 → (D.chart S).center + (D.chart S).ins 0 (𝔓.varSh 𝔮 S 0 c) ∈ (D.chart S).O := by
  let X := D.chart S
  let q : (𝒥 → ℝ) → X.Sp 0 := fun c => X.center + X.ins 0 (𝔓.varSh 𝔮 S 0 c)
  have hq : Continuous q := continuous_const.add ((X.ins 0).continuous.comp (𝔓.varSh 𝔮 S 0).continuous)
  have hq0 : q 0 = X.center := by
    change X.center + X.ins 0 (𝔓.varSh 𝔮 S 0 (0 : 𝒥 → ℝ)) = _
    rw [show 𝔓.varSh 𝔮 S 0 (0 : 𝒥 → ℝ) = 0 from map_zero (𝔓.varSh 𝔮 S 0), map_zero, add_zero]
  have hO := ChartData.mem_O_iff.1 X.center_mem
  obtain ⟨W, hW, hWe⟩ := (isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB).2
  have e1 : ∀ᶠ c in 𝓝 (0 : 𝒥 → ℝ), q c ∈ X.U := hq.continuousAt.eventually (X.isOpen_U.mem_nhds (by rw [hq0]; exact hO.1.1))
  have e2 : ∀ᶠ c in 𝓝 (0 : 𝒥 → ℝ), (q c).1 ∈ W := (continuous_fst.comp hq).continuousAt.eventually (hW.mem_nhds (by
    change (q 0).1 ∈ W
    rw [hq0]; exact (hWe ▸ hO.1.2.1).1))
  have e3 : ∀ᶠ c in 𝓝 (0 : 𝒥 → ℝ), (q c).1.2.2 ∈ X.K.dom X.L X.hB := ((continuous_snd.comp (continuous_snd.comp continuous_fst)).comp hq).continuousAt.eventually ((X.K.isOpen_dom X.L X.hB).mem_nhds (by
    change (q 0).1.2.2 ∈ _
    rw [hq0]; exact hO.1.2.2.1))
  filter_upwards [e1, e2, e3] with c h1 h2 h3 hc
  have hqc : q c = ((0, 0, D.v₀ + 𝔓.shOp 𝔮 0 c), 0) := 𝔓.center_add_varSh 𝔮 S c
  change q c ∈ X.O
  have hlev : X.level (q c) = X.lam := by
    rw [hqc]
    exact (𝔓.level_add_shOp 𝔮 D.v₀ c).trans (by rw [hc, add_zero]; rfl)
  have hdom : (q c).1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB := by
    rw [hWe]
    exact ⟨h2, fun m => by rw [hqc]; exact le_rfl⟩
  have hsat : X.K.Sat X.L X.hB (q c).1.2.2 := by
    intro z hz
    have h5 := ChartData.sat_of_mem X.center_mem z hz
    have h6 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A (q c).1.2.2 = anchorLevel X.𝓕.𝔅 X.L X.hB X.A X.center.1.2.2 := hlev
    rw [h6]
    have hzp : z ∉ B.punct := X.K.notMem_punct hz (X.K.self_mem hz)
    have hcon := (D.con z hz).2.2.1
    by_cases hcyl : B.IsTrivialCyl z
    · have h7 : mapOf δ X.𝓕.𝔅 X.L X.hB (q c).1.2.2 z = mapOf δ X.𝓕.𝔅 X.L X.hB X.center.1.2.2 z := by
        rw [hqc]
        refine 𝔓.mapOf_add_shOp_off 𝔮 D.v₀ c ?_
        rintro b ⟨y, rfl⟩
        exact (𝔓.not_cyl b y).2 hcyl
      rw [h7]; exact h5
    · obtain ⟨b, y, rfl⟩ := 𝔓.cover z hcyl
      have hy : y ∉ (𝔓.C b).punct := fun h => hzp (((𝔮 b).hR.punct y).2 h)
      have h7 : mapOf δ X.𝓕.𝔅 X.L X.hB (q c).1.2.2 (𝔓.e b y) = mapOf δ X.𝓕.𝔅 X.L X.hB X.center.1.2.2 (𝔓.e b y) + (c b, 0) := by
        rw [hqc]
        exact 𝔓.mapOf_add_shOp 𝔮 D.v₀ c b hy
      have hl : (X.K.type (𝔓.e b y)).lev = none := by
        cases hl : (X.K.type (𝔓.e b y)).lev with
        | none => rfl
        | some r => exact absurd (hcon.second r hl).1 hcyl
      rw [h7]
      refine ⟨?_, ?_, ?_⟩
      · rw [Prod.snd_add, add_zero]; exact h5.1
      · rw [Prod.snd_add, add_zero]; exact h5.2.1
      · unfold ConstraintType.dev; rw [hl]; rfl
  have hr : ∀ m, (q c).1.1 m = 0 := fun m => by rw [hqc]; rfl
  have ha : (q c).1.2.1 = 0 := by rw [hqc]
  have hgl : (q c).1 ∈ glueDom X.hB := mem_glueDom_of_tauDom hdom.1.1
  refine ChartData.mem_O_iff.2 ⟨⟨h1, hdom, h3, ?_, Constraints.kap_eq_of_sat h3 hsat⟩, hlev⟩
  have htau : tau X.hβ X.𝓕.𝔅 X.L X.hB (q c).1 = (q c).1 := tau_zero (fun z => hr (ifaceIdx X.hB z)) ha
  refine tgt_eq_self (hk := D.agrees_zero) hdom.1 htau ?_
  intro y hy hy'
  have hoff : OffGlued X.𝓕.𝔅 (q c).1 y := fun j hj => (hj (pairGl_eq_zero hr ha j)).elim
  · have h8 : glueAt X.β X.𝓕.𝔅 X.L D.agrees_zero (q c).1 y = mapOf δ X.𝓕.𝔅 X.L X.hB (q c).1.2.2 y := ChartData.glueAt_eq_mapOf (X := X) hgl hr D.agrees_zero hoff hy'
    change (glueAt X.β X.𝓕.𝔅 X.L D.agrees_zero (q c).1 y).2 ∈ _
    rw [h8, hqc]
    change (mapOf δ D.𝓕.𝔅 L hB (D.v₀ + 𝔓.shOp 𝔮 0 c) y).2 ∈ range L.emb
    have h9 : (mapOf δ D.𝓕.𝔅 L hB (D.v₀ + 𝔓.shOp 𝔮 0 c) y).2 = (mapOf δ D.𝓕.𝔅 L hB D.v₀ y).2 := by
      by_cases hyb : ∃ b, y ∈ range (𝔓.e b)
      · obtain ⟨b, y', rfl⟩ := hyb
        rw [𝔓.mapOf_add_shOp 𝔮 D.v₀ c b fun h => hy' (((𝔮 b).hR.punct y').2 h), Prod.snd_add, add_zero]
      · rw [𝔓.mapOf_add_shOp_off 𝔮 D.v₀ c fun b h => hyb ⟨b, h⟩]
    rw [h9, D.h₀.1 y hy']
    exact mem_range_self _

/-- The shifts which do not change the levels of the floors. -/
abbrev LevelKer : Type := LinearMap.ker (𝔓.levelMean (D := D))

/-- The variations which belong to these shifts. -/
def kerSh : ScOperator (ScBanach.const (𝔓.LevelKer (D := D))) (D.chart S).Var :=
  (𝔓.varSh 𝔮 S).comp (ScOperator.ofConst (LinearMap.toContinuousLinearMap (LinearMap.ker (𝔓.levelMean (D := D))).subtype))

theorem kerSh_apply (c : 𝔓.LevelKer (D := D)) : 𝔓.kerSh 𝔮 S 0 c = 𝔓.varSh 𝔮 S 0 (c : 𝒥 → ℝ) := rfl

theorem eventually_kerSh_mem : ∀ᶠ c : 𝔓.LevelKer (D := D) in 𝓝 0, (D.chart S).center + (D.chart S).ins 0 (𝔓.kerSh 𝔮 S 0 c) ∈ (D.chart S).O := by
  have h : Tendsto (fun c : 𝔓.LevelKer (D := D) => (c : 𝒥 → ℝ)) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto' _ _ rfl
  filter_upwards [h.eventually (𝔓.eventually_shift_mem 𝔮 S)] with c hc
  exact hc c.2

/-- **The variation along a small shift** is the shift of the centre. -/
theorem eventually_var_kerSh : ∀ᶠ c : 𝔓.LevelKer (D := D) in 𝓝 0, (D.chart S).var (𝔓.kerSh 𝔮 S 0 c) = (D.chart S).center + (D.chart S).ins 0 (𝔓.kerSh 𝔮 S 0 c) :=
  (𝔓.eventually_kerSh_mem 𝔮 S).mono fun _ hc => (D.chart S).retr.apply_eq_self_of_mem_retract hc

/-- **The pieces remain at the centres of their charts.** -/
theorem eventually_varb_kerSh (h : D.v₀ ∈ (ZSp δ hB N).smooth) (b : 𝒥) : ∀ᶠ c : 𝔓.LevelKer (D := D) in 𝓝 0, (𝔮 b).varb S (S' b) (𝔓.kerSh 𝔮 S 0 c) = ((𝔮 b).D'.chart (S' b)).center := by
  let X' := (𝔮 b).D'.chart (S' b)
  have hU : ∀ᶠ c : 𝔓.LevelKer (D := D) in 𝓝 0, 𝔓.kerSh 𝔮 S 0 c ∈ (𝔮 b).varbDom S (S' b) :=
    (𝔓.kerSh 𝔮 S 0).continuous.continuousAt.eventually (((𝔮 b).isOpen_varbDom S (S' b) h).mem_nhds (by
      rw [show 𝔓.kerSh 𝔮 S 0 (0 : 𝔓.LevelKer (D := D)) = 0 from map_zero (𝔓.kerSh 𝔮 S 0)]; exact (𝔮 b).zero_mem_varbDom S (S' b)))
  filter_upwards [𝔓.eventually_var_kerSh 𝔮 S, hU] with c hc hu
  have h1 : (D.chart S).var (𝔓.kerSh 𝔮 S 0 c) = ((0, 0, D.v₀ + 𝔓.shOp 𝔮 0 (c : 𝒥 → ℝ)), 0) := hc.trans (𝔓.center_add_varSh 𝔮 S c)
  set q : X'.Sp 0 := (𝔮 b).res ((D.chart S).var (𝔓.kerSh 𝔮 S 0 c)) with hq
  have hqU : q ∈ X'.retr.U := hu.2
  have hE : IsEmpty (Fin X'.B.top) := by rw [show X'.B.top = 0 from (𝔮 b).top]; infer_instance
  have hq2 : q = ((0, 0, zShift X'.𝓕.𝔅 X'.L X'.hB (fun _ => (c : 𝒥 → ℝ) b) X'.v₀), 0) := by
    rw [hq, h1]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (map_zero (𝔮 b).lam)
    exact (𝔓.resZ_add_shOp 𝔮 D.v₀ c b).trans (congrArg _ (𝔮 b).restr.center.symm)
  have hlev : X'.level q = X'.lam + fun _ => (c : 𝒥 → ℝ) b := by
    rw [hq2]; exact anchorLevel_zShift _ _ _ _ _ _
  have ht : X'.toLevel q = X'.center := by
    have h2 : (X'.toLevel q).1.2.2 = X'.v₀ := by
      change zShift X'.𝓕.𝔅 X'.L X'.hB (X'.lam - X'.level q) q.1.2.2 = _
      rw [hlev, hq2]
      change zShift X'.𝓕.𝔅 X'.L X'.hB _ (zShift X'.𝓕.𝔅 X'.L X'.hB _ X'.v₀) = _
      rw [← zShift_add, sub_add_cancel_left, neg_add_cancel, zShift_zero]
    refine Prod.ext (Prod.ext (funext fun m => hE.elim m) (Prod.ext ?_ h2)) ?_
    · change q.1.2.1 = 0
      rw [hq2]
    · change q.2 = 0
      rw [hq2]
  have h3 := (ChartData.retr_eq_tau_toLevel hqU (by rw [ht]; exact ChartData.sat_of_mem X'.center_mem) (𝔮 b).D'.agrees_zero (by
    rw [ht]; exact fun y hy hy' => ChartData.glueAt_mem_range X'.center_mem (𝔮 b).D'.agrees_zero hy hy')).2
  change X'.retr q = X'.center
  rw [h3, ht]
  refine Prod.ext (tau_zero (fun z => hE.elim (ifaceIdx X'.hB z)) rfl) ?_
  rw [hq2]; rfl

/-- **The derivative of the variation along a shift.** -/
theorem scDeriv_var_kerSh (h : D.v₀ ∈ (ZSp δ hB N).smooth) {U : Set ((D.chart S).Var 0)} (hU : IsOpen U) (h0 : 0 ∈ U) (hUs : U ⊆ (D.chart S).varDom) (c : 𝔓.LevelKer (D := D)) :
    scDeriv (E := (D.chart S).Var) (F := (D.chart S).Sp) U (D.chart S).var 0 (𝔓.kerSh 𝔮 S 0 c) = (D.chart S).ins 0 (𝔓.kerSh 𝔮 S 0 c) :=
  scDeriv_of_affine hU h0 (((D.chart S).isScSmooth_var h).of_subset (relOpen_univ' hU).isScDomain hUs) (𝔓.kerSh 𝔮 S) ((D.chart S).ins.comp (𝔓.kerSh 𝔮 S)) ((D.chart S).center_smooth h) (𝔓.eventually_var_kerSh 𝔮 S) c

/-- **The derivative of the variation of a piece along a shift is `0`.** -/
theorem scDeriv_varb_kerSh (h : D.v₀ ∈ (ZSp δ hB N).smooth) (b : 𝒥) {U : Set ((D.chart S).Var 0)} (hU : IsOpen U) (h0 : 0 ∈ U) (hUs : U ⊆ (𝔮 b).varbDom S (S' b)) (c : 𝔓.LevelKer (D := D)) :
    scDeriv (E := (D.chart S).Var) (F := ((𝔮 b).D'.chart (S' b)).Sp) U ((𝔮 b).varb S (S' b)) 0 (𝔓.kerSh 𝔮 S 0 c) = 0 :=
  scDeriv_of_affine hU h0 (((𝔮 b).isScSmooth_varb S (S' b) h).of_subset (relOpen_univ' hU).isScDomain hUs) (𝔓.kerSh 𝔮 S) ⟨fun _ => 0, fun _ _ => map_zero _⟩ ((𝔮 b).center_smooth' S (S' b) h)
    ((𝔓.eventually_varb_kerSh 𝔮 S S' h b).mono fun _ hc => hc.trans (add_zero _).symm) c

/-- The shifts are independent. -/
theorem ins_kerSh_injective (hne : ∀ b, ∃ y, y ∉ (𝔓.C b).punct) : Injective fun c : 𝔓.LevelKer (D := D) => (D.chart S).ins 0 (𝔓.kerSh 𝔮 S 0 c) := fun c c' h => by
  have h1 : 𝔓.shOp 𝔮 0 (c : 𝒥 → ℝ) = 𝔓.shOp 𝔮 0 (c' : 𝒥 → ℝ) := congrArg (fun p : (D.chart S).Sp 0 => p.1.2.2) h
  refine Subtype.ext (funext fun b => ?_)
  obtain ⟨y, hy⟩ := hne b
  have h2 := 𝔓.mapOf_add_shOp 𝔮 D.v₀ c b hy
  rw [h1, 𝔓.mapOf_add_shOp 𝔮 D.v₀ c' b hy] at h2
  exact (congrArg Prod.fst (add_left_cancel h2)).symm

/-- The constants which are equal on each floor change the levels by these constants. -/
theorem levelMean_floor (t : Fin (B.top + 1) → ℝ) : 𝔓.levelMean (D := D) (fun b => t (𝔓.i b)) = t := by
  classical
  funext i
  have h1 : ∀ x ∈ D.A.Υ i, ∑ b, (if x ∈ range (𝔓.e b) then LinearMap.proj (R := ℝ) (φ := fun _ : 𝒥 => ℝ) b else 0) (fun b => t (𝔓.i b)) = t i := fun x hx => by
    obtain ⟨b, y, rfl⟩ := 𝔓.cover x (D.anchor_spec i x hx).1
    rw [Finset.sum_eq_single b]
    · rw [if_pos (mem_range_self y)]
      exact congrArg t (Fin.ext ((𝔓.floor b y).symm.trans (D.A.floor i _ hx)))
    · intro b' _ hb'
      rw [if_neg]; · rfl
      rintro ⟨y', h⟩
      exact hb' (𝔓.disj _ _ _ _ h)
    · exact fun h => absurd (Finset.mem_univ b) h
  simp only [levelMean, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (D.A.nonempty i))

/-- **The dimension of the space of the shifts** is the number of the pieces minus the number of the floors. -/
theorem finrank_levelKer : Module.finrank ℝ (𝔓.LevelKer (D := D)) + (B.top + 1) = Fintype.card 𝒥 := by
  have h1 : Module.finrank ℝ (LinearMap.range (𝔓.levelMean (D := D))) + Module.finrank ℝ (𝔓.LevelKer (D := D)) = _ := LinearMap.finrank_range_add_finrank_ker (𝔓.levelMean (D := D))
  rw [LinearMap.range_eq_top.2 fun t => ⟨_, 𝔓.levelMean_floor t⟩, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  omega

end PieceSystem

end SFT
