import SFT.Building.MapEvaluation
import SFT.Building.GluedValues
import SFT.Building.ConstraintFunction

/-!
# Smoothness of the glued maps on the levels

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2 and 10; HWZ, *Applications of Polyfold Theory I*, Proposition 2.54.

`w_x = ⊕̄(x)` is the glued map for `x = (r, a, ũ)`. At a point `y` of `S` which is neither a puncture nor a nodal point the value `w_x([y])` is of class `C^{m+1}` in `(x, y)`
for `x` on level `m`, up to the shift of the floor. The point may lie in a disc, glued or not.

* `contDiffAt_gluedShift_sub`: the difference of the shifts of two floors which are glued to one floor is a smooth function of `r`.
* **`contDiffAt_preVec`**: the interpolation on the necks. At a neck which is not glued the point stays at a bounded distance from the end, there the glued map is the map itself.
* `GlueReg`: the open set of the `x`, not only with `r ≥ 0`, for which the formulas are used.
* **`contDiffAt_repVal`**: the values of the glued maps at points `y(z)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. The shifts -/

section Shift

theorem contDiffAt_expProfile {r : ℝ} (h : r ≠ 0) : ContDiffAt ℝ ∞ expProfile r := ((contDiffAt_id.inv h).exp).sub contDiffAt_const

variable {k : ℕ}

/-- The difference of the shifts of two floors which are glued to one floor is a smooth function of `r`. -/
theorem contDiffAt_gluedShift_sub {r₀ : Fin k → ℝ} {i j : Fin (k + 1)} (h : floorIndex r₀ i = floorIndex r₀ j) :
    ContDiffAt ℝ ∞ (fun r : Fin k → ℝ => gluedShift r j - gluedShift r i) r₀ := by
  have key : ∀ i j : Fin (k + 1), i ≤ j → floorIndex r₀ i = floorIndex r₀ j → ContDiffAt ℝ ∞ (fun r : Fin k → ℝ => gluedShift r j - gluedShift r i) r₀ := by
    intro i j
    induction j using Fin.induction with
    | zero =>
      intro hij _
      obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
      simp only [sub_self]; exact contDiffAt_const
    | succ m ih =>
      intro hij h
      rcases hij.eq_or_lt with rfl | hlt
      · simp only [sub_self]; exact contDiffAt_const
      · have h1 : i ≤ m.castSucc := Fin.le_castSucc_iff.2 hlt
        have h2 := floorIndex_mono r₀ (show (i : ℕ) ≤ m from h1)
        have h3 := floorIndex_mono r₀ (Nat.le_succ (m : ℕ))
        rw [Fin.val_succ] at h
        have h4 : floorIndex r₀ i = floorIndex r₀ m := le_antisymm h2 (h ▸ h3)
        have h5 : r₀ m ≠ 0 := fun h6 => by have := floorIndex_succ_of_eq h6; omega
        have h7 : ContDiffAt ℝ ∞ (fun r : Fin k → ℝ => expProfile (r m)) r₀ := (contDiffAt_expProfile h5).comp r₀ (contDiff_apply ℝ ℝ m).contDiffAt
        refine ((ih h1 h4).add h7).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_apply m).continuousAt.eventually_ne h5] with r hr
        rw [(gluedShift_succ m).2 hr]; ring
  rcases le_total i j with hij | hij
  · exact key i j hij h
  · exact ((key j i hij h.symm).neg).congr_of_eventuallyEq (Eventually.of_forall fun r => (neg_sub _ _).symm)

/-- Floors which are glued to one floor remain so for nearby parameters. -/
theorem eventually_floorIndex_eq {r₀ : Fin k → ℝ} {i j : ℕ} (h : floorIndex r₀ i = floorIndex r₀ j) : ∀ᶠ r in 𝓝 r₀, floorIndex r i = floorIndex r j := by
  have key : ∀ i j : ℕ, i ≤ j → floorIndex r₀ i = floorIndex r₀ j → ∀ᶠ r in 𝓝 r₀, floorIndex r i = floorIndex r j := fun i j hij h => by
    have h1 : ∀ m : Fin k, i ≤ m → (m : ℕ) < j → r₀ m ≠ 0 := fun m h2 h3 h0 => by
      have h4 := floorIndex_succ_of_eq h0
      have h5 := floorIndex_mono r₀ h2
      have h6 := floorIndex_mono r₀ (show (m : ℕ) + 1 ≤ j from h3)
      omega
    have h2 : ∀ᶠ r in 𝓝 r₀, ∀ m : Fin k, i ≤ m → (m : ℕ) < j → r m ≠ 0 := eventually_all.2 fun m => by
      by_cases h3 : i ≤ m ∧ (m : ℕ) < j
      · exact ((continuous_apply m).continuousAt.eventually_ne (h1 m h3.1 h3.2)).mono fun r hr _ _ => hr
      · exact Eventually.of_forall fun r a b => absurd ⟨a, b⟩ h3
    filter_upwards [h2] with r hr
    refine congrArg Finset.card (Finset.filter_congr fun m _ => ?_)
    exact ⟨fun a => ⟨a.1.trans_le hij, a.2⟩, fun a => ⟨lt_of_not_ge fun b => hr m b a.1 a.2, a.2⟩⟩
  rcases le_total i j with hij | hij
  · exact key i j hij h
  · exact (key j i hij h.symm).mono fun r hr => hr.symm

end Shift

/-! ## 2. The interpolation on the necks -/

section PreVec

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ → ℝ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {C : Z → PlumbingPar X} {q : Z → X.S} {V : Z → X.S → F} {z₀ : Z} {k : WithTop ℕ∞}

lemma radius_ge {c : ℂ} (hc : c ≠ 0) {M : ℝ} (h : ‖c‖ ≤ Real.exp (-2 * Real.pi * M)) : M ≤ radius c := by
  have hpi := Real.pi_pos
  have h1 := (Real.log_le_iff_le_exp (norm_pos_iff.2 hc)).2 h
  rw [radius, le_div_iff₀ (by positivity)]
  linarith

/-- **The values of the interpolated maps** at the points `q(z)`, for a point `q(z₀)` of `S°` which is not nodal, are as smooth as the data. -/
theorem contDiffAt_preVec (hβ : IsCutoff β) (hk : k ≤ ∞) (hC : ∀ x, ContDiffAt ℝ k (fun z => (C z).at' x) z₀) (hL : LongNecks (C z₀))
    (hq : ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) k q z₀) (hp : q z₀ ∈ 𝒟.dom (C z₀)) (hn : q z₀ ∉ nodalPts X) (h1 : ContDiffAt ℝ k (fun z => V z (q z)) z₀)
    (h2 : ∀ x p', 𝒟.RelAt (C z₀) x (q z₀) p' → ∀ q' : Z → X.S, ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) k q' z₀ → q' z₀ = p' → ContDiffAt ℝ k (fun z => V z (q' z)) z₀) :
    ContDiffAt ℝ k (fun z => preVec 𝒟 (C z) β (V z) (q z)) z₀ := by
  have hne : ∀ x, q z₀ ∈ 𝒟.cdisk x 1 → 𝒟.chart x (q z₀) ≠ 0 := fun x hx h0 => hn (by
    have h3 : q z₀ = x.1 := (𝒟.chart x).injOn hx.1 (self_mem_cdisk (𝒟 := 𝒟) x zero_le_one).1 (h0.trans (𝒟.zero x).symm)
    exact h3 ▸ x.2)
  have hch : ∀ x, q z₀ ∈ (𝒟.chart x).source → ContDiffAt ℝ k (fun z => 𝒟.chart x (q z)) z₀ := fun x hx =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp z₀ ((contMDiffAt_chart hx).of_le hk) hq)
  by_cases h : ∃ x, (C z₀).at' x ≠ 0 ∧ q z₀ ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    have h4 := hch x hx.1
    have h5 := hne x (disk_subset_cdisk _ _ hx)
    have hr := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
    have h6 : ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) k (fun z => 𝒟.trans (C z) x (q z)) z₀ := by
      have h7 : ContDiffAt ℝ k (fun z => (C z).at' x / 𝒟.chart x (q z)) z₀ := by
        simp only [div_eq_mul_inv]; exact (hC x).mul (h4.inv h5)
      have h8 : ‖(C z₀).at' x / 𝒟.chart x (q z₀)‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ hr.lt_norm.le (norm_nonneg _)
      exact ContMDiffAt.comp (g := 𝒟.pt (partner x)) z₀ ((contMDiffAt_pt h8).of_le hk) h7.contMDiffAt
    have h7 : ContDiffAt ℝ k (fun z => weight β ((C z).at' x) (𝒟.chart x (q z))) z₀ := by
      have a1 : ContDiffAt ℝ k (fun z => radius (𝒟.chart x (q z))) z₀ := ContDiffAt.comp (g := radius) z₀ ((contDiffAt_radius h5).of_le hk) h4
      have a2 : ContDiffAt ℝ k (fun z => radius ((C z).at' x)) z₀ := ContDiffAt.comp (g := radius) (f := fun z => (C z).at' x) z₀ ((contDiffAt_radius h0).of_le hk) (hC x)
      exact (hβ.smooth.contDiffAt.of_le hk).comp z₀ (a1.sub (a2.div_const 2))
    have h9 : ContDiffAt ℝ k (fun z => weight β ((C z).at' x) (𝒟.chart x (q z)) • V z (q z) +
        (1 - weight β ((C z).at' x) (𝒟.chart x (q z))) • V z (𝒟.trans (C z) x (q z))) z₀ :=
      (h7.smul h1).add ((contDiffAt_const.sub h7).smul (h2 x _ hr _ h6 rfl))
    refine h9.congr_of_eventuallyEq ?_
    filter_upwards [(hC x).continuousAt.eventually_ne h0, hq.continuousAt.eventually ((𝒟.isOpen_disk x 1).mem_nhds hx)] with z a b
    exact preVec_of_mem a b
  · push Not at h
    refine h1.congr_of_eventuallyEq ?_
    have hfin := (finite_nodalPts X).to_subtype
    have key : ∀ x, ∀ᶠ z in 𝓝 z₀, (C z).at' x ≠ 0 → q z ∈ 𝒟.disk x 1 → radius (𝒟.chart x (q z)) ≤ radius ((C z).at' x) / 2 - 1 := fun x => by
      by_cases h3 : q z₀ ∈ 𝒟.cdisk x 1
      · have h4 : ContinuousAt (fun z => radius (𝒟.chart x (q z))) z₀ :=
          ContinuousAt.comp (g := radius) (contDiffAt_radius (hne x h3)).continuousAt (hch x h3.1).continuousAt
        by_cases h0 : (C z₀).at' x = 0
        · have h5 : ∀ᶠ z in 𝓝 z₀, ‖(C z).at' x‖ < Real.exp (-2 * Real.pi * (2 * (radius (𝒟.chart x (q z₀)) + 1) + 2)) :=
            (hC x).continuousAt.norm.eventually (gt_mem_nhds (by beta_reduce; rw [h0, norm_zero]; exact Real.exp_pos _))
          filter_upwards [h4.eventually (gt_mem_nhds (lt_add_one _)), h5] with z a b c _
          have := radius_ge c b.le
          linarith
        · have h6 : radius (𝒟.chart x (q z₀)) = 0 := (radius_eq_iff (hne x h3)).2 (by
            rw [mul_zero, Real.exp_zero]
            exact le_antisymm h3.2 (not_lt.1 fun h7 => h x h0 ⟨h3.1, h7⟩))
          have h7 := hL x h0
          have h8 : ContinuousAt (fun z => radius ((C z).at' x) / 2 - 1) z₀ :=
            ((ContinuousAt.comp (g := radius) (f := fun z => (C z).at' x) (contDiffAt_radius h0).continuousAt (hC x).continuousAt).div_const 2).sub_const 1
          filter_upwards [h4.eventually_lt h8 (by rw [h6]; linarith)] with z a _ _ using a.le
      · filter_upwards [hq.continuousAt.eventually ((isClosed_cdisk x le_rfl).isOpen_compl.mem_nhds h3)] with z a _ b
        exact absurd (disk_subset_cdisk _ _ b) a
    filter_upwards [eventually_all.2 key] with z hz
    by_cases hx : ∃ x, (C z).at' x ≠ 0 ∧ q z ∈ 𝒟.disk x 1
    · obtain ⟨x, h0, hx⟩ := hx
      rw [preVec_of_mem h0 hx, weight_eq_one hβ (hz x h0 hx), sub_self, zero_smul, add_zero, one_smul]
    · exact preVec_of_notMem fun x h0 hp => hx ⟨x, h0, hp⟩

end PreVec

/-! ## 3. The glued maps -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- **The set of the data** `x = (r, a, ũ)`, not only with `r ≥ 0`, for which the glued maps are used. -/
structure GlueReg (x : (GSp δ hB N) 0) : Prop where
  mem : x ∈ glueOpen hB
  lt : ∀ e, ‖glPar x e‖ < 1 / 2

theorem GlueReg.of_mem {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) : GlueReg x := ⟨hx.1, norm_glPar_lt hx⟩

variable {x : (GSp δ hB N) 0}

theorem GlueReg.eventually {x₀ : (GSp δ hB N) 0} (h : GlueReg x₀) : ∀ᶠ x in 𝓝 x₀, GlueReg x := by
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ p ∈ (NodedSurface.sigma Y).nodes, ‖glPar x p‖ < 1 / 2 :=
    ((NodedSurface.sigma Y).finite_nodes.eventually_all).2 fun p _ => (contDiffAt_glPar hB 0 (x := x₀) h.mem p).continuousAt.norm.eventually (gt_mem_nhds (h.lt p))
  filter_upwards [(isOpen_glueOpen hB).mem_nhds h.mem, h1] with x a b
  refine ⟨a, fun e => ?_⟩
  by_cases he : e ∈ (NodedSurface.sigma Y).nodes
  · exact b e he
  · rw [glPar, dif_neg fun ⟨z, hz⟩ => he (hz ▸ z.2.1), dif_neg fun h => he h.1, norm_zero]; norm_num

theorem GlueReg.at_eq (h : GlueReg x) (c : I) (y : nodalPts (Y c)) :
    (gluePar x c).at' y = gluingConst (glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) := by
  have h1 : (gluePar x c).at' y = if ‖glPar x (Sym2.map (Sigma.mk c) (nodeOf y).1)‖ < 1 then gluingConst (glPar x (Sym2.map (Sigma.mk c) (nodeOf y).1)) else 0 := rfl
  rw [h1, if_pos ((h.lt _).trans (by norm_num)), nodeOf_eq]
  rfl

theorem GlueReg.longNecks (h : GlueReg x) (c : I) : LongNecks (gluePar x c) := fun y h0 => by
  rw [h.at_eq] at h0 ⊢
  have h1 := fun h => h0 (gluingConst_eq_zero_iff.2 h)
  rw [gluingConst_eq h1, radius_expPolar]
  exact (by norm_num : (2 : ℝ) < 4).trans (Neck.four_lt_glLength h1 (h.lt _))

/-- The floors at the two ends of a glued neck are glued to one floor. -/
theorem GlueReg.floorIndex_eq (h : GlueReg x) {c : I} {y : nodalPts (Y c)} (h0 : (gluePar x c).at' y ≠ 0) :
    floorIndex x.1 (B.floor ⟨c, y.1⟩) = floorIndex x.1 (B.floor ⟨c, (partner y).1⟩) := by
  have key : ∀ z : IfacePair B, glPar x s(z.1.1, z.1.2) ≠ 0 → floorIndex x.1 (B.floor z.1.1) = floorIndex x.1 (B.floor z.1.2) := fun z hz => by
    have h1 : x.1 (ifaceIdx hB z) ≠ 0 := fun h2 => hz (by rw [glPar_iface, parGl, h2, orbitGluing_zero])
    rw [z.2.2]
    exact (floorIndex_succ_of_ne h1).symm
  have h1 : glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ≠ 0 := fun h2 => h0 (by rw [h.at_eq, h2, gluingConst_zero])
  rcases hB.floor_node _ _ (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) with h2 | h2 | h2
  · rw [h2]
  · exact key ⟨(_, _), h2⟩ h1
  · exact (key ⟨(_, _), h2⟩ (Sym2.eq_swap (a := (⟨c, y.1⟩ : (NodedSurface.sigma Y).S)) ▸ h1)).symm

/-- A disc at a nodal point contains no puncture besides its centre. -/
theorem disk_notMem_punct (𝔅 : BuildingDisks B) {c : I} {y : nodalPts (Y c)} {p : (Y c).S} (hp : p ∈ (𝔅.𝒟 c).disk y 1) (h0 : (𝔅.𝒟 c).chart y p ≠ 0) :
    (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun h => by
  have h1 := SmallDiskStructure.disk_subset_cdisk _ _ hp
  rcases free_or_nodal h with h2 | hn
  · have h3 := 𝔅.free_hol _ h2
    exact Set.disjoint_left.1 (𝔅.free_nodal _ h2 c y) ⟨0, mem_closedBall_self zero_le_one, (congrArg _ h3.2.1.symm).trans ((𝔅.free _ h2).left_inv h3.1)⟩ ⟨p, h1, rfl⟩
  · have h2 := SmallDiskStructure.eq_of_mem (SmallDiskStructure.self_mem_cdisk (𝒟 := 𝔅.𝒟 c) ⟨p, hn⟩ zero_le_one) h1
    exact h0 (h2 ▸ (𝔅.𝒟 c).zero ⟨p, hn⟩)

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (β : ℝ → ℝ)

/-- **The value of the glued map** `w_x` at the point `[y]` of the glued surface, `y ∈ S`. -/
def repVal (x : (GSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : Tgt N := preVec (𝔅.𝒟 y.1) (gluePar x y.1) β (fun p => shiftedMap 𝔅 L x ⟨y.1, p⟩) y.2

variable {𝔅 L β}

/-- The maps `s_i ∗ ũ_i`, shifted by a floor `b` which is glued to the floor of the point. -/
theorem contDiffAt_shiftedMap (m : ℕ) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {v : Z → (GSp δ hB N) m} {y : Z → (NodedSurface.sigma Y).S} {z₀ : Z}
    (hv : ContDiffAt ℝ (m + 1) v z₀) (hy : ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) (m + 1) y z₀) (hn : y z₀ ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {b : Fin (B.top + 1)}
    (hb : floorIndex ((GSp δ hB N).toBase m (v z₀)).1 b = floorIndex ((GSp δ hB N).toBase m (v z₀)).1 (B.floor (y z₀))) :
    ContDiffAt ℝ (m + 1) (fun z => tShift (-gluedShift ((GSp δ hB N).toBase m (v z)).1 b) (shiftedMap 𝔅 L ((GSp δ hB N).toBase m (v z)) (y z))) z₀ := by
  obtain ⟨R, A, V, h⟩ := exists_gsp_parts N hB m
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  have h1 := contDiffAt_mapOf_comp hB 𝔅 L m (V.contDiff.contDiffAt.comp z₀ hv) hy hn
  have h2 : ContDiffAt ℝ (m + 1) (fun z => gluedShift (R (v z)) (flo hB (y z₀)) - gluedShift (R (v z)) b) z₀ :=
    ContDiffAt.comp (g := fun r => gluedShift r (flo hB (y z₀)) - gluedShift r b) (f := fun z => R (v z)) z₀
      ((contDiffAt_gluedShift_sub (by rw [h] at hb; exact hb)).of_le hle) (R.contDiff.contDiffAt.comp z₀ hv)
  refine ((h1.fst.add h2).prodMk h1.snd).congr_of_eventuallyEq ?_
  filter_upwards [hy.continuousAt.eventually (hB.eventually_nhds fun h => hn (Or.inl h))] with z a
  rw [shiftedMap_apply 𝔅 L _ a.1, show flo hB (y z) = flo hB (y z₀) from Fin.ext a.2, h (v z)]
  exact Prod.ext (by simp only [Function.comp, tShift]; ring) rfl

/-- The version for points in one piece. -/
theorem contDiffAt_repVal_piece (hβ : IsCutoff β) (m : ℕ) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {v : Z → (GSp δ hB N) m} {c : I} {q : Z → (Y c).S} {z₀ : Z}
    (hv : ContDiffAt ℝ (m + 1) v z₀) (hq : ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) (m + 1) q z₀) (hx : GlueReg ((GSp δ hB N).toBase m (v z₀)))
    (hd : q z₀ ∈ (𝔅.𝒟 c).dom (gluePar ((GSp δ hB N).toBase m (v z₀)) c)) (hn : (⟨c, q z₀⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {b : Fin (B.top + 1)}
    (hb : floorIndex ((GSp δ hB N).toBase m (v z₀)).1 b = floorIndex ((GSp δ hB N).toBase m (v z₀)).1 (B.floor ⟨c, q z₀⟩)) :
    ContDiffAt ℝ (m + 1) (fun z => tShift (-gluedShift ((GSp δ hB N).toBase m (v z)).1 b) (repVal 𝔅 L β ((GSp δ hB N).toBase m (v z)) ⟨c, q z⟩)) z₀ := by
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  have hin : ∀ {q' : Z → (Y c).S}, ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) (m + 1) q' z₀ →
      ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) (m + 1) (fun z => (⟨c, q' z⟩ : (NodedSurface.sigma Y).S)) z₀ := fun h =>
    ContMDiffAt.comp (g := fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) z₀ (contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c).contMDiffAt h
  have hv0 : ContinuousAt (fun z => (GSp δ hB N).toBase m (v z)) z₀ := ((GSp δ hB N).toBase m).continuous.continuousAt.comp hv.continuousAt
  have hC : ∀ y : nodalPts (Y c), ContDiffAt ℝ (m + 1) (fun z => (gluePar ((GSp δ hB N).toBase m (v z)) c).at' y) z₀ := fun y => by
    have h1 := ContDiffAt.comp (g := fun x : (GSp δ hB N) m => glPar ((GSp δ hB N).toBase m x) s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) z₀
      ((contDiffAt_glPar hB m hx.mem _).of_le hle) hv
    refine ((contDiff_gluingConst.contDiffAt.of_le hle).comp z₀ h1).congr_of_eventuallyEq ?_
    filter_upwards [hv0.eventually hx.eventually] with z a using a.at_eq c y
  have key := contDiffAt_preVec (V := fun z p => tShift (-gluedShift ((GSp δ hB N).toBase m (v z)).1 b) (shiftedMap 𝔅 L ((GSp δ hB N).toBase m (v z)) ⟨c, p⟩))
    hβ hle hC (hx.longNecks c) hq hd (fun h => hn (Or.inr (mem_nodalPts_sigma.2 h))) (contDiffAt_shiftedMap m hv (hin hq) hn hb) fun y p' hr q' hq' h0 => by
      subst h0
      refine contDiffAt_shiftedMap m hv (hin hq') (disk_notMem_punct 𝔅 hr.2.2.1 hr.symm.chart_ne_zero) ?_
      rw [hb, floor_disc 𝔅 hB (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.1), hx.floorIndex_eq hr.1, floor_disc 𝔅 hB (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.2.1)]
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun z => (preVec_tShift _ _ _).symm)

/-- **The values of the glued maps** `w_x([y])` are of class `C^{m+1}` on level `m`, up to the shift of the floor, at the points which are neither punctures nor nodal points. -/
theorem contDiffAt_repVal (hβ : IsCutoff β) (m : ℕ) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {v : Z → (GSp δ hB N) m} {y : Z → (NodedSurface.sigma Y).S} {z₀ : Z}
    (hv : ContDiffAt ℝ (m + 1) v z₀) (hy : ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) (m + 1) y z₀) (hx : GlueReg ((GSp δ hB N).toBase m (v z₀)))
    (hd : (y z₀).2 ∈ (𝔅.𝒟 (y z₀).1).dom (gluePar ((GSp δ hB N).toBase m (v z₀)) (y z₀).1)) (hn : y z₀ ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {b : Fin (B.top + 1)}
    (hb : floorIndex ((GSp δ hB N).toBase m (v z₀)).1 b = floorIndex ((GSp δ hB N).toBase m (v z₀)).1 (B.floor (y z₀))) :
    ContDiffAt ℝ (m + 1) (fun z => tShift (-gluedShift ((GSp δ hB N).toBase m (v z)).1 b) (repVal 𝔅 L β ((GSp δ hB N).toBase m (v z)) (y z))) z₀ := by
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨c, q₀, h0⟩ : ∃ c q₀, y z₀ = ⟨c, q₀⟩ := ⟨_, _, rfl⟩
  have h1 : pieceRetr Y c (y z₀) = q₀ := (congrArg (pieceRetr Y c) h0).trans (pieceRetr_mk c q₀)
  have hq : ContMDiffAt 𝓘(ℝ, Z) 𝓘(ℝ, E2) (m + 1) (fun z => pieceRetr Y c (y z)) z₀ := ((contMDiff_pieceRetr c).contMDiffAt.of_le hle).comp z₀ hy
  have h2 : ∀ᶠ z in 𝓝 z₀, y z = ⟨c, pieceRetr Y c (y z)⟩ := by
    have h3 : range (fun p : (Y c).S => (⟨c, p⟩ : (NodedSurface.sigma Y).S)) ∈ 𝓝 (y z₀) :=
      (isOpen_range_sigmaMk (σ := fun c => (Y c).S)).mem_nhds ⟨q₀, h0.symm⟩
    filter_upwards [hy.continuousAt.eventually h3] with z ⟨p, hp⟩
    rw [← hp]; exact congrArg (fun p : (Y c).S => (⟨c, p⟩ : (NodedSurface.sigma Y).S)) (pieceRetr_mk c p).symm
  have h4 : y z₀ = ⟨c, pieceRetr Y c (y z₀)⟩ := h2.self_of_nhds
  have key := contDiffAt_repVal_piece (𝔅 := 𝔅) (L := L) hβ m hv hq hx (by rw [h1]; rw [h0] at hd; exact hd) (h4 ▸ hn) (b := b) (by rw [← h4]; exact hb)
  exact key.congr_of_eventuallyEq (h2.mono fun z hz => congrArg (fun y => tShift _ (repVal 𝔅 L β _ y)) hz)

end Glued

end SFT
