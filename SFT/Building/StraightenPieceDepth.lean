import SFT.Building.StraightenPieceMain
import SFT.Building.PiecesNearWalkSupport

/-!
# The map of a piece on compact parts of the core

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13, and Section 17.

The map `pieceVal` of a piece is straightened at the depth `ℓ` at the free punctures. On a compact part of the core it does not depend on `ℓ`, if `ℓ` is large, and the bound for `ℓ` is the same for all parameters in a compact set.

* `exists_endCoord_bound`: `|h_y(w, ζ)| ≥ e^{-2π(ℓ + 1)}` for `s ≤ M`, `w` in a compact set and `ℓ ≥ ℓ₀(M)`.
* `mixVal`, **`exists_pieceVal_eq`**: the value of `pieceVal` on a compact part of the core.
* `exists_coreSet`: every compact part of the core lies in `{s ≤ ℓ}` for large `ℓ`.
* **`eventually_visible`**: near an element with `r = 0`, `a = 0` the glued map is the map itself on a compact part of the core.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength glTwist)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem

/-- `|Γ(w, ζ)|` is bounded below for `w` in a compact set and `s ≤ M`. -/
theorem DiscFamily.exists_bound {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} (Γ : DiscFamily W O) {W₀ : Set W} (hW : IsCompact W₀) (hWO : W₀ ⊆ O) (M : ℝ) :
    ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∀ w ∈ W₀, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ M → Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ‖Γ.G (w, expPolar p)‖ := by
  set A : Set ℂ := closedBall 0 1 ∩ {z | Real.exp (-2 * Real.pi * M) ≤ ‖z‖} with hA
  have hAc : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hpA : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ M → expPolar p ∈ A := fun p h1 h2 => ⟨expPolar_mem_ball h1, by
    change _ ≤ ‖expPolar p‖
    rw [General.norm_expPolar']; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])⟩
  obtain ⟨m, hm, hb⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ W₀ ×ˢ A, m ≤ ‖Γ.G x‖ := by
    rcases (W₀ ×ˢ A).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, h1⟩ := (hW.prod hAc).exists_isMinOn h (f := fun x => ‖Γ.G x‖) fun x hx => ((Γ.smooth x.1 (hWO hx.1) x.2).continuousAt.norm).continuousWithinAt
      exact ⟨_, norm_pos_iff.2 (Γ.ne_zero x.1 (hWO hx.1) x.2 fun h0 => by
        have := hx.2.2
        rw [h0, mem_ofPred_eq, norm_zero] at this
        exact absurd this (not_le.2 (Real.exp_pos _))), fun y hy => h1 hy⟩
  have h1 : Tendsto (fun ℓ : ℝ => Real.exp (-2 * Real.pi * (ℓ + 1))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (by linarith [Real.pi_pos])
  obtain ⟨ℓ₀, h2⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hm))
  exact ⟨ℓ₀, fun ℓ hℓ w hw p hp hpM => (h2 ℓ hℓ).trans (hb (w, expPolar p) ⟨hw, hpA p hp hpM⟩)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β β' : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}

/-! ## 1. Compact parts of the core -/

variable [T2Space Q]

/-- Every compact part of the core lies in `{s ≤ ℓ}`, `ℓ` large. -/
theorem exists_coreSet (𝔅 : BuildingDisks B) {K : Set (NodedSurface.sigma Y).S} (hK : IsCompact K) (hKn : ∀ q ∈ K, q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    ∃ M : ℝ, ∀ ℓ ≥ M, K ⊆ coreSet hB 𝔅 ∅ ℓ := by
  have h1 : ∀ᶠ ℓ : ℝ in atTop, ∀ q ∈ K, q ∈ coreSet hB 𝔅 ∅ ℓ := by
    have h2 : ∀ x ∈ (endSystem δ hB).finite_pts.toFinset, ∀ᶠ ℓ : ℝ in atTop, Disjoint K ((𝔅.chart x).symm '' ball 0 (Real.exp (-2 * Real.pi * ℓ))) := fun x hx => by
      have hx' := (mem_pts_iff hB).1 ((endSystem δ hB).finite_pts.mem_toFinset.1 hx)
      obtain ⟨⟨g1, g2, -⟩, g3⟩ := 𝔅.isHolChart hx'
      have h0 : (0 : ℂ) ∈ (𝔅.chart x).target := g3 (mem_closedBall_self zero_le_one)
      have h3 : (𝔅.chart x).symm 0 = x := by rw [← g2, (𝔅.chart x).left_inv g1]
      have h4 : (𝔅.chart x).symm ⁻¹' Kᶜ ∈ 𝓝 (0 : ℂ) := ((𝔅.chart x).continuousAt_symm h0).preimage_mem_nhds (by rw [h3]; exact hK.isClosed.isOpen_compl.mem_nhds fun h => hKn x h hx')
      obtain ⟨r, hr, h5⟩ := Metric.mem_nhds_iff.1 h4
      have h6 : Tendsto (fun ℓ : ℝ => Real.exp (-2 * Real.pi * ℓ)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
      filter_upwards [h6.eventually (gt_mem_nhds hr)] with ℓ hℓ
      refine disjoint_left.2 fun q hq ⟨w, hw, hqw⟩ => ?_
      exact h5 (ball_subset_ball hℓ.le hw) (hqw ▸ hq)
    filter_upwards [(Finset.eventually_all _).2 h2] with ℓ hℓ q hq
    exact ⟨notMem_empty _, fun x hx h => disjoint_left.1 (hℓ x ((endSystem δ hB).finite_pts.mem_toFinset.2 hx)) hq h⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  exact ⟨M, fun ℓ hℓ q hq => hM ℓ hℓ q hq⟩

theorem isCompact_coreSet (𝔅 : BuildingDisks B) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : IsCompact (coreSet hB 𝔅 ∅ ℓ) := (isClosed_coreSet isOpen_empty hℓ).isCompact

theorem coreSet_notMem {𝔅 : BuildingDisks B} {ℓ : ℝ} {q : (NodedSurface.sigma Y).S} (hq : q ∈ coreSet hB 𝔅 ∅ ℓ) : q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun h =>
  hq.2 q ((mem_pts_iff hB).2 h) ⟨0, mem_ball_self (Real.exp_pos _), by
    rw [← (𝔅.isHolChart h).1.2.1, (𝔅.chart q).left_inv (𝔅.isHolChart h).1.1]⟩

/-- **Near an element with `r = 0` and `a = 0` the glued map is the map**, on a compact part of the core. -/
theorem eventually_visible (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hβ : IsCutoff β) {Z : Type*} [TopologicalSpace Z] {x : Z → (GSp δ hB N) 0} {z₀ : Z} {v₀ : (ZSp δ hB N) 0} (hx : ContinuousAt x z₀) (h0 : x z₀ = (0, 0, v₀))
    {K : Set (NodedSurface.sigma Y).S} (hK : IsCompact K) (hKn : ∀ q ∈ K, q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    ∀ᶠ z in 𝓝 z₀, ∀ q ∈ K, q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (x z)) ∧ ∀ (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)),
      glueAt β 𝔅 L hk (x z) q = tShift (gluedShift (x z).1 (flo hB q)) (mapOf δ 𝔅 L hB (x z).2.2 q) := by
  refine (hK.eventually_forall_of_forall_eventually (P := fun z q => q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (x z)) ∧
    repVal 𝔅 L β (x z) q = tShift (gluedShift (x z).1 (flo hB q)) (mapOf δ 𝔅 L hB (x z).2.2 q)) fun x₀ hx₀ => ?_).mono fun z h q hq =>
      ⟨(h q hq).1, fun k hk => (vecGlue_proj (U := fun y => shiftedMap 𝔅 L (x z) ⟨q.1, y⟩) hβ (h q hq).1).trans (h q hq).2⟩
  obtain ⟨c, q₀⟩ := x₀
  have hn := hKn _ hx₀
  refine Perturbation.nhds_piece (p := fun z : Z × (NodedSurface.sigma Y).S => z.2 ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (x z.1)) ∧
    repVal 𝔅 L β (x z.1) z.2 = tShift (gluedShift (x z.1).1 (flo hB z.2)) (mapOf δ 𝔅 L hB (x z.1).2.2 z.2)) ?_
  have cx : ContinuousAt (fun z : Z × (Y c).S => x z.1) (z₀, q₀) := ContinuousAt.comp (g := x) (x := (z₀, q₀)) hx continuousAt_fst
  have h1 := Perturbation.eventually_repVal_eq (𝔅 := 𝔅) (L := L) (hB := hB) hβ (Z := Z × (Y c).S) (x := fun z => x z.1) (z₀ := (z₀, q₀)) (v₀ := v₀) cx h0 (c := c) (q := fun z => z.2)
    continuousAt_snd hn (f := flo hB ⟨c, q₀⟩) rfl
  have cq : Tendsto (fun z : Z × (Y c).S => (⟨c, z.2⟩ : (NodedSurface.sigma Y).S)) (𝓝 (z₀, q₀)) (𝓝 ⟨c, q₀⟩) :=
    ((isOpenEmbedding_pieceMk (Y := Y) c).continuous.comp continuous_snd).tendsto (z₀, q₀)
  let _ := hB.fintypeFree
  have h2 : ∀ᶠ z : Z × (Y c).S in 𝓝 (z₀, q₀), flo hB (⟨c, z.2⟩ : (NodedSurface.sigma Y).S) = flo hB ⟨c, q₀⟩ :=
    (cq.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const ⟨c, q₀⟩)).mono fun z h => Fin.ext h
  have hg : GlueReg (x z₀) := by
    rw [h0]; exact .of_mem (mem_glueDom_zero (a := 0) (fun e => (norm_zero (E := ℂ)).trans_lt (by norm_num)) v₀)
  have hC : Tendsto (fun z : Z × (Y c).S => (gluePar (x z.1) c, z.2)) (𝓝 (z₀, q₀)) (𝓝 (gluePar (x z₀) c, q₀)) := by
    refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)) (continuous_snd.tendsto _)
    obtain ⟨y, rfl⟩ := exists_nodeOf e
    change Tendsto (fun z : Z × (Y c).S => (gluePar (x z.1) c).at' y) _ (𝓝 ((gluePar (x z₀) c).at' y))
    have h3 : ContinuousAt (fun z : Z × (Y c).S => glPar (x z.1) s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) (z₀, q₀) :=
      ContinuousAt.comp (g := fun x : (GSp δ hB N) 0 => glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) (contDiffAt_glPar hB 0 (x := x z₀) hg.mem _).continuousAt cx
    refine (contDiff_gluingConst.continuous.continuousAt.comp h3).congr ?_ |>.tendsto
    filter_upwards [cx.eventually hg.eventually] with z a using (a.at_eq c y).symm
  have hq₀ : q₀ ∈ (𝔅.𝒟 c).dom (gluePar (x z₀) c) := by rw [h0, show gluePar (((0, 0, v₀) : (GSp δ hB N) 0)) = 0 from gluePar_center v₀]; exact fun x hx => absurd rfl hx
  have h4 := hC.eventually (eventually_mem_dom hq₀ fun h => hn (Or.inr (mem_nodalPts_sigma.2 h)))
  filter_upwards [h1, h2, h4] with z a b d
  refine ⟨d, ?_⟩
  rw [b]
  refine Eq.trans ?_ (congrArg (tShift (gluedShift (x z.1).1 (flo hB ⟨c, q₀⟩))) a)
  exact Prod.ext (by simp only [tShift]; ring) rfl

/-! ## 2. The value on the core -/

variable {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) {A : ∀ c, Set (Y c).nodes}
  {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) (Θ : RN N → RN C.N) (Γf Γf' : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c))

/-- **The coordinates `h_y` are bounded below** for `s ≤ M`. -/
theorem exists_endCoord_bound {W₀ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)} (hW : ∀ c, IsCompact (W₀ c)) (hWO : ∀ c, W₀ c ⊆ OΛ c) (y : (NodedSurface.sigma Y).S) (M : ℝ) :
    ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∀ w ∈ W₀ y.1, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ M → Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ‖endCoord D Γf y.1 y.2 w (expPolar p)‖ := by
  classical
  obtain ⟨c, x⟩ := y
  by_cases h1 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos
  · obtain ⟨ℓ₀, h⟩ := (Γf c x).exists_bound (hW c) (hWO c) M
    exact ⟨ℓ₀, fun ℓ hℓ w hw p hp hpM => by rw [endCoord, if_pos h1]; exact h ℓ hℓ w hw p hp hpM⟩
  · by_cases h2 : x ∈ nodalPts (Y c)
    · obtain ⟨ℓ₀, h⟩ := ((D c).Γ ⟨x, h2⟩).exists_bound (hW c) (hWO c) M
      exact ⟨ℓ₀, fun ℓ hℓ w hw p hp hpM => by rw [endCoord, if_neg h1, dif_pos h2]; exact h ℓ hℓ w hw p hp hpM⟩
    · exact ⟨M, fun ℓ hℓ w hw p hp hpM => by
        rw [endCoord, if_neg h1, dif_neg h2, General.norm_expPolar']; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, hℓ])⟩

variable (L β) in
/-- `u_z` without the change at the nodes inside the floors. -/
def splitV (z : Λ × (𝓕.PSp N hB) 0) (y : (NodedSurface.sigma Y).S) : Tgt N := splitVal L β (S y.1) (flo hB y) z y.2

variable (L β A) in
/-- **The value of `pieceVal` on the core**: near the free punctures the values are joined with their projections to `Q`. -/
def mixVal (𝔅' : BuildingDisks C') (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (z : Λ × (𝓕.PSp N hB) 0) : (NodedSurface.sigma Y').S → Tgt N :=
  freeCorr 𝔅' (fun q => sumVal L β S A z (e q)) fun y ζ => L.tgt ((splitV L β S z (e ((𝔅'.chart y.1).symm ζ))).1, C.ret (Θ (splitV L β S z (e ((𝔅'.chart y.1).symm ζ))).2))

/-- **If the values of `u_z` lie in `Q`**, the projections change nothing. -/
theorem mixVal_eq (hC : C'.IsBuilding 3 (δ.δ 0).δ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) {𝔅' : BuildingDisks C'} {z : Λ × (𝓕.PSp N hB) 0} {y : (NodedSurface.sigma Y').S} (hy : y ∉ C'.punct ∪ (NodedSurface.sigma Y').nodalPts) {w : Tgt N}
    (h1 : sumVal L β S A z (e y) = w) (h2 : splitV L β S z (e y) = w) (hw : w.2 ∈ range L.emb) : mixVal L β S A (C := C) Θ 𝔅' e z y = w := by
  by_cases hd : ∃ y' : FreePunct C', y ∈ 𝔅'.disc y'.1
  · obtain ⟨y', hy'⟩ := hd
    obtain ⟨p, hp, rfl⟩ := (𝔅'.isDisk hC ((mem_pts_iff hC).2 (Or.inl y'.mem_punct))).exists_polar hy' fun h => hy (Or.inl (h ▸ y'.mem_punct))
    obtain ⟨q, hq⟩ := hw
    refine (freeCorr_polar y' hp).trans ?_
    change _ • L.tgt ((splitV L β S z (e ((NodedSurface.sigma Y').polar (𝔅'.chart y'.1) p))).1, C.ret (Θ (splitV L β S z (e ((NodedSurface.sigma Y').polar (𝔅'.chart y'.1) p))).2)) + _ • sumVal L β S A z (e ((NodedSurface.sigma Y').polar (𝔅'.chart y'.1) p)) = w
    rw [h1, h2, ← hq, hΘ, C.ret_emb]
    have h3 : L.tgt (w.1, q) = w := Prod.ext rfl hq
    rw [h3, ← add_smul, add_sub_cancel, one_smul]
  · push Not at hd
    exact (freeCorr_of_notMem hd).trans h1

/-- **On a compact part of the core `pieceVal` does not depend on `ℓ`**, for large `ℓ`. -/
theorem exists_pieceVal_eq [IsEmpty (IfacePair C')] (hC : C'.IsBuilding 3 (δ.δ 0).δ) (hR : C'.IsRestr B e) {𝔅' : BuildingDisks C'} (hD : DiscRestr 𝔅' 𝓕.𝔅 e)
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {W₀ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)} (hW : ∀ c, IsCompact (W₀ c)) (hWO : ∀ c, W₀ c ⊆ OΛ c)
    {K : Set (NodedSurface.sigma Y').S} (hK : IsCompact K) (hKn : ∀ q ∈ K, q ∉ C'.punct ∪ (NodedSurface.sigma Y').nodalPts) :
    ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∀ z : Λ × (𝓕.PSp N hB) 0, (∀ c, (z.1, (S c).v (splitPar 𝓕 c z)) ∈ W₀ c) → ∀ q ∈ K, pieceVal L β S A G Θ Γf Γf' 𝔅' e ℓ z q = mixVal L β S A (C := C) Θ 𝔅' e z q := by
  classical
  let _ := hC.fintypeFree
  obtain ⟨M, hM⟩ := exists_coreSet (hB := hC) 𝔅' hK hKn
  have ends : ∀ y : FreePunct C', ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, _ := fun y => exists_endCoord_bound (D := D) Γf hW hWO (e y.1) M
  choose ℓ₀ hℓ₀ using ends
  refine ⟨∑ y, |ℓ₀ y|, fun ℓ hℓ z hz q hq => ?_⟩
  by_cases hd : ∃ y : FreePunct C', q ∈ 𝔅'.disc y.1
  · obtain ⟨y, hy⟩ := hd
    have hyp : y.1 ∈ C'.punct ∪ (NodedSurface.sigma Y').nodalPts := Or.inl y.mem_punct
    obtain ⟨p, hp, rfl⟩ := (𝔅'.isDisk hC ((mem_pts_iff hC).2 hyp)).exists_polar hy fun h => hKn q hq (Or.inl (h ▸ y.mem_punct))
    have hpM : p.1 ≤ M := not_lt.1 fun h => polar_notMem_coreSet ((mem_pts_iff hC).2 hyp) h (hM M le_rfl hq)
    rw [pieceVal, mixVal, freeCorr_polar y hp, freeCorr_polar y hp]
    refine congrArg (fun v => β₀ p.1 • v + _) ?_
    have h1 : e ((NodedSurface.sigma Y').polar (𝔅'.chart y.1) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (e y.1)) p := hD _ hyp _ (expPolar_mem_ball hp)
    have h2 : e y.1 ∈ B.punct := (hR.punct y.1).2 y.mem_punct
    have hℓ1 : ℓ₀ y ≤ ℓ := ((le_abs_self _).trans (Finset.single_le_sum (f := fun y => |ℓ₀ y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y))).trans hℓ
    have h3 := hℓ₀ y ℓ hℓ1 _ (hz _) p hp hpM
    have key : ∀ (y₀ q₀ : (NodedSurface.sigma Y).S), y₀ ∈ B.punct → q₀ = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart y₀) p → Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ‖endCoord D Γf y₀.1 y₀.2 (z.1, (S y₀.1).v (splitPar 𝓕 y₀.1 z)) (expPolar p)‖ →
        strVal L β S G Θ Γf Γf' ℓ z y₀ (expPolar p) = L.tgt ((splitV L β S z q₀).1, C.ret (Θ (splitV L β S z q₀).2)) := by
      rintro ⟨c, x⟩ ⟨c', q'⟩ hy₀ hq₀ hb
      have hc : c' = c := by
        by_cases h4 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos
        · exact congrArg Sigma.fst (hq₀.trans (freePt 𝓕 hB h4 hp).2.1.symm)
        · have hx : x ∈ nodalPts (Y c) := by
            rcases hy₀ with (h5 | ⟨z', h5⟩) | (h5 | ⟨z', h5⟩)
            exacts [absurd (Or.inr h5) h4, mem_nodalPts_sigma.1 h5.mem_nodalPts.1, absurd (Or.inl h5) h4, mem_nodalPts_sigma.1 h5.mem_nodalPts.2]
          exact congrArg Sigma.fst (hq₀.trans (polar_chart 𝓕.𝔅 ⟨x, hx⟩ p hB))
      subst hc
      have hfl : flo hB (⟨c', x⟩ : (NodedSurface.sigma Y).S) = flo hB ⟨c', q'⟩ := by
        obtain ⟨z', hz'⟩ := PEnd.exists_pt hy₀
        refine Fin.ext ?_
        rw [hq₀, ← hz']
        exact (floor_polar 𝓕.𝔅 hB z' hp).symm
      rw [strVal_eq S G Θ Γf Γf' hB hΓ hy₀ (hWO _ (hz _)) hp hb hq₀, hfl]; rfl
    exact key _ _ h2 h1 h3
  · push Not at hd
    rw [pieceVal, mixVal, freeCorr_of_notMem hd, freeCorr_of_notMem hd]

end SFT
