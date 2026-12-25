import SFT.Building.MapSpace
import SFT.Building.SphereSurface
import GWMemoir.General.TransversalSections

/-!
# The evaluation `(ũ, p) ↦ ũ(p)` on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.6 and the proof of Proposition 2.54; Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4.

The maps of level `m` are locally of class `H^{3+m}` off the punctures and the nodal points, so of class `C^{m+1}` by the Sobolev embedding theorem, and the evaluation is of class
`C^{m+1}` in the map and in the point together.

* `contDiff_evC_pair`: `(h, p) ↦ h(p)` is of class `C^{m+1}` on `H^{3+m, d}(ℝ × S¹) × (ℝ × ℝ)`.
* **`EndSystem.contMDiffAt_ev`**: `(h, x) ↦ h(x)` is of class `C^{m+1}` on `(W.sp F 3)_m × S`, near the points `x` which are not in `W`.
* **`contMDiffAt_mapOf`**: `(v, x) ↦ mapOf v x` is of class `C^{m+1}` on `(ZSp δ hB N)_m × S`, off the punctures and nodal points.
* `contDiffAt_mapOf_comp`: the same for elements and points which depend on parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Functions on the cylinder -/

/-- **The evaluation on `H^{3+m,d}(ℝ × S¹)` is of class `C^{m+1}`.** -/
theorem contDiff_evC_pair (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (hk : 2 ≤ 3 + m) :
    ContDiff ℝ (m + 1) fun x : H (3 + m) hd × (ℝ × ℝ) => evC hk x.1 x.2 := by
  let ι : H (3 + m) hd →L[ℝ] H (m + 1 + 2) hd := inclH hd hd (show m + 1 + 2 ≤ 3 + m by omega) le_rfl
  let ι' : H (3 + m) hd →L[ℝ] H 3 hd := inclH hd hd (show 3 ≤ 3 + m by omega) le_rfl
  have h1 := (contDiff_evS (hd := hd) (m + 1)).comp ((ι.contDiff.comp contDiff_fst).prodMk (contDiff_snd (E := H (3 + m) hd) (F := ℝ × ℝ)))
  rw [Nat.cast_add, Nat.cast_one] at h1
  suffices h : (fun x : H (3 + m) hd × (ℝ × ℝ) => evC hk x.1 x.2) = (fun x : H (m + 1 + 2) hd × (ℝ × ℝ) => evS (m + 1) x.2 x.1) ∘
      fun x : H (3 + m) hd × (ℝ × ℝ) => (ι x.1, x.2) from h ▸ h1
  funext x
  have h2 : H.val (ι x.1) = H.val x.1 := valCLM_inclH hd hd (show m + 1 + 2 ≤ 3 + m by omega) le_rfl _
  have h3 : H.val (ι' x.1) = H.val x.1 := valCLM_inclH hd hd (show 3 ≤ 3 + m by omega) le_rfl _
  have h4 : evC hk x.1 = fun q => evH q (ι' x.1) :=
    evC_eq hk x.1 (continuous_evH _) (evH_per _) (by rw [← h3]; exact evH_ae _)
  rw [h4]
  exact (evS_eq_evH x.2 (ι x.1) (ι' x.1) (h2.trans h3.symm)).symm

/-- A function of the form `χ(x) (V v)(c(x)) + D v`, with `V` and `D` linear, is of class `C^{m+1}` in `(v, x)`. -/
theorem contMDiffAt_of_local {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ} {d : ℝ} {hd : 0 ≤ d}
    (hk : 2 ≤ 3 + m) (V : Z →L[ℝ] H (3 + m) hd) (D : Z →L[ℝ] ℝ) {c : S → ℝ × ℝ} {χ : S → ℝ} {y : S}
    (hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ c y) (hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ y) {f : Z → S → ℝ}
    (hf : ∀ᶠ x in 𝓝 y, ∀ v, f v x = χ x * evC hk (V v) (c x) + D v) {v₀ : Z} :
    ContMDiffAt (𝓘(ℝ, Z).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) (m + 1) (fun q : Z × S => f q.1 q.2) (v₀, y) := by
  have hs : Tendsto (fun q : Z × S => q.2) (𝓝 (v₀, y)) (𝓝 y) := continuousAt_snd
  have key : (fun q : Z × S => f q.1 q.2) =ᶠ[𝓝 (v₀, y)] fun q : Z × S => χ q.2 * evC hk (V q.1) (c q.2) + D q.1 := (hs.eventually hf).mono fun q h => h q.1
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  have k1 : ContMDiffAt (𝓘(ℝ, Z).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × ℝ) (m + 1) (fun q : Z × S => c q.2) (v₀, y) :=
    ContMDiffAt.comp (g := c) (v₀, y) (hc.of_le hle) contMDiffAt_snd
  have k2 : ContMDiffAt (𝓘(ℝ, Z).prod 𝓘(ℝ, E2)) 𝓘(ℝ, Z) (m + 1) (fun q : Z × S => q.1) (v₀, y) := contMDiffAt_fst
  have k3 := (contDiff_evC_pair m hd hk).comp ((V.contDiff.comp contDiff_fst).prodMk (contDiff_snd (E := Z) (F := ℝ × ℝ)))
  have k4 := ContMDiffAt.comp (v₀, y) k3.contMDiff.contMDiffAt (k2.prodMk_space k1)
  have k5 : ContMDiffAt (𝓘(ℝ, Z).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) (m + 1) (fun q : Z × S => χ q.2) (v₀, y) :=
    ContMDiffAt.comp (g := χ) (v₀, y) (hχ.of_le hle) contMDiffAt_snd
  have k6 : ContMDiffAt (𝓘(ℝ, Z).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) (m + 1) (fun q : Z × S => D q.1) (v₀, y) := (D.contDiff.contMDiff.contMDiffAt).comp (v₀, y) k2
  have k7 : ContMDiffAt (𝓘(ℝ, Z).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) (m + 1) (fun q : Z × S => χ q.2 * evC hk (V q.1) (c q.2) + D q.1) (v₀, y) := (k5.mul k4).add k6
  exact k7.congr_of_eventuallyEq key

/-! ## 2. Functions on the surface -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The chart function of an element of level `m`. -/
def Cover.blkL (A : W.Cover) (m : ℕ) (a : A.Idx) : (A.blocks 3) m →L[ℝ] H (3 + m) (Neck.δ_nonneg (A.wt a) (A.wt_zero a) (A.wt_mono a) m) where
  toFun v := Cover.blk v a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    classical
    exact (continuous_apply a).comp continuous_fst

/-- The constants of an element of level `m`. -/
def Cover.cstL (A : W.Cover) (m : ℕ) (x : W.pts) : (A.blocks 3) m →L[ℝ] ℝ where
  toFun v := Cover.cst v x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    classical
    exact (continuous_apply x).comp continuous_snd

/-- **Local form of the evaluation**: near `y` the value is a smooth function times the value of the chart function, plus a constant. -/
theorem exists_local_evR {y : X.S} (hq : y ∉ W.pts) (m : ℕ) : ∃ (d : ℝ) (hd : 0 ≤ d) (V : (W.spR 3 (by norm_num)) m →L[ℝ] H (3 + m) hd)
    (D : (W.spR 3 (by norm_num)) m →L[ℝ] ℝ) (c : X.S → ℝ × ℝ) (χ : X.S → ℝ),
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ c y ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ y ∧
    ∀ᶠ x in 𝓝 y, ∀ v : (W.spR 3 (by norm_num)) m, evR (W := W) (ℓ := 3) (by norm_num) m x v =
      χ x * evC (Cover.two_le (ℓ := 3) (by norm_num) m) (V v) (c x) + D v := by
  obtain ⟨a, p, h1, h2, h3⟩ := W.cov.exists_cut_one hq
  have h4 : y ∈ (W.cov.ch a).source := h3 ▸ W.cov.pol_mem h2.le
  have h5 : W.cov.ch a y = expPolar p := by rw [← h3]; exact W.cov.ch_pol h2.le
  have h6 := (W.cov.isHol a).smooth y h4
  obtain ⟨c₀, hc₀, hc₁⟩ := exists_local_cyl (z₀ := expPolar p) (expPolar_ne_zero p)
  have h7 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => c₀ (W.cov.ch a x)) y :=
    ContMDiffAt.comp (g := c₀) y (h5 ▸ hc₀.contMDiffAt) h6
  have h8 : ∀ᶠ x in 𝓝 y, expPolar (c₀ (W.cov.ch a x)) = W.cov.ch a x := h6.continuousAt.eventually (h5 ▸ hc₁)
  have h9 : (c₀ (W.cov.ch a y)).1 = p.1 := (expPolar_injOn (h8.self_of_nhds.trans h5)).1
  have h0 : W.cov.cut a (c₀ (W.cov.ch a y)).1 ≠ 0 := by rw [h9, h1]; exact one_ne_zero
  have h10 : ∀ᶠ x in 𝓝 y, W.cov.cut a (c₀ (W.cov.ch a x)).1 ≠ 0 :=
    ((W.cov.contDiff_cut a).continuous.continuousAt.comp (f := fun x => (c₀ (W.cov.ch a x)).1) (continuousAt_fst.comp h7.continuousAt)).eventually_ne h0
  refine ⟨_, Neck.δ_nonneg (W.cov.wt a) (W.cov.wt_zero a) (W.cov.wt_mono a) m,
    (W.cov.blkL m a).comp ((W.cov.blocks 3).levelSub (W.cov.sub (by norm_num)) m).subtypeL,
    (a.elim (fun _ => 0) fun x => W.cov.cstL m x : (W.cov.blocks 3) m →L[ℝ] ℝ).comp
      ((W.cov.blocks 3).levelSub (W.cov.sub (by norm_num)) m).subtypeL, fun x => c₀ (W.cov.ch a x),
    fun x => (W.cov.cut a (c₀ (W.cov.ch a x)).1)⁻¹, h7, ?_, ?_⟩
  · have l1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (W.cov.cut a p.1)⁻¹) (c₀ (W.cov.ch a y)) :=
      ((W.cov.contDiff_cut a).contDiffAt.comp _ contDiffAt_fst).inv h0
    exact ContMDiffAt.comp (g := fun p : ℝ × ℝ => (W.cov.cut a p.1)⁻¹) y l1.contMDiffAt h7
  · filter_upwards [h8, h10, (W.cov.ch a).open_source.mem_nhds h4] with x e1 e2 e3 v
    have g1 : Cover.IsRep (by norm_num) (fun y => evR (W := W) (ℓ := 3) (by norm_num) m y v) ((W.cov.blocks 3).toBase m v.1) := v.2.1
    have g2 := g1.1 a (c₀ (W.cov.ch a x))
    have g3 : W.cov.pol a (c₀ (W.cov.ch a x)) = x := by
      rw [Cover.pol, NodedSurface.polar, e1, (W.cov.ch a).left_inv e3]
    have g4 := (congrFun (Cover.ev_toBase (by norm_num) v.1 a) (c₀ (W.cov.ch a x))).symm.trans g2
    have g5 : Cover.lim a (fun y => evR (W := W) (ℓ := 3) (by norm_num) m y v) =
        (a.elim (fun _ => 0) fun x => W.cov.cstL m x : (W.cov.blocks 3) m →L[ℝ] ℝ) v.1 := by
      rcases a with j | x'
      · rfl
      · exact (g1.2 x').symm.trans (Cover.cst_toBase v.1 x')
    have g6 := eq_sub_iff_add_eq.1 ((inv_mul_eq_iff_eq_mul₀ e2).2 (g4.trans (by rw [Cover.rep, g3, g5])))
    exact g6.symm

theorem contMDiffAt_evR (m : ℕ) {v₀ : (W.spR 3 (by norm_num)) m} {y : X.S} (hq : y ∉ W.pts) :
    ContMDiffAt (𝓘(ℝ, (W.spR 3 (by norm_num)) m).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) (m + 1)
      (fun q : (W.spR 3 (by norm_num)) m × X.S => evR (W := W) (ℓ := 3) (by norm_num) m q.2 q.1) (v₀, y) := by
  obtain ⟨d, hd, V, D, c, χ, h7, h8, key⟩ := exists_local_evR hq m
  exact contMDiffAt_of_local (Cover.two_le (ℓ := 3) (by norm_num) m) V D h7 h8 (f := fun v x => evR (W := W) (ℓ := 3) (by norm_num) m x v) key

variable (F) in
/-- **The evaluation `(h, x) ↦ h(x)` is of class `C^{m+1}` on level `m`**, near the points which do not belong to `W`. -/
theorem contMDiffAt_ev (m : ℕ) {q : (W.sp F 3 (by norm_num)) m × X.S} (hq : q.2 ∉ W.pts) :
    ContMDiffAt (𝓘(ℝ, (W.sp F 3 (by norm_num)) m).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) (m + 1)
      (fun q : (W.sp F 3 (by norm_num)) m × X.S => W.ev F (ℓ := 3) (by norm_num) m q.2 q.1) q := by
  have h1 : (fun q : (W.sp F 3 (by norm_num)) m × X.S => W.ev F (ℓ := 3) (by norm_num) m q.2 q.1) =
      fun q => ∑ i, evR (W := W) (ℓ := 3) (by norm_num) m q.2 (W.coord F (by norm_num) i m q.1) • Module.finBasis ℝ F i :=
    funext fun q => W.ev_apply _ _
  rw [h1]
  refine ContMDiffAt.sum fun i _ => ?_
  have h2 : ContMDiffAt (𝓘(ℝ, (W.sp F 3 (by norm_num)) m).prod 𝓘(ℝ, E2)) (𝓘(ℝ, (W.spR 3 (by norm_num)) m).prod 𝓘(ℝ, E2)) (m + 1)
      (fun q : (W.sp F 3 (by norm_num)) m × X.S => (W.coord F (by norm_num) i m q.1, q.2)) q :=
    ((W.coord F (by norm_num) i m).contDiff.contMDiff.contMDiffAt.comp q contMDiffAt_fst).prodMk contMDiffAt_snd
  have h3 := ContMDiffAt.comp q (contMDiffAt_evR (W := W) m (v₀ := W.coord F (by norm_num) i m q.1) hq) h2
  exact h3.smul contMDiffAt_const

end EndSystem

/-! ## 3. The maps of the model space -/

section Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} (hB : B.IsBuilding 3 (δ.δ 0).δ)

variable (δ N) in
theorem exists_level_parts [Fintype (FreePunct B)] (m : ℕ) : ∃ (P : (ZSp δ hB N) m →L[ℝ] NPar B)
    (R : (ZSp δ hB N) m →L[ℝ] ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) m), ∀ v,
      ZSp.par ((ZSp δ hB N).toBase m v) = P v ∧ ZSp.rest ((ZSp δ hB N).toBase m v) = ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)).toBase m (R v) := by
  obtain rfl : ‹Fintype (FreePunct B)› = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  refine ⟨ContinuousLinearMap.fst ℝ _ _, ContinuousLinearMap.snd ℝ _ _, fun v => ?_⟩
  have h1 := ScBanach.prod_toBase (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) m v
  exact ⟨(congrArg Prod.fst h1).trans (ScBanach.const_toBase (NPar B) m _), congrArg Prod.snd h1⟩

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N)

/-- **The evaluation `(ũ, x) ↦ ũ(x)` is of class `C^{m+1}` on level `m`**, near the points `x` which are neither punctures nor nodal points. -/
theorem contMDiffAt_mapOf (m : ℕ) {v₀ : (ZSp δ hB N) m} {x : (NodedSurface.sigma Y).S} (hx : x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    ContMDiffAt (𝓘(ℝ, (ZSp δ hB N) m).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN N) (m + 1)
      (fun q : (ZSp δ hB N) m × (NodedSurface.sigma Y).S => mapOf δ 𝔅 L hB ((ZSp δ hB N).toBase m q.1) q.2) (v₀, x) := by
  have := hB.fintypeFree
  obtain ⟨P, R, hPR⟩ := exists_level_parts N δ hB m
  have h1 : (fun q : (ZSp δ hB N) m × (NodedSurface.sigma Y).S => mapOf δ 𝔅 L hB ((ZSp δ hB N).toBase m q.1) q.2) =
      fun q => (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) m q.2 (R q.1) + stdMap 𝔅 L (P q.1) q.2 := funext fun q => by
    rw [mapOf_eq, (hPR q.1).1, (hPR q.1).2, EndSystem.ev_toBase]
  rw [h1]
  have hf : ContMDiffAt (𝓘(ℝ, (ZSp δ hB N) m).prod 𝓘(ℝ, E2)) 𝓘(ℝ, (ZSp δ hB N) m) (m + 1) (fun q : (ZSp δ hB N) m × (NodedSurface.sigma Y).S => q.1) (v₀, x) :=
    contMDiffAt_fst
  have hs : ContMDiffAt (𝓘(ℝ, (ZSp δ hB N) m).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) (m + 1) (fun q : (ZSp δ hB N) m × (NodedSurface.sigma Y).S => q.2) (v₀, x) :=
    contMDiffAt_snd
  have h2 := (endSystem δ hB).contMDiffAt_ev (ℝ × RN N) m (q := (R v₀, x)) fun h => hx ((mem_pts_iff hB).1 h)
  have h3 := (contMDiffAt_stdMap (𝔅 := 𝔅) (L := L) hB (q := (P v₀, x)) fun h => hx (Or.inl h)).of_le (show ((m : WithTop ℕ∞) + 1) ≤ ∞ by exact_mod_cast le_top)
  have h4 := ContMDiffAt.comp (v₀, x) h2 ((R.contDiff.contMDiff.contMDiffAt.comp (v₀, x) hf).prodMk hs)
  have h5 := ContMDiffAt.comp (v₀, x) h3 ((P.contDiff.contMDiff.contMDiffAt.comp (v₀, x) hf).prodMk hs)
  exact h4.add h5

/-- The same for a point `x(p)` and an element `v(p)` which depend on a parameter `p`. -/
theorem contDiffAt_mapOf_comp (m : ℕ) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {v : P → (ZSp δ hB N) m} {x : P → (NodedSurface.sigma Y).S} {p₀ : P}
    (hv : ContDiffAt ℝ (m + 1) v p₀) (hx : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E2) (m + 1) x p₀) (h0 : x p₀ ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    ContDiffAt ℝ (m + 1) (fun p => mapOf δ 𝔅 L hB ((ZSp δ hB N).toBase m (v p)) (x p)) p₀ :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp p₀ (contMDiffAt_mapOf hB 𝔅 L m (v₀ := v p₀) h0) (hv.contMDiffAt.prodMk hx))

end Building

end SFT
