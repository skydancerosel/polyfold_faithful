import SFT.Building.FormEndOps
import SFT.Building.EndSections
import SFT.Filler.NeckLocality
import SFT.Fredholm.GluedFamily

/-!
# Maps on the surface read on the two ends of a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 11.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.4.

`W` is a system of points with weights on a noded surface, `x_+`, `x_-` two of its points with disjoint discs and the same weights: the two ends of a neck. In polar coordinates `(s, t)`, `s > 0`, of the discs
the maps which vanish at the points of `W` give the pairs `(h^x, h^y)` of the space `pairSc` of the filler, `h^y` in the coordinates `(-s, -t)`.

* `SFT.Fredholm.raises_of_forall`: an operator raises the level if all its values are in the next level (closed graph theorem).
* `IsRamp k a`: a smooth function of `s`, `0` for `s ≤ 0`, `1` for `s ≥ a`; `rampFn`: the function on the surface.
* `PairEnds W δ`: the two ends. `PairEnds.Reads u x`: the pair `x` consists of the values of the map `u`.
* **`PairEnds.exists_rho`**, **`PairEnds.exists_eta`**: restriction and extension by zero with a cut-off function, as sc-operators.
* `exists_mulPair`: the multiplication of the pairs with a function of `s`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Orbit (vecE)
open GWMemoir.Neck (S1)

noncomputable section

/-! ## 1. Operators with values in the next level -/

namespace SFT.Fredholm

/-- **An operator raises the level if all its values do.** -/
theorem raises_of_forall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F : ScBanach} {m : ℕ} {A : V →L[ℝ] F m}
    (h : ∀ x, ∃ y : F (m + 1), F.incl m y = A x) : Raises F m A := by
  choose K hK using h
  have hi := F.incl_injective m
  let L : V →ₗ[ℝ] F (m + 1) :=
    { toFun := K
      map_add' := fun x y => hi (by rw [map_add, hK, hK, hK, map_add])
      map_smul' := fun c x => hi (by rw [RingHom.id_apply, map_smul, hK, hK, map_smul]) }
  have hL : IsClosed (L.graph : Set (V × F (m + 1))) := by
    have e : (L.graph : Set (V × F (m + 1))) = {p | A p.1 = F.incl m p.2} := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq]
      exact ⟨fun e => by rw [e]; exact (hK x).symm, fun e => hi (e.symm.trans (hK x).symm)⟩
    rw [e]
    exact isClosed_eq (A.continuous.comp continuous_fst) ((F.incl m).continuous.comp continuous_snd)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hL, fun x => (hK x).symm⟩

end SFT.Fredholm

namespace SFT

/-! ## 2. Cut-off functions of `s` -/

/-- **A smooth function of `s`** which is `0` for `s ≤ 0` and `1` for `s ≥ a`. -/
structure IsRamp (k : ℝ → ℝ) (a : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  zero : ∀ s ≤ 0, k s = 0
  one : ∀ s, a ≤ s → k s = 1

lemma isRamp_cutAt {a : ℝ} (ha : 0 ≤ a) : IsRamp (cutAt a) (a + 1) :=
  ⟨contDiff_cutAt a, fun _ hs => cutAt_zero (hs.trans ha), fun _ hs => cutAt_one hs⟩

open Classical in
/-- The function `k(s)` in the coordinate `z = e^{-2π(s+it)}`. -/
def rampC (k : ℝ → ℝ) (z : ℂ) : ℝ := if z = 0 then 1 else k (radius z)

namespace IsRamp

variable {k : ℝ → ℝ} {a : ℝ} (h : IsRamp k a)

lemma rampC_expPolar (k : ℝ → ℝ) (p : ℝ × ℝ) : rampC k (expPolar p) = k p.1 := by
  rw [rampC, if_neg (expPolar_ne_zero p), radius_expPolar]

include h

lemma near : ∀ᶠ z in 𝓝 (0 : ℂ), rampC k z = 1 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * a))] with z hz
  by_cases h0 : z = 0
  · rw [rampC, if_pos h0]
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    rw [rampC_expPolar, h.one]
    rw [mem_ball_zero_iff, GWMemoir.norm_expPolar, Real.exp_lt_exp] at hz
    nlinarith [Real.pi_pos]

lemma zero_of_norm {z : ℂ} (hz : 1 ≤ ‖z‖) : rampC k z = 0 := by
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq (norm_pos_iff.1 (one_pos.trans_le hz))
  rw [GWMemoir.norm_expPolar, Real.one_le_exp_iff] at hz
  rw [rampC_expPolar, h.zero]; nlinarith [Real.pi_pos]

lemma contDiff_rampC : ContDiff ℝ ∞ (rampC k) := contDiff_iff_contDiffAt.2 fun z => by
  by_cases h0 : z = 0
  · subst h0
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq h.near
  · have h1 : ContDiffAt ℝ ∞ radius z := by
      unfold radius
      exact ((contDiffAt_norm ℝ h0).log (norm_ne_zero_iff.2 h0)).neg.div_const _
    refine (h.smooth.contDiffAt.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    rw [rampC, if_neg hw]; rfl

theorem isCut {X : NodedSurface} {W : EndSystem X} {x : X.S} (hx : x ∈ W.pts) : W.IsCut x (rampC k) where
  smooth := h.contDiff_rampC
  zero _ hz := h.zero_of_norm hz
  near := by rw [h.near.self_of_nhds]; exact h.near
  avoid h' := absurd hx h'

end IsRamp

/-- **The function `k(s)` on the disc**, `0` off the disc. -/
def rampFn {X : NodedSurface} (φ : OpenPartialHomeomorph X.S ℂ) (k : ℝ → ℝ) : X.S → ℝ := EndSystem.extFn φ (rampC k) fun _ => 1

section RampFn

variable {X : NodedSurface} {W : EndSystem X} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {k : ℝ → ℝ} {a : ℝ} (hk : IsRamp k a) (h : W.IsDisk φ x) (hx : x ∈ W.pts)

/-- The closed disc is closed. -/
lemma EndSystem.IsDisk.isClosed_disc (h : W.IsDisk φ x) : IsClosed (φ.symm '' closedBall 0 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (φ.continuousOn_symm.mono h.target)).isClosed

lemma EndSystem.IsDisk.polar_disc {X : NodedSurface} (φ : OpenPartialHomeomorph X.S ℂ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : X.polar φ p ∈ φ.symm '' closedBall 0 1 :=
  ⟨expPolar p, mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])), rfl⟩

/-- A point of the disc is the centre or has polar coordinates `s ≥ 0`. -/
lemma EndSystem.IsDisk.exists_polar (h : W.IsDisk φ x) {y : X.S} (hy : y ∈ φ.symm '' closedBall 0 1) (hyx : y ≠ x) : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ y = X.polar φ p := by
  obtain ⟨z, hz, rfl⟩ := hy
  by_cases h0 : z = 0
  · subst h0
    have h1 := φ.left_inv h.hol.1
    rw [h.hol.2.1] at h1
    exact absurd h1 hyx
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    refine ⟨p, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hz
    nlinarith [Real.pi_pos]

include h

lemma rampFn_polar {p : ℝ × ℝ} (hp : 0 ≤ p.1) : rampFn φ k (X.polar φ p) = k p.1 := by
  rw [rampFn, EndSystem.extFn_mem (h.polar_mem hp), h.apply_polar hp, IsRamp.rampC_expPolar, mul_one]

include hk hx

lemma eventually_rampFn_zero {y : X.S} (hy : y ∉ φ.symm '' closedBall 0 1) : ∀ᶠ z in 𝓝 y, rampFn φ k z = 0 := h.eventually_extFn_zero (hk.isCut hx) _ hy

lemma rampFn_off {y : X.S} (hy : y ∉ φ.symm '' closedBall 0 1) : rampFn φ k y = 0 := (eventually_rampFn_zero hk h hx hy).self_of_nhds

lemma rampFn_near : ∀ᶠ y in 𝓝 x, rampFn φ k y = 1 := by
  have h1 : ∀ᶠ y in 𝓝 x, rampC k (φ y) = 1 := (φ.continuousAt h.hol.1).eventually (by rw [h.hol.2.1]; exact hk.near)
  filter_upwards [h1, φ.open_source.mem_nhds h.hol.1] with y hy hys
  rw [rampFn, EndSystem.extFn_mem hys, hy, mul_one]

/-- Near the other points of `W` the function is `0`. -/
lemma rampFn_near_other {y : X.S} (hy : y ∈ W.pts) (hyx : y ≠ x) : ∀ᶠ z in 𝓝 y, rampFn φ k z = 0 :=
  eventually_rampFn_zero hk h hx fun h1 => by
    obtain ⟨p, hp, rfl⟩ := h.exists_polar h1 hyx
    exact h.polar_notMem hp hy

theorem contMDiff_rampFn : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (rampFn φ k) := fun y => by
  by_cases hy : y ∈ φ.symm '' closedBall 0 1
  · have hys : y ∈ φ.source := by obtain ⟨z, hz, rfl⟩ := hy; exact φ.map_target (h.target hz)
    refine (hk.contDiff_rampC.contMDiff.contMDiffAt.comp y (h.hol.smooth y hys)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hys] with z hz
    rw [rampFn, EndSystem.extFn_mem hz, mul_one]; rfl
  · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_rampFn_zero hk h hx hy)

/-- The function is constant near every point of `W`. -/
lemma rampFn_const {y : X.S} (hy : y ∈ W.pts) : ∀ᶠ z in 𝓝 y, rampFn φ k z = rampFn φ k y := by
  by_cases hyx : y = x
  · subst hyx
    have := rampFn_near hk h hx
    rw [this.self_of_nhds]; exact this
  · have := rampFn_near_other hk h hx hy hyx
    rw [this.self_of_nhds]; exact this

end RampFn

/-! ## 3. The pair of ends of a neck -/

open SFT.Filler (IsRep IsMulOp)

/-- **The two ends of a neck**: two points of `W` with the same weights `δ` and disjoint discs. -/
structure PairEnds {X : NodedSurface} (W : EndSystem X) (δ : ℕ → ℝ) where
  x : Bool → X.S
  φ : Bool → OpenPartialHomeomorph X.S ℂ
  mem : ∀ b, x b ∈ W.pts
  disk : ∀ b, W.IsDisk (φ b) (x b)
  disj : Disjoint ((φ true).symm '' closedBall 0 1) ((φ false).symm '' closedBall 0 1)
  wt : ∀ b m, W.w m (x b) = δ m

namespace PairEnds

variable {X : NodedSurface} {W : EndSystem X} {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {ι : Type} [Fintype ι] {ℓ : ℕ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ}

/-- The closed disc at the end `b`. -/
def disc (b : Bool) : Set X.S := (𝓔.φ b).symm '' closedBall 0 1

lemma disjoint_disc {b b' : Bool} (h : b ≠ b') : Disjoint (𝓔.disc b) (𝓔.disc b') := by
  cases b <;> cases b' <;> first | exact absurd rfl h | exact 𝓔.disj | exact 𝓔.disj.symm

/-- **The pair `x` consists of the values of the map `u`** at the two ends. -/
def Reads (hk : 2 ≤ ℓ + m) (u : X.S → Orbit.Tgt ι) (x : (pairSc ℓ δ h0 hmono (Option ι)) m) : Prop :=
  ∃ f, IsRep hk x f ∧ ∀ b (y : ℝ × ℝ), 0 < y.1 → f b y = u (X.polar (𝓔.φ b) y)

variable {𝓔} {hk : 2 ≤ ℓ + m}

lemma Reads.unique {u : X.S → Orbit.Tgt ι} {x x' : (pairSc ℓ δ h0 hmono (Option ι)) m} (h : 𝓔.Reads hk u x) (h' : 𝓔.Reads hk u x') : x = x' := by
  obtain ⟨f, h1, h2⟩ := h
  obtain ⟨f', h3, h4⟩ := h'
  exact h1.unique h3 fun b y hy => (h2 b y hy).trans (h4 b y hy).symm

/-- The values of a pair, in the coordinates of the two ends. -/
lemma isRep_fnC {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → Orbit.Tgt ι} (h : IsRep hk x f) {y : ℝ × ℝ} (hy : 0 < y.1) (o : Option ι) :
    fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 o) (⟨y.1, hy.le⟩, (y.2 : S1)) = (vecE ι).symm (f true y) o ∧
      fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 o) (⟨-y.1, neg_nonpos.2 hy.le⟩, ((-y.2 : ℝ) : S1)) = (vecE ι).symm (f false y) o := by
  obtain ⟨u, v, rfl, h1⟩ := h.ex
  obtain ⟨h2, h3⟩ := h1 y hy
  rw [h2, h3]
  simp only [SFT.Filler.cv, ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨fnC_modP_mk m hk (u o) _, fnC_modN_mk m hk (v o) _⟩

/-- Two pairs with the same values are equal; the values of a map determine the pair. -/
lemma reads_of_fnC {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {u : X.S → Orbit.Tgt ι}
    (h1 : ∀ (y : ℝ × ℝ) (hy : 0 < y.1) o, fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 o) (⟨y.1, hy.le⟩, (y.2 : S1)) = (vecE ι).symm (u (X.polar (𝓔.φ true) y)) o)
    (h2 : ∀ (y : ℝ × ℝ) (hy : 0 < y.1) o, fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 o) (⟨-y.1, neg_nonpos.2 hy.le⟩, ((-y.2 : ℝ) : S1)) =
      (vecE ι).symm (u (X.polar (𝓔.φ false) y)) o) : 𝓔.Reads hk u x := by
  obtain ⟨f, hf⟩ := SFT.Filler.exists_isRep_one hk x
  refine ⟨f, hf, fun b y hy => (vecE ι).symm.injective (funext fun o => ?_)⟩
  cases b
  · rw [← h2 y hy o, (isRep_fnC hf hy o).2]
  · rw [← h1 y hy o, (isRep_fnC hf hy o).1]

variable (𝓔) {hℓ : 2 ≤ ℓ}

lemma two_le_kP (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) (m : ℕ) : 2 ≤ (Orbit.modP ℓ δ h0 hmono).k m := hℓ.trans (Nat.le_add_right _ _)

lemma two_le_kN (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) (m : ℕ) : 2 ≤ (Orbit.modN ℓ δ h0 hmono).k m := hℓ.trans (Nat.le_add_right _ _)

/-- The operators of the two ends in the coordinates of `ℝ × ℝ^ι`. -/
lemma exists_ends {k : ℝ → ℝ} {a : ℝ} (hr : IsRamp k a) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) :
    Nonempty (EndSystem.EndOps W.free (Orbit.Tgt ι) hℓ (𝓔.φ true) (𝓔.x true) (rampC k) isSide_pos (Orbit.modP ℓ δ h0 hmono) (two_le_kP h0 hmono hℓ) (vecE ι).symm) ∧
      Nonempty (EndSystem.EndOps W.free (Orbit.Tgt ι) hℓ (𝓔.φ false) (𝓔.x false) (rampC k) isSide_neg (Orbit.modN ℓ δ h0 hmono) (two_le_kN h0 hmono hℓ) (vecE ι).symm) := by
  have hx : ∀ b, 𝓔.x b ∈ W.free.pts := fun b => by rw [EndSystem.free_pts]; exact 𝓔.mem b
  exact ⟨EndSystem.exists_endOps (𝓔.disk true).free (hx _) (hr.isCut (hx _)) isSide_pos _ _ hℓ (fun _ => rfl) fun m => (𝓔.wt true m).symm,
    EndSystem.exists_endOps (𝓔.disk false).free (hx _) (hr.isCut (hx _)) isSide_neg _ _ hℓ (fun _ => rfl) fun m => (𝓔.wt false m).symm⟩

/-- **The restriction to the two ends** of a map which vanishes at the points of `W`. -/
theorem exists_rho (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) : ∃ ρ : ScOperator (W.free.sp (Orbit.Tgt ι) ℓ hℓ) (pairSc ℓ δ h0 hmono (Option ι)),
    ∀ m (hk : 2 ≤ ℓ + m) v, 𝓔.Reads hk (fun y => W.free.ev (Orbit.Tgt ι) hℓ m y v) (ρ m v) := by
  obtain ⟨⟨A⟩, ⟨A'⟩⟩ := 𝓔.exists_ends (ι := ι) (isRamp_cutAt (le_refl 0)) h0 hmono hℓ
  have hx : ∀ b m (v : (W.free.sp (Orbit.Tgt ι) ℓ hℓ) m), W.free.ev (Orbit.Tgt ι) hℓ m (𝓔.x b) v = 0 := fun b m v => (EndSystem.mem_free.1 (EndSystem.ev_mem v)).1 _ (𝓔.mem b)
  refine ⟨EndSystem.EndOps.pairRho A A', fun m hk v => reads_of_fnC (fun y hy o => ?_) fun y hy o => ?_⟩
  · refine (A.ρ_apply m v o ⟨y.1, hy.le⟩ y.2).trans ?_
    simp only [one_mul, hx, sub_zero]
  · refine (A'.ρ_apply m v o ⟨-y.1, neg_nonpos.2 hy.le⟩ (-y.2)).trans ?_
    simp only [neg_one_mul, neg_neg, hx, sub_zero]

/-- **The extension by zero** with the cut-off function `k(s)`. -/
theorem exists_eta {k : ℝ → ℝ} {a : ℝ} (hr : IsRamp k a) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 2 ≤ ℓ) :
    ∃ η : ScOperator (pairSc ℓ δ h0 hmono (Option ι)) (W.free.sp (Orbit.Tgt ι) ℓ hℓ), ∀ m (hk : 2 ≤ ℓ + m) x f, IsRep hk x f →
      (∀ b (y : ℝ × ℝ), 0 < y.1 → W.free.ev (Orbit.Tgt ι) hℓ m (X.polar (𝓔.φ b) y) (η m x) = k y.1 • f b y) ∧
        ∀ y, (∀ b (p : ℝ × ℝ), 0 < p.1 → y ≠ X.polar (𝓔.φ b) p) → W.free.ev (Orbit.Tgt ι) hℓ m y (η m x) = 0 := by
  obtain ⟨⟨A⟩, ⟨A'⟩⟩ := 𝓔.exists_ends (ι := ι) hr h0 hmono hℓ
  -- the operator of an end is `0` off the disc
  have z1 : ∀ m v, ∀ y ∉ 𝓔.disc true, W.free.ev (Orbit.Tgt ι) hℓ m y (A.η m v) = 0 := fun m v y hy => A.η_zero m v y fun hys => Or.inl (by
    by_contra hcon; exact hy ⟨𝓔.φ true y, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, (𝓔.φ true).left_inv hys⟩)
  have z2 : ∀ m v, ∀ y ∉ 𝓔.disc false, W.free.ev (Orbit.Tgt ι) hℓ m y (A'.η m v) = 0 := fun m v y hy => A'.η_zero m v y fun hys => Or.inl (by
    by_contra hcon; exact hy ⟨𝓔.φ false y, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, (𝓔.φ false).left_inv hys⟩)
  have e : ∀ m x y, W.free.ev (Orbit.Tgt ι) hℓ m y (EndSystem.EndOps.pairEta A A' m x) = W.free.ev (Orbit.Tgt ι) hℓ m y (A.η m x.1) + W.free.ev (Orbit.Tgt ι) hℓ m y (A'.η m x.2) :=
    fun m x y => (congrArg _ (EndSystem.EndOps.pairEta_apply A A' m x)).trans (map_add _ _ _)
  have pd : ∀ b {p : ℝ × ℝ}, 0 ≤ p.1 → X.polar (𝓔.φ b) p ∈ 𝓔.disc b := fun b p hp => EndSystem.IsDisk.polar_disc _ hp
  refine ⟨EndSystem.EndOps.pairEta A A', fun m hk x f hf => ⟨fun b y hy => ?_, fun y hy => ?_⟩⟩
  · rw [e]
    refine (vecE ι).symm.injective (funext fun o => ?_)
    cases b
    · rw [z1 m _ _ (Set.disjoint_right.1 𝓔.disj (pd false hy.le)), zero_add, A'.η_apply m x.2 y hy.le o, IsRamp.rampC_expPolar, map_smul, Pi.smul_apply, smul_eq_mul,
        ← (isRep_fnC hf hy o).2]
      simp only [neg_one_mul]
    · rw [z2 m _ _ (Set.disjoint_left.1 𝓔.disj (pd true hy.le)), add_zero, A.η_apply m x.1 y hy.le o, IsRamp.rampC_expPolar, map_smul, Pi.smul_apply, smul_eq_mul,
        ← (isRep_fnC hf hy o).1]
      simp only [one_mul]
  · have key : ∀ b, y ∈ (𝓔.φ b).source → 1 ≤ ‖𝓔.φ b y‖ ∨ 𝓔.φ b y = 0 := fun b hys => by
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨p, hp, -⟩ := exists_expPolar_eq h2
      refine hy b p ?_ ?_
      · rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at h1
        nlinarith [Real.pi_pos]
      · rw [NodedSurface.polar, hp, (𝓔.φ b).left_inv hys]
    rw [e, A.η_zero m _ y (key true), A'.η_zero m _ y (key false), add_zero]

end PairEnds

/-! ## 4. Multiplications of the pairs -/

/-- **The multiplication with a smooth function of `s`** which is constant for large `|s|`. -/
theorem exists_mulPair {ι : Type} [Fintype ι] {δ : ℕ → ℝ} {ℓ m : ℕ} (hk : 2 ≤ ℓ + m) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a₁ a₂ c₁ c₂ : ℝ}
    (h1 : ∀ s ≤ a₁, g s = c₁) (h2 : ∀ s, a₂ ≤ s → g s = c₂) :
    ∃ θ : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m, IsMulOp (fun _ y => g y.1) θ := by
  obtain ⟨T, -, h⟩ := SFT.Filler.exists_opFamily (ι := ι) (Λ := Unit) (h0 := h0) (h0' := h0) (hmono := hmono) (hmono' := hmono) hk hk (fun _ f b y => g y.1 • f b y)
    (fun κ e f hf => by
      have h3 : UniSmooth (fun (_ : κ × Bool) _ => 1) fun _ (x : ℝ × ℝ) => g x.1 := by
        have := uniSmooth_cut (ι := κ × Bool) hg (S := univ) isClosed_univ (fun s hs => absurd (mem_univ s) hs) h1 h2 fun _ => 0
        simpa only [indicator_univ, sub_zero] using this
      exact hf.smul (GWMemoir.Neck.δ_nonneg δ h0 hmono m) h3 (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl)
    (fun _ r f f' _ _ b y _ => by module) (fun _ f f' e b y hy => by rw [e b y hy])
  exact ⟨T (), fun _ => h ()⟩

end SFT
