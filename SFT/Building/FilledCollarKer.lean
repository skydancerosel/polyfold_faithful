import SFT.Building.FilledCollarShear
import SFT.Building.FilledNecksAll

/-!
# The variables of the core, without the shears

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

* `linN m b (c, x)`: the variables `((n, v), x + w)`, without shears; it is affine in `(b, (c, x))`.
* `dSh m c x = Sh_ϑ(x + x₀) - (x + x₀)`: the change by the shears; it is `0` away from the necks.
* **`kMap_varN`**: `kMap (n, x') = kMap (n, x + w) + (0, dSh)`: the linear conditions are at points off the discs, so the projection onto their kernel does not see the shears.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) (χ : Pr X.B → ℝ → ℝ) (x₀ : ∀ m, secF 𝒜 h m)
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

variable (𝒜 h) in
/-- **The variables without shears**: `((n, v), x + w)`. -/
def linN (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m := ((nB b x.1, x.1.2.2.1), splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (x.1.2.2.2, x.2))

/-- The change by the shears, `Sh_ϑ(x + x₀) - (x + x₀)`. -/
def dSh (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) : secF 𝒜 h m := HSub.hSub (α := secF 𝒜 h m) (β := secF 𝒜 h m) (shF M χ x₀ m c x) x

/-- The change by the shears, as a section with values at the nodes. -/
def dShM (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) : secM 𝒜 h m := splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (0, dSh M χ x₀ m c x)

lemma varN_eq (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : varN M χ x₀ m b x = linN 𝒜 h m b x + (0, dShM M χ x₀ m x.1 x.2) := by
  refine Prod.ext (add_zero _).symm ?_
  change splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (x.1.2.2.2, shF M χ x₀ m x.1 x.2) = splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (x.1.2.2.2, x.2) + splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (0, dSh M χ x₀ m x.1 x.2)
  rw [← map_add]
  refine congrArg _ (Prod.ext (add_zero _).symm ?_)
  exact (add_sub_cancel _ _).symm

lemma sev_dSh (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) (y : (NodedSurface.sigma X.Y).S) : sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m y (dSh M χ x₀ m c x) =
    sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m y ((pairSystem (h := h) 𝒯).secShear M χ (thB c) m (x + x₀ m)) - sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m y (x + x₀ m) := by
  refine (map_sub _ _ _).trans ?_
  rw [shF]
  refine (congrArg (· - _) (map_sub _ _ _)).trans ?_
  rw [map_add, sub_sub, add_comm (sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m y (x₀ m))]

lemma sev_dShM (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) (y : (NodedSurface.sigma X.Y).S) : sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m y (dShM M χ x₀ m c x) = sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m y (dSh M χ x₀ m c x) := by
  rw [dShM, splitNodes_sev, map_zero, Pi.zero_apply, add_zero]

/-- Away from the necks the change by the shears is `0`. -/
lemma sev_dSh_off (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hO : ∀ j, (pairEnds X j).Off y) : sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m y (dSh M χ x₀ m c x) = 0 := by
  rw [sev_dSh]
  exact sub_eq_zero.2 ((pairSystem (h := h) 𝒯).sev_secShear_off M (thB c) (x + x₀ m) (by rwa [EndSystem.free_pts]) hO)

/-- **The projection onto the kernel of the linear conditions does not see the shears.** -/
theorem kMap_varN (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) :
    kMap 𝒜 h Φ m ((varN M χ x₀ m b x).1.1, (varN M χ x₀ m b x).2) = kMap 𝒜 h Φ m ((linN 𝒜 h m b x).1.1, (linN 𝒜 h m b x).2) + (0, dShM M χ x₀ m x.1 x.2) := by
  have e1 : ((varN M χ x₀ m b x).1.1, (varN M χ x₀ m b x).2) = ((linN 𝒜 h m b x).1.1, (linN 𝒜 h m b x).2) + ((0 : NPar X.B), dShM M χ x₀ m x.1 x.2) := by
    rw [varN_eq]; exact Prod.ext rfl rfl
  rw [e1, map_add]
  refine congrArg _ ?_
  -- the change by the shears is in the kernel
  set d := dShM M χ x₀ m x.1 x.2 with hd
  have h0 : conMap 𝒜 h X.K ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m (0, d))) = 0 := by
    refine (conMap_congr (ξ' := 0) X.anchorsOff X.K fun y a c => ?_).trans (map_zero _)
    have h3 : SecSp.val ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m (0, d))) y = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m y d := by
      have h4 : SecSp.sect ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m (0, d))) = (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).toBase m d := congrArg Prod.snd (ScBanach.prod_toBase _ _ m _)
      rw [SecSp.val, h4, sev_base]
    have h5 : SecSp.val (0 : (SecSp 𝒜 h) 0) y = 0 := map_zero (SecSp.valL 𝒜 h y)
    rw [h3, h5, hd, sev_dShM]
    have hy : y ∉ (endSystem δ X.hB).pts := fun hy => c y ((mem_pts_iff X.hB).1 hy) (have hd := (X.𝓕.𝔅.isDisk X.hB hy).hol; ⟨X.𝓕.𝔅.chart y y, by rw [hd.2.1]; exact mem_closedBall_self zero_le_one, (X.𝓕.𝔅.chart y).left_inv hd.1⟩)
    refine sev_dSh_off M χ x₀ m _ _ hy fun j b' p hp e => c _ ((mem_pts_iff X.hB).1 (pairPt_mem_pts X (j, !b'))) ?_
    rw [e]
    exact polar_mem_disc _ hp.le
  have h1 := kerIncl_proj h0
  have h2 : kerIncl X 𝒜 h 0 (Φ 0 ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m (0, d)))) = (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (0, d)) := by rw [← h1, hΦ]
  refine (SecSp 𝒜 h).toBase_injective m ?_
  refine ((kerIncl X 𝒜 h).toBase_comm m _).trans ((congrArg _ (Φ.toBase_comm m _)).trans h2)

/-! ## The variables without shears are affine -/

variable (𝒜 h) in
theorem continuous_linN (m : ℕ) : Continuous fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => linN 𝒜 h m q.1 q.2 :=
  ((continuous_nB.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.fst.snd.snd.fst).prodMk
    (((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) m).continuous.comp (continuous_snd.fst.snd.snd.snd.prodMk continuous_snd.snd))

variable (𝒜 h) in
/-- The linear part of the variables without shears. -/
def linNL (m : ℕ) : CV X 𝒜 h × secF 𝒜 h m →L[ℝ] (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m where
  toFun x := linN 𝒜 h m (pv₀ X) x
  map_add' x y := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun z => ?_) rfl) rfl) ?_
    · exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
    · exact map_add ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) m) (x.1.2.2.2, x.2) (y.1.2.2.2, y.2)
  map_smul' r x := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun z => ?_) rfl) rfl) ?_
    · exact Prod.ext (mul_zero _).symm (Prod.ext (mul_zero _).symm rfl)
    · exact map_smul ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) m) r (x.1.2.2.2, x.2)
  cont := (continuous_linN 𝒜 h m).comp (continuous_const.prodMk continuous_id)

theorem linN_eq (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : linN 𝒜 h m b x = linN 𝒜 h m b 0 + linNL 𝒜 h m x := by
  refine Prod.ext (Prod.ext (Prod.ext (funext fun z => ?_) (zero_add _).symm) (zero_add _).symm) ?_
  · exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext (zero_add _).symm (zero_add _).symm))
  · exact (zero_add _).symm.trans (congrArg (· + _) (map_zero ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) m)).symm)

variable (𝒜 h) in
theorem linN_zero (m : ℕ) : linN 𝒜 h m (pv₀ X) 0 = 0 := map_zero (linNL 𝒜 h m)

/-- A continuous linear map of the variables without shears satisfies the contraction estimate. -/
theorem contracts_linN (m : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] V) : Contracts (fun b x => T (linN 𝒜 h m b x)) (fun _ => T.comp (linNL 𝒜 h m)) (pv₀ X) := fun ε hε => ⟨1, one_pos, Eventually.of_forall fun b x y _ _ => by
  beta_reduce
  rw [linN_eq m b x, linN_eq m b y, ← map_sub, add_sub_add_left_eq_sub, ← map_sub, ContinuousLinearMap.comp_apply, sub_self, norm_zero]; positivity⟩

theorem tendsto_linN (m : ℕ) : Tendsto (fun b : ↥(pvQ X) => linN 𝒜 h m b 0) (𝓝 (pv₀ X)) (𝓝 0) := by
  have h1 := ((continuous_linN 𝒜 h m).comp (continuous_id.prodMk (continuous_const (y := (0 : CV X 𝒜 h × secF 𝒜 h m))))).tendsto (pv₀ X)
  simp only [comp_apply, id] at h1
  rwa [linN_zero] at h1

end SFT.Filler
