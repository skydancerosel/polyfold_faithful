import SFT.Building.FilledNecksDiff
import SFT.Building.FilledNecksTriv
import SFT.Building.BuildingNecks

/-!
# The parameters of the necks at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3 to §4.5.

The centre of the coordinates is a building `ũ₀` with the parameters `n₀ = (c^x, c^y, m, ϑ)` at the interface pairs.  Its ends are asymptotic to the cylinders `(±T s + c, γ(±k t + phase))` with these parameters.

* `centre_ends`: the constant and the limit loop of `ũ₀` at a puncture, in terms of `n₀`.
* **`centre_orbit`**: the two ends at an interface pair in the form which is used for the neck of the orbit, with `p₀ = n₀(z)`.
* `halfVal_cen_iface`, `halfVal_cen_node`: the readings of the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ}

/-! ## 1. The ends of the centre -/

/-- The limits of the centre at an end, from its coordinates. -/
lemma centre_lim (e : PEnd X.B) (t : ℝ) : Tendsto (fun s : ℝ => (X.B.a ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t)) - (e.sgn * perOf X.B e.pt * s + e.cst (ZSp.par X.v₀)),
    X.L.emb (X.B.u ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t))))) atTop (𝓝 (0, X.L.emb (X.L.γ e.pt (angE e (ZSp.par X.v₀, t))))) := by
  have hpol := (chart_hol (𝔅 := X.𝓕.𝔅) e.pt).tendsto_polar t
  have h0 : (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 e.pt (ZSp.rest X.v₀) = 0 := (EndSystem.ev_mem _).2.1 _ e.pt_mem
  have h2 := ((EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest X.v₀))).1.tendsto e.pt).comp hpol
  rw [h0] at h2
  have h3 := h2.add_const ((0 : ℝ), X.L.emb (X.L.γ e.pt (angE e (ZSp.par X.v₀, t))))
  rw [zero_add] at h3
  refine h3.congr' ?_
  obtain ⟨s₁, hs₁⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) e.pt).exists_polar_mem (X.hB.eventually_punct e.pt)
  filter_upwards [eventually_ge_atTop (max s₁ 1)] with s h5
  have h6 : (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart e.pt) (s, t) ∉ X.B.punct := (hs₁ (s, t) ((le_max_left _ _).trans h5)).2.1
  have h7 := X.h₀.1 _ h6
  rw [mapOf_eq, stdMap_polar X.hB _ e (zero_le_one.trans ((le_max_right _ _).trans h5)), Real.smoothTransition.one_of_one_le ((le_max_right _ _).trans h5), one_smul] at h7
  have h8 := Prod.ext_iff.1 h7
  refine Prod.ext ?_ ?_
  · have h9 := h8.1
    simp only [stdVal, Prod.fst_add] at h9
    simp only [comp_apply, Prod.fst_add]
    linarith
  · exact h8.2

/-- **The constant and the limit loop at a puncture.** -/
theorem centre_ends (e : PEnd X.B) {W : EndSystem (NodedSurface.sigma X.Y)} {P : orbits H} (hP : X.B.orbit e.pt = some P) {c : ℝ} {γ : EmbeddedLoop E Q} (h1 : OrbitEndAt W J X.B.a X.B.u e.pt (X.𝓕.𝔅.chart e.pt) e.sgn c P.1 γ) :
    c = e.cst (ZSp.par X.v₀) ∧ ∀ t : ℝ, γ.1 ((e.sgn * P.1.k * t : ℝ) : S¹) = X.L.γ e.pt (angE e (ZSp.par X.v₀, t)) := by
  have hT : perOf X.B e.pt = P.1.T := by rw [perOf, hP]; rfl
  have hs : ∀ t : ℝ, Tendsto (fun s : ℝ => (s, t)) atTop (comap Prod.fst atTop) := fun t => tendsto_comap_iff.2 tendsto_id
  constructor
  · have a1 := (tendsto_of_end le_rfl (W.w_pos 0 _) (h1.end_.a_cls 2 0)).comp (hs 0)
    have a2 := (continuous_fst.tendsto _).comp (centre_lim e 0)
    have a3 := a2.sub a1
    refine (sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds (x := c - e.cst (ZSp.par X.v₀)) (f := atTop (α := ℝ))) ((a3.congr fun s => ?_).trans_eq (by simp))))
    simp only [comp_apply, hT]
    ring
  · intro t
    refine X.L.embedding.injective ((WithLp.equiv 2 _).injective (funext fun i => ?_))
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => (X.L.emb q) i := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff).comp X.L.smooth
    have a1 := (tendsto_of_end le_rfl (W.w_pos 0 _) (h1.end_.u_cls _ hf 2 0)).comp (hs t)
    have a2 := (((by fun_prop : Continuous fun v : RN X.N => v i).comp continuous_snd).tendsto _).comp (centre_lim e t)
    have a3 := a2.sub a1
    rw [sub_zero] at a3
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (sub_sub_cancel _ _).symm) a3

/-- **Both ends at an interface pair.** With `p₀ = n₀(z) = (c^x, c^y, m, ϑ)` the ends of `ũ₀` have the constants `c^x`, `c^y` and the phases `phX p₀`, `phY p₀` with respect to the loop of the chart. -/
theorem centre_orbit (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : X.L.γ z.1.1 = γ.1) :
    ∃ γ₁ γ₂ : EmbeddedLoop E Q, OrbitEndAt (endSystem δ X.hB) J X.B.a X.B.u z.1.1 (X.𝓕.𝔅.chart z.1.1) 1 ((ZSp.par X.v₀).1 z).1 P.1 γ₁ ∧
      OrbitEndAt (endSystem δ X.hB) J X.B.a X.B.u z.1.2 (X.𝓕.𝔅.chart z.1.2) (-1) ((ZSp.par X.v₀).1 z).2.1 P.1 γ₂ ∧
      (∀ t : ℝ, γ₁.1 ((1 * P.1.k * t : ℝ) : S¹) = γ.1 ((P.1.k * t + phX ((ZSp.par X.v₀).1 z) 0 : ℝ) : S¹)) ∧
      ∀ t : ℝ, γ₂.1 ((-1 * P.1.k * t : ℝ) : S¹) = γ.1 ((P.1.k * (-t) + phY P.1.k ((ZSp.par X.v₀).1 z) 0 : ℝ) : S¹) := by
  have hp : X.B.IsIface z.1.1 z.1.2 := z.2
  have hP' : X.B.orbit z.1.2 = some P := ((hB 0).orbit_iface _ _ hp).symm.trans hP
  have hc : ∀ j b, (NodedSurface.sigma X.Y).IsHolChart (X.𝓕.𝔅.chart (pairPt (B := X.B) (j, b))) (pairPt (j, b)) := fun j b => (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).hol
  obtain ⟨cx, γ₁, h1⟩ := IsBuilding.orbitEndAt_chart hB X.hB.finite_punct hP (Or.inl rfl) (fun m => (hB m).end_pos _ (Or.inr ⟨_, hp⟩) P hP) (hc (.inl z) false)
  obtain ⟨cy, γ₂, h2⟩ := IsBuilding.orbitEndAt_chart hB X.hB.finite_punct hP' (Or.inr rfl) (fun m => (hB m).end_neg _ (Or.inr ⟨_, hp⟩) P hP') (hc (.inl z) true)
  obtain ⟨rfl, l1⟩ := centre_ends (.inl z) hP h1
  obtain ⟨rfl, l2⟩ := centre_ends (.inr (.inl z)) hP' h2
  have hk : covOf X.B z.1.1 = P.1.k := by rw [covOf, hP]; rfl
  have hk' : covOf X.B z.1.2 = P.1.k := by rw [covOf, hP']; rfl
  refine ⟨γ₁, γ₂, h1, h2, fun t => (l1 t).trans ?_, fun t => (l2 t).trans ?_⟩
  · change X.L.γ z.1.1 ((1 * (covOf X.B z.1.1 : ℝ) * t + ((ZSp.par X.v₀).1 z).2.2.1 : ℝ) : S¹) = _
    rw [hγ, hk, one_mul, phX, Prod.snd_zero, add_zero]
  · change X.L.γ z.1.2 ((-1 * (covOf X.B z.1.2 : ℝ) * t + (((ZSp.par X.v₀).1 z).2.2.1 + covOf X.B z.1.1 * ((ZSp.par X.v₀).1 z).2.2.2) : ℝ) : S¹) = _
    rw [← X.L.iface _ _ hp, hγ, hk, hk', phY, Prod.snd_zero, add_zero, Int.cast_natCast]
    ring_nf

/-- The two ends of the pair `j`, with the chosen discs. The end `true` is the first point of the pair. -/
def pairEnds (X : ChartData δ) (j : Pr X.B) : PairEnds (endSystem δ X.hB).free (wtP X j) where
  x b := pairPt (j, !b)
  φ b := X.𝓕.𝔅.chart (pairPt (j, !b))
  mem b := by rw [EndSystem.free_pts]; exact pairPt_mem_pts X _
  disk b := (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, !b))).free
  disj := X.𝓕.𝔅.disjoint_disc ((mem_pts_iff X.hB).1 (pairPt_mem_pts X _)) ((mem_pts_iff X.hB).1 (pairPt_mem_pts X _)) fun h => by
    have := pairPt_injective X.hB h; simp at this
  wt b m := w_pairPt X j (!b) m

/-! ## 2. The readings of the centre -/

variable {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

lemma tot_cen {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : SecSp.tot C.D (SecSp.cen 𝒜 h X.v₀) y = 0 := by
  rw [SecSp.tot, SecSp.val_cen, SecSp.par_cen, C.D.fld_zero 𝒜 hy, add_zero]

/-- **The reading of the centre at an interface pair**: `ũ₀` in the chart minus the cylinder with the parameters `n₀`. -/
theorem halfVal_cen_iface (z : IfacePair X.B) (b : Bool) {p : ℝ × ℝ} (hp : C.T.s₁ ≤ p.1) :
    halfVal (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2 b p =
      (X.B.a (polP X (.inl z) b p) - ((pEnd z b).sgn * perOf X.B z.1.1 * p.1 + (pEnd z b).cst (ZSp.par X.v₀)),
        C.κ z.1.1 (X.B.u (polP X (.inl z) b p)) - C.κ z.1.1 (X.L.γ z.1.1 (angE (pEnd z b) (ZSp.par X.v₀, p.2)))) := by
  have h1 : 1 ≤ p.1 := C.T.one_le.trans hp
  have h2 : hlf C.Λ (toRN (finrank ℝ E)) (.inl z) b (C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)) p = kStd C.Λ (toRN (finrank ℝ E)) z b ((ZSp.par X.v₀).1 z) p +
      (if b then valN (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2 (dnP p) else valP (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2 (upP p)) := by
    rw [← SecSp.par_cen (𝒜 := 𝒜) (h := h) (v₀ := X.v₀), ← C.T.rd_par]
    cases b <;> rfl
  have h3 := h2.symm.trans (C.T.hlf_rd (.inl z) b _ p hp)
  rw [tot_cen C (C.T.near (.inl z, b) p hp).1] at h3
  rw [halfVal, eq_sub_of_add_eq' h3, kStd_eq, SFT.idProd_apply]
  have e1 : C.κ (pEnd z b).pt = C.κ z.1.1 := (ch_pEnd (Λ := C.Λ) z b).trans (C.Λ.ch_eq (.inl z, false)).symm
  have e2 : C.Λ.ch (.inl z) = C.κ z.1.1 := (C.Λ.ch_eq (.inl z, false)).symm
  refine Prod.ext ?_ ?_
  · change X.B.a _ + 0 - _ = _
    rw [add_zero]
  · change (toRN (finrank ℝ E)).symm (toRN _ (C.Λ.ext _ _ + C.Λ.Θ _ _ 0) - toRN _ _) = _
    rw [map_zero, add_zero, map_sub, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, C.Λ.ext_eq _ _ (near_K C (.inl z) b hp), gam_pEnd, e1, e2]

/-- **The reading of the centre at a node**: `ũ₀` in the chart minus its value at the node. -/
theorem halfVal_cen_node (e : FloorNode X.B) (b : Bool) {p : ℝ × ℝ} (hp : C.T.s₁ ≤ p.1) :
    halfVal (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)).2 b p =
      (X.B.a (polP X (.inr e) b p) - X.B.a (nodeL e), C.κ (nodeL e) (X.B.u (polP X (.inr e) b p)) - C.κ (nodeL e) (X.B.u (nodeL e))) := by
  have h2 : hlf C.Λ (toRN (finrank ℝ E)) (.inr e) b (C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)) p = (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)).1 +
      (if b then valN (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)).2 (dnP p) else valP (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)).2 (upP p)) := by
    cases b <;> rfl
  have h3 := h2.symm.trans (C.T.hlf_rd (.inr e) b _ p hp)
  have e2 : C.Λ.ch (.inr e) = C.κ (nodeL e) := (C.Λ.ch_eq (.inr e, false)).symm
  have hK : X.B.u (nodeL e) ∈ C.Λ.K (.inr e) := C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e))
  rw [tot_cen C (C.T.near (.inr e, b) p hp).1, rd_node_fst, SecSp.val_cen] at h3
  rw [halfVal, eq_sub_of_add_eq' h3, SFT.idProd_apply]
  refine Prod.ext ?_ ?_
  · change X.B.a _ + 0 - (X.B.a _ + 0) = _
    rw [add_zero, add_zero]
  · change (toRN (finrank ℝ E)).symm (toRN _ (C.Λ.ext _ _ + C.Λ.Θ _ _ 0) - toRN _ (C.Λ.ext _ _ + C.Λ.Θ _ _ 0)) = _
    rw [map_zero, map_zero, add_zero, add_zero, map_sub, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, C.Λ.ext_eq _ _ (near_K C (.inr e) b hp), C.Λ.ext_eq _ _ hK, e2]

end SFT.Filler
