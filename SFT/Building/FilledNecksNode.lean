import SFT.Building.FilledNecksSrc
import Polyfold.Chapter6.SmoothFiniteDimRanges

/-!
# The necks at the nodes, for the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

* `nodRd C e w`: the reading at the node `e` of the centre plus the field `w` of values at the nodes; `contDiff_nodLev`: it is `C^∞` in `w`, with values in each level.
* **`contracts_nodVar`**: the contraction property for the variables `(w_b(c), h_b(c))` of the neck at `e`.
* `near_node`: the reading of the point with the variables `(b, (c, x))` has near the ends the values of `k₀ + h_b(c) + ρ_e x`.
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

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

lemma NearAt.trans' {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {S : ℝ} {x x' x'' : (pairSc ℓ d h0 hmono ι) m} (h₁ : NearAt S x x') (h₂ : NearAt S x' x'') : NearAt S x x'' :=
  ⟨fun i => by filter_upwards [h₁.1 i, h₂.1 i] with y a b h1 h2 using (a h1 h2).trans (b h1 h2), fun i => by filter_upwards [h₁.2 i, h₂.2 i] with y a b h1 h2 using (a h1 h2).trans (b h1 h2)⟩

lemma NearAt.symm' {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {S : ℝ} {x x' : (pairSc ℓ d h0 hmono ι) m} (h₁ : NearAt S x x') : NearAt S x' x :=
  ⟨fun i => by filter_upwards [h₁.1 i] with y a h1 h2 using (a h1 h2).symm, fun i => by filter_upwards [h₁.2 i] with y a h1 h2 using (a h1 h2).symm⟩

lemma NearAt.mono' {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {S S' : ℝ} (hS : S ≤ S') {x x' : (pairSc ℓ d h0 hmono ι) m} (h₁ : NearAt S x x') : NearAt S' x x' :=
  ⟨fun i => by filter_upwards [h₁.1 i] with y a h1 h2 using a h1 (Ioi_subset_Ioi hS h2), fun i => by filter_upwards [h₁.2 i] with y a h1 h2 using a h1 (Iio_subset_Iio (neg_le_neg hS) h2)⟩

lemma NearAt.of_eq {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {S : ℝ} {x x' : (pairSc ℓ d h0 hmono ι) m} (h₁ : x = x') : NearAt S x x' := h₁ ▸ NearAt.refl _

/-- If `k₀` has the values of `y₀` near the ends and `h = y - y₀`, then `k₀ + (h + r)` has the values of `y + r`. -/
lemma nearAt_sum {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} {S : ℝ} {k h r : (pairSc ℓ d h0 hmono ι) m} {y y₀ : (pairSc ℓ d h0 hmono ι) 0}
    (hk : NearAt S ((pairSc ℓ d h0 hmono ι).toBase m k) y₀) (hh : (pairSc ℓ d h0 hmono ι).toBase m h = y - y₀) : NearAt S (y + (pairSc ℓ d h0 hmono ι).toBase m r) ((pairSc ℓ d h0 hmono ι).toBase m (k + (h + r))) := by
  have h1 : (pairSc ℓ d h0 hmono ι).toBase m (k + (h + r)) = (pairSc ℓ d h0 hmono ι).toBase m k + ((y - y₀) + (pairSc ℓ d h0 hmono ι).toBase m r) := by rw [map_add, map_add, hh]
  have h2 : y + (pairSc ℓ d h0 hmono ι).toBase m r = y₀ + ((y - y₀) + (pairSc ℓ d h0 hmono ι).toBase m r) := by abel
  rw [h1, h2]
  exact hk.symm'.add (NearAt.refl _)

/-! ## 1. The values at the nodes as variables -/

variable (𝒜 h) in
/-- The centre plus the field of the values `w` at the nodes. -/
def nodPt (w : (mapBundle 𝒜 h).nodVal) : (SecSp 𝒜 h) 0 := SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase 0 (mkM 𝒜 h 0 (0, splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (w, 0)))

lemma val_nodPt (w : (mapBundle 𝒜 h).nodVal) (y : (NodedSurface.sigma X.Y).S) : SecSp.val (nodPt 𝒜 h w) y = (mapBundle 𝒜 h).nodField w y := by
  rw [nodPt, val_cen_add, splitNodes_sev, map_zero, zero_add]

lemma nodPt_zero : nodPt 𝒜 h 0 = SecSp.cen 𝒜 h X.v₀ := by
  have h1 : mkM 𝒜 h 0 ((0 : NPar X.B), splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 ((0 : (mapBundle 𝒜 h).nodVal), (0 : secF 𝒜 h 0))) = 0 :=
    Prod.ext rfl ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) 0).map_zero
  exact (congrArg (fun z => SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase 0 z) h1).trans ((congrArg (SecSp.cen 𝒜 h X.v₀ + ·) (map_zero _)).trans (add_zero _))

theorem isScSmooth_nodPt : IsScSmooth (E := ScBanach.const (mapBundle 𝒜 h).nodVal) (F := SecSp 𝒜 h) univ (nodPt 𝒜 h) := by
  have hU : IsScDomain (ScBanach.const (mapBundle 𝒜 h).nodVal) univ := (isScDomain_of_isOpen isOpen_univ)
  have h1 : IsScSmooth (E := ScBanach.const (mapBundle 𝒜 h).nodVal) (F := ScBanach.const (NPar X.B)) univ fun _ => ZSp.par X.v₀ :=
    IsScSmooth.of_contDiffOn_finiteDimensional hU contDiffOn_const
  have h2 : IsScSmooth (E := ScBanach.const (mapBundle 𝒜 h).nodVal) (F := EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) univ
      fun w => splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (w, 0) :=
    (((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)).toScOperator).comp (inlSc _ _)).isScSmooth hU
  refine (h1.scPair hU h2).congr hU fun w _ => ?_
  refine Prod.ext ?_ ?_
  · exact (add_zero _).symm
  · exact (zero_add _).symm

/-- The reading at the node `e`. -/
def nodRd (e : FloorNode X.B) (w : (mapBundle 𝒜 h).nodVal) : El C.Λ (toRN (finrank ℝ E)) (.inr e) := C.T.rd (.inr e) (nodPt 𝒜 h w)

theorem isScSmooth_nodRd (e : FloorNode X.B) : IsScSmooth (E := ScBanach.const (mapBundle 𝒜 h).nodVal) (F := elSc C.Λ (toRN (finrank ℝ E)) (.inr e)) univ (nodRd C e) :=
  IsScSmooth.comp (isScDomain_of_isOpen isOpen_univ) (isScDomain_of_isOpen isOpen_univ) (C.T.smooth_rd (.inr e)) isScSmooth_nodPt fun _ _ => mem_univ _

/-- The reading on the level `m`. -/
def nodLev (e : FloorNode X.B) (m : ℕ) (w : (mapBundle 𝒜 h).nodVal) : (elSc C.Λ (toRN (finrank ℝ E)) (.inr e)) m := levelMap (E := ScBanach.const (mapBundle 𝒜 h).nodVal) (nodRd C e) m w

theorem contDiff_nodLev (e : FloorNode X.B) (m : ℕ) : ContDiff ℝ ∞ (nodLev C e m) :=
  contDiffOn_univ.1 ((isScSmooth_nodRd C e).contDiffOn_levelMap_const (isScDomain_of_isOpen isOpen_univ) m)

theorem toBase_nodLev (e : FloorNode X.B) (m : ℕ) (w : (mapBundle 𝒜 h).nodVal) : (elSc C.Λ (toRN (finrank ℝ E)) (.inr e)).toBase m (nodLev C e m w) = nodRd C e w :=
  ((isScSmooth_nodRd C e 0).isSc0.toBase_levelMap (E := ScBanach.const (mapBundle 𝒜 h).nodVal) (x := w) (mem_univ _)).trans (congrArg (nodRd C e) (ScBanach.const_toBase _ m w))

/-! ## 2. The variables of the neck -/

/-- `w_b(c)`: the value at the node in the chart, minus the point `z₀`. -/
def nodW (e : FloorNode X.B) (m : ℕ) (c : CV X 𝒜 h) : Fin (finrank ℝ E) → ℝ :=
  (toRN (finrank ℝ E)).symm (nodLev C e m c.2.2.2).1.2 - (toRN (finrank ℝ E)).symm (nodLev C e m 0).1.2

/-- `h_b(c)`: the change of the reading by the field of values. -/
def nodH (e : FloorNode X.B) (m : ℕ) (c : CV X 𝒜 h) : (pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))) m :=
  unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) m (nodLev C e m c.2.2.2).2 -
    unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) m (nodLev C e m 0).2

lemma nodW_zero (e : FloorNode X.B) (m : ℕ) : nodW C e m 0 = 0 := sub_self _
lemma nodH_zero (e : FloorNode X.B) (m : ℕ) : nodH C e m 0 = 0 := sub_self _

theorem contDiff_nodVar (e : FloorNode X.B) (m : ℕ) : ContDiff ℝ ∞ fun c : CV X 𝒜 h => (nodW C e m c, nodH C e m c) := by
  have h0 : ContDiff ℝ ∞ fun c : CV X 𝒜 h => nodLev C e m c.2.2.2 := (contDiff_nodLev C e m).comp contDiff_snd.snd.snd
  refine ContDiff.prodMk ?_ ?_
  · exact ((toRN (finrank ℝ E)).symm.contDiff.comp h0.fst.snd).sub contDiff_const
  · exact ((unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) m).contDiff.comp h0.snd).sub contDiff_const

lemma nodLev_fst (e : FloorNode X.B) (m : ℕ) (w : (mapBundle 𝒜 h).nodVal) : (nodLev C e m w).1 = (nodRd C e w).1 :=
  (ScBanach.const_toBase _ m _).symm.trans ((congrArg Prod.fst (ScBanach.prod_toBase _ _ m (nodLev C e m w))).symm.trans (congrArg Prod.fst (toBase_nodLev C e m w)))

lemma nodLev_snd (e : FloorNode X.B) (m : ℕ) (w : (mapBundle 𝒜 h).nodVal) : (orbitSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e))).toBase m (nodLev C e m w).2 = (nodRd C e w).2 :=
  (congrArg Prod.snd (ScBanach.prod_toBase _ _ m (nodLev C e m w))).symm.trans (congrArg Prod.snd (toBase_nodLev C e m w))

/-- `w_b(c)` on the level `0`. -/
lemma nodW_eq (e : FloorNode X.B) (m : ℕ) (c : CV X 𝒜 h) : nodW C e m c = (toRN (finrank ℝ E)).symm (nodRd C e c.2.2.2).1.2 - (toRN (finrank ℝ E)).symm (nodRd C e (0 : (mapBundle 𝒜 h).nodVal)).1.2 := by
  rw [nodW, nodLev_fst, nodLev_fst]

/-- `h_b(c)` on the level `0`. -/
lemma toBase_nodH (e : FloorNode X.B) (m : ℕ) (c : CV X 𝒜 h) : (pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))).toBase m (nodH C e m c) =
    unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (nodRd C e c.2.2.2).2 - unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (nodRd C e (0 : (mapBundle 𝒜 h).nodVal)).2 := by
  have h1 : ∀ w, (pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))).toBase m (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) m (nodLev C e m w).2) =
      unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (nodRd C e w).2 := fun w =>
    ((unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e))).toBase_comm m _).trans (congrArg _ (nodLev_snd C e m w))
  exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (h1 _) (h1 _))

/-- **The contraction property of the variables at the node.** They do not depend on `b`. -/
theorem contracts_nodVar (e : FloorNode X.B) (m : ℕ) {P : Type} [TopologicalSpace P] (b₀ : P) :
    Contracts (fun (_ : P) (c : CV X 𝒜 h) => (nodW C e m c, nodH C e m c)) (fun _ => fderiv ℝ (fun c : CV X 𝒜 h => (nodW C e m c, nodH C e m c)) 0) b₀ :=
  contracts_const_iff.2 ((contDiff_nodVar C e m).contDiffAt.hasStrictFDerivAt (by simp))

/-! ## 3. The reading of the point -/

/-- The value at the node of the centre is `u(e)` in the chart. -/
lemma nodRd_fst (e : FloorNode X.B) : (toRN (finrank ℝ E)).symm (nodRd C e (0 : (mapBundle 𝒜 h).nodVal)).1.2 = C.κ (nodeL e) (X.B.u (nodeL e)) := by
  have hK : X.B.u (nodeL e) ∈ C.Λ.K (.inr e) := C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e))
  have e2 : C.Λ.ch (.inr e) = C.κ (nodeL e) := (C.Λ.ch_eq (.inr e, false)).symm
  have h1 : (nodRd C e (0 : (mapBundle 𝒜 h).nodVal)).1 = kn C.Λ (toRN (finrank ℝ E)) (.inr e) (nodeL e) 0 := by
    rw [nodRd, nodPt_zero]
    exact (rd_node_fst C e _).trans (by rw [SecSp.val_cen])
  rw [h1]
  change (toRN (finrank ℝ E)).symm (toRN _ (C.Λ.ext _ _ + C.Λ.Θ _ _ 0)) = _
  rw [map_zero, add_zero, ContinuousLinearEquiv.symm_apply_apply, C.Λ.ext_eq _ _ hK, e2]

/-- The sections of the bundle without values at the ends are zero at the nodes. -/
lemma sev_free_nodeL (e : FloorNode X.B) {m : ℕ} (x : secF 𝒜 h m) : sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m (nodeL e) x = 0 :=
  ((mem_secs_free _).1 (sev_mem (hB := (mapBundle 𝒜 h).isMatched_free) (hℓ := Nat.le_succ 2) x)).2 _ (pairPt_mem_pts X (.inr e, false))

variable {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (x₀ : ∀ m, secF 𝒜 h m)
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-- `ρ_j` with values in the pair space of the pair `j`. -/
abbrev rhoN (j : Pr X.B) (m : ℕ) : secF 𝒜 h m →L[ℝ] (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) m := (M j).ρ m

include hχ in
/-- The reading of `x' = Sh_ϑ(x + x₀) - x₀` on the neck `j`. -/
theorem ρ_shF (j : Pr X.B) (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) :
    rhoN M j m (shF M χ x₀ m c x) = pairShear 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))) (χ j) (thB c j) m (rhoN M j m x + rhoN M j m (x₀ m)) - rhoN M j m (x₀ m) := by
  have h1 := (pairSystem (h := h) 𝒯).ρ_secShear M hχ (thB c) j m (x + x₀ m)
  refine (map_sub (rhoN M j m) _ _).trans (congrArg (· - rhoN M j m (x₀ m)) (h1.trans ?_))
  exact congrArg _ (map_add (rhoN M j m) _ _)

include hχ in
/-- **The reading of the point at the node `e`**: the value is that of the field `w`, and near the ends the reading is that of the field plus `ρ_e x`. -/
theorem rd_ptN_node (hM : ∀ j, Matched C j (𝒯 j)) (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (e : FloorNode X.B) :
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S, S₀ ≤ S → ∀ (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m),
      (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x))).1 = (nodRd C e x.1.2.2.2).1 ∧
      NearAt S (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x))).2)
        (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (nodRd C e x.1.2.2.2).2 + (pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))).toBase m (rhoN M (.inr e) m x.2)) := by
  obtain ⟨S₁, h1⟩ := rd_add_node C e (hM (.inr e)) (M (.inr e))
  refine ⟨max S₁ (max C.T.s₁ 2), zero_le_two.trans ((le_max_right _ _).trans (le_max_right _ _)), fun S hS m b x => ?_⟩
  have hS1 : S₁ ≤ S := (le_max_left _ _).trans hS
  have hS2 : C.T.s₁ ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hS3 : 2 ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  have a1 := rd_node_congr C e hS2 (ξ := kerIncl X 𝒜 h 0 (Φ 0 (ptN M χ x₀ m b x))) (ξ' := ptN M χ x₀ m b x) fun b' p hp => hv _ _ b' p (hS3.trans hp)
  have a2 := h1 S hS1 (nodPt 𝒜 h x.1.2.2.2) (ptN M χ x₀ m b x) ((sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (shF M χ x₀ m x.1 x.2))
    (by rw [val_ptN, val_nodPt, sev_free_nodeL, add_zero]) fun b' p _ => by rw [val_ptN, val_nodPt]; rfl
  have a3 : rhoN M (.inr e) 0 ((sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (shF M χ x₀ m x.1 x.2)) = (pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))).toBase m (rhoN M (.inr e) m x.2) := by
    refine ((M (.inr e)).ρ.toBase_comm m _).symm.trans (congrArg _ ?_)
    refine (ρ_shF M hχ x₀ (.inr e) m x.1 x.2).trans ?_
    exact (congrArg (· - _) (pairShear_zero _ (hχ (.inr e)).prof m _)).trans (add_sub_cancel_right _ _)
  exact ⟨a1.1.trans a2.1, a1.2.trans' (a2.2.trans' (.of_eq (congrArg (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (nodRd C e x.1.2.2.2).2 + ·) a3)))⟩

/-! ## 4. The forms on the level `m` -/

/-- A property near `(b₀, 0)`, as it is used in the estimates. -/
lemma exists_ball_of_eventually {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] {b₀ : P} {p : P × V → Prop} (hp : ∀ᶠ q in 𝓝 (b₀, (0 : V)), p q) : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : V, ‖x‖ < ε → p (b, x) := by
  rw [nhds_prod_eq, eventually_prod_iff] at hp
  obtain ⟨pa, ha, pb, hb, hab⟩ := hp
  obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 hb
  exact ⟨ε, hε, ha.mono fun b h1 x hx => hab h1 (hb' (by rwa [dist_zero_right]))⟩

lemma eventually_of_exists_ball {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] {b₀ : P} {p : P × V → Prop} (hp : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : V, ‖x‖ < ε → p (b, x)) : ∀ᶠ q in 𝓝 (b₀, (0 : V)), p q := by
  obtain ⟨ε, hε, h1⟩ := hp
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk (Metric.ball_mem_nhds (0 : V) hε)] with q hq
  exact hq.1 q.2 (by simpa using hq.2)

include hχ in
/-- `varN` tends to the centre of the variables of `srcB`. -/
theorem tendsto_varN (m : ℕ) : Tendsto (fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => (kPV q.1, varN M χ x₀ m q.1 q.2)) (𝓝 (pv₀ X, 0)) (𝓝 (kPar₀ X, 0)) := by
  have h1 : Continuous fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => (kPV q.1, varN M χ x₀ m q.1 q.2) := (continuous_kPV.comp continuous_fst).prodMk (continuous_varN M x₀ hχ m)
  have h2 : (kPV (pv₀ X), varN M χ x₀ m (pv₀ X) 0) = (kPar₀ X, 0) := Prod.ext rfl (varN_zero M x₀ hχ m)
  exact h2 ▸ h1.tendsto (pv₀ X, 0)

include hχ in
/-- **The forms on the level `m` have the readings of `f`**, for `(b, (c, x))` near the centre. -/
theorem exists_reads_filM {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) :
    ∃ ε > 0, ∀ᶠ b in 𝓝 (pv₀ X), ∀ x : CV X 𝒜 h × secF 𝒜 h m, ‖x‖ < ε → srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x) ∈ W ∩ kquad X 𝒜 h ∧
      ∀ (j : Pr X.B) (S : ℝ) (z : (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0),
        (∀ η : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0, (mapBundle 𝒜 h).formsFree le_rfl 0 η = f (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x)) → (pairSystem (h := h) 𝒯).FormReads (B := mapBundle 𝒜 h.free) (m := 0) j S η z) →
          (pairSystem (h := h) 𝒯).FormReads (B := mapBundle 𝒜 h.free) (m := m) j S (((mapBundle 𝒜 h).formsFree le_rfl m).symm (filM Φ f m (kPV b) (varN M χ x₀ m b x))) z := by
  have h1 := (tendsto_srcB C hΦ m).eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (hf.isOpen.mem_nhds hf.cen_mem)) self_mem_nhdsWithin)
  have h2 := eventually_of_exists_ball (V := (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) (b₀ := kPar₀ X) (p := fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => ∀ z, (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m q.1 q.2) = evM 𝒜 h z (f (srcB 𝒜 h Φ m q.1 q.2))) (eventually_filM hf hΦ m)
  refine exists_ball_of_eventually (V := CV X 𝒜 h × secF 𝒜 h m) (b₀ := pv₀ X) (p := fun q => srcB 𝒜 h Φ m (kPV q.1) (varN M χ x₀ m q.1 q.2) ∈ W ∩ kquad X 𝒜 h ∧ ∀ (j : Pr X.B) (S : ℝ) (z : (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0),
    (∀ η : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0, (mapBundle 𝒜 h).formsFree le_rfl 0 η = f (srcB 𝒜 h Φ m (kPV q.1) (varN M χ x₀ m q.1 q.2)) → (pairSystem (h := h) 𝒯).FormReads (B := mapBundle 𝒜 h.free) (m := 0) j S η z) →
      (pairSystem (h := h) 𝒯).FormReads (B := mapBundle 𝒜 h.free) (m := m) j S (((mapBundle 𝒜 h).formsFree le_rfl m).symm (filM Φ f m (kPV q.1) (varN M χ x₀ m q.1 q.2))) z) ?_
  filter_upwards [(tendsto_varN M hχ x₀ m).eventually h1, (tendsto_varN M hχ x₀ m).eventually h2] with q hq1 hq2
  refine ⟨hq1, fun j S z hz hk g hg b y hy => ?_⟩
  refine Eq.trans ?_ (hz (((mapBundle 𝒜 h).formsFree le_rfl 0).symm (f (srcB 𝒜 h Φ m (kPV q.1) (varN M χ x₀ m q.1 q.2)))) (ContinuousLinearEquiv.apply_symm_apply _ _) hk g hg b y hy)
  have e1 : ∀ y, (mapBundle 𝒜 h.free).ev le_rfl m y (((mapBundle 𝒜 h).formsFree le_rfl m).symm (filM Φ f m (kPV q.1) (varN M χ x₀ m q.1 q.2))) =
      (mapBundle 𝒜 h.free).ev le_rfl 0 y (((mapBundle 𝒜 h).formsFree le_rfl 0).symm (f (srcB 𝒜 h Φ m (kPV q.1) (varN M χ x₀ m q.1 q.2)))) := fun y => by
    have a1 := (mapBundle 𝒜 h).formsFree_ev le_rfl m (((mapBundle 𝒜 h).formsFree le_rfl m).symm (filM Φ f m (kPV q.1) (varN M χ x₀ m q.1 q.2))) y
    have a2 := (mapBundle 𝒜 h).formsFree_ev le_rfl 0 (((mapBundle 𝒜 h).formsFree le_rfl 0).symm (f (srcB 𝒜 h Φ m (kPV q.1) (varN M χ x₀ m q.1 q.2)))) y
    rw [ContinuousLinearEquiv.apply_symm_apply] at a1 a2
    exact a1.symm.trans ((hq2 y).trans a2)
  exact congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => sgn b • (((pairSystem (h := h) 𝒯).𝒯 j).T b).L ((NodedSurface.sigma X.Y).polar (((pairSystem (h := h) 𝒯).𝓔 j).φ b) y) (T _)) (e1 _)

/-! ## 5. The estimate on the neck at a node -/

/-- The shears `Sh_{-ϑ}` of the forms do not change the reading on a neck with `ϑ_n = 0`. -/
theorem _root_.SFT.NeckSystem.ReadsOver.formShear {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ} {𝒮 : NeckSystem B A 𝒩 ι} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} {M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)}
    {C V' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Ct' : Set V'} {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] {e : V' →L[ℝ] ∀ n, V n}
    {b₀ : ↥Ct'} {σ : ℝ} {m : ℕ} {n : 𝒩} {f : ↥Ct' → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    {g : V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {r : ↥Ct' → C → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hR : 𝒮.ReadsOver M (e := e) b₀ σ m n f g r) {χ : 𝒩 → ℝ → ℝ} (hχ : ∀ n, IsNeckProfile (𝒮.𝒯 n).s₀ (χ n)) {θ : C → 𝒩 → ℝ} (hθ : ∀ c, θ c n = 0) :
    𝒮.ReadsOver M (e := e) b₀ σ m n (fun b x => 𝒮.formShear M χ (θ x.1) m (f b x)) g r := by
  obtain ⟨ε, hε, h1⟩ := hR
  refine ⟨ε, hε, h1.mono fun b h2 x hx hk u v hu hv => h2 x hx hk u v ?_ hv⟩
  rwa [𝒮.ρ'_formShear M hχ, hθ, pairShear_zero _ (hχ n).prof] at hu

variable {V : Pr X.B → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)] {Ct : ∀ j, Set (V j)}
  {L : ∀ j, V j → ScOperator (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))))}
  {ev : PV X →L[ℝ] ∀ j, V j} {hev : ∀ b ∈ pvQ X, ev b ∈ univ.pi Ct}

include hχ in
/-- **The estimate on the neck at the node `e`** for the filled section in the variables `(b, (c, x))`, on every level, for all large `σ`. `k₀` is the reading of the centre near the ends, and `α` the coordinate `a_e` of the parameters. -/
theorem neckEstimate_node {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂)
    (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p))
    (hM : ∀ j, Matched C j (𝒯 j)) (e : FloorNode X.B)
    {A : ℂ × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))} (hA : ContDiff ℝ ∞ A)
    (hread : ∀ p ∈ W ∩ kquad X 𝒜 h, ReadsPair C (.inr e) s₂ (f p) (fillLvl (nodeVarNeck hA 0) (nodeVarData hA 0) (nodeVarData hA 0) le_rfl (wtP X (.inr e)) (wtP_pos X (.inr e)) (wtP_mono X (.inr e)) X.hβ 0
        (p.1.2.1 e, (toRN (finrank ℝ E)).symm (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).1.2) (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2)))
    (hG : GluingFamily (𝒯 (.inr e)) (Ct (.inr e)) (L (.inr e))) {α : V (.inr e) → ℂ} (hα : ∀ b : PV X, α (ev b (.inr e)) = b.2.2 e)
    {k₀ : ∀ m, (pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))) m}
    (hg : IsNeckSection J (wtP_pos X (.inr e)) (wtP_mono X (.inr e)) le_rfl X.hβ (V (.inr e)) (Ct (.inr e)) (L (.inr e)) (Fin (finrank ℝ E) → ℝ) fun m a =>
      nodeSection hA (C.κ (nodeL e) (X.B.u (nodeL e))) le_rfl (wtP_pos X (.inr e)) (wtP_mono X (.inr e)) X.hβ m (k₀ m) (α a))
    {S₁ : ℝ} (hk₀ : ∀ m, NearAt S₁ ((pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))).toBase m (k₀ m))
      (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)).2)) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ m, (pairSystem (h := h) 𝒯).NeckEstimateOver M Ct L hev (pv₀ X) σ m (.inr e) (filN M χ x₀ Φ f m) := by
  obtain ⟨S₂, h20, h2⟩ := rd_ptN_node C M hχ x₀ hM hv e
  obtain ⟨S₃, h3⟩ := formReads_of_readsPair C hM (.inr e) s₂
  set S := max (max S₁ S₂) (max S₃ ((𝒯 (.inr e)).s₀ + 2)) with hS
  refine ⟨S, fun σ hσ m => ?_⟩
  have hz : ev (pv₀ X).1 = 0 := map_zero ev
  have hα0 : Tendsto (fun b : ↥(pvQ X) => α (ev b (.inr e))) (𝓝 (pv₀ X)) (𝓝 0) := by
    simp only [hα]
    exact (((continuous_apply e).comp continuous_subtype_val.snd.snd).tendsto (pv₀ X))
  refine (pairSystem (h := h) 𝒯).neckEstimateOver_of_readsOver M Ct L hev hG (b₀ := pv₀ X) rfl hg (contracts_nodVar C e m (pv₀ X)) (StrongAt.const _) ?_ (((pairSystem (h := h) 𝒯).readsOver_node (S := S) hA (C.κ (nodeL e) (X.B.u (nodeL e))) hα0
    (w := fun _ c => nodW C e m c) (h := fun _ c => nodH C e m c)
    (Z := fun b x => unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x))).2)
    ((le_max_right _ _).trans (le_max_right _ _)) (by linarith) (k₀ m) ?_).formShear hχ (θ := fun c => -thB c) fun c => neg_zero)
  · rw [nodW_zero, nodH_zero]; exact tendsto_const_nhds
  · obtain ⟨ε, hε, h4⟩ := exists_reads_filM C M hχ x₀ (Φ := Φ) hf hΦ m
    refine ⟨ε, hε, h4.mono fun b h5 x hx => ?_⟩
    obtain ⟨h6, h7⟩ := h5 x hx
    obtain ⟨h8, h9⟩ := h2 S ((le_max_right _ _).trans (le_max_left _ _)) m b x
    constructor
    · refine h7 (.inr e) S _ fun η hη => h3 S ((le_max_left _ _).trans (le_max_right _ _)) η _ ?_
      have h10 := hread _ h6
      rw [hη]
      have hp : ((α (ev b.1 (.inr e)), C.κ (nodeL e) (X.B.u (nodeL e)) + nodW C e m x.1) : ℂ × (Fin (finrank ℝ E) → ℝ)) =
          ((srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x)).1.2.1 e, (toRN (finrank ℝ E)).symm (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) (srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x))).1.2) :=
        Prod.ext (hα b.1) (by rw [nodW_eq, nodRd_fst, add_sub_cancel, h8])
      rw [← hp] at h10
      exact h10
    · have h11 := (hk₀ m).mono' (S' := S) ((le_max_left _ _).trans (le_max_left _ _))
      have h12 : (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)) = nodRd C e (0 : (mapBundle 𝒜 h).nodVal) := congrArg (C.T.rd (.inr e)) nodPt_zero.symm
      rw [h12] at h11
      exact h9.trans' (nearAt_sum h11 (toBase_nodH C e m x.1))

end SFT.Filler
