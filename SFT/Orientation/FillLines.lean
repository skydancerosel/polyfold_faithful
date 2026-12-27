import SFT.Orientation.FillPairs
import SFT.Filler.SectionFredholmCR
import SFT.Orbit.StraightenSwap

/-!
# The retraction with fixed parameters along the lines with constant parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

Let `p` be a point of the model, and `v` a direction such that the parameters `(r, a, v)`, the asymptotic constants and the values at the nodes of `p + v` are those of `p` (`SameP`). On the line `p + t v` the splicing projections do not
change, and they are linear; so `kfix (p + t v) - p` is linear in `t`.

* `SameP`, `SameP.line`: the points with equal parameters.
* **`kfix_line`**: `kfix (p + t v) = p + t (kfix (p + v) - p)`.
* `unE_line`: the pairs of maps are linear in `t` up to pairs which are zero for `s ≥ s₁`.
* **`sameP_of_deriv`**: if the derivative of `t ↦ kfix (p + t v)` is zero at `t = 0`, and `(r, a, v)` do not change, then `p + v` has the parameters of `p`.
* **`exists_line`**: for smooth pairs of maps `k_j` with `π_j k_j = 0` there is a smooth direction `v` with `kfix (p + v) = p` and the pairs of maps of `p + v` are those of `p` plus `k_j`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

/-- **An affine function which is constant on the fibres of `κ`** does not change in a direction `v` in which the derivative of `κ` at the fixed point `p` is zero. -/
theorem eq_of_affine {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {w : E → V} {κ : E → E} {p v : E} (hc : ContinuousAt w p) (ha : ∀ (q : E) (t : ℝ), w (p + t • q) - w p = t • (w (p + q) - w p))
    (hk : ∀ q, w (κ q) = w q) (hD : Tendsto (fun t : ℝ => t⁻¹ • (κ (p + t • v) - p)) (𝓝[>] 0) (𝓝 0)) : w (p + v) = w p := by
  have h1 : Tendsto (fun t : ℝ => w (p + t⁻¹ • (κ (p + t • v) - p)) - w p) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => p + t⁻¹ • (κ (p + t • v) - p)) (𝓝[>] 0) (𝓝 p) := by simpa using tendsto_const_nhds.add hD
    simpa using (hc.tendsto.comp h2).sub_const (w p)
  have h2 : Tendsto (fun t : ℝ => w (p + t⁻¹ • (κ (p + t • v) - p)) - w p) (𝓝[>] 0) (𝓝 (w (p + v) - w p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0 : t ≠ 0 := ne_of_gt ht
    have h3 := ha (t⁻¹ • (κ (p + t • v) - p)) t
    rw [smul_smul, mul_inv_cancel₀ h0, one_smul, add_sub_cancel, hk, ha v t] at h3
    exact smul_right_injective _ h0 h3
  exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. The readings on a line -/

/-- The section of a point. -/
abbrev secO (p : (KSrc X 𝒜 h) 0) : (SecSp 𝒜 h) 0 := kerIncl X 𝒜 h 0 p.1.2.2

lemma secO_line (p v : (KSrc X 𝒜 h) 0) (t : ℝ) : secO (p + t • v) = secO p + t • secO v :=
  (map_add (kerIncl X 𝒜 h 0) p.1.2.2 (t • v.1.2.2)).trans (congrArg (_ + ·) (map_smul (kerIncl X 𝒜 h 0) t v.1.2.2))

lemma val_line (ξ w : (SecSp 𝒜 h) 0) (t : ℝ) (y : (NodedSurface.sigma X.Y).S) : SecSp.val (ξ + t • w) y = SecSp.val ξ y + t • SecSp.val w y :=
  (map_add (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y) (SecSp.sect ξ) (t • SecSp.sect w)).trans (congrArg (_ + ·) (map_smul (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y) t (SecSp.sect w)))

/-- The change of the field is linear in `t`, if the parameters do not change. -/
lemma tot_line {ξ w : (SecSp 𝒜 h) 0} (hw : SecSp.par w = 0) (t : ℝ) (y : (NodedSurface.sigma X.Y).S) : SecSp.tot C.D (ξ + t • w) y = SecSp.tot C.D ξ y + t • SecSp.val w y := by
  have h1 : SecSp.par (ξ + t • w) = SecSp.par ξ := (congrArg (fun m : NPar X.B => SecSp.par ξ + t • m) hw).trans (by rw [smul_zero, add_zero])
  rw [SecSp.tot, SecSp.tot, h1, val_line, add_assoc]

lemma tot_line_node {ξ w : (SecSp 𝒜 h) 0} (t : ℝ) (e : FloorNode X.B) (b : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    SecSp.tot C.D (ξ + t • w) (pairPol X (.inr e) b z) = SecSp.tot C.D ξ (pairPol X (.inr e) b z) + t • SecSp.val w (pairPol X (.inr e) b z) := by
  rw [SecSp.tot, SecSp.tot, fld_node e b _ (polar_mem_disc _ hz), fld_node e b _ (polar_mem_disc _ hz), zero_add, zero_add, val_line]

/-- **The change of the readings is linear in `t`** for `s ≥ s₁`. -/
lemma hlf_line {ξ w : (SecSp 𝒜 h) 0} (j : Pr X.B) (b : Bool) {z : ℝ × ℝ} (hz : C.T.s₁ ≤ z.1) (hw : ∀ t : ℝ, SecSp.tot C.D (ξ + t • w) (pairPol X j b z) = SecSp.tot C.D ξ (pairPol X j b z) + t • SecSp.val w (pairPol X j b z)) (t : ℝ) :
    hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j (ξ + t • w)) z - hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j ξ) z =
      t • (hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j (ξ + w)) z - hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j ξ) z) := by
  have h1 := hw 1
  rw [one_smul, one_smul] at h1
  rw [C.T.hlf_rd j b _ z hz, C.T.hlf_rd j b _ z hz, C.T.hlf_rd j b _ z hz]
  change kn _ _ j (pairPol X j b z) (SecSp.tot C.D (ξ + t • w) (pairPol X j b z)) - kn _ _ j (pairPol X j b z) (SecSp.tot C.D ξ (pairPol X j b z)) = t • (kn _ _ j (pairPol X j b z) (SecSp.tot C.D (ξ + w) (pairPol X j b z)) - kn _ _ j (pairPol X j b z) (SecSp.tot C.D ξ (pairPol X j b z)))
  rw [hw t, h1]
  refine Prod.ext ?_ ?_
  · simp only [kn, Prod.fst_sub, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
  · simp only [kn, Prod.snd_sub, Prod.smul_snd, Prod.snd_add, map_add, map_smul]
    module

/-! ## 2. The values at the nodes -/

/-- The value at the node is the limit of the reading. -/
lemma tendsto_node (e : FloorNode X.B) (x : El C.Λ (toRN (finrank ℝ E)) (.inr e)) : Tendsto (fun s : ℝ => hlf C.Λ (toRN (finrank ℝ E)) (.inr e) false x (s, 0)) atTop (𝓝 x.1) := by
  have h1 : Tendsto (fun s : ℝ => valP x.2 (upP (s, 0))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨S, hS⟩ := exists_small_valP (δ.wt_pos none) x.2 hε
    filter_upwards [eventually_ge_atTop (max S 0)] with s hs
    rw [dist_zero_right]
    refine hS.self_of_nhds _ ?_
    change S ≤ |max s 0|
    exact (le_max_left S 0).trans (hs.trans ((le_max_left s 0).trans (le_abs_self _)))
  have h2 : Tendsto (fun s : ℝ => x.1 + valP x.2 (upP (s, 0))) atTop (𝓝 (x.1 + 0)) := tendsto_const_nhds.add h1
  rw [add_zero] at h2
  exact h2

variable (C) in
/-- The value of the reading at the node. -/
def ndVal (e : FloorNode X.B) (ξ : (SecSp 𝒜 h) 0) : Tgt (finrank ℝ E) := (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).1

lemma ndVal_line (e : FloorNode X.B) (ξ w : (SecSp 𝒜 h) 0) (t : ℝ) : ndVal C e (ξ + t • w) - ndVal C e ξ = t • (ndVal C e (ξ + w) - ndVal C e ξ) := by
  have h1 := (tendsto_node e (C.T.rd (.inr e) (ξ + t • w))).sub (tendsto_node e (C.T.rd (.inr e) ξ))
  have h2 := ((tendsto_node e (C.T.rd (.inr e) (ξ + w))).sub (tendsto_node e (C.T.rd (.inr e) ξ))).const_smul t
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_ge_atTop C.T.s₁] with s hs
  exact hlf_line (.inr e) false hs (fun t => tot_line_node t e false (C.T.nonneg (p := (s, 0)) hs)) t

lemma ndVal_md (e : FloorNode X.B) (x : ∀ j, El C.Λ (toRN (finrank ℝ E)) j) (ξ : (SecSp 𝒜 h) 0) : ndVal C e (C.T.md x ξ) = (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from x (.inr e)).1 := by
  refine tendsto_nhds_unique ((tendsto_node e _).congr' ?_) (tendsto_node e (x (.inr e)))
  filter_upwards [eventually_ge_atTop C.T.s₁] with s hs
  exact C.T.hlf_md _ _ (.inr e) false (p := (s, 0)) hs

lemma continuous_ndVal (e : FloorNode X.B) : Continuous (ndVal C e) := by
  have h3 : Continuous (C.T.rd (.inr e)) := continuousOn_univ.1 ((C.T.smooth_rd (.inr e)) 0).continuousOn_base
  exact continuous_fst.comp h3

/-! ## 3. Points with equal parameters -/

variable (C) in
/-- **Equality of all parameters**: `(r, a, v)`, the asymptotic constants, and the values at the nodes. -/
structure SameP (q p : (KSrc X 𝒜 h) 0) : Prop where
  r : q.1.1 = p.1.1
  a : q.1.2.1 = p.1.2.1
  v : q.2 = p.2
  par : SecSp.par (secO q) = SecSp.par (secO p)
  node : ∀ e, ndVal C e (secO q) = ndVal C e (secO p)

lemma sameE_of {ξ ξ' : (SecSp 𝒜 h) 0} (h1 : SecSp.par ξ = SecSp.par ξ') (h2 : ∀ e, ndVal C e ξ = ndVal C e ξ') : ∀ j, SameE C j (C.T.rd j ξ) (C.T.rd j ξ')
  | .inl z => (C.T.rd_par z ξ).trans ((congrFun (congrArg Prod.fst h1) z).trans (C.T.rd_par z ξ').symm)
  | .inr e => h2 e

lemma SameP.sameE {q p : (KSrc X 𝒜 h) 0} (hs : SameP C q p) (j : Pr X.B) : SameE C j (readK C j q) (readK C j p) := sameE_of hs.par hs.node j

lemma par_line (ξ w : (SecSp 𝒜 h) 0) (t : ℝ) : SecSp.par (ξ + t • w) - SecSp.par ξ = t • (SecSp.par (ξ + w) - SecSp.par ξ) := by
  have h1 : SecSp.par (ξ + t • w) = SecSp.par ξ + t • SecSp.par w := rfl
  have h2 : SecSp.par (ξ + w) = SecSp.par ξ + SecSp.par w := rfl
  rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left]

lemma SameP.par_zero {p v : (KSrc X 𝒜 h) 0} (hs : SameP C (p + v) p) : SecSp.par (secO v) = 0 := by
  have h1 := hs.par
  have h2 := secO_line p v 1
  rw [one_smul, one_smul] at h2
  rw [h2] at h1
  exact add_eq_left.1 (show SecSp.par (secO p) + SecSp.par (secO v) = SecSp.par (secO p) from h1)

/-- The parameters are constant on the line. -/
lemma SameP.line {p v : (KSrc X 𝒜 h) 0} (hs : SameP C (p + v) p) (t : ℝ) : SameP C (p + t • v) p := by
  have h1 : v.1.1 = 0 := add_eq_left.1 (show p.1.1 + v.1.1 = p.1.1 from hs.r)
  have h2 : v.1.2.1 = 0 := add_eq_left.1 (show p.1.2.1 + v.1.2.1 = p.1.2.1 from hs.a)
  have h3 : v.2 = 0 := add_eq_left.1 (show p.2 + v.2 = p.2 from hs.v)
  have h4 := secO_line p v 1
  rw [one_smul, one_smul] at h4
  refine ⟨?_, ?_, ?_, ?_, fun e => ?_⟩
  · change p.1.1 + t • v.1.1 = p.1.1; rw [h1, smul_zero, add_zero]
  · change p.1.2.1 + t • v.1.2.1 = p.1.2.1; rw [h2, smul_zero, add_zero]
  · change p.2 + t • v.2 = p.2; rw [h3, smul_zero, add_zero]
  · rw [secO_line, ← sub_eq_zero, par_line, ← h4, hs.par, sub_self, smul_zero]
  · rw [secO_line, ← sub_eq_zero, ndVal_line, ← h4, hs.node, sub_self, smul_zero]

/-- The retraction does not change the parameters. -/
lemma sameP_kfix (q : (KSrc X 𝒜 h) 0) : SameP C (kfix C q) q := by
  have e : secO (kfix C q) = C.T.md (fun j => pjE C q.1.1 q.1.2.1 j (C.T.rd j (secO q))) (secO q) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C q)
  refine ⟨rfl, rfl, rfl, ?_, fun e' => ?_⟩
  · rw [e, C.T.par_md]
    exact Prod.ext (funext fun z => C.T.rd_par z _) rfl
  · rw [e, ndVal_md]; rfl

/-- **The parameters do not change in the kernel of the linearization.** -/
theorem sameP_of_deriv {p v : (KSrc X 𝒜 h) 0} (h1 : v.1.1 = 0) (h2 : v.1.2.1 = 0) (h3 : v.2 = 0) (hD : Tendsto (fun t : ℝ => t⁻¹ • (kfix C (p + t • v) - p)) (𝓝[>] 0) (𝓝 0)) : SameP C (p + v) p := by
  have hs : ∀ q t, secO (p + t • q) = secO p + t • secO q := secO_line p
  have hs1 : ∀ q, secO (p + q) = secO p + secO q := fun q => by have := hs q 1; rwa [one_smul, one_smul] at this
  have hc : Continuous (secO (X := X) (𝒜 := 𝒜) (h := h)) := (kerIncl X 𝒜 h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  refine ⟨?_, ?_, ?_, ?_, fun e => ?_⟩
  · change p.1.1 + v.1.1 = _; rw [h1, add_zero]
  · change p.1.2.1 + v.1.2.1 = _; rw [h2, add_zero]
  · change p.2 + v.2 = _; rw [h3, add_zero]
  · exact eq_of_affine (w := fun q => SecSp.par (secO q)) (continuous_fst.comp hc).continuousAt (fun q t => by simp only [hs, hs1]; exact par_line _ _ t) (fun q => (sameP_kfix q).par) hD
  · exact eq_of_affine (w := fun q => ndVal C e (secO q)) ((continuous_ndVal e).comp hc).continuousAt (fun q t => by simp only [hs, hs1]; exact ndVal_line e _ _ t) (fun q => (sameP_kfix q).node e) hD

/-! ## 4. The retraction on the line -/

variable {𝒵 : ∀ z, IfaceChart C z} {𝒩 : ∀ e, NodeChart C e} {p v : (KSrc X 𝒜 h) 0}

lemma sdE_smul (j : Pr X.B) (b : Bool) (t : ℝ) (k : (pairX X j) 0) (z : ℝ × ℝ) : sdE X j b (t • k) z = t • sdE X j b k z := by
  unfold sdE
  rw [map_smul]
  cases b
  · exact valP_smul_sc _ _ _
  · exact valN_smul_sc _ _ _

/-- **The pairs of maps on the line** are linear in `t`, up to a pair which is zero for `s ≥ s₁`. -/
theorem unE_line (O : ∀ j, PairOps 𝒵 𝒩 p j) (hs : SameP C (p + v) p) (j : Pr X.B) (t : ℝ) :
    (O j).π (unE C j (readK C j (p + t • v)) - unE C j (readK C j p) - t • (unE C j (readK C j (p + v)) - unE C j (readK C j p))) = unE C j (readK C j (p + t • v)) - unE C j (readK C j p) - t • (unE C j (readK C j (p + v)) - unE C j (readK C j p)) := by
  refine (O j).loc _ fun b z hz => ?_
  have h4 := secO_line p v 1
  rw [one_smul, one_smul] at h4
  rw [sdE_sub, sdE_smul, ← hlf_sub ((hs.line t).sameE j), ← hlf_sub (hs.sameE j), sub_eq_zero]
  have h5 := hlf_line (C := C) (ξ := secO p) (w := secO v) j b hz (fun t => tot_line hs.par_zero t _) t
  rw [← secO_line, ← h4] at h5
  exact h5

/-- A point of the model is fixed by the projections. -/
lemma PairOps.π_core {j : Pr X.B} (O : PairOps 𝒵 𝒩 p j) (hp : p ∈ C.kcore) : O.π (unE C j (readK C j p)) = unE C j (readK C j p) := by
  rw [← O.pjE_eq _ sameE_refl, (pjE_eq_self_iff C).2 (hp.2 j)]

/-- The part `(1 - π) k` of the pair of maps is linear in `t`. -/
lemma unE_line' (O : ∀ j, PairOps 𝒵 𝒩 p j) (hp : p ∈ C.kcore) (hs : SameP C (p + v) p) (j : Pr X.B) (t : ℝ) :
    (O j).π (unE C j (readK C j (p + t • v))) - unE C j (readK C j (p + t • v)) = t • ((O j).π (unE C j (readK C j (p + v))) - unE C j (readK C j (p + v))) := by
  have h1 := unE_line O hs j t
  simp only [map_sub, map_smul, (O j).π_core hp] at h1
  rw [← sub_eq_zero] at h1 ⊢
  rw [← h1]
  module

/-- The filler is linear in `t`. -/
lemma F_line (O : ∀ j, PairOps 𝒵 𝒩 p j) (hp : p ∈ C.kcore) (hs : SameP C (p + v) p) (j : Pr X.B) (t : ℝ) : (O j).F (unE C j (readK C j (p + t • v))) = t • (O j).F (unE C j (readK C j (p + v))) := by
  have h1 := congrArg (O j).F (unE_line' O hp hs j t)
  rw [map_sub, map_smul, map_sub, (O j).F_π, (O j).F_π, zero_sub, zero_sub, smul_neg] at h1
  exact neg_injective h1

/-- The section of `kfix q` at a point of a disc. -/
lemma tot_kfix_disc (O : ∀ j, PairOps 𝒵 𝒩 p j) {q : (KSrc X 𝒜 h) 0} (hq : SameP C q p) (j : Pr X.B) (b : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.1) (hy : pairPol X j b z ∉ X.B.punct) :
    SecSp.tot C.D (secO (kfix C q)) (pairPol X j b z) = SecSp.tot C.D (secO q) (pairPol X j b z) +
      Real.smoothTransition z.1 • kL C.Λ (toRN (finrank ℝ E)) 𝒜 j (pairPol X j b z) (sdE X j b ((O j).π (unE C j (readK C j q)) - unE C j (readK C j q)) z) := by
  have e : secO (kfix C q) = C.T.md (fun j => pjE C q.1.1 q.1.2.1 j (C.T.rd j (secO q))) (secO q) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C q)
  rw [e]
  refine (C.T.tot_md _ _ j b z hz hy).trans ?_
  rw [hlf_sub (sameE_pjE _ _) b z, hq.r, hq.a, (O j).pjE_eq _ (hq.sameE j)]

lemma tot_kfix_out (q : (KSrc X 𝒜 h) 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) (hd : ∀ q, y ∉ X.𝓕.𝔅.disc (pairPt (B := X.B) q)) : SecSp.tot C.D (secO (kfix C q)) y = SecSp.tot C.D (secO q) y := by
  have e : secO (kfix C q) = C.T.md (fun j => pjE C q.1.1 q.1.2.1 j (C.T.rd j (secO q))) (secO q) := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kfix C q)
  rw [e]; exact C.T.tot_md_off _ _ y hy hd

/-- Two points with the same parameters are equal if the fields are equal. -/
lemma eq_of_tot {q q' : (KSrc X 𝒜 h) 0} (hs : SameP C q q') (h1 : ∀ y ∉ X.B.punct, (∀ q, y ∉ X.𝓕.𝔅.disc (pairPt (B := X.B) q)) → SecSp.tot C.D (secO q) y = SecSp.tot C.D (secO q') y)
    (h2 : ∀ j b (z : ℝ × ℝ), 0 ≤ z.1 → pairPol X j b z ∉ X.B.punct → SecSp.tot C.D (secO q) (pairPol X j b z) = SecSp.tot C.D (secO q') (pairPol X j b z)) : q = q' := by
  have h3 : secO q = secO q' := by
    refine SecSp.ext_tot (D := C.D) hs.par fun y hy => ?_
    have hy' : y ∉ X.B.punct := fun h => hy (Or.inl h)
    by_cases h4 : ∃ q, y ∈ X.𝓕.𝔅.disc (pairPt (B := X.B) q)
    · obtain ⟨⟨j, b⟩, h4⟩ := h4
      rcases disc_cases X.𝓕.𝔅 h4 with rfl | ⟨z, hz, rfl⟩
      · exact absurd (pairPt_mem (j, b)) hy
      · exact h2 j b z hz hy'
    · exact h1 y hy' fun q hq => h4 ⟨q, hq⟩
  have h4 : q.1.2.2 = q'.1.2.2 := by rw [← kerProj_incl q.1.2.2, ← kerProj_incl q'.1.2.2]; exact congrArg _ h3
  exact Prod.ext (Prod.ext hs.r (Prod.ext hs.a h4)) hs.v

/-- **The retraction is linear on the line.** -/
theorem kfix_line (O : ∀ j, PairOps 𝒵 𝒩 p j) (hp : p ∈ C.kcore) (hs : SameP C (p + v) p) (t : ℝ) : kfix C (p + t • v) = p + t • (kfix C (p + v) - p) := by
  have e1 : ∀ t : ℝ, secO (p + t • v) = secO p + t • secO v := secO_line p v
  have e1' : secO (p + v) = secO p + secO v := by have := e1 1; rwa [one_smul, one_smul] at this
  have hsk : SameP C (p + (kfix C (p + v) - p)) p := by
    rw [add_sub_cancel]
    have h1 := sameP_kfix (C := C) (p + v)
    exact ⟨h1.r.trans hs.r, h1.a.trans hs.a, h1.v.trans hs.v, h1.par.trans hs.par, fun e => (h1.node e).trans (hs.node e)⟩
  have hr := hsk.line t
  have hl : SameP C (kfix C (p + t • v)) p := by
    have h1 := sameP_kfix (C := C) (p + t • v)
    have h2 := hs.line t
    exact ⟨h1.r.trans h2.r, h1.a.trans h2.a, h1.v.trans h2.v, h1.par.trans h2.par, fun e => (h1.node e).trans (h2.node e)⟩
  -- the field on the line through `kfix (p + v)`
  have key : ∀ y, SecSp.tot C.D (secO (p + t • (kfix C (p + v) - p))) y = SecSp.tot C.D (secO p) y + t • (SecSp.tot C.D (secO (kfix C (p + v))) y - SecSp.tot C.D (secO p) y) := fun y => by
    have h1 := tot_line (C := C) (ξ := secO p) hsk.par_zero t y
    have h2 := tot_line (C := C) (ξ := secO p) hsk.par_zero 1 y
    rw [← secO_line, one_smul, add_sub_cancel, one_smul] at h2
    rw [← secO_line] at h1
    rw [h1, h2, add_sub_cancel_left]
  have key' : ∀ y, SecSp.tot C.D (secO (p + t • v)) y = SecSp.tot C.D (secO p) y + t • (SecSp.tot C.D (secO (p + v)) y - SecSp.tot C.D (secO p) y) := fun y => by
    have h1 := tot_line (C := C) (ξ := secO p) hs.par_zero t y
    have h2 := tot_line (C := C) (ξ := secO p) hs.par_zero 1 y
    rw [one_smul, one_smul, ← e1'] at h2
    rw [← e1] at h1
    rw [h1, h2, add_sub_cancel_left]
  refine eq_of_tot ⟨hl.r.trans hr.r.symm, hl.a.trans hr.a.symm, hl.v.trans hr.v.symm, hl.par.trans hr.par.symm, fun e => (hl.node e).trans (hr.node e).symm⟩ (fun y hy hd => ?_) fun j b z hz hy => ?_
  · rw [tot_kfix_out _ hy hd, key, key', tot_kfix_out _ hy hd]
  · rw [tot_kfix_disc O (hs.line t) j b hz hy, key, key', tot_kfix_disc O hs j b hz hy, unE_line' O hp hs, sdE_smul, kL_smul]
    simp only [smul_sub, smul_add, smul_smul, mul_comm t]
    abel

/-! ## 5. Directions with given pairs of maps -/

lemma smooth_md {x : ∀ j, El C.Λ (toRN (finrank ℝ E)) j} (hx : ∀ j, x j ∈ (elSc C.Λ (toRN (finrank ℝ E)) j).smooth) {ξ : (SecSp 𝒜 h) 0} (hξ : ξ ∈ (SecSp 𝒜 h).smooth) : C.T.md x ξ ∈ (SecSp 𝒜 h).smooth := by
  have hu := isScDomain_univ (ScBanach.const ℝ)
  have h1 := C.T.smooth_md hu (fun j => isScSmooth_const' hu (hx j)) (isScSmooth_const' hu hξ)
  exact (h1 0).mem_smooth (mem_univ _) (mem_smooth_const (0 : ℝ))

lemma smooth_putE {j : Pr X.B} {x : El C.Λ (toRN (finrank ℝ E)) j} {k : (pairX X j) 0} (hx : x ∈ (elSc C.Λ (toRN (finrank ℝ E)) j).smooth) (hk : k ∈ (pairX X j).smooth) :
    putE C j x (unE C j x + k) ∈ (elSc C.Λ (toRN (finrank ℝ E)) j).smooth := by
  rcases j with z | e
  · have h1 := op_mem_smooth (sndSc (ScBanach.const W4) (WeightedOrbit.sc (kOrb C.Λ (toRN (finrank ℝ E)) z))) hx
    exact mem_smooth_pair (mem_smooth_const _) (op_mem_smooth (swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) (Submodule.add_mem _ (op_mem_smooth (unswapSc (finrank ℝ E) _ _ _) h1) hk))
  · have h1 := op_mem_smooth (sndSc (ScBanach.const (ℝ × RN (finrank ℝ E))) (orbitSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _))) hx
    exact mem_smooth_pair (mem_smooth_const _) (op_mem_smooth (swapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) (Submodule.add_mem _ (op_mem_smooth (unswapSc (finrank ℝ E) _ _ _) h1) hk))

/-- **Directions with given pairs of maps.** -/
theorem exists_line (O : ∀ j, PairOps 𝒵 𝒩 p j) (hp : p ∈ C.kcore) (hps : p ∈ (KSrc X 𝒜 h).smooth) (k : ∀ j, (pairX X j) 0) (hk : ∀ j, k j ∈ (pairX X j).smooth) (hπ : ∀ j, (O j).π (k j) = 0) :
    ∃ v ∈ (KSrc X 𝒜 h).smooth, SameP C (p + v) p ∧ kfix C (p + v) = p ∧ ∀ j, (O j).F (unE C j (readK C j (p + v))) = (O j).F (k j) := by
  let x : ∀ j, El C.Λ (toRN (finrank ℝ E)) j := fun j => putE C j (C.T.rd j (secO p)) (unE C j (C.T.rd j (secO p)) + k j)
  let q : (KSrc X 𝒜 h) 0 := projK ((p.1.1, p.1.2.1, C.T.md x (secO p)), p.2)
  have hq : secO q = C.T.md x (secO p) := kerIncl_proj ((conMap_md C.T X.anchorsOff X.K _ _).trans (conMap_kerIncl _))
  have hx : ∀ j, SameE C j (x j) (C.T.rd j (secO p)) := fun j => sameE_putE _
  have hs : SameP C q p := by
    refine ⟨rfl, rfl, rfl, ?_, fun e => ?_⟩
    · rw [hq, C.T.par_md]
      exact Prod.ext (funext fun z => Eq.trans (α := W4) (hx (.inl z)) (C.T.rd_par z _)) rfl
    · rw [hq, ndVal_md]; exact hx (.inr e)
  -- the pairs of maps of `q`
  have hu : ∀ j, (O j).π (unE C j (readK C j q) - (unE C j (readK C j p) + k j)) = unE C j (readK C j q) - (unE C j (readK C j p) + k j) := fun j => (O j).loc _ fun b z hz => by
    have h1 : SameE C j (readK C j q) (x j) := (hs.sameE j).trans (hx j).symm
    have h2 := hlf_sub h1 b z
    have h3 : unE C j (x j) = unE C j (readK C j p) + k j := unE_putE _
    rw [h3] at h2
    rw [← h2, sub_eq_zero]
    change hlf _ _ j b (C.T.rd j (secO q)) z = _
    rw [hq]; exact C.T.hlf_md _ _ j b hz
  have hu' : ∀ j, (O j).π (unE C j (readK C j q)) - unE C j (readK C j q) = -k j := fun j => by
    have h1 := hu j
    simp only [map_sub, map_add, (O j).π_core hp, hπ j, add_zero] at h1
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]; abel
  refine ⟨q - p, ?_, ?_⟩
  · have h1 : secO p ∈ (SecSp 𝒜 h).smooth := op_mem_smooth (kerIncl X 𝒜 h) (op_mem_smooth (sndSc _ _) (op_mem_smooth (sndSc _ _) (op_mem_smooth (fstSc _ _) hps)))
    have h2 : ∀ j, C.T.rd j (secO p) ∈ (elSc C.Λ (toRN (finrank ℝ E)) j).smooth := fun j => ((C.T.smooth_rd j) 0).mem_smooth (mem_univ _) h1
    have h3 := op_mem_smooth (kerProj X 𝒜 h) (smooth_md (fun j => smooth_putE (h2 j) (hk j)) h1)
    exact Submodule.sub_mem _ (mem_smooth_pair (mem_smooth_pair (mem_smooth_const _) (mem_smooth_pair (mem_smooth_const _) h3)) (mem_smooth_const _)) hps
  · rw [add_sub_cancel]
    refine ⟨hs, ?_, fun j => ?_⟩
    · have h1 := sameP_kfix (C := C) q
      refine eq_of_tot ⟨h1.r.trans hs.r, h1.a.trans hs.a, h1.v.trans hs.v, h1.par.trans hs.par, fun e => (h1.node e).trans (hs.node e)⟩ (fun y hy hd => ?_) fun j b z hz hy => ?_
      · rw [tot_kfix_out _ hy hd, hq]; exact C.T.tot_md_off _ _ y hy hd
      · rw [tot_kfix_disc O hs j b hz hy, hu' j, hq]
        have h2 := C.T.tot_md x (secO p) j b z hz hy
        have h3 : unE C j (x j) = unE C j (readK C j p) + k j := unE_putE _
        rw [hlf_sub (hx j), h3, show unE C j (readK C j p) + k j - unE C j (C.T.rd j (secO p)) = k j from add_sub_cancel_left _ _] at h2
        rw [show SecSp.tot C.D (C.T.md x (secO p)) (pairPol X j b z) = _ from h2, ← neg_one_smul ℝ (k j), sdE_smul, kL_smul, neg_one_smul, smul_neg]
        exact add_neg_cancel_right _ _
    · have h1 := congrArg (O j).F (hu' j)
      rw [map_sub, (O j).F_π, zero_sub, map_neg] at h1
      exact neg_injective h1

end SFT.Filler
