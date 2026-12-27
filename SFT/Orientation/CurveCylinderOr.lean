import SFT.Orientation.CylinderClause
import SFT.Orientation.LevelShear
import SFT.Orientation.FloorPull

/-!
# The orientation of a floor and of its curves and trivial cylinders

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

A floor of a building is divided into the part `true`, which contains the anchors, and the part `false`, which consists of trivial cylinders with one constraint point on each (`IsCylUnion`). By `near_curveCylinders` the operator of the floor, with variations and constraints and up to the shifts, is the direct sum of the operator of the part `true` and of an isomorphism.
Here the orientations are compared: the one of the floor is the one of the part `true`, times `1 ⊗ 1*`, times the Koszul sign which brings the punctures of the floor into the order (punctures of the part `true`, then the pairs (positive end, negative end) of the cylinders).

* `DomainVar.rot_restr`, `conjOr_varPair`: the complex structure of the variations on the parts.
* `conPair`, **`conjOr_conPair`**: the orientation of the constraints on the two parts.
* `con_pairS_eq`: the constraints of a pair, `(e₂, e₁ - L (ℓ₂, 0))`.
* **`glue_levelOr_curveCylinders`**: the statement for all splittings of the shifts, with levels in any space of finite dimension from which the levels of the floors can be read, and for all coordinates over the same variables.
* **`glue_floorLevelOr_curveCylinders`**: the statement for `near_curveCylinders`. No cylinder at all is allowed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} [Fintype W.Γ]

/-! ## 1. The variations -/

section Variations

variable (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  {Z : Set X.S} (p : ∀ i, (𝒰.surf i).S) (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y))

/-- **The complex structure of the variations on a part.** -/
theorem DomainVar.rot_restr (v : ∀ i, V' i) (i : Bool) : κ.symm (𝒱.rot (κ v)) i = (DomainVar.restr 𝒰 p 𝒱 κ hκ i).rot (v i) := by
  have : ∀ i, Nonempty (𝒰.surf i).S := fun i => ⟨p i⟩
  have : Nonempty X.S := ⟨𝒰.val true (p _)⟩
  let π := (𝒰.emb p i).pullH (X := X.conn) (X' := (𝒰.surf i).conn) (Z := Z) (Z' := 𝒰.val i ⁻¹' Z) fun _ h => h
  have h1 : ∀ v : ∀ i, V' i, (DomainVar.restr 𝒰 p 𝒱 κ hκ i).cls (v i) = π (𝒱.cls (κ v)) := fun v =>
    congrArg (General.H1.mk (𝒰.surf i).j (𝒰.val i ⁻¹' Z)) (Omega01.ext fun y w => congrArg (fun T : E2 →L[ℝ] E2 => T w) ((DomainVar.restr_val 𝒰 p 𝒱 κ hκ v i y).trans (𝒰.pull_val p _ i y).symm))
  refine (DomainVar.restr 𝒰 p 𝒱 κ hκ i).cls.injective ?_
  rw [h1, κ.apply_symm_apply, DomainVar.cls_rot, DomainVar.cls_rot, h1]
  exact map_smul π Complex.I (𝒱.cls (κ v))

/-- The variations on the two parts, as variations on the surface. -/
def varPair (κ : (∀ i, V' i) ≃L[ℝ] V) : (V' true × V' false) ≃L[ℝ] V := (boolE V').trans κ

/-- **The complex orientation of the variations** is the sum of those on the parts. -/
theorem conjOr_varPair : conjOr (varPair κ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (varPair κ)) (sumK (vcx (DomainVar.restr 𝒰 p 𝒱 κ hκ true).rot_rot) (vcx (DomainVar.restr 𝒰 p 𝒱 κ hκ false).rot_rot)) = vcx 𝒱.rot_rot := by
  rw [sumK_vcx]
  refine conjOr_vcx _ _ _ (fun v => κ.symm.injective (funext fun i => ?_)) _
  have h1 := DomainVar.rot_restr 𝒰 p 𝒱 κ hκ (boolE V' v) i
  refine Eq.trans ?_ h1.symm
  change κ.symm (κ _) i = _
  rw [κ.symm_apply_apply]
  cases i <;> rfl

end Variations

/-! ## 2. The constraints -/

section Constraints

variable (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {K : Type} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N)

attribute [local instance] Classical.propDecidable

/-- The families over the points on the two parts. -/
def conRestr (M : P → Type) [∀ p, NormedAddCommGroup (M p)] [∀ p, NormedSpace ℝ (M p)] : (∀ p, M p) →L[ℝ] ((∀ q : {p // 𝒦.pt p ∈ 𝒰.U true}, M q.1) × (∀ q : {p // 𝒦.pt p ∈ 𝒰.U false}, M q.1)) :=
  (ContinuousLinearMap.pi fun q => .proj q.1).prod (ContinuousLinearMap.pi fun q => .proj q.1)

theorem conRestr_bijective (M : P → Type) [∀ p, NormedAddCommGroup (M p)] [∀ p, NormedSpace ℝ (M p)] : Bijective (conRestr 𝒰 𝒦 M) := by
  constructor
  · intro v w e
    funext p
    obtain ⟨i, hi, -⟩ := 𝒰.cover (𝒦.pt p)
    cases i
    · exact congrFun (congrArg Prod.snd e) ⟨p, hi⟩
    · exact congrFun (congrArg Prod.fst e) ⟨p, hi⟩
  · rintro ⟨v, w⟩
    have hd : ∀ p, 𝒦.pt p ∈ 𝒰.U false → 𝒦.pt p ∉ 𝒰.U true := fun p h h' => Bool.noConfusion ((𝒰.cover (𝒦.pt p)).unique h h')
    refine ⟨fun p => if h : 𝒦.pt p ∈ 𝒰.U true then v ⟨p, h⟩ else if h : 𝒦.pt p ∈ 𝒰.U false then w ⟨p, h⟩ else 0, Prod.ext (funext fun q => dif_pos q.2) (funext fun q => ?_)⟩
    exact (dif_neg (hd _ q.2)).trans (dif_pos q.2)

/-- **The values of the constraints on the two parts.** -/
def conPair (M : P → Type) [∀ p, NormedAddCommGroup (M p)] [∀ p, NormedSpace ℝ (M p)] [∀ p, CompleteSpace (M p)] : ((∀ q : {p // 𝒦.pt p ∈ 𝒰.U true}, M q.1) × (∀ q : {p // 𝒦.pt p ∈ 𝒰.U false}, M q.1)) ≃L[ℝ] (∀ p, M p) :=
  (ContinuousLinearEquiv.ofBijective (conRestr 𝒰 𝒦 M) (LinearMap.ker_eq_bot.2 (conRestr_bijective 𝒰 𝒦 M).1) (LinearMap.range_eq_top.2 (conRestr_bijective 𝒰 𝒦 M).2)).symm

variable {𝒰} in
theorem conPair_eq_iff {M : P → Type} [∀ p, NormedAddCommGroup (M p)] [∀ p, NormedSpace ℝ (M p)] [∀ p, CompleteSpace (M p)] {v} {w : ∀ p, M p} : w = conPair 𝒰 𝒦 M v ↔ (∀ q : {p // 𝒦.pt p ∈ 𝒰.U true}, w q.1 = v.1 q) ∧ ∀ q : {p // 𝒦.pt p ∈ 𝒰.U false}, w q.1 = v.2 q := by
  rw [conPair, ContinuousLinearEquiv.eq_symm_apply]
  exact ⟨fun h => ⟨fun q => congrFun (congrArg Prod.fst h) q, fun q => congrFun (congrArg Prod.snd h) q⟩, fun h => Prod.ext (funext h.1) (funext h.2)⟩

theorem conPair_true {M : P → Type} [∀ p, NormedAddCommGroup (M p)] [∀ p, NormedSpace ℝ (M p)] [∀ p, CompleteSpace (M p)] (v) (q : {p // 𝒦.pt p ∈ 𝒰.U true}) : conPair 𝒰 𝒦 M v q.1 = v.1 q := ((conPair_eq_iff 𝒦).1 rfl).1 q
theorem conPair_false {M : P → Type} [∀ p, NormedAddCommGroup (M p)] [∀ p, NormedSpace ℝ (M p)] [∀ p, CompleteSpace (M p)] (v) (q : {p // 𝒦.pt p ∈ 𝒰.U false}) : conPair 𝒰 𝒦 M v q.1 = v.2 q := ((conPair_eq_iff 𝒦).1 rfl).2 q

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

include 𝒜 h in
/-- The derivative of the map of a part at a point of a constraint. -/
theorem PointCon.d_ptAt (i : Bool) (q : {p // 𝒦.pt p ∈ 𝒰.U i}) : (𝒰.surf i).d (ambMap Φ (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) (𝒦.ptAt 𝒰 i q) = X.d (ambMap Φ a u) (𝒦.pt q.1) := by
  have h1 : 𝒰.val i (𝒦.ptAt 𝒰 i q) = 𝒦.pt q.1 := 𝒦.val_ptAt i q
  have h2 : 𝒰.val i (𝒦.ptAt 𝒰 i q) ∉ W.pts := h1 ▸ 𝒦.off q.1
  exact (d_part (hU := 𝒰.closed i) (h := ambMap Φ a u) ((smooth_ambMap 𝒜 (h.smooth _ h2).1 (h.smooth _ h2).2).mdifferentiableAt (n := ∞) (by simp))).trans (congrArg (X.d (ambMap Φ a u)) h1)

variable [Fintype K] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (hΥ : ∀ k, ∀ x ∈ 𝓁.Υ k, x ∈ 𝒰.U true)

include 𝒜 h in
/-- The constraints of the part with the anchors are transversal. -/
theorem PointCon.isTransversal_onPart (ht : 𝒦.IsTransversal Φ a u) : (𝒦.onPart hΥ).IsTransversal Φ (fun y => a (𝒰.val true y)) fun y => u (𝒰.val true y) := 𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht true

/-- **The orientation of the values of the constraints** is the sum of those of the two parts. -/
theorem conjOr_conPair (ht : 𝒦.IsTransversal Φ a u) :
    conjOr (conPair 𝒰 𝒦 N) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (conPair 𝒰 𝒦 N)) (sumK ((𝒦.onPart hΥ).conOr (𝒦.isTransversal_onPart 𝒰 𝒜 h hΥ ht)) (ptNormalOr (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false))) = 𝒦.conOr ht := by
  rw [PointCon.conOr, ptNormalOr, ← conjOr_sumK, sumK_vcx, PointCon.conOr]
  let σ := conPair 𝒰 𝒦 fun _ : P => E2
  have hσ : ∀ v, σ ((tanRot (𝒦.onPart hΥ).pt).prodMap (tanRot (𝒦.ptAt 𝒰 false)) v) = tanRot 𝒦.pt (σ v) := fun v => by
    refine ((conPair_eq_iff 𝒦).2 ⟨fun q => ?_, fun q => ?_⟩).symm
    · change X.j.J (𝒦.pt q.1) (σ v q.1) = X.j.J (𝒰.val true (𝒦.ptAt 𝒰 true q)) (v.1 q)
      rw [conPair_true, 𝒦.val_ptAt true q]
    · change X.j.J (𝒦.pt q.1) (σ v q.1) = X.j.J (𝒰.val false (𝒦.ptAt 𝒰 false q)) (v.2 q)
      rw [conPair_false, 𝒦.val_ptAt false q]
  rw [← conjOr_vcx (prodJ_sq' (tanRot_sq (𝒦.onPart hΥ).pt) (tanRot_sq (𝒦.ptAt 𝒰 false))) (tanRot_sq 𝒦.pt) σ hσ (zK_equiv σ)]
  rw [conjOr_conjOr_congr _ _ (zK_equiv (σ.trans (𝒦.tanE ht))) (fun v => ?_) (fun _ => rfl), conjOr_conjOr_congr _ _ (zK_equiv (σ.trans (𝒦.tanE ht))) (fun _ => rfl) (fun _ => rfl)]
  refine ((conPair_eq_iff 𝒦).2 ⟨fun q => ?_, fun q => ?_⟩).symm
  · change 𝒦.L q.1 (X.d (ambMap Φ a u) (𝒦.pt q.1) (σ v q.1)) = 𝒦.L q.1 ((𝒰.surf true).d (ambMap Φ (fun y => a (𝒰.val true y)) fun y => u (𝒰.val true y)) (𝒦.ptAt 𝒰 true q) (v.1 q))
    rw [conPair_true, 𝒦.d_ptAt 𝒰 𝒜 h true q]
  · change 𝒦.L q.1 (X.d (ambMap Φ a u) (𝒦.pt q.1) (σ v q.1)) = 𝒦.L q.1 ((𝒰.surf false).d (ambMap Φ (fun y => a (𝒰.val false y)) fun y => u (𝒰.val false y)) (𝒦.ptAt 𝒰 false q) (v.2 q))
    rw [conPair_false, 𝒦.d_ptAt 𝒰 𝒜 h false q]

end Constraints

/-! ## 3. The orientation -/

section Pair

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m)
  (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] [DecidableEq W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  {Z : Set X.S} (p : ∀ i, (𝒰.surf i).S) (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (hW : W.pts ⊆ Z)
  {K : Type} [Fintype K] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N) (hΥ : ∀ k, ∀ x ∈ 𝓁.Υ k, x ∈ 𝒰.U true)

attribute [local instance] Classical.propDecidable

/-- `w ↦ - L_p (w_{i (z_p)}, 0)` at the points on the part `false`, `0` at the other points. -/
def conShift : (K → ℝ) →L[ℝ] (∀ p, N p) := ContinuousLinearMap.pi fun p => if 𝒦.pt p ∈ 𝒰.U false then -(𝒦.L p ∘L .inl ℝ ℝ (ι → ℝ) ∘L .proj (𝓁.fl (𝒦.pt p))) else 0

theorem conShift_true (w : K → ℝ) (q : {p // 𝒦.pt p ∈ 𝒰.U true}) : conShift 𝒰 𝒦 w q.1 = 0 := by
  change (if 𝒦.pt q.1 ∈ 𝒰.U false then -(𝒦.L q.1 ∘L .inl ℝ ℝ (ι → ℝ) ∘L .proj (𝓁.fl (𝒦.pt q.1))) else 0 : (K → ℝ) →L[ℝ] N q.1) w = 0
  rw [if_neg fun h' => Bool.noConfusion ((𝒰.cover (𝒦.pt q.1)).unique h' q.2)]; rfl

theorem conShift_false (w : K → ℝ) (q : {p // 𝒦.pt p ∈ 𝒰.U false}) : conShift 𝒰 𝒦 w q.1 = -𝒦.L q.1 (w (𝓁.fl (𝒦.pt q.1)), 0) := by
  change (if 𝒦.pt q.1 ∈ 𝒰.U false then -(𝒦.L q.1 ∘L .inl ℝ ℝ (ι → ℝ) ∘L .proj (𝓁.fl (𝒦.pt q.1))) else 0 : (K → ℝ) →L[ℝ] N q.1) w = _
  rw [if_pos q.2]; rfl

/-- **The constraints of a pair**: at the points on the part `false` they are relative to the levels of the part `true`. -/
theorem con_pairS_eq (ho : HasOrbitEnds W J a u) (w) : 𝒦.conV 𝒜 h D₀ hℓ m V (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w) =
    conPair 𝒰 𝒦 N ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true) w.1, cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦 w.2) +
      conShift 𝒰 𝒦 ((𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ w.1.2) := by
  refine sub_eq_iff_eq_add.1 ((conPair_eq_iff 𝒦).2 ⟨fun q => ?_, fun q => ?_⟩)
  · rw [Pi.sub_apply, conShift_true, sub_zero]
    exact con_pairS_true 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 hΥ w q
  · rw [Pi.sub_apply, conShift_false, sub_neg_eq_add]
    have e1 := pairS_apply 𝒜 h ho D₀ hℓ m 𝒰 κ w false (𝒦.ptAt_off false q)
    rw [𝒦.val_ptAt false q] at e1
    refine (congrArg (· + _) ((𝒦.con_apply _ _).trans (congrArg (𝒦.L q.1) (congrArg₂ (· - ·) e1 (congrArg (fun r : ℝ => (r, (0 : ι → ℝ))) (lev_pairS_true 𝒜 h ho D₀ hℓ m 𝒰 κ hΥ w (𝓁.fl (𝒦.pt q.1)))))))).trans ?_
    rw [map_sub]
    exact sub_add_cancel _ _

variable {X₀ X₂ X₁ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  {lA : List (𝒰.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) {pp nn : {p // 𝒦.pt p ∈ 𝒰.U false} → (𝒰.sys false).Γ} {lC : List {p // 𝒦.pt p ∈ 𝒰.U false}} {l₀ : List W.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀)
  (hp : (lA.map (Partition.IsSplit.pt 𝒰 true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝒰 false)).Perm l₀)

include hl hp in
theorem nodup_pairList_of_perm : (pairList pp nn lC).Nodup := List.Nodup.of_map _ (List.nodup_append.1 (hp.nodup_iff.2 hl)).2.1

include hl' hp in
theorem mem_pairList_of_perm (x : (𝒰.sys false).Γ) : x ∈ pairList pp nn lC := by
  have h1 := hp.mem_iff.2 (hl' (Partition.IsSplit.pt 𝒰 false x))
  rw [List.mem_append, List.mem_map, List.mem_map] at h1
  rcases h1 with ⟨y, -, e⟩ | ⟨y, hy, e⟩
  · exact absurd e (Partition.IsSplit.pt_ne (𝒰 := 𝒰) (by simp) _ _)
  · exact Partition.IsSplit.pt_injective (𝒰 := 𝒰) false e ▸ hy

set_option maxHeartbeats 1000000 in
include hl hl' hp in
/-- **The orientation of a floor and of its two parts, for given splittings of the shifts.** The levels have values in any space `Λ` from which the levels of the floors can be read by `σ`, for example `ℝ` for one floor. `A` is any isomorphism over the same variables. -/
theorem glue_levelOr_curveCylinders [Subsingleton (V' false)] (ht : 𝒦.IsTransversal Φ a u) (hC : IsCylUnion (𝒰.orbits 𝒪 false) pp nn (𝒦.ptAt 𝒰 false)) (hn : lC.Nodup) (hm : ∀ q, q ∈ lC)
    {c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₀} {c₂ : ConstraintCut ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) X₂} {c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁}
    {Λ L₀ L₂ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [CompleteSpace L₀] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂]
    (s : ShiftSplit (c.op (varCol 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)) Λ L₀)
    (s₂ : ShiftSplit (c₂.op (varCol 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (pts_part 𝒰 hW true)) (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m)) Λ L₂)
    {lev : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] Λ} {lev₂ : (V' true × Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ) →L[ℝ] Λ}
    (hs : ∀ x, (s.toE x).1 = lev (c.incl x)) (hs₂ : ∀ x, (s₂.toE x).1 = lev₂ (c₂.incl x)) (hlev : ∀ w, lev (pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 κ w) = lev₂ w.1)
    (σ : Λ →L[ℝ] (K → ℝ)) (hσ : ∀ w, σ (lev₂ w) = (𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ w.2)
    {A : L₀ ≃L[ℝ] (L₂ × X₁)} {G : (mapBundle 𝒜 h).sp ℓ hℓ m ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h true)).sp ℓ hℓ m × (mapBundle 𝒜 (𝒰.restr_map h false)).sp ℓ hℓ m)}
    (hAi : ∀ y, c.incl (s.incl y) = pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 κ (c₂.incl (s₂.incl (A y).1), c₁.incl (A y).2)) (hG : ∀ f, G f = ((isSplit_map 𝒜 h 𝒰).formU hℓ m).symm f)
    (nA : Orientation.Near A G s.op (Orientation.prodOp s₂.op (c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m))))
    (τ : Or (zK Λ)) :
    ∃ hI : IsIso (c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m)),
      glue nA (levelOr s τ (floorOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW ht c (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')))) =
        sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝒰 false)))
          (sumRay (levelOr s₂ τ (floorOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.onPart hΥ) (pts_part 𝒰 hW true) (𝒦.isTransversal_onPart 𝒰 𝒜 h hΥ ht) c₂
            (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (mapOr 𝒜 (𝒰.restr_map h true) hℓ (hU.part true) hA hA')))) (unitOr hI)) := by
  have hq := nodup_pairList_of_perm 𝒰 𝒦 hl hp
  have hq' := mem_pairList_of_perm 𝒰 𝒦 hl' hp
  obtain ⟨hI, e1⟩ := exists_constrOr_eq_unitOr_cylConV 𝒜 h D₀ hℓ m 𝒰 𝒦 (hU.part false) ht hC hn hm rfl hq hq' (V' := V') (DomainVar.restr 𝒰 p 𝒱 κ hκ false).rot_rot
    (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) c₁
  refine ⟨hI, ?_⟩
  -- the operators, variations and constraints
  have eS := floorMapOp_pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰
  have hS := near_of_eq eS
  have he : ∀ w : (V' true × V' false) × (Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ),
      𝒦.conV 𝒜 h D₀ hℓ m V (varPair κ w.1, pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 w.2) = conPair 𝒰 𝒦 N ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true) (w.1.1, w.2.1), cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦 (w.1.2, w.2.2)) +
        (conShift 𝒰 𝒦 ∘L σ) (lev₂ (w.1.1, w.2.1)) := fun w =>
    (con_pairS_eq 𝒜 h D₀ hℓ m 𝒰 κ 𝒦 hΥ 𝒪.hasOrbitEnds ((w.1.1, w.2.1), (w.1.2, w.2.2))).trans (congrArg (_ + ·) (congrArg (conShift 𝒰 𝒦) (hσ (w.1.1, w.2.1)).symm))
  have hV : Even (finrank ℝ (V' false)) := by rw [finrank_zero_of_subsingleton]; exact Even.zero
  have hN := even_finrank_of_transversal (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false)
  have key := glue_levelOr_constrOr_pair s₂ s hs₂ hs hS (varPair κ) (conPair 𝒰 𝒦 N) (conShift 𝒰 𝒦 ∘L σ) he (fun w => hlev ((w.1.1, w.2.1), (w.1.2, w.2.2))) hAi hG nA hV hN
    (vcx (DomainVar.restr 𝒰 p 𝒱 κ hκ true).rot_rot) (vcx (DomainVar.restr 𝒰 p 𝒱 κ hκ false).rot_rot) ((𝒦.onPart hΥ).conOr (𝒦.isTransversal_onPart 𝒰 𝒜 h hΥ ht)) (ptNormalOr (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false)) τ
    (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (mapOr 𝒜 (𝒰.restr_map h true) hℓ (hU.part true) hA hA'))
    (floorConstOr 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (mapOr 𝒜 (𝒰.restr_map h false) hℓ (hU.part false) hq hq'))
  rw [conjOr_varPair 𝒰 p 𝒱 κ hκ, conjOr_conPair 𝒰 𝒦 𝒜 h hΥ ht, glue_eq_conjOr hS eS, floorConstOr_union (𝒪 := 𝒪) 𝒜 h D₀ hℓ m 𝒰, e1] at key
  -- the order of the punctures
  let l : ∀ i, List (𝒰.sys i).Γ := fun i => match i with
    | true => lA
    | false => pairList pp nn lC
  have n1 : ∀ i, (l i).Nodup := fun i => by cases i <;> assumption
  have n2 : ∀ i x, x ∈ l i := fun i => by cases i <;> assumption
  have k1 := mapOr_union_perm (𝒜 := 𝒜) (h := h) 𝒰 hℓ hU n1 n2 hp hl hl'
  rw [koszulExp_reverse _ hp (hp.nodup_iff.2 hl), Weyl.koszulExp_comm _ hp (hp.nodup_iff.2 hl)] at k1
  rw [k1, sgZ, floorConstOr_sgn, floorOr, constrOr_sgn, levelOr_sgn, glue_sgn, sgZ]
  exact congrArg (sgn _) key

include hl hl' hp in
/-- **The orientation of a floor and of its curves and trivial cylinders.** The part `true` contains the anchors; the part `false` consists of trivial cylinders with one constraint point on each (`IsCylUnion`), with exactly one of the constraint points on each, or is empty. In the coordinates of `near_curveCylinders` the orientation of the floor is the one of the part `true` times
`1 ⊗ 1*`, up to the Koszul sign for the order (punctures of the part `true`, pairs of the ends of the cylinders). -/
theorem glue_floorLevelOr_curveCylinders [DecidableEq K] [Subsingleton (V' false)] (ht : 𝒦.IsTransversal Φ a u) (hC : IsCylUnion (𝒰.orbits 𝒪 false) pp nn (𝒦.ptAt 𝒰 false)) (hn : lC.Nodup) (hm : ∀ q, q ∈ lC)
    (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₀) (c₂ : ConstraintCut ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) X₂) (c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) (τ : Or (zK (K → ℝ))) :
    ∃ hI : IsIso (c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m)),
      glue (near_curveCylinders 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ c c₂ c₁) (floorLevelOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW ht c τ (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl'))) =
        sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝒰 true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝒰 false)))
          (sumRay (floorLevelOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.onPart hΥ) (pts_part 𝒰 hW true) (𝒦.isTransversal_onPart 𝒰 𝒜 h hΥ ht) c₂ τ
            (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (mapOr 𝒜 (𝒰.restr_map h true) hℓ (hU.part true) hA hA'))) (unitOr hI)) := by
  let s := floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c
  let s₂ := floorSplit 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.onPart hΥ) (pts_part 𝒰 hW true) c₂
  have i1 : ∀ y, s.incl y = (y : X₀) := fun y => (congrArg (· + (y : X₀)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ hℓ m 𝓁)))).trans (zero_add _)
  have i2 : ∀ y, s₂.incl y = (y : X₂) := fun y => (congrArg (· + (y : X₂)) (map_zero (cutShift c₂ (floorShiftMap 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (𝓁.onPart hΥ))))).trans (zero_add _)
  refine glue_levelOr_curveCylinders 𝒜 h D₀ hℓ m hU 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ hA hA' hl hl' hp ht hC hn hm s s₂ (lev := 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L .snd ℝ _ _)
    (lev₂ := (𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ ∘L .snd ℝ _ _) (fun _ => rfl) (fun _ => rfl)
    (fun w => funext fun k => lev_pairS_true 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 κ hΥ w k) (.id ℝ _) (fun _ => rfl) (fun y => ?_) (fun _ => rfl) (near_curveCylinders 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ c c₂ c₁) τ
  rw [i1, i2]
  exact ((jointPair_floor 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ).incl_iso c c₂ c₁ y).symm

end Pair

end SFT
