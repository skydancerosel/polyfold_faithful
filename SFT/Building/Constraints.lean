import SFT.Building.MapSpaceShift
import SFT.Building.MapSuperposition
import SFT.Building.SliceChart

/-!
# The constraints at the additional marked points, and the retraction onto the maps which satisfy them

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4 and Definition 8.6. A building is made stable by
finitely many additional points `z ∈ Ξ` of two kinds.

* First kind: `H_z ⊂ Q` is a submanifold of codimension `2` near `u(z)`, and the constraint is `u(z) ∈ H_z`.
* Second kind, on trivial cylinders: `H_z ⊂ Q` has codimension `1`, `ā_z` is a real number, and the constraint is `u(z) ∈ H_z`,
  `a(z) - ℓ_i(ũ) = ā_z`, where `ℓ_i` is the average of the `ℝ`-component over the anchors on the floor of `z`.

Contents.

* `ConstraintType`: `H_z` with an adapted chart `ψ_z` of `ℝᴺ`, and `ā_z` for the second kind. `Constraints 𝔅 A ℛ`: the points, their types and
  cut-off functions `χ_z` with disjoint supports off the discs at punctures and nodes and off the anchors.
* `Constraints.Sat`: `ũ` satisfies the constraints; **`sat_iff`**: the geometric form, for maps with values in `ℝ × Q`.
* **`Constraints.kap`**: `κ(ũ) = (a - χ_z · (a(z) - ℓ_i(ũ) - ā_z), ψ_z⁻¹(ψ_z(u) - χ_z · sec pr ψ_z(u(z))))` near `z`, without the term in `a` for the
  first kind, and `κ(ũ) = ũ` elsewhere. `mapOf_kap`, `mapOf_kap_off`, `par_kap`, `angleOf_kap`.
* **`isScSmooth_kap`**, `isOpen_dom`: `κ` is sc-smooth on the open set `dom`; **`kap_spec`**: it is a retraction of `dom` onto the elements of `dom`
  which satisfy the constraints. **`anchorLevel_kap`**: `ℓ ∘ κ = ℓ`. **`kap_mem_range`**: `κ` preserves the maps with values in `ℝ × Q`.
* **`kap_comm`**: `κ` commutes with the action of the automorphisms.
* **`kap_comm_of_eqOn`**: `κ` commutes with every map `T` which on the supports of the `χ_z` and at the anchors is `ũ ↦ ũ` or `ũ ↦ (Id × ℛ) ∘ ũ`, and
  which elsewhere does not depend on the values of `ũ` on the supports. This is the form in which the retraction `τ` of the gluing at the punctures and
  nodes, and its composition with `Id × ℛ`, enter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. One constraint -/

section OneConstraint

variable {N : ℕ}

/-- **The type of a constraint**: the submanifold `H`, with an adapted chart, and the number `ā` for a constraint of the second kind. -/
structure ConstraintType (φ : Q → RN N) (ℛ : RN N → RN N) where
  d : ℕ
  H : Transversal E Q d
  C : SliceChart φ ℛ H
  lev : Option ℝ
  codim : d = if lev.isSome then 1 else 2

namespace ConstraintType

variable {φ : Q → RN N} {ℛ : RN N → RN N} (D : ConstraintType (E := E) φ ℛ)

/-- The deviation of the `ℝ`-component: `a - ℓ - ā` for the second kind, `0` for the first kind. -/
def dev (a l : ℝ) : ℝ := D.lev.elim 0 fun r => a - l - r

theorem contDiff_dev : ContDiff ℝ ∞ fun q : ℝ × ℝ => D.dev q.1 q.2 := by
  unfold dev
  cases D.lev with
  | none => exact contDiff_const
  | some r => exact (contDiff_fst.sub contDiff_snd).sub contDiff_const

/-- The change of the value `x`, where `w` is the value at the constraint point, `l` the level of the floor, `c` the value of the cut-off. -/
def corr (w : ℝ × RN N) (l c : ℝ) (x : ℝ × RN N) : ℝ × RN N :=
  if c = 0 then 0 else (-(c * D.dev w.1 l), D.C.move c (D.C.pr (D.C.ψ w.2)) x.2 - x.2)

/-- The values for which `corr` is used. -/
def reg : Set (((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N)) :=
  {q | q.1.1.2 ∈ D.C.ψ.source ∧ (D.C.pr (D.C.ψ q.1.1.2), q.2.1, q.2.2.2) ∈ D.C.moveDom}

theorem contDiffOn_prψ : ContDiffOn ℝ ∞ (fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => (D.C.pr (D.C.ψ q.1.1.2), q.2.1, q.2.2.2))
    {q | q.1.1.2 ∈ D.C.ψ.source} := by
  have h1 : ContDiff ℝ ∞ fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => q.1.1.2 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => (q.2.1, q.2.2.2) := by fun_prop
  exact (D.C.pr.contDiff.comp_contDiffOn (D.C.smooth.comp h1.contDiffOn fun _ h => h)).prodMk h2.contDiffOn

theorem isOpen_reg : IsOpen D.reg := by
  have h1 : IsOpen {q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) | q.1.1.2 ∈ D.C.ψ.source} := D.C.ψ.open_source.preimage (by fun_prop)
  exact D.contDiffOn_prψ.continuousOn.isOpen_inter_preimage h1 D.C.isOpen_moveDom

variable {D} in
theorem corr_eq {w : ℝ × RN N} {l c : ℝ} {x : ℝ × RN N} (h : ((w, l), c, x) ∈ D.reg) :
    D.corr w l c x = (-(c * D.dev w.1 l), D.C.move c (D.C.pr (D.C.ψ w.2)) x.2 - x.2) := by
  unfold corr
  split_ifs with hc
  · subst hc
    rw [SliceChart.move_zero h.2.1, zero_mul, neg_zero, sub_self]; rfl
  · rfl

theorem contDiffOn_corr : ContDiffOn ℝ ∞ (fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => D.corr q.1.1 q.1.2 q.2.1 q.2.2) D.reg := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => D.C.move q.2.1 (D.C.pr (D.C.ψ q.1.1.2)) q.2.2.2) D.reg :=
    D.C.contDiffOn_move.comp (D.contDiffOn_prψ.mono fun _ h => h.1) fun _ h => h.2
  have h2 : ContDiff ℝ ∞ fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => D.dev q.1.1.1 q.1.2 :=
    D.contDiff_dev.comp (g := fun q : ℝ × ℝ => D.dev q.1 q.2) (f := fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => (q.1.1.1, q.1.2)) (by fun_prop)
  have h3 : ContDiff ℝ ∞ fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => q.2.1 := by fun_prop
  have h4 : ContDiff ℝ ∞ fun q : ((ℝ × RN N) × ℝ) × ℝ × (ℝ × RN N) => q.2.2.2 := by fun_prop
  exact ((h3.mul h2).neg.contDiffOn.prodMk (h1.sub h4.contDiffOn)).congr fun q hq => corr_eq hq

/-- `w` satisfies the constraint, with `l` the level of the floor. -/
def Sat (w : ℝ × RN N) (l : ℝ) : Prop := w.2 ∈ D.C.ψ.source ∧ D.C.pr (D.C.ψ w.2) = 0 ∧ D.dev w.1 l = 0

variable {D}

theorem sat_iff {w : ℝ × RN N} {l : ℝ} (hφ : Injective φ) (hw : w.2 ∈ D.C.ψ.source) (h : w.2 ∈ range φ) :
    D.Sat w l ↔ w.2 ∈ φ '' D.H.carrier ∧ ∀ r, D.lev = some r → w.1 - l = r := by
  rw [Sat, SliceChart.pr_eq_zero_iff hφ hw h, and_iff_right hw]
  refine and_congr_right fun _ => ?_
  unfold dev
  cases D.lev with
  | none => simp
  | some r => simp [sub_eq_zero]

theorem corr_of_sat {w : ℝ × RN N} {l c : ℝ} {x : ℝ × RN N} (h : D.Sat w l) (hx : x.2 ∈ D.C.ψ.source) : D.corr w l c x = 0 := by
  unfold corr
  split_ifs
  · rfl
  · rw [h.2.1, h.2.2, SliceChart.move_zero' hx, mul_zero, neg_zero, sub_self]; rfl

theorem mem_reg_of_sat {w : ℝ × RN N} {l c : ℝ} {x : ℝ × RN N} (h : D.Sat w l) (hx : x.2 ∈ D.C.ψ.source) : ((w, l), c, x) ∈ D.reg := by
  refine ⟨h.1, hx, ?_⟩
  change D.C.ψ x.2 - c • D.C.sec (D.C.pr (D.C.ψ w.2)) ∈ _
  rw [h.2.1, map_zero, smul_zero, sub_zero]
  exact D.C.ψ.map_source hx

theorem corr_source {w : ℝ × RN N} {l c : ℝ} {x : ℝ × RN N} (h : ((w, l), c, x) ∈ D.reg) : (x + D.corr w l c x).2 ∈ D.C.ψ.source := by
  rw [corr_eq h, Prod.snd_add, add_sub_cancel]
  exact SliceChart.move_mem h.2

/-- The value at the point itself, where the cut-off is `1`, satisfies the constraint after the change. -/
theorem sat_corr {w : ℝ × RN N} {l : ℝ} (h : ((w, l), 1, w) ∈ D.reg) : D.Sat (w + D.corr w l 1 w) l := by
  refine ⟨corr_source h, ?_, ?_⟩
  · rw [corr_eq h, Prod.snd_add, add_sub_cancel, SliceChart.pr_move h.2, one_smul, sub_self]
  · rw [corr_eq h, Prod.fst_add]
    unfold dev
    cases D.lev with
    | none => rfl
    | some r => simp only [Option.elim_some, one_mul]; ring

theorem corr_mem_range (hfix : ∀ x, ℛ (φ x) = φ x) {w : ℝ × RN N} {l c : ℝ} {x : ℝ × RN N} (h : ((w, l), c, x) ∈ D.reg) (hx : x.2 ∈ range φ) :
    (x + D.corr w l c x).2 ∈ range φ := by
  rw [corr_eq h, Prod.snd_add, add_sub_cancel]
  exact SliceChart.move_mem_range hfix h.2 hx

/-- The change commutes with `Id × ℛ`. -/
theorem corr_ret {w : ℝ × RN N} {l c : ℝ} {x : ℝ × RN N} (h : ((w, l), c, x) ∈ D.reg) :
    (((w.1, ℛ w.2), l), c, (x.1, ℛ x.2)) ∈ D.reg ∧
      (x.1, ℛ x.2) + D.corr (w.1, ℛ w.2) l c (x.1, ℛ x.2) = ((x + D.corr w l c x).1, ℛ (x + D.corr w l c x).2) := by
  have h1 := D.C.ret w.2 h.1
  have h2 := SliceChart.move_ret h.2
  have h3 : D.C.pr (D.C.ψ (ℛ w.2)) = D.C.pr (D.C.ψ w.2) := by rw [h1.2, D.C.pr_p]
  have h4 : (((w.1, ℛ w.2), l), c, (x.1, ℛ x.2)) ∈ D.reg := ⟨h1.1, by
    change (D.C.pr (D.C.ψ (ℛ w.2)), c, ℛ x.2) ∈ _
    rw [h3]; exact h2.1⟩
  refine ⟨h4, ?_⟩
  rw [corr_eq h4, corr_eq h]
  refine Prod.ext rfl ?_
  simp only [Prod.snd_add, add_sub_cancel]
  rw [h3]; exact h2.2

end ConstraintType

end OneConstraint

/-! ## 2. Systems of constraints and the map `κ` -/

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-- **Constraint points** with their types and cut-off functions. -/
structure Constraints (𝔅 : BuildingDisks B) (A : Anchors B) (φ : Q → RN N) (ℛ : RN N → RN N) where
  pts : Finset (NodedSurface.sigma Y).S
  type : (NodedSurface.sigma Y).S → ConstraintType (E := E) φ ℛ
  χ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℝ
  smooth : ∀ z ∈ pts, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (χ z)
  one : ∀ z ∈ pts, χ z z = 1
  core : ∀ z ∈ pts, ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, Disjoint (tsupport (χ z)) ((𝔅.chart x).symm '' closedBall 0 1)
  anchor : ∀ z ∈ pts, ∀ i, ∀ x ∈ A.Υ i, x ∉ tsupport (χ z)
  disj : ∀ z ∈ pts, ∀ z' ∈ pts, z ≠ z' → Disjoint (tsupport (χ z)) (tsupport (χ z'))

namespace Constraints

section Kap

variable {𝔅 : BuildingDisks B} {A : Anchors B} {φ : Q → RN N} {ℛ : RN N → RN N} (K : Constraints (E := E) 𝔅 A φ ℛ) (L : BaseLoops B N)
  (hB : B.IsBuilding 3 (δ.δ 0).δ)

theorem self_mem {z : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) : z ∈ tsupport (K.χ z) :=
  subset_tsupport _ (by rw [mem_support, K.one z hz]; exact one_ne_zero)

theorem notMem_punct {z x : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) (hx : x ∈ tsupport (K.χ z)) : x ∉ B.punct := fun h =>
  Set.disjoint_left.1 (K.core z hz x (Or.inl h)) hx (𝔅.mem_disc (Or.inl h))

theorem disjoint_pts {z : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) : Disjoint (tsupport (K.χ z)) (endSystem δ hB).pts :=
  Set.disjoint_left.2 fun _ hx h => Set.disjoint_left.1 (K.core z hz _ ((mem_pts_iff hB).1 h)) hx (𝔅.mem_disc ((mem_pts_iff hB).1 h))

/-- On the supports the map is given by the part `h` of `(n, h)`. -/
theorem mapOf_eq_ev (v : (ZSp δ hB N) 0) {z x : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) (hx : x ∈ tsupport (K.χ z)) :
    mapOf δ 𝔅 L hB v x = (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 x (ZSp.rest v) := by
  rw [mapOf_eq, stdMap_of_notMem _ fun y hy h => Set.disjoint_left.1 (K.core z hz y (Or.inl hy)) hx h, add_zero]

/-- The value at `z` and the level of the floor of `z`. -/
def param (z : (NodedSurface.sigma Y).S) (v : (ZSp δ hB N) 0) : (ℝ × RN N) × ℝ :=
  (mapOf δ 𝔅 L hB v z, anchorLevel 𝔅 L hB A v (flo hB z))

variable (𝔅 A) in
theorem isScSmooth_param {z : (NodedSurface.sigma Y).S} (hz : z ∉ B.punct) :
    IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const ((ℝ × RN N) × ℝ)) univ
      fun v => (mapOf δ 𝔅 L hB v z, anchorLevel 𝔅 L hB A v (flo hB z)) := by
  have hu := isScDomain_univ (ZSp δ hB N)
  have h1 := isScSmooth_mapOf 𝔅 L hB hz
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const ℝ) univ fun v => anchorLevel 𝔅 L hB A v (flo hB z) :=
    isScSmooth_smooth_comp (isScSmooth_anchorLevel 𝔅 L hB A) (contDiff_apply ℝ ℝ (flo hB z))
  have h3 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const ((ℝ × RN N) × ℝ)) univ
      fun v => ContinuousLinearMap.inl ℝ (ℝ × RN N) ℝ (mapOf δ 𝔅 L hB v z) + ContinuousLinearMap.inr ℝ (ℝ × RN N) ℝ (anchorLevel 𝔅 L hB A v (flo hB z)) :=
    IsScSmooth.add hu (isScSmooth_smooth_comp h1 (ContinuousLinearMap.contDiff _)) (isScSmooth_smooth_comp h2 (ContinuousLinearMap.contDiff _))
  refine (congrArg (IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const ((ℝ × RN N) × ℝ)) univ) (funext fun v => ?_)).mp h3
  simp

/-- **The set on which `κ` is defined**: near `z` the values lie in the chart `ψ_z`, before and after the change. -/
def dom : Set ((ZSp δ hB N) 0) :=
  {v | ∀ z ∈ K.pts, ∀ x ∈ tsupport (K.χ z), (param L hB (𝔅 := 𝔅) (A := A) z v, K.χ z x, mapOf δ 𝔅 L hB v x) ∈ (K.type z).reg}

theorem exists_term {z : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) :
    ∃ N' : ((ℝ × RN N) × ℝ) × ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0 → ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0,
      IsScSmooth (E := (ScBanach.const ((ℝ × RN N) × ℝ)).prod ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)))
        (F := (endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)) ((endSystem δ hB).valSet (ℓ := 3) (Nat.le_succ 2) (K.χ z) (K.type z).reg) N' ∧
      ∀ q : ((ℝ × RN N) × ℝ) × ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)) 0,
        q ∈ (endSystem δ hB).valSet (ℓ := 3) (Nat.le_succ 2) (K.χ z) (K.type z).reg → ∀ y, (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (Nat.le_succ 2) 0 y (N' q) =
        (K.type z).corr q.1.1 q.1.2 (K.χ z y) ((endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (Nat.le_succ 2) 0 y q.2) := by
  obtain ⟨N', h1, h2⟩ := (endSystem δ hB).exists_superpose_open (ℓ := 3) (by norm_num) (K.smooth z hz) (K.disjoint_pts hB hz) (K.type z).isOpen_reg
    (K.type z).contDiffOn_corr fun p x => show (K.type z).corr p.1 p.2 0 x = 0 from if_pos rfl
  exact ⟨N', h1, fun q hq y => h2 q.1 q.2 hq y⟩

/-- The change of the part `h` at `z`. -/
def term (z : K.pts) : ((ℝ × RN N) × ℝ) × ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0 → ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0 :=
  (K.exists_term hB z.2).choose

/-- **The map `κ`.** -/
def kap (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 :=
  ZSp.mk (ZSp.par v) (ZSp.rest v + ∑ z : K.pts, K.term hB z (param L hB (𝔅 := 𝔅) (A := A) z.1 v, ZSp.rest v))

@[simp] theorem par_kap (v : (ZSp δ hB N) 0) : ZSp.par (K.kap L hB v) = ZSp.par v := rfl

theorem angleOf_kap (v : (ZSp δ hB N) 0) (z z' : (NodedSurface.sigma Y).S) : angleOf δ 𝔅 hB (K.kap L hB v) z z' = angleOf δ 𝔅 hB v z z' := rfl

theorem dom_eq : K.dom L hB = ⋂ z : K.pts, (fun v => (param L hB (𝔅 := 𝔅) (A := A) z.1 v, ZSp.rest v)) ⁻¹'
    (endSystem δ hB).valSet (ℓ := 3) (by norm_num) (K.χ z.1) (K.type z.1).reg := by
  ext v
  simp only [mem_iInter, dom, mem_ofPred_eq, mem_preimage, EndSystem.valSet, Subtype.forall]
  refine forall₂_congr fun z hz => forall₂_congr fun x hx => ?_
  rw [K.mapOf_eq_ev L hB v hz hx]

theorem isScSmooth_pair (z : K.pts) : IsScSmooth (E := ZSp δ hB N)
    (F := (ScBanach.const ((ℝ × RN N) × ℝ)).prod ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))) univ
      fun v => (param L hB (𝔅 := 𝔅) (A := A) z.1 v, ZSp.rest v) := by
  have hu := isScDomain_univ (ZSp δ hB N)
  let _ := hB.fintypeFree
  exact IsScSmooth.scPair hu (isScSmooth_param 𝔅 A L hB (K.notMem_punct z.2 (K.self_mem z.2)))
    ((ScBanach.prodSndOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth hu)

theorem isOpen_dom : IsOpen (K.dom L hB) := by
  rw [dom_eq]
  exact isOpen_iInter_of_finite fun z => ((endSystem δ hB).isOpen_valSet (by norm_num) (K.smooth z.1 z.2).continuous (K.type z.1).isOpen_reg).preimage
    (continuous_of_isScSmooth (K.isScSmooth_pair L hB z))

theorem isScDomain_dom : IsScDomain (ZSp δ hB N) (K.dom L hB) := by
  simpa only [univ_inter] using (isScDomain_univ (ZSp δ hB N)).inter_isOpen (K.isOpen_dom L hB)

/-- **`κ` is sc-smooth.** -/
theorem isScSmooth_kap : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) (K.dom L hB) (K.kap L hB) := by
  have hU := K.isScDomain_dom L hB
  let _ := hB.fintypeFree
  set S := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)
  have h1 : ∀ z : K.pts, IsScSmooth (E := ZSp δ hB N) (F := S) (K.dom L hB)
      fun v => K.term hB z (param L hB (𝔅 := 𝔅) (A := A) z.1 v, ZSp.rest v) := fun z => by
    have hV : IsScDomain ((ScBanach.const ((ℝ × RN N) × ℝ)).prod S) ((endSystem δ hB).valSet (ℓ := 3) (by norm_num) (K.χ z.1) (K.type z.1).reg) := by
      simpa only [univ_inter] using (isScDomain_univ _).inter_isOpen
        ((endSystem δ hB).isOpen_valSet (by norm_num) (K.smooth z.1 z.2).continuous (K.type z.1).isOpen_reg)
    refine IsScSmooth.comp hU hV (K.exists_term hB z.2).choose_spec.1 (IsScSmooth.of_subset hU (subset_univ _) (K.isScSmooth_pair L hB z)) fun v hv => ?_
    rw [dom_eq] at hv
    exact mem_iInter.1 hv z
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := S) (K.dom L hB) ZSp.rest :=
    (ScBanach.prodSndOp (ScBanach.const (NPar B)) S).isScSmooth hU
  have h3 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) (K.dom L hB) ZSp.par :=
    (ScBanach.prodFstOp (ScBanach.const (NPar B)) S).isScSmooth hU
  exact IsScSmooth.scPair hU h3 (h2.add hU (IsScSmooth.finsetSum hU Finset.univ fun z _ => h1 z))

variable {K L hB} {v : (ZSp δ hB N) 0}

theorem ev_term (hv : v ∈ K.dom L hB) (z : K.pts) (x : (NodedSurface.sigma Y).S) :
    (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 x (K.term hB z (param L hB (𝔅 := 𝔅) (A := A) z.1 v, ZSp.rest v)) =
      (K.type z.1).corr (mapOf δ 𝔅 L hB v z.1) (anchorLevel 𝔅 L hB A v (flo hB z.1)) (K.χ z.1 x) (mapOf δ 𝔅 L hB v x) := by
  have h1 := hv
  rw [dom_eq] at h1
  refine ((K.exists_term hB z.2).choose_spec.2 _ (mem_iInter.1 h1 z) x).trans ?_
  by_cases hx : x ∈ tsupport (K.χ z.1)
  · rw [K.mapOf_eq_ev L hB v z.2 hx]; rfl
  · rw [image_eq_zero_of_notMem_tsupport hx, ConstraintType.corr, ConstraintType.corr, if_pos rfl, if_pos rfl]

/-- **The values of `κ(ũ)` near `z`.** -/
theorem mapOf_kap (hv : v ∈ K.dom L hB) {z x : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) (hx : x ∈ tsupport (K.χ z)) :
    mapOf δ 𝔅 L hB (K.kap L hB v) x = mapOf δ 𝔅 L hB v x +
      (K.type z).corr (mapOf δ 𝔅 L hB v z) (anchorLevel 𝔅 L hB A v (flo hB z)) (K.χ z x) (mapOf δ 𝔅 L hB v x) := by
  rw [mapOf_eq hB (K.kap L hB v), kap, ZSp.rest_mk, ZSp.par_mk, map_add, map_sum, Finset.sum_eq_single ⟨z, hz⟩, ev_term hv, add_right_comm, ← mapOf_eq]
  · intro z' _ hne
    rw [ev_term hv, image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 (K.disj z hz z'.1 z'.2 fun h' => hne (Subtype.ext h'.symm)) hx h,
      ConstraintType.corr, if_pos rfl]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **`κ(ũ) = ũ` off the supports.** -/
theorem mapOf_kap_off (hv : v ∈ K.dom L hB) {x : (NodedSurface.sigma Y).S} (hx : ∀ z ∈ K.pts, x ∉ tsupport (K.χ z)) :
    mapOf δ 𝔅 L hB (K.kap L hB v) x = mapOf δ 𝔅 L hB v x := by
  rw [mapOf_eq hB (K.kap L hB v), kap, ZSp.rest_mk, ZSp.par_mk, map_add, map_sum, Finset.sum_eq_zero, add_zero, ← mapOf_eq]
  intro z _
  rw [ev_term hv, image_eq_zero_of_notMem_tsupport (hx _ z.2), ConstraintType.corr, if_pos rfl]

/-- **`ℓ ∘ κ = ℓ`.** -/
theorem anchorLevel_kap (hv : v ∈ K.dom L hB) : anchorLevel 𝔅 L hB A (K.kap L hB v) = anchorLevel 𝔅 L hB A v := by
  funext i
  rw [anchorLevel, anchorLevel]
  exact congrArg _ (Finset.sum_congr rfl fun x hx => by rw [mapOf_kap_off hv fun z hz => K.anchor z hz i x hx])

variable (K L hB) in
/-- **`ũ` satisfies the constraints.** -/
def Sat (v : (ZSp δ hB N) 0) : Prop := ∀ z ∈ K.pts, (K.type z).Sat (mapOf δ 𝔅 L hB v z) (anchorLevel 𝔅 L hB A v (flo hB z))

/-- The geometric form of the constraints: `u(z) ∈ H_z`, and `a(z) - ℓ_i(ũ) = ā_z` for the second kind. -/
theorem sat_iff (hφ : Injective φ) (h1 : ∀ z ∈ K.pts, (mapOf δ 𝔅 L hB v z).2 ∈ (K.type z).C.ψ.source)
    (h2 : ∀ z ∈ K.pts, (mapOf δ 𝔅 L hB v z).2 ∈ range φ) :
    K.Sat L hB v ↔ ∀ z ∈ K.pts, (mapOf δ 𝔅 L hB v z).2 ∈ φ '' (K.type z).H.carrier ∧
      ∀ r, (K.type z).lev = some r → (mapOf δ 𝔅 L hB v z).1 - anchorLevel 𝔅 L hB A v (flo hB z) = r :=
  forall₂_congr fun z hz => ConstraintType.sat_iff hφ (h1 z hz) (h2 z hz)

/-- A map which satisfies the constraints is in the domain if its values on the supports lie in the charts. -/
theorem mem_dom_of_sat (h : K.Sat L hB v) (h1 : ∀ z ∈ K.pts, ∀ x ∈ tsupport (K.χ z), (mapOf δ 𝔅 L hB v x).2 ∈ (K.type z).C.ψ.source) :
    v ∈ K.dom L hB := fun z hz x hx => ConstraintType.mem_reg_of_sat (h z hz) (h1 z hz x hx)

theorem ext_mapOf {v w : (ZSp δ hB N) 0} (h : ZSp.par v = ZSp.par w) (h' : ∀ x ∉ B.punct, mapOf δ 𝔅 L hB v x = mapOf δ 𝔅 L hB w x) : v = w :=
  ZSp.ext h ((mapOf_eq_iff hB).1 h').1

theorem kap_eq_of_sat (hv : v ∈ K.dom L hB) (h : K.Sat L hB v) : K.kap L hB v = v := by
  refine ext_mapOf (𝔅 := 𝔅) (L := L) rfl fun x _ => ?_
  by_cases hx : ∃ z ∈ K.pts, x ∈ tsupport (K.χ z)
  · obtain ⟨z, hz, hx⟩ := hx
    rw [mapOf_kap hv hz hx, ConstraintType.corr_of_sat (h z hz) (show (mapOf δ 𝔅 L hB v x).2 ∈ _ from (hv z hz x hx).2.1), add_zero]
  · push Not at hx
    exact mapOf_kap_off hv hx

theorem sat_kap (hv : v ∈ K.dom L hB) : K.Sat L hB (K.kap L hB v) := fun z hz => by
  have h1 := hv z hz z (K.self_mem hz)
  rw [K.one z hz] at h1
  rw [mapOf_kap hv hz (K.self_mem hz), anchorLevel_kap hv, K.one z hz]
  exact ConstraintType.sat_corr h1

theorem kap_mem_dom (hv : v ∈ K.dom L hB) : K.kap L hB v ∈ K.dom L hB :=
  mem_dom_of_sat (sat_kap hv) fun z hz x hx => by
    rw [mapOf_kap hv hz hx]
    exact ConstraintType.corr_source (hv z hz x hx)

variable (K L hB) in
/-- **`κ` is an sc-smooth retraction of the open set `dom` onto the elements of `dom` which satisfy the constraints.** -/
theorem kap_spec : IsOpen (K.dom L hB) ∧ IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) (K.dom L hB) (K.kap L hB) ∧
    MapsTo (K.kap L hB) (K.dom L hB) (K.dom L hB) ∧ (∀ v ∈ K.dom L hB, K.kap L hB (K.kap L hB v) = K.kap L hB v) ∧
    (∀ v ∈ K.dom L hB, K.kap L hB v = v ↔ K.Sat L hB v) ∧ K.kap L hB '' K.dom L hB = {v ∈ K.dom L hB | K.Sat L hB v} :=
  ⟨K.isOpen_dom L hB, K.isScSmooth_kap L hB, fun _ => kap_mem_dom, fun _ hv => kap_eq_of_sat (kap_mem_dom hv) (sat_kap hv),
    fun _ hv => ⟨fun h => h ▸ sat_kap hv, kap_eq_of_sat hv⟩, Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact ⟨kap_mem_dom hv, sat_kap hv⟩)
      fun v hv => ⟨v, hv.1, kap_eq_of_sat hv.1 hv.2⟩⟩

/-- **`κ` preserves the maps with values in `ℝ × Q`.** -/
theorem kap_mem_range (hfix : ∀ x, ℛ (φ x) = φ x) (hv : v ∈ K.dom L hB) (h : ∀ x ∉ B.punct, (mapOf δ 𝔅 L hB v x).2 ∈ range φ) :
    ∀ x ∉ B.punct, (mapOf δ 𝔅 L hB (K.kap L hB v) x).2 ∈ range φ := fun x hx' => by
  by_cases hx : ∃ z ∈ K.pts, x ∈ tsupport (K.χ z)
  · obtain ⟨z, hz, hx⟩ := hx
    rw [mapOf_kap hv hz hx]
    exact ConstraintType.corr_mem_range hfix (hv z hz x hx) (h x hx')
  · push Not at hx
    rw [mapOf_kap_off hv hx]
    exact h x hx'

/-! ## 3. The maps which commute with `κ` -/

/-- **`κ` commutes with the maps `T` which are the identity, or `Id × ℛ`, on the supports of the cut-offs and at the anchors**, and for which the
parameters and the values off the supports are the same at `ũ` and at `κ(ũ)`. The conditions are at one element `v`. -/
theorem kap_comm_of_eqOn {T : (ZSp δ hB N) 0 → (ZSp δ hB N) 0} (hv : v ∈ K.dom L hB) {ρ : ℝ × RN N → ℝ × RN N}
    (hρ : ρ = _root_.id ∨ ρ = Prod.map _root_.id ℛ) (h1 : ∀ i, ∀ x ∈ A.Υ i, (mapOf δ 𝔅 L hB (T v) x).1 = (mapOf δ 𝔅 L hB v x).1)
    (h2 : ∀ z ∈ K.pts, ∀ x ∈ tsupport (K.χ z), mapOf δ 𝔅 L hB (T v) x = ρ (mapOf δ 𝔅 L hB v x) ∧
      mapOf δ 𝔅 L hB (T (K.kap L hB v)) x = ρ (mapOf δ 𝔅 L hB (K.kap L hB v) x))
    (h3 : ∀ x ∉ B.punct, (∀ z ∈ K.pts, x ∉ tsupport (K.χ z)) → mapOf δ 𝔅 L hB (T (K.kap L hB v)) x = mapOf δ 𝔅 L hB (T v) x)
    (h4 : ZSp.par (T (K.kap L hB v)) = ZSp.par (T v)) : T v ∈ K.dom L hB ∧ K.kap L hB (T v) = T (K.kap L hB v) := by
  have hl : anchorLevel 𝔅 L hB A (T v) = anchorLevel 𝔅 L hB A v := by
    funext i
    rw [anchorLevel, anchorLevel, Finset.sum_congr rfl (h1 i)]
  have key : ∀ z ∈ K.pts, ∀ x ∈ tsupport (K.χ z), ((mapOf δ 𝔅 L hB (T v) z, anchorLevel 𝔅 L hB A (T v) (flo hB z)), K.χ z x, mapOf δ 𝔅 L hB (T v) x) ∈
      (K.type z).reg ∧ mapOf δ 𝔅 L hB (T v) x + (K.type z).corr (mapOf δ 𝔅 L hB (T v) z) (anchorLevel 𝔅 L hB A (T v) (flo hB z)) (K.χ z x)
        (mapOf δ 𝔅 L hB (T v) x) = ρ (mapOf δ 𝔅 L hB v x + (K.type z).corr (mapOf δ 𝔅 L hB v z) (anchorLevel 𝔅 L hB A v (flo hB z)) (K.χ z x)
          (mapOf δ 𝔅 L hB v x)) := fun z hz x hx => by
    have h5 := hv z hz x hx
    rw [hl, (h2 z hz x hx).1, (h2 z hz z (K.self_mem hz)).1]
    rcases hρ with rfl | rfl
    · exact ⟨h5, rfl⟩
    · exact ConstraintType.corr_ret h5
  have hT : T v ∈ K.dom L hB := fun z hz x hx => (key z hz x hx).1
  refine ⟨hT, ext_mapOf (𝔅 := 𝔅) (L := L) h4.symm fun x hx' => ?_⟩
  by_cases hx : ∃ z ∈ K.pts, x ∈ tsupport (K.χ z)
  · obtain ⟨z, hz, hx⟩ := hx
    rw [mapOf_kap hT hz hx, (key z hz x hx).2, (h2 z hz x hx).2, mapOf_kap hv hz hx]
  · push Not at hx
    rw [mapOf_kap_off hT hx, h3 x hx' hx]

/-! ## 4. The automorphisms -/

variable (K) in
/-- The constraints are invariant under `e`. -/
structure IsInv (e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)) : Prop where
  pts : ∀ z, z ∈ K.pts ↔ e.φ z ∈ K.pts
  type : ∀ z ∈ K.pts, K.type (e.φ z) = K.type z
  χ : ∀ z ∈ K.pts, ∀ x, K.χ (e.φ z) (e.φ x) = K.χ z x
  Υ : ∀ i, e.φ '' (A.Υ i : Set (NodedSurface.sigma Y).S) = A.Υ i

variable {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)}

theorem IsInv.tsupport (h : K.IsInv e) {z x : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) : x ∈ tsupport (K.χ z) ↔ e.φ x ∈ tsupport (K.χ (e.φ z)) := by
  have h1 : K.χ z = K.χ (e.φ z) ∘ e.φ := funext fun y => (h.χ z hz y).symm
  rw [h1]
  exact Set.ext_iff.1 (tsupport_comp_eq_preimage (K.χ (e.φ z)) e.φ.toHomeomorph) x

/-- If `v'` is the element `v` transported by `e`, then `κ(v')` is `κ(v)` transported by `e`. -/
theorem isPullOf_kap (h : K.IsInv e) (hc : CombIso e B B) {v' : (ZSp δ hB N) 0} (hp : IsPullOf e 𝔅 𝔅 L L v' v) (hv : v ∈ K.dom L hB) :
    v' ∈ K.dom L hB ∧ (∀ x ∉ B.punct, mapOf δ 𝔅 L hB (K.kap L hB v') x = mapOf δ 𝔅 L hB (K.kap L hB v) (e.φ x)) := by
  have hl := anchorLevel_pull 𝔅 L hB A h.Υ hp
  have hf : ∀ z, flo hB (e.φ z) = flo hB z := fun z => Fin.ext (hc.floor z).symm
  have hv' : v' ∈ K.dom L hB := fun z hz x hx => by
    have h1 := hv (e.φ z) ((h.pts z).1 hz) (e.φ x) ((h.tsupport hz).1 hx)
    rw [h.type z hz, h.χ z hz, param, hf] at h1
    rw [param, hl, hp.1 z (K.notMem_punct hz (K.self_mem hz)), hp.1 x (K.notMem_punct hz hx)]
    exact h1
  refine ⟨hv', fun x hx' => ?_⟩
  by_cases hx : ∃ z ∈ K.pts, x ∈ _root_.tsupport (K.χ z)
  · obtain ⟨z, hz, hx⟩ := hx
    rw [mapOf_kap hv' hz hx, mapOf_kap hv ((h.pts z).1 hz) ((h.tsupport hz).1 hx), h.type z hz, h.χ z hz, hf, hl, hp.1 x hx',
      hp.1 z (K.notMem_punct hz (K.self_mem hz))]
  · push Not at hx
    rw [mapOf_kap_off hv' hx, mapOf_kap_off hv, hp.1 x hx']
    intro z hz h1
    obtain ⟨z, rfl⟩ := e.surjective z
    exact hx z ((h.pts z).2 hz) ((h.tsupport ((h.pts z).2 hz)).2 h1)

/-- **`κ` commutes with the automorphisms**: `Θ` is the normalized action of `e` on the space of maps, see `exists_unique_transition`. -/
theorem kap_comm (h : K.IsInv e) (hc : CombIso e B B) {Θ : (ZSp δ hB N) 0 → (ZSp δ hB N) 0}
    (hΘ : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ Θ) (hp : ∀ v, IsPullOf e 𝔅 𝔅 L L (Θ v) v) (hv : v ∈ K.dom L hB) :
    Θ v ∈ K.dom L hB ∧ Θ (K.kap L hB v) = K.kap L hB (Θ v) := by
  obtain ⟨h1, h2⟩ := isPullOf_kap h hc (hp v) hv
  refine ⟨h1, ?_⟩
  -- the segments from `v` to `κ(v)` and from `Θ(v)` to `κ(Θ(v))`
  let seg : (ZSp δ hB N) 0 → ℝ → (ZSp δ hB N) 0 := fun w t => ZSp.mk (ZSp.par w) (ZSp.rest w + t • (ZSp.rest (K.kap L hB w) - ZSp.rest w))
  have hseg : ∀ w, Continuous (seg w) := fun w => by
    have h3 : Continuous fun t : ℝ => ZSp.rest w + t • (ZSp.rest (K.kap L hB w) - ZSp.rest w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (continuous_const (y := ZSp.par w)).prodMk h3
  have h0 : ∀ w, seg w 0 = w := fun w => by simp only [seg, zero_smul, add_zero]; rfl
  have h1' : ∀ w, seg w 1 = K.kap L hB w := fun w => by simp only [seg, one_smul, add_sub_cancel]; rfl
  have hval : ∀ w t x, mapOf δ 𝔅 L hB (seg w t) x = mapOf δ 𝔅 L hB w x + t • (mapOf δ 𝔅 L hB (K.kap L hB w) x - mapOf δ 𝔅 L hB w x) := fun w t x => by
    simp only [mapOf_eq, seg, ZSp.rest_mk, ZSp.par_mk, par_kap, map_add, map_smul, map_sub, add_sub_add_right_eq_sub]
    rw [add_right_comm]
  have h5 := congrFun (lift_unique (𝔅 := 𝔅) (L := L) hB ((continuous_of_isScSmooth hΘ).comp (hseg v)) (hseg (Θ v)) (fun t => ⟨fun x hx => ?_, fun z z' => ?_⟩)
    (z₀ := (0 : ℝ)) (by simp only [comp_apply, h0])) 1
  · simpa only [comp_apply, h1'] using h5
  · rw [comp_apply, (hp _).1 x hx, hval, hval, h2 x hx, (hp v).1 x hx]
  · rw [comp_apply, (hp _).2 z z']
    exact ((hp v).2 z z').symm

end Kap

end Constraints

end SFT
