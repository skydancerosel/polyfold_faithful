import GWMemoir.GlueDataNodes
import GWMemoir.S2GenRot

/-!
# Genus-zero trees of round spheres

HWZ, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), Definition 1.2 (p. 3),
for domains which are trees of round spheres, the nodal points at `±e₂` of their components.

* `NTSph k = S² ⊕ (S² ⊕ (⋯ ⊕ S²))`, `k + 1` spheres, with its topology, charts and manifold
  structure (those of Mathlib's `ChartedSpace.sum`), and `NTSph.ntJ k = jStd ⊔ ⋯ ⊔ jStd`.  For
  `k = 1` these are, definitionally, `S22` with the instances and the structure `jStd.sum jStd`
  of `twoSpheres`.
* `NTSph.comp k v : S² → NTSph k`, the component `v : Fin (k + 1)`, an open embedding, and
  `NTSph.proj`, its inverse.  `contMDiffAt_comp_iff`, `mdifferentiableAt_comp_iff`,
  `mfderiv_comp_eq`, `ntJ_comp`, `target_univ`: everything at a point of the component `v` is
  read on `S²`.
* `SphTree m`: `k` nodes and `k + 1` components; the node `j` joins `e₂` of the component
  `j + 1` with `±e₂` (`sgn j`) of the component `par j < j + 1`, so the components form a tree;
  `m` marked points off the nodal points.  `SphTree.X : NodalSurface m`; `SphTree.endPt`; each
  component carries at most the two nodal points `±e₂`.
* `SphTree.nodeChart`: `σ₋₁` (centred at `e₂`) or `σ₁` (centred at `-e₂`) on the component of
  the point; **`SphTree.isHolChart_nodeChart`**, `SphTree.chartsOnto`, `SphTree.IsStdNeck`,
  **`SphTree.exists_stdNeck_atlas`**, `SphTree.exists_stdNeck_atlas_glue`,
  `SphTree.neckSmooth_of_isStdNeck`, and the conditions of `GlueCharts` that hold for every
  tree (`nodeChart_target`, `contMDiffAt_nodeChart`, `contMDiff_nodeChart_symm`;
  `disjoint_nodeChart` for nodal points on distinct components).
* `ntFlip`, the half-turn `(x, y, z) ↦ (x, −y, −z)` about the first axis: a rotation
  (`ntFlip_isRot`) taking `-e₂` to `e₂`, with `σ₁ = σ₋₁ ∘ ρ` (`nt_holChart_one_eq_rot`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace GWMemoir

/-! ## 1. `k + 1` round spheres -/

/-- `k + 1` round spheres `S² ⊕ (S² ⊕ (⋯ ⊕ S²))`. -/
def NTSph : ℕ → Type
  | 0 => S2
  | k + 1 => S2 ⊕ NTSph k

namespace NTSph

instance instTop : ∀ k, TopologicalSpace (NTSph k)
  | 0 => (inferInstance : TopologicalSpace S2)
  | k + 1 => @instTopologicalSpaceSum S2 (NTSph k) _ (instTop k)

instance instT2 : ∀ k, T2Space (NTSph k)
  | 0 => (inferInstance : T2Space S2)
  | k + 1 => by have := instT2 k; exact (inferInstance : T2Space (S2 ⊕ NTSph k))

instance instCpt : ∀ k, CompactSpace (NTSph k)
  | 0 => (inferInstance : CompactSpace S2)
  | k + 1 => by have := instCpt k; exact (inferInstance : CompactSpace (S2 ⊕ NTSph k))

instance instCS : ∀ k, ChartedSpace E2 (NTSph k)
  | 0 => (inferInstance : ChartedSpace E2 S2)
  | k + 1 => by have := instCS k; exact (inferInstance : ChartedSpace E2 (S2 ⊕ NTSph k))

instance instMfd : ∀ k, IsManifold 𝓘(ℝ, E2) ∞ (NTSph k)
  | 0 => (inferInstance : IsManifold 𝓘(ℝ, E2) ∞ S2)
  | k + 1 => by have := instMfd k; exact (inferInstance : IsManifold 𝓘(ℝ, E2) ∞ (S2 ⊕ NTSph k))

/-- The almost complex structure `jStd ⊔ ⋯ ⊔ jStd`. -/
def ntJ : ∀ k, AlmostComplexStructure E2 (NTSph k)
  | 0 => jStd
  | k + 1 => jStd.sum (ntJ k)

/-- The component `v` of `NTSph k`. -/
def comp : ∀ k, Fin (k + 1) → S2 → NTSph k
  | 0, _, z => z
  | k + 1, v, z => Fin.cases (motive := fun _ => NTSph (k + 1)) (Sum.inl z)
      (fun v => (Sum.inr (comp k v z) : S2 ⊕ NTSph k)) v

/-- The component and the point of `S²` of a point of `NTSph k`. -/
def proj : ∀ k, NTSph k → Fin (k + 1) × S2
  | 0, z => (0, z)
  | k + 1, y => Sum.elim (fun z => ((0 : Fin (k + 2)), z))
      (fun y => ((proj k y).1.succ, (proj k y).2)) (y : S2 ⊕ NTSph k)

theorem proj_comp : ∀ k (v : Fin (k + 1)) (z : S2), proj k (comp k v z) = (v, z)
  | 0, v, z => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl
  | k + 1, v, z => by
    induction v using Fin.cases with
    | zero => rfl
    | succ v =>
      change ((proj k (comp k v z)).1.succ, (proj k (comp k v z)).2) = _
      rw [proj_comp k v z]

theorem comp_proj : ∀ k (y : NTSph k), comp k (proj k y).1 (proj k y).2 = y
  | 0, _ => rfl
  | k + 1, y => by
    rcases (show ∃ y' : S2 ⊕ NTSph k, y' = y from ⟨y, rfl⟩) with ⟨y' | y', rfl⟩
    · rfl
    · change (Sum.inr (comp k (proj k y').1 (proj k y').2) : S2 ⊕ NTSph k) = Sum.inr y'
      rw [comp_proj k y']

theorem comp_inj {k : ℕ} {v v' : Fin (k + 1)} {z z' : S2} :
    comp k v z = comp k v' z' ↔ v = v' ∧ z = z' := by
  constructor
  · intro h
    have := congrArg (proj k) h
    rw [proj_comp, proj_comp] at this
    exact Prod.ext_iff.1 this
  · rintro ⟨rfl, rfl⟩; rfl

theorem exists_comp {k : ℕ} (y : NTSph k) : ∃ v z, comp k v z = y :=
  ⟨_, _, comp_proj k y⟩

theorem isOpenEmbedding_comp : ∀ k (v : Fin (k + 1)), IsOpenEmbedding (comp k v)
  | 0, _ => IsOpenEmbedding.id
  | k + 1, v => by
    induction v using Fin.cases with
    | zero => exact IsOpenEmbedding.inl
    | succ v => exact IsOpenEmbedding.inr.comp (isOpenEmbedding_comp k v)

theorem continuous_comp (k : ℕ) (v : Fin (k + 1)) : Continuous (comp k v) :=
  (isOpenEmbedding_comp k v).continuous

theorem contMDiff_comp : ∀ k (v : Fin (k + 1)), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (comp k v)
  | 0, _ => contMDiff_id
  | k + 1, v => by
    induction v using Fin.cases with
    | zero => exact ContMDiff.inl
    | succ v => exact ContMDiff.inr.comp (contMDiff_comp k v)

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

theorem contMDiffAt_comp_iff {n : ℕ∞ω} : ∀ k (v : Fin (k + 1)) (f : NTSph k → N) (z : S2),
    ContMDiffAt 𝓘(ℝ, E2) I' n f (comp k v z) ↔ ContMDiffAt 𝓘(ℝ, E2) I' n (f ∘ comp k v) z
  | 0, _, _, _ => Iff.rfl
  | k + 1, v, f, z => by
    induction v using Fin.cases with
    | zero => exact contMDiffAt_inl_iff (M := S2) (M' := NTSph k) (f := f)
    | succ v =>
      exact (contMDiffAt_inr_iff (M := S2) (M' := NTSph k) (f := f)).trans
        (contMDiffAt_comp_iff k v _ z)

theorem mdifferentiableAt_comp_iff : ∀ k (v : Fin (k + 1)) (f : NTSph k → N) (z : S2),
    MDifferentiableAt 𝓘(ℝ, E2) I' f (comp k v z) ↔ MDifferentiableAt 𝓘(ℝ, E2) I' (f ∘ comp k v) z
  | 0, _, _, _ => Iff.rfl
  | k + 1, v, f, z => by
    induction v using Fin.cases with
    | zero => exact mdifferentiableAt_inl_iff (M := S2) (M' := NTSph k) (f := f)
    | succ v =>
      exact (mdifferentiableAt_inr_iff (M := S2) (M' := NTSph k) (f := f)).trans
        (mdifferentiableAt_comp_iff k v _ z)

theorem mfderiv_comp_eq : ∀ k (v : Fin (k + 1)) (f : NTSph k → N) (z : S2),
    (mfderiv 𝓘(ℝ, E2) I' f (comp k v z) : E2 →L[ℝ] E') = mfderiv 𝓘(ℝ, E2) I' (f ∘ comp k v) z
  | 0, _, _, _ => rfl
  | k + 1, v, f, z => by
    induction v using Fin.cases with
    | zero => exact mfderiv_inl (M := S2) (M' := NTSph k) f z
    | succ v =>
      exact (mfderiv_inr (M := S2) (M' := NTSph k) f (comp k v z)).trans
        (mfderiv_comp_eq k v _ z)

end Transport

theorem ntJ_comp : ∀ k (v : Fin (k + 1)) (z : S2), (ntJ k).J (comp k v z) = jStdMap z
  | 0, _, _ => rfl
  | k + 1, v, z => by
    induction v using Fin.cases with
    | zero => rfl
    | succ v => exact ntJ_comp k v z

theorem target_univ (k : ℕ) (y : NTSph k) : (extChartAt 𝓘(ℝ, E2) y).target = univ := by
  induction k with
  | zero => exact S2_target y
  | succ k ih =>
    obtain ⟨v, z, rfl⟩ := exists_comp y
    induction v using Fin.cases with
    | zero => exact (extChartAt_target_inl (M' := NTSph k) z).trans (S2_target z)
    | succ v => exact (extChartAt_target_inr (M := S2) (comp k v z)).trans (ih _)

/-! ### Charts of `S²` on a component -/

/-- The chart `φ` of `S²` on the component `v`. -/
def liftChart (k : ℕ) (v : Fin (k + 1)) (φ : OpenPartialHomeomorph S2 ℂ) :
    OpenPartialHomeomorph (NTSph k) ℂ :=
  φ.lift_openEmbedding (isOpenEmbedding_comp k v)

variable {k : ℕ} {v : Fin (k + 1)} {φ : OpenPartialHomeomorph S2 ℂ}

theorem liftChart_comp : (liftChart k v φ ∘ comp k v : S2 → ℂ) = φ :=
  funext fun _ => OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem liftChart_apply (z : S2) : liftChart k v φ (comp k v z) = φ z :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem liftChart_source : (liftChart k v φ).source = comp k v '' φ.source :=
  OpenPartialHomeomorph.lift_openEmbedding_source _ _

theorem liftChart_target : (liftChart k v φ).target = φ.target :=
  OpenPartialHomeomorph.lift_openEmbedding_target _ _

theorem liftChart_symm : ⇑(liftChart k v φ).symm = comp k v ∘ φ.symm :=
  OpenPartialHomeomorph.lift_openEmbedding_symm _ _

theorem contMDiffAt_liftChart (hφ : ∀ z ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ z) :
    ∀ y ∈ (liftChart k v φ).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (liftChart k v φ) y := by
  rw [liftChart_source]
  rintro _ ⟨z, hz, rfl⟩
  rw [contMDiffAt_comp_iff, liftChart_comp]
  exact hφ z hz

theorem contMDiff_liftChart_symm (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (liftChart k v φ).symm := by
  rw [liftChart_symm]
  exact (contMDiff_comp k v).comp hφ

theorem disjoint_liftChart {v' : Fin (k + 1)} {φ' : OpenPartialHomeomorph S2 ℂ} (h : v ≠ v') :
    Disjoint (liftChart k v φ).source (liftChart k v' φ').source := by
  rw [liftChart_source, liftChart_source, Set.disjoint_left]
  rintro _ ⟨z, -, rfl⟩ ⟨z', -, he⟩
  exact h (comp_inj.1 he).1.symm

end NTSph

/-! ## 2. The charts `σ∓` at `±e₂` and the rotation `−e₂ ↦ e₂` -/

/-- `e₂` for `b = true`, `-e₂` otherwise. -/
def ntSignPt (b : Bool) : S2 := bif b then pt 2 else -pt 2

theorem ntSignPt_coe2 (b : Bool) : ((ntSignPt b : S2) : E3) 2 = bif b then 1 else -1 := by
  cases b <;> simp [ntSignPt, pt, coe_neg_sphere]

theorem ntSignPt_injective : Injective ntSignPt := by
  intro b b' h
  have := congrArg (fun y : S2 => (y : E3) 2) h
  simp only [ntSignPt_coe2] at this
  cases b <;> cases b' <;> first | rfl | (simp at this; norm_num at this)

/-- The holomorphic chart centred at `ntSignPt b`: `σ₋₁` at `e₂`, `σ₁` at `-e₂`. -/
def ntSgnHol (b : Bool) : OpenPartialHomeomorph S2 ℂ :=
  bif b then holChart (-1) (by norm_num) else holChart 1 (by norm_num)

/-- The chart `ntSgnHol` of the hemisphere of a point: `σ₁` if `y₂ < 0`, `σ₋₁` otherwise. -/
def ntSgnChart (z : S2) : OpenPartialHomeomorph S2 ℂ :=
  ntSgnHol (decide (0 ≤ (z : E3) 2))

theorem ntSgnChart_signPt (b : Bool) : ntSgnChart (ntSignPt b) = ntSgnHol b := by
  cases b <;> norm_num [ntSgnChart, ntSignPt_coe2]

theorem ntSgnHol_target (b : Bool) : (ntSgnHol b).target = univ := by
  cases b <;> rfl

theorem ntSgnHol_mem_source (b : Bool) : ntSignPt b ∈ (ntSgnHol b).source := by
  cases b
  · change (1 : ℝ) * ((-pt 2 : S2) : E3) 2 ≠ 1
    simp [pt, coe_neg_sphere]; norm_num
  · exact pt2_mem_holChart_neg_source

theorem ntSgnHol_signPt (b : Bool) : ntSgnHol b (ntSignPt b) = 0 := by
  cases b
  · change stereoC 1 ((-pt 2 : S2) : E3) = 0
    simp [stereoC, pt, coe_neg_sphere]
  · exact holChart_neg_pt2

theorem ntSgnHol_holo (b : Bool) (y : S2) (hy : y ∈ (ntSgnHol b).source) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (ntSgnHol b) y ∧
      ∀ v, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (ntSgnHol b) y (jStdMap y v)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (ntSgnHol b) y v) := by
  cases b
  · exact holChart_holo 1 (by norm_num) y hy
  · exact holChart_holo (-1) (by norm_num) y hy

theorem ntSgnHol_contMDiffAt (b : Bool) :
    ∀ y ∈ (ntSgnHol b).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (ntSgnHol b) y := by
  cases b
  · exact fun y hy => contMDiffAt_holChart 1 (by norm_num) hy
  · exact fun y hy => contMDiffAt_holChart (-1) (by norm_num) hy

theorem ntSgnHol_contMDiff_symm (b : Bool) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (ntSgnHol b).symm := by
  cases b
  · exact contMDiff_holChart_symm 1 (by norm_num)
  · exact contMDiff_holChart_symm (-1) (by norm_num)

/-- The signs of the half-turn about the first axis. -/
def ntFlipSign (i : Fin 3) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

/-- **The half-turn** `(x, y, z) ↦ (x, −y, −z)` about the first axis. -/
def ntFlip : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrRight 2 ntFlipSign

lemma ntFlip_apply (v : E3) (i : Fin 3) : ntFlip v i = if i = 0 then v i else -v i := by
  change ntFlipSign i (v i) = _
  unfold ntFlipSign
  split_ifs <;> rfl

/-- The half-turn about the first axis is a rotation. -/
theorem ntFlip_isRot : IsRot ntFlip := fun a b => by
  ext i
  fin_cases i <;>
    simp [ntFlip_apply, crossL_apply, cross_apply] <;> ring

/-- `ρ(−e₂) = e₂`. -/
theorem ntFlip_rotS_neg_pt2 : rotS ntFlip (-pt 2) = pt 2 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [ntFlip_apply, pt, coe_neg_sphere]

/-- **`σ₁ = σ₋₁ ∘ ρ`** for the half-turn `ρ` about the first axis. -/
theorem nt_holChart_one_eq_rot (y : S2) :
    holChart 1 (by norm_num) y = holChart (-1) (by norm_num) (rotS ntFlip y) := by
  change stereoC 1 (y : E3) = stereoC (-1) (ntFlip (y : E3))
  simp only [stereoC, ntFlip_apply]
  simp

theorem nt_holChart_one_source_iff (y : S2) :
    y ∈ (holChart 1 (by norm_num)).source ↔
      rotS ntFlip y ∈ (holChart (-1) (by norm_num)).source := by
  change (1 : ℝ) * (y : E3) 2 ≠ 1 ↔ (-1 : ℝ) * ntFlip (y : E3) 2 ≠ 1
  rw [ntFlip_apply]
  simp

/-! ## 3. Trees of spheres -/

/-- **A genus-zero tree of round spheres** with `m` marked points: `k` nodes and `k + 1`
components (`NTSph k`).  The node `j` joins `e₂` of the component `j + 1` with `±e₂`
(`e₂` for `sgn j = true`) of the component `par j < j + 1`; no point is used by two nodes; the
marked points are off the nodal points. -/
structure SphTree (m : ℕ) where
  k : ℕ
  par : Fin k → Fin (k + 1)
  par_lt : ∀ j, par j < j.succ
  sgn : Fin k → Bool
  par_inj : ∀ j j', par j = par j' → sgn j = sgn j' → j = j'
  par_child : ∀ j (j' : Fin k), par j = j'.succ → sgn j = false
  marked : Fin m ↪ NTSph k
  marked_not_nodal : ∀ i j, marked i ≠ NTSph.comp k (par j) (ntSignPt (sgn j)) ∧
    marked i ≠ NTSph.comp k j.succ (pt 2)

namespace SphTree

variable {m : ℕ} (T : SphTree m)

/-- The point `±e₂` (`vb.2`) of the component `vb.1`. -/
def endPt (vb : Fin (T.k + 1) × Bool) : NTSph T.k := NTSph.comp T.k vb.1 (ntSignPt vb.2)

/-- The two ends of the node `j`: `(par j, sgn j)` and `(j + 1, e₂)`. -/
def ends (j : Fin T.k) : (Fin (T.k + 1) × Bool) × (Fin (T.k + 1) × Bool) :=
  ((T.par j, T.sgn j), (j.succ, true))

theorem endPt_inj {vb vb' : Fin (T.k + 1) × Bool} : T.endPt vb = T.endPt vb' ↔ vb = vb' := by
  rw [endPt, endPt, NTSph.comp_inj, ntSignPt_injective.eq_iff, Prod.ext_iff]

/-- The nodal pairs `{endPt (ends j).1, endPt (ends j).2}`. -/
def nodeSet : Set (Sym2 (NTSph T.k)) :=
  range fun j => s(T.endPt (T.ends j).1, T.endPt (T.ends j).2)

/-- The ends of distinct nodes are distinct, and the two ends of a node are distinct. -/
theorem ends_inj {j j' : Fin T.k} {a a' : Bool}
    (h : T.endPt (bif a then (T.ends j).2 else (T.ends j).1) =
      T.endPt (bif a' then (T.ends j').2 else (T.ends j').1)) : j = j' ∧ a = a' := by
  rw [endPt_inj] at h
  cases a <;> cases a' <;> simp only [cond_true, cond_false, ends, Prod.mk.injEq] at h
  · exact ⟨T.par_inj j j' h.1 h.2, rfl⟩
  · exact absurd (T.par_child j j' h.1) (by rw [h.2]; decide)
  · exact absurd (T.par_child j' j h.1.symm) (by rw [← h.2]; decide)
  · exact ⟨Fin.succ_injective _ h.1, rfl⟩

theorem mem_nodeSet_iff {x : NTSph T.k} {p : Sym2 (NTSph T.k)} (hp : p ∈ T.nodeSet) :
    x ∈ p ↔ ∃ j a, p = s(T.endPt (T.ends j).1, T.endPt (T.ends j).2) ∧
      x = T.endPt (bif a then (T.ends j).2 else (T.ends j).1) := by
  obtain ⟨j, rfl⟩ := hp
  constructor
  · intro hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [⟨j, false, rfl, rfl⟩, ⟨j, true, rfl, rfl⟩]
  · rintro ⟨j', a, h, rfl⟩
    rw [h]
    cases a
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

theorem connected : ConnectedSpace (Quot fun x y : NTSph T.k => s(x, y) ∈ T.nodeSet) := by
  let r := fun x y : NTSph T.k => s(x, y) ∈ T.nodeSet
  have hq : Continuous (Quot.mk r) := continuous_quot_mk
  have hcon : ∀ v, IsConnected (range (Quot.mk r ∘ NTSph.comp T.k v)) := fun v =>
    isConnected_range (hq.comp (NTSph.continuous_comp _ v))
  have key : ∀ (n : ℕ) (v : Fin (T.k + 1)), (v : ℕ) = n →
      range (Quot.mk r ∘ NTSph.comp T.k v) ⊆
        connectedComponent (Quot.mk r (NTSph.comp T.k 0 (pt 2))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      induction v using Fin.cases with
      | zero => exact (hcon 0).isPreconnected.subset_connectedComponent ⟨pt 2, rfl⟩
      | succ j =>
        have hlt : (T.par j : ℕ) < n := by rw [← hv]; exact T.par_lt j
        have hp := ih _ hlt (T.par j) rfl ⟨ntSignPt (T.sgn j), rfl⟩
        have hmeet : Quot.mk r (NTSph.comp T.k (T.par j) (ntSignPt (T.sgn j))) =
            Quot.mk r (NTSph.comp T.k j.succ (pt 2)) := Quot.sound ⟨j, rfl⟩
        rw [Function.comp_apply, hmeet] at hp
        rw [connectedComponent_eq hp]
        exact (hcon _).isPreconnected.subset_connectedComponent ⟨pt 2, rfl⟩
  refine connectedSpace_iff_connectedComponent.2 ⟨Quot.mk r (NTSph.comp T.k 0 (pt 2)), ?_⟩
  refine eq_univ_of_forall fun q => ?_
  induction q using Quot.ind with
  | mk y =>
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    exact key _ v rfl ⟨z, rfl⟩

/-- **The tree of spheres as a noded Riemann surface** (Memoir Definition 1.2). -/
abbrev X : NodalSurface m where
  S := NTSph T.k
  j := NTSph.ntJ T.k
  marked := T.marked
  nodes := T.nodeSet
  finite_nodes := finite_range _
  not_diag p hp := by
    obtain ⟨j, rfl⟩ := hp
    rw [Sym2.mk_isDiag_iff]
    intro h
    have := (T.ends_inj (j := j) (j' := j) (a := false) (a' := true) h).2
    exact Bool.false_ne_true this
  disjoint p hp q hq x hxp hxq := by
    obtain ⟨j, a, rfl, rfl⟩ := (T.mem_nodeSet_iff hp).1 hxp
    obtain ⟨j', a', rfl, h⟩ := (T.mem_nodeSet_iff hq).1 hxq
    rw [(T.ends_inj h).1]
  marked_not_nodal i p hp hx := by
    obtain ⟨j, a, -, h⟩ := (T.mem_nodeSet_iff hp).1 hx
    cases a
    exacts [(T.marked_not_nodal i j).1 h, (T.marked_not_nodal i j).2 h]
  connected := T.connected

theorem X_S : T.X.S = NTSph T.k := rfl

theorem X_nodes : T.X.nodes = T.nodeSet := rfl

/-- The nodal points are the ends of the nodes. -/
theorem mem_nodalPts_iff {x : T.X.S} :
    x ∈ T.X.nodalPts ↔ ∃ j a, x = T.endPt (bif a then (T.ends j).2 else (T.ends j).1) := by
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨j, a, -, h⟩ := (T.mem_nodeSet_iff hp).1 hx
    exact ⟨j, a, h⟩
  · rintro ⟨j, a, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, (T.mem_nodeSet_iff ⟨j, rfl⟩).2 ⟨j, a, rfl, rfl⟩⟩

theorem exists_endPt_of_nodal {x : T.X.S} (hx : x ∈ T.X.nodalPts) :
    ∃ vb, x = T.endPt vb := by
  obtain ⟨j, a, rfl⟩ := T.mem_nodalPts_iff.1 hx
  exact ⟨_, rfl⟩

/-- **At most two nodal points on each component**, `e₂` and `-e₂`: the nodal points of the
component `v` are among the two points `endPt (v, b)`. -/
theorem nodal_on_comp {v : Fin (T.k + 1)} {z : S2} (hx : NTSph.comp T.k v z ∈ T.X.nodalPts) :
    z = ntSignPt true ∨ z = ntSignPt false := by
  obtain ⟨vb, h⟩ := T.exists_endPt_of_nodal hx
  rw [endPt, NTSph.comp_inj] at h
  rw [h.2]
  cases vb.2 <;> simp

/-- The charts of `T.X` are onto `ℝ²`. -/
theorem chartsOnto : ChartsOnto T.X := NTSph.target_univ T.k

/-! ## 4. The neck charts -/

/-- **The neck chart** at a point: `σ₋₁` (centred at `e₂`) or `σ₁` (centred at `-e₂`), by the
hemisphere of the point, on its component. -/
def nodeChart (y : T.X.S) : OpenPartialHomeomorph T.X.S ℂ :=
  NTSph.liftChart T.k (NTSph.proj T.k y).1 (ntSgnChart (NTSph.proj T.k y).2)

theorem nodeChart_endPt (vb : Fin (T.k + 1) × Bool) :
    T.nodeChart (T.endPt vb) = NTSph.liftChart T.k vb.1 (ntSgnHol vb.2) := by
  rw [nodeChart, endPt, NTSph.proj_comp, ntSgnChart_signPt]

/-- The lift of `ntSgnHol b` to the component `v` is a holomorphic chart centred at
`endPt (v, b)`. -/
theorem isHolChart_liftChart (vb : Fin (T.k + 1) × Bool) :
    T.X.IsHolChart (NTSph.liftChart T.k vb.1 (ntSgnHol vb.2)) (T.endPt vb) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [NTSph.liftChart_source]
    exact ⟨_, ntSgnHol_mem_source vb.2, rfl⟩
  · rw [endPt, NTSph.liftChart_apply, ntSgnHol_signPt]
  · intro y hy
    rw [NTSph.liftChart_source] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hh := ntSgnHol_holo vb.2 z hz
    have e := NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, ℂ)) T.k vb.1
      (NTSph.liftChart T.k vb.1 (ntSgnHol vb.2) : NTSph T.k → ℂ) z
    rw [NTSph.liftChart_comp] at e
    refine ⟨?_, fun w => ?_⟩
    · change MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ)
        (NTSph.liftChart T.k vb.1 (ntSgnHol vb.2) : NTSph T.k → ℂ) (NTSph.comp T.k vb.1 z)
      rw [NTSph.mdifferentiableAt_comp_iff, NTSph.liftChart_comp]
      exact hh.1
    · change (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ)
          (NTSph.liftChart T.k vb.1 (ntSgnHol vb.2) : NTSph T.k → ℂ) (NTSph.comp T.k vb.1 z)
          ((NTSph.ntJ T.k).J (NTSph.comp T.k vb.1 z) w)) = Complex.I *
        (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ)
          (NTSph.liftChart T.k vb.1 (ntSgnHol vb.2) : NTSph T.k → ℂ) (NTSph.comp T.k vb.1 z) w)
      rw [e, NTSph.ntJ_comp]
      exact hh.2 w

/-- **The neck charts are holomorphic charts centred at the nodal points.** -/
theorem isHolChart_nodeChart (x : T.X.S) (hx : x ∈ T.X.nodalPts) :
    T.X.IsHolChart (T.nodeChart x) x := by
  obtain ⟨vb, rfl⟩ := T.exists_endPt_of_nodal hx
  rw [nodeChart_endPt]
  exact T.isHolChart_liftChart vb

theorem nodeChart_target (y : T.X.S) : (T.nodeChart y).target = univ := by
  rw [nodeChart, NTSph.liftChart_target]
  exact ntSgnHol_target _

theorem contMDiffAt_nodeChart (y : T.X.S) :
    ∀ y' ∈ (T.nodeChart y).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (T.nodeChart y) y' :=
  NTSph.contMDiffAt_liftChart (ntSgnHol_contMDiffAt _)

theorem contMDiff_nodeChart_symm (y : T.X.S) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (T.nodeChart y).symm :=
  NTSph.contMDiff_liftChart_symm (ntSgnHol_contMDiff_symm _)

/-- Neck charts at points of distinct components have disjoint sources. -/
theorem disjoint_nodeChart {y y' : T.X.S} (h : (NTSph.proj T.k y).1 ≠ (NTSph.proj T.k y').1) :
    Disjoint (T.nodeChart y).source (T.nodeChart y').source :=
  NTSph.disjoint_liftChart h

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The neck charts of `A` are the charts `nodeChart`. -/
def IsStdNeck {q : Q} (A : SectionAtlas (E := E) T.X (fun _ => q)) : Prop :=
  ∀ j, A.hol j = T.nodeChart (A.node j)

/-- **Witness**: the constant map from a tree of spheres has an atlas with the neck charts
`nodeChart`. -/
theorem exists_stdNeck_atlas (q : Q) :
    ∃ A : SectionAtlas (E := E) T.X (fun _ => q), T.IsStdNeck A :=
  exists_sectionAtlas_of_charts T.X _ continuous_const T.nodeChart T.isHolChart_nodeChart

/-- An atlas with the neck charts `nodeChart`, one neck chart at each nodal point, and closed
discs `r² ≤ 1/8` off the nodal points. -/
theorem exists_stdNeck_atlas_glue (q : Q) :
    ∃ A : SectionAtlas (E := E) T.X (fun _ => q), T.IsStdNeck A ∧ Injective A.node ∧
      ∀ i, ∀ p ∈ closedDisc, ∀ j, T.X.discPt (A.center i) (A.ε i) p ≠ A.node j :=
  exists_sectionAtlas_glue T.X _ continuous_const T.nodeChart T.isHolChart_nodeChart

theorem neckSmooth_of_isStdNeck {q : Q} {A : SectionAtlas (E := E) T.X (fun _ => q)}
    (hA : T.IsStdNeck A) : NeckSmooth A := fun j ζ _ => by
  rw [hA j]
  exact (T.contMDiff_nodeChart_symm _).mdifferentiableAt (by simp)

end Atlas

end SphTree

end GWMemoir
