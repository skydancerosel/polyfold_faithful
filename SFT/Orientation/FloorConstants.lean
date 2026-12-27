import SFT.Orientation.VariationsFaceAssemble
import SFT.Orientation.BreakCorr
import SFT.Orientation.FaceChartPar
import SFT.Orientation.PointConst

/-!
# The constants of the two floors and the direction at the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `X'` be a chart centred at a building with two floors. An element of a floor, that is, constants at its ends and a section, and a direction `v` in the space of the maps of `X'` correspond to each other if the element has the values of the derivative of the maps in the direction `v`, up to a shift of the floor.

* `ChartData.IsPartDir`: this relation.
* **`ChartData.IsPartDir.const`**: then the constants of the element at an end are those of the direction, up to the shift. This follows from the limits at the ends.
* **`ChartData.IsPartDir.iface`**: at an interface the difference of the constants of the upper and of the lowest floor, in the coordinates `ζ = b + i A λ`, is `(s₁ - s₀ + ċ' - ċ, T ϑ̇)`, where `s₁`, `s₀` are the shifts, `(ċ, ċ', ṁ, ϑ̇)` the parameters of the direction at the interface.
* **`ChartData.floors_const`**: the comparison of the constants of the two floors with the direction at a point near the building, in the form which is used in `CentreSetup.NearFaceCon.isFloorGluing`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

namespace ChartData

variable {X : ChartData δ} [∀ i, Fintype (X.floorPart.sys i).Γ] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {D : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}

variable (𝒜 h D) in
/-- **The element `w` of the part `i` corresponds to the direction `v`**: at all points without weights its value is the derivative of the maps of the chart at the centre in the direction `v`, up to the shift `s_k` on the floor `k`. -/
def IsPartDir (i : Bool) (w : Dom ((X.floorPart.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) (v : (ZSp δ X.hB X.N) 0) (s : Fin (X.B.top + 1) → ℝ) : Prop :=
  ∀ y, X.floorPart.val i y ∉ (endSystem δ X.hB).pts → cvT X.N (fullEv 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) y w) =
    derMap X.𝓕.𝔅 X.L X.v₀ (X.floorPart.val i y) v + (s (flo X.hB (X.floorPart.val i y)), 0)

variable {i : Bool} {w : Dom ((X.floorPart.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)} {v : (ZSp δ X.hB X.N) 0} {s : Fin (X.B.top + 1) → ℝ}

/-- **The constants of a part are those of the direction**, up to the shift of the floor. -/
theorem IsPartDir.const (hw : IsPartDir 𝒜 h D i w v s) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (y : (X.floorPart.sys i).Γ) (e : PEnd X.B) (he : X.floorPart.val i y.1 = e.pt) :
    w.1 y = ((endConst (ZSp.par v) e).1 + s (flo X.hB e.pt), (endConst (ZSp.par v) e).2) := by
  let W := endSystem δ X.hB
  let hr := X.floorPart.restr_map h i
  have hU : ∀ k, X.endPts e k ∈ X.floorPart.U i := fun k => by
    refine (X.mem_floorPart _ i).2 ((congrArg X.isUpper (X.flo_endPts e k)).trans ?_)
    exact (X.mem_floorPart e.pt i).1 (he ▸ pval_mem (hU := X.floorPart.closed i) y.1)
  choose ys hys using fun k => exists_pval (hU := X.floorPart.closed i) (hU k)
  have hys' : ∀ k, X.floorPart.val i (ys k) = X.endPts e k := hys
  have hA : (X.floorPart.choice D i y).A = e.sgn * perOf X.B e.pt := by
    have h1 : (⟨X.floorPart.val i y.1, y.2⟩ : W.Γ) = ⟨e.pt, e.pt_mem⟩ := Subtype.ext he
    exact (congrArg (fun z => (D z).A) h1).trans (X.slope_eq_period hB D e)
  have hA0 : e.sgn * perOf X.B e.pt ≠ 0 := mul_ne_zero (by rcases e.isEndSign with h | h <;> rw [h] <;> norm_num) (perOf_pos (B := X.B) e.pt).ne'
  -- the points of the part approach the end
  have a1 : Tendsto ys atTop (𝓝[≠] y.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k h1 => X.endPts_notMem e k ?_⟩
    · refine (isOpenEmbedding_pval (hU := X.floorPart.closed i)).tendsto_nhds_iff.2 ((X.tendsto_endPts e).congr' ?_ |>.trans (le_of_eq (congrArg 𝓝 he.symm)))
      exact Eventually.of_forall fun k => (hys k).symm
    · rw [← hys' k, show ys k = y.1 from h1, he]
      exact e.pt_mem
  have a0 : ∀ᶠ k in atTop, X.endPts e k ∉ W.pts := by
    have h1 : IsClosed (W.pts \ {e.pt}) := (W.finite_pts.subset sdiff_subset).isClosed
    filter_upwards [(X.tendsto_endPts e).eventually (h1.isOpen_compl.mem_nhds fun h2 => h2.2 rfl)] with k hk h2
    exact hk ⟨h2, fun h3 => X.endPts_notMem e k ((show X.endPts e k = e.pt from h3) ▸ e.pt_mem)⟩
  let q : Q := X.loopPt e (ZSp.par X.v₀)
  let R : Q → Fin X.N → ℝ := fun q => tanMap E (emC X.L) q (H.reeb q)
  have a2 : Tendsto (fun k => X.B.u (X.floorPart.val i (ys k))) atTop (𝓝 q) := by
    refine X.L.embedding.tendsto_nhds_iff.2 ((X.tendsto_mapOf_free X.v₀ e).congr fun k => ?_)
    exact (congrArg Prod.snd (X.h₀.1 _ (X.endPts_notMem e k))).trans (congrArg (fun z => X.L.emb (X.B.u z)) (hys' k).symm)
  have hR : Continuous R := by
    have h1 : Continuous fun q => (𝒜.A (emC X.L q) (1, 0)).2 := continuous_snd.comp ((𝒜.smooth_A.continuous.comp 𝒜.emb.contMDiff.continuous).clm_apply continuous_const)
    exact h1.congr fun q => congrArg Prod.snd (𝒜.A_one q)
  let ev : ℕ → ℝ × (Fin X.N → ℝ) := fun k => fullEv 0 (isMatched_mapBundle 𝒜 hr) ((X.floorPart.choice D i).fields 𝒜 hr) (le_refl 2) (ys k) w
  have a3 : Tendsto (fun k => constSec H (emC X.L) (fun z => X.B.u (X.floorPart.val i z)) ((w.1 y).1, (w.1 y).2 * (X.floorPart.choice D i y).A) (ys k) - ev k) atTop (𝓝 0) :=
    (tendsto_fullEv 𝒜 hr (X.floorPart.choice D i) (le_refl 2) 0 w y).comp a1
  have a4 : Tendsto ev atTop (𝓝 ((w.1 y).1, ((w.1 y).2 * (X.floorPart.choice D i y).A) • R q)) := by
    have h1 : Tendsto (fun k => constSec H (emC X.L) (fun z => X.B.u (X.floorPart.val i z)) ((w.1 y).1, (w.1 y).2 * (X.floorPart.choice D i y).A) (ys k)) atTop (𝓝 ((w.1 y).1, ((w.1 y).2 * (X.floorPart.choice D i y).A) • R q)) :=
      tendsto_const_nhds.prodMk_nhds (((hR.tendsto q).comp a2).const_smul _)
    have h2 := h1.sub a3
    rw [sub_zero] at h2
    exact h2.congr fun k => sub_sub_cancel _ _
  have a5 := (((cvT X.N).continuous.tendsto _).comp a4)
  have a6 := (X.tendsto_derMap_free X.v₀ v e).add_const ((s (flo X.hB e.pt), 0) : ℝ × RN X.N)
  have a7 := tendsto_nhds_unique a5 (a6.congr' (a0.mono fun k hk => by
    have h1 := hw (ys k) (by rw [hys']; exact hk)
    rw [hys', X.flo_endPts e k] at h1
    exact h1.symm))
  rw [cvT_apply] at a7
  have a8 : (w.1 y).1 = (endConst (ZSp.par v) e).1 + s (flo X.hB e.pt) := congrArg Prod.fst a7
  refine Prod.ext a8 ?_
  have b1 : ((w.1 y).2 * (X.floorPart.choice D i y).A) • X.reebN q = ((endConst (ZSp.par v) e).2 * (e.sgn * perOf X.B e.pt)) • X.reebN q :=
    ((map_smul (crdN X.N).symm _ (R q)).symm.trans (congrArg Prod.snd a7)).trans (add_zero _)
  have b2 := smul_left_injective ℝ (X.reebN_ne_zero q) b1
  rw [hA] at b2
  exact mul_right_cancel₀ hA0 b2

/-! ## 2. The constants of the two floors -/

/-- **The constants at an interface**: in the coordinates `(b, A λ)` the difference of the constants of the upper and of the lowest floor is `(s₁ - s₀ + ċ' - ċ, T ϑ̇)`. -/
theorem IsPartDir.iface {w₂ : Dom ((X.floorPart.sys true).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h true)) (le_refl 2)} {w₁ : Dom ((X.floorPart.sys false).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h false)) (le_refl 2)}
    (hw₂ : IsPartDir 𝒜 h D true w₂ v s) (hw₁ : IsPartDir 𝒜 h D false w₁ v s) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) (y₂ : (X.floorPart.sys true).Γ) (y₁ : (X.floorPart.sys false).Γ) (h₂ : X.floorPart.val true y₂.1 = z.1.2) (h₁ : X.floorPart.val false y₁.1 = z.1.1) :
    (((w₂.1 y₂).1, (w₂.1 y₂).2 * (X.floorPart.choice D true y₂).A) : ℝ × ℝ) - ((w₁.1 y₁).1, (w₁.1 y₁).2 * (X.floorPart.choice D false y₁).A) =
      ((s (ifaceIdx X.hB z).succ - s (ifaceIdx X.hB z).castSucc) + ((ifPar X.hB z v).2.1 - (ifPar X.hB z v).1), perOf X.B z.1.1 * (ifPar X.hB z v).2.2.2) := by
  have eT : perOf X.B z.1.2 = perOf X.B z.1.1 := by rw [perOf, perOf, X.hB.orbit_iface _ _ z.2]
  have ek : covOf X.B z.1.2 = covOf X.B z.1.1 := by rw [covOf, covOf, X.hB.orbit_iface _ _ z.2]
  have e₂ : flo X.hB z.1.2 = (ifaceIdx X.hB z).succ := Fin.ext z.2.2
  have e₁ : flo X.hB z.1.1 = (ifaceIdx X.hB z).castSucc := Fin.ext rfl
  have a₂ : (X.floorPart.choice D true y₂).A = -1 * perOf X.B z.1.1 := by
    have h3 : (⟨X.floorPart.val true y₂.1, y₂.2⟩ : (endSystem δ X.hB).Γ) = ⟨PEnd.pt (B := X.B) (.inr (.inl z)), PEnd.pt_mem (.inr (.inl z))⟩ := Subtype.ext h₂
    exact ((congrArg (fun z => (D z).A) h3).trans (X.slope_eq_period hB D (.inr (.inl z)))).trans (congrArg (-1 * ·) eT)
  have a₁ : (X.floorPart.choice D false y₁).A = 1 * perOf X.B z.1.1 := by
    have h3 : (⟨X.floorPart.val false y₁.1, y₁.2⟩ : (endSystem δ X.hB).Γ) = ⟨PEnd.pt (B := X.B) (.inl z), PEnd.pt_mem (.inl z)⟩ := Subtype.ext h₁
    exact (congrArg (fun z => (D z).A) h3).trans (X.slope_eq_period hB D (.inl z))
  have b₂ := hw₂.const hB y₂ (.inr (.inl z)) h₂
  have b₁ := hw₁.const hB y₁ (.inl z) h₁
  rw [endConst_upper, show PEnd.pt (B := X.B) (.inr (.inl z)) = z.1.2 from rfl, e₂, ek] at b₂
  rw [endConst_lower, show PEnd.pt (B := X.B) (.inl z) = z.1.1 from rfl, e₁] at b₁
  have hk := covOf_ne_zero (B := X.B) z.1.1
  rw [a₂, a₁, b₂, b₁]
  refine Prod.ext ?_ ?_
  · change ((ZSp.par v).1 z).2.1 + _ - (((ZSp.par v).1 z).1 + _) = _ + (((ZSp.par v).1 z).2.1 - ((ZSp.par v).1 z).1)
    ring
  · change -(((ZSp.par v).1 z).2.2.1 + covOf X.B z.1.1 * ((ZSp.par v).1 z).2.2.2) / covOf X.B z.1.1 * (-1 * perOf X.B z.1.1) - ((ZSp.par v).1 z).2.2.1 / covOf X.B z.1.1 * (1 * perOf X.B z.1.1) = perOf X.B z.1.1 * ((ZSp.par v).1 z).2.2.2
    field_simp
    ring

/-- The ends of the two parts at an interface, for a building with two floors. -/
theorem exists_ifaceEnds (ht : X.B.top = 1) {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} (hpF : ∀ i (y : (X.floorPart.sys i).Γ), pF i y ↔ X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos) (z : IfacePair X.B) :
    (∃ y : {y // pF true y}, X.floorPart.val true y.1.1 = z.1.2) ∧ ∃ y : {y // pF false y}, X.floorPart.val false y.1.1 = z.1.1 := by
  have key : ∀ (i : Bool) (e : PEnd X.B), X.isUpper (flo X.hB e.pt) = i → e.pt ∉ X.B.neg ∪ X.B.pos → ∃ y : {y // pF i y}, X.floorPart.val i y.1.1 = e.pt := fun i e he hf => by
    obtain ⟨y, hy⟩ := exists_pval (hU := X.floorPart.closed i) ((X.mem_floorPart e.pt i).2 he)
    have hy' : X.floorPart.val i y = e.pt := hy
    have h1 : X.floorPart.val i y ∈ X.B.punct := hy' ▸ e.pt_mem
    exact ⟨⟨⟨y, h1⟩, (hpF i ⟨y, h1⟩).2 (hy' ▸ hf)⟩, hy'⟩
  have hn : ∀ x ∈ (NodedSurface.sigma X.Y).nodalPts, x ∉ X.B.neg ∪ X.B.pos := fun x hx hf => Set.disjoint_left.1 X.hB.free_nodal (hf.elim (fun h => Or.inl (Or.inl h)) Or.inr) hx
  have hl := (ifaceIdx X.hB z).2
  refine ⟨key true (.inr (.inl z)) (decide_eq_true ?_) (hn _ ⟨_, z.2.1, Sym2.mem_mk_right _ _⟩), key false (.inl z) (decide_eq_false ?_) (hn _ ⟨_, z.2.1, Sym2.mem_mk_left _ _⟩)⟩
  · change 0 < X.B.floor z.1.2
    rw [z.2.2]; exact Nat.succ_pos _
  · change ¬0 < X.B.floor z.1.1
    have : X.B.floor z.1.1 < X.B.top := hl
    omega

section Floors

variable [IsEmpty (FloorNode X.B)] {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)] (hpF : ∀ i (y : (X.floorPart.sys i).Γ), pF i y ↔ X.floorPart.val i y.1 ∉ X.B.neg ∪ X.B.pos)
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (θ : ∀ i, K ≃L[ℝ] ({y // pF i y} → ℝ × ℝ)) (ζK : K ≃L[ℝ] (IfacePair X.B → ℝ × ℝ))

/-- **The constants of the elements of the two floors, compared with a direction `t`** at a point `p₀` of the chart: the relations `hz`, `hf₂`, `hf₁` of `CentreSetup.NearFaceCon.isFloorGluing`. The elements have the sections `σ₂`, `σ₁`, the constants `q₂`, `q₁` at the free ends and `k₂`, `k₁` at the interface, read by `θ`.
They correspond to a direction `v` with the shifts `s_k = ds_k(ṙ) - ds_j(ṙ) + m` of the floors, and `t` has the same `c' - c`, `ϑ` and constants at the free ends as `v` (`he`, see `FaceChart.endRead_scDeriv`). `ζK` reads the constants in the coordinates `ζ = b + i A λ`, from both sides (`hζ₂`, `hζ₁`). -/
theorem floors_const (ht : X.B.top = 1) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ)
    (hζ₂ : ∀ k z (y : {y // pF true y}), X.floorPart.val true y.1.1 = z.1.2 → ζK k z = ((θ true k y).1, (θ true k y).2 * (X.floorPart.choice D true y.1).A))
    (hζ₁ : ∀ k z (y : {y // pF false y}), X.floorPart.val false y.1.1 = z.1.1 → ζK k z = ((θ false k y).1, (θ false k y).2 * (X.floorPart.choice D false y.1).A))
    {p₀ t : X.Sp 0} (hr : ∀ l, p₀.1.1 l ≠ 0) {j : Fin (X.B.top + 1)} {m : ℝ} (he : endRead (ZSp.par t.1.2.2) = endRead (ZSp.par v)) (hs : ∀ k, s k = X.shDer p₀.1.1 k t.1.1 - X.shDer p₀.1.1 j t.1.1 + m)
    {k₂ k₁ : K} {q₂ : {y // ¬pF true y} → ℝ × ℝ} {q₁ : {y // ¬pF false y} → ℝ × ℝ} {σ₂ σ₁} (hw₂ : IsPartDir 𝒜 h D true ((endSplit (pF true)).symm (q₂, θ true k₂), σ₂) v s) (hw₁ : IsPartDir 𝒜 h D false ((endSplit (pF false)).symm (q₁, θ false k₁), σ₁) v s) :
    (∀ z, ζK (k₂ - k₁) z = (deriv Neck.expProfile (p₀.1.1 (ifaceIdx X.hB z)) * t.1.1 (ifaceIdx X.hB z) + ((ifPar X.hB z t.1.2.2).2.1 - (ifPar X.hB z t.1.2.2).1), perOf X.B z.1.1 * (ifPar X.hB z t.1.2.2).2.2.2)) ∧
      (∀ y, q₂ y = freeCst hpF j p₀ t true y + (m, 0)) ∧ ∀ y, q₁ y = freeCst hpF j p₀ t false y + (m, 0) := by
  have hc : ∀ (i : Bool) (q : {y // ¬pF i y} → ℝ × ℝ) (k : {y // pF i y} → ℝ × ℝ) (y : {y // pF i y}), (endSplit (pF i)).symm (q, k) y.1 = k y := fun i q k y => congrFun (congrArg Prod.snd ((endSplit (pF i)).apply_symm_apply (q, k))) y
  have hc' : ∀ (i : Bool) (q : {y // ¬pF i y} → ℝ × ℝ) (k : {y // pF i y} → ℝ × ℝ) (y : {y // ¬pF i y}), (endSplit (pF i)).symm (q, k) y.1 = q y := fun i q k y => congrFun (congrArg Prod.fst ((endSplit (pF i)).apply_symm_apply (q, k))) y
  have free : ∀ (i : Bool) (q : {y // ¬pF i y} → ℝ × ℝ) (k : {y // pF i y} → ℝ × ℝ) (σ), IsPartDir 𝒜 h D i ((endSplit (pF i)).symm (q, k), σ) v s → ∀ y, q y = freeCst hpF j p₀ t i y + (m, 0) := fun i q k σ hw y => by
    have h1 := hw.const hB y.1 (.inr (.inr (ChartData.freeParts hpF ⟨i, y⟩))) rfl
    have h2 : endConst (ZSp.par t.1.2.2) (.inr (.inr (ChartData.freeParts hpF ⟨i, y⟩))) = endConst (ZSp.par v) (.inr (.inr (ChartData.freeParts hpF ⟨i, y⟩))) := by
      have h3 := congrFun (congrArg Prod.snd he) (ChartData.freeParts hpF ⟨i, y⟩)
      exact congrArg (fun P : ℝ × ℝ => ((P.1, PEnd.sgn (B := X.B) (.inr (.inr (ChartData.freeParts hpF ⟨i, y⟩))) * P.2 / covOf X.B (ChartData.freeParts hpF ⟨i, y⟩).1) : ℝ × ℝ)) h3
    refine ((hc' i q k y).symm.trans h1).trans ?_
    rw [hs, freeCst, h2]
    exact Prod.ext (add_assoc _ _ _).symm (add_zero _).symm
  refine ⟨fun z => ?_, free true q₂ _ σ₂ hw₂, free false q₁ _ σ₁ hw₁⟩
  obtain ⟨⟨y₂, h₂⟩, ⟨y₁, h₁⟩⟩ := X.exists_ifaceEnds ht hpF z
  have h3 := hw₂.iface hw₁ hB z y₂.1 y₁.1 h₂ h₁
  dsimp only at h3
  rw [hc, hc, ← hζ₂ k₂ z y₂ h₂, ← hζ₁ k₁ z y₁ h₁] at h3
  rw [map_sub, Pi.sub_apply, h3, hs, hs, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, X.shDer_succ hr]
  have h4 := congrFun (congrArg Prod.fst he) z
  exact Prod.ext (congrArg (_ + ·) (congrArg Prod.fst h4).symm) (congrArg (_ * ·) (congrArg Prod.snd h4).symm)

end Floors

end ChartData

end All

end SFT
