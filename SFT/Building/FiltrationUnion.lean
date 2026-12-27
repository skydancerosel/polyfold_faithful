import SFT.Building.FiltrationSlab
import SFT.Building.BuildingTower

/-!
# Unions of stable buildings and trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 and 3.4.

* **`Building.side α β`**: two buildings of the same height side by side. The floor `i` of the union consists of the floors `i` of `α` and `β`. `inv_side`: `t(α ⊔ β) = t(α) + t(β)`; `isHolomorphic_side`.
* **`isHolomorphic_cylinder`**: the trivial cylinder `(s, t) ↦ (Ts, γ(kt))` over a periodic orbit `([γ], T, k)` is `J̃`-holomorphic.
* **`Building.exists_add_cyl`**: to a holomorphic building one can add trivial cylinders over given periodic orbits on all floors; the result is a holomorphic building of the same height with the invariant `t(α) + (0, 0, 0, s, s)`.
* **`Building.exists_add`**: for holomorphic buildings `α`, `β` there is a holomorphic building with the invariant `t(α) + t(β)`, whose height is the sum of the heights: first the floors of `α`, then those of `β`, completed by
  trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

/-! ## 1. Two buildings side by side -/

section Side

variable {k : ℕ} {δ : OrbitsStar H → ℝ} (α β : Building H k δ)

/-- The disjoint union of the surfaces. -/
def sideDom : NodedSurface :=
  NodedSurface.disj (two α β) ∅ finite_empty (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)

/-- The inclusion of the first surface. -/
def sideL (y : α.dom.S) : (sideDom α β).S := (⟨false, y⟩ : Σ b, (two α β b).S)

/-- The inclusion of the second surface. -/
def sideR (y : β.dom.S) : (sideDom α β).S := (⟨true, y⟩ : Σ b, (two α β b).S)

variable {α β}

theorem side_cases (x : (sideDom α β).S) : (∃ y, x = sideL α β y) ∨ ∃ y, x = sideR α β y := by
  obtain ⟨(_ | _), y⟩ := x
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

theorem sideL_injective : Injective (sideL α β) := fun _ _ h => sigma_mk_injective (β := fun b => (two α β b).S) (i := false) h

theorem sideR_injective : Injective (sideR α β) := fun _ _ h => sigma_mk_injective (β := fun b => (two α β b).S) (i := true) h

theorem sideL_ne_sideR (y : α.dom.S) (y' : β.dom.S) : sideL α β y ≠ sideR α β y' := fun h =>
  Bool.false_ne_true (congrArg (fun x : Σ b, (two α β b).S => x.1) h)

theorem isEmb_sideL : NodedSurface.IsEmb (X := sideDom α β) (Y := α.dom) (sideL α β) := NodedSurface.isEmb_inj (𝒴 := two α β) false

theorem isEmb_sideR : NodedSurface.IsEmb (X := sideDom α β) (Y := β.dom) (sideR α β) := NodedSurface.isEmb_inj (𝒴 := two α β) true

theorem tm_sideL (y : α.dom.S) : tm α.dom (sideDom α β) (sideL α β) y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_inj (𝒴 := two α β) false y

theorem tm_sideR (y : β.dom.S) : tm β.dom (sideDom α β) (sideR α β) y = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_inj (𝒴 := two α β) true y

theorem mem_nodes_side {x x' : (sideDom α β).S} : s(x, x') ∈ (sideDom α β).nodes ↔ (∃ y y', s(y, y') ∈ α.dom.nodes ∧ x = sideL α β y ∧ x' = sideL α β y') ∨
    ∃ y y', s(y, y') ∈ β.dom.nodes ∧ x = sideR α β y ∧ x' = sideR α β y' := by
  constructor
  · rintro (⟨(_ | _), q, hq, h⟩ | h)
    · induction q using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨a, b, hq, rfl, rfl⟩
        · exact Or.inl ⟨b, a, Eq.mp (congrArg (· ∈ (two α β _).nodes) Sym2.eq_swap) hq, rfl, rfl⟩
    · induction q using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨a, b, hq, rfl, rfl⟩
        · exact Or.inr ⟨b, a, Eq.mp (congrArg (· ∈ (two α β _).nodes) Sym2.eq_swap) hq, rfl, rfl⟩
    · exact h.elim
  · rintro (⟨y, y', h, rfl, rfl⟩ | ⟨y, y', h, rfl, rfl⟩)
    · exact Or.inl ⟨false, _, h, rfl⟩
    · exact Or.inl ⟨true, _, h, rfl⟩

theorem mem_nodes_sideL {y y' : α.dom.S} : s(sideL α β y, sideL α β y') ∈ (sideDom α β).nodes ↔ s(y, y') ∈ α.dom.nodes := by
  rw [mem_nodes_side]
  constructor
  · rintro (⟨a, b, h, h1, h2⟩ | ⟨a, b, h, h1, h2⟩)
    · rwa [sideL_injective h1, sideL_injective h2]
    · exact absurd h1 (sideL_ne_sideR _ _)
  · exact fun h => Or.inl ⟨y, y', h, rfl, rfl⟩

theorem mem_nodes_sideR {y y' : β.dom.S} : s(sideR α β y, sideR α β y') ∈ (sideDom α β).nodes ↔ s(y, y') ∈ β.dom.nodes := by
  rw [mem_nodes_side]
  constructor
  · rintro (⟨a, b, h, h1, h2⟩ | ⟨a, b, h, h1, h2⟩)
    · exact absurd h1.symm (sideL_ne_sideR _ _)
    · rwa [sideR_injective h1, sideR_injective h2]
  · exact fun h => Or.inr ⟨y, y', h, rfl, rfl⟩

theorem notMem_nodes_side (y : α.dom.S) (y' : β.dom.S) : s(sideL α β y, sideR α β y') ∉ (sideDom α β).nodes := fun h => by
  rcases mem_nodes_side.1 h with ⟨a, b, -, -, h2⟩ | ⟨a, b, -, h1, -⟩
  · exact sideL_ne_sideR _ _ h2.symm
  · exact sideL_ne_sideR _ _ h1

theorem notMem_nodes_side' (y : α.dom.S) (y' : β.dom.S) : s(sideR α β y', sideL α β y) ∉ (sideDom α β).nodes := fun h =>
  notMem_nodes_side y y' (by rw [Sym2.eq_swap]; exact h)

variable (α β) in
/-- The data of the union. -/
def sideData : BuildingData H (sideDom α β) where
  neg := {x | glueFun (α := α) (β := β) (· ∈ α.data.neg) (· ∈ β.data.neg) x}
  mark := {x | glueFun (α := α) (β := β) (· ∈ α.data.mark) (· ∈ β.data.mark) x}
  pos := {x | glueFun (α := α) (β := β) (· ∈ α.data.pos) (· ∈ β.data.pos) x}
  top := α.data.top
  floor := glueFun (α := α) (β := β) α.data.floor β.data.floor
  orbit := glueFun (α := α) (β := β) α.data.orbit β.data.orbit
  a := glueFun (α := α) (β := β) α.data.a β.data.a
  u := glueFun (α := α) (β := β) α.data.u β.data.u
  angle := glueFun (α := α) (β := β) (fun y => glueFun (α := α) (β := β) (α.data.angle y) fun _ => ∅) fun y => glueFun (α := α) (β := β) (fun _ => ∅) (β.data.angle y)

theorem agree_sideL : BuildingData.Agree (sideL α β) α.data (sideData α β) 0 where
  emb := isEmb_sideL
  floor _ := rfl
  nodes _ _ := mem_nodes_sideL
  node_mem y x h := by
    rcases side_cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact ⟨y', rfl⟩
    · exact absurd h.1 (notMem_nodes_side _ _)
  mark _ := Iff.rfl
  pos y := by
    refine or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨sideL α β y', mem_nodes_sideL.2 hy.1, hy.2⟩⟩
    rcases side_cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact ⟨y', mem_nodes_sideL.1 hx.1, hx.2⟩
    · exact absurd hx.1 (notMem_nodes_side _ _)
  neg y := by
    refine or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨sideL α β y', mem_nodes_sideL.2 hy.1, hy.2⟩⟩
    rcases side_cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact ⟨y', mem_nodes_sideL.1 hx.1, hx.2⟩
    · exact absurd hx.1 (notMem_nodes_side' _ _)
  orbit _ := rfl
  a _ := rfl
  u _ := rfl
  angle y y' := by rw [tm_sideL, tm_sideL]; rfl

theorem agree_sideR : BuildingData.Agree (sideR α β) β.data (sideData α β) 0 where
  emb := isEmb_sideR
  floor _ := rfl
  nodes _ _ := mem_nodes_sideR
  node_mem y x h := by
    rcases side_cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact absurd h.1 (notMem_nodes_side' _ _)
    · exact ⟨y', rfl⟩
  mark _ := Iff.rfl
  pos y := by
    refine or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨sideR α β y', mem_nodes_sideR.2 hy.1, hy.2⟩⟩
    rcases side_cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact absurd hx.1 (notMem_nodes_side' _ _)
    · exact ⟨y', mem_nodes_sideR.1 hx.1, hx.2⟩
  neg y := by
    refine or_congr Iff.rfl ⟨fun ⟨x, hx⟩ => ?_, fun ⟨y', hy⟩ => ⟨sideR α β y', mem_nodes_sideR.2 hy.1, hy.2⟩⟩
    rcases side_cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact absurd hx.1 (notMem_nodes_side _ _)
    · exact ⟨y', mem_nodes_sideR.1 hx.1, hx.2⟩
  orbit _ := rfl
  a _ := rfl
  u _ := rfl
  angle y y' := by rw [tm_sideR, tm_sideR]; rfl

theorem side_floor_node (x y : (sideDom α β).S) (h : s(x, y) ∈ (sideDom α β).nodes) :
    (sideData α β).floor x = (sideData α β).floor y ∨ (sideData α β).IsIface x y ∨ (sideData α β).IsIface y x := by
  rcases mem_nodes_side.1 h with ⟨y, y', h1, rfl, rfl⟩ | ⟨y, y', h1, rfl, rfl⟩
  · rw [agree_sideL.isIface_iff, agree_sideL.isIface_iff]; exact α.isBuilding.floor_node _ _ h1
  · rw [agree_sideR.isIface_iff, agree_sideR.isIface_iff]; exact β.isBuilding.floor_node _ _ h1

private theorem isBuilding_side_aux [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (ht : α.data.top = β.data.top) (C : ∀ b, BuildingData H (two α β b)) (ι : ∀ b, (two α β b).S → (sideDom α β).S)
    (h : ∀ b, BuildingData.Agree (ι b) (C b) (sideData α β) 0) (hC : ∀ b, (C b).IsBuilding k δ) (h0 : ι false = sideL α β) (h1 : ι true = sideR α β) :
    (sideData α β).IsBuilding k δ := by
  refine BuildingData.IsBuilding.of_cover (s := fun _ => 0) h hC (fun x => ?_) hk hδ ?_ (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) side_floor_node (fun x x' hx => ?_) (fun x x' hx hr => ?_) fun i hi => ?_
  · rcases side_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨false, y, congrFun h0 y⟩
    · exact ⟨true, y, congrFun h1 y⟩
  · refine disjoint_left.2 fun x hx ⟨p, hp, hxp⟩ => ?_
    obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.1 hxp
    rcases mem_nodes_side.1 hp with ⟨y, y', h1, rfl, rfl⟩ | ⟨y, y', h1, rfl, rfl⟩
    · exact (show y ∈ _ → y ∉ _ from fun h => disjoint_left.1 α.isBuilding.free_nodal h) hx ⟨_, h1, Sym2.mem_mk_left _ _⟩
    · exact (show y ∈ _ → y ∉ _ from fun h => disjoint_left.1 β.isBuilding.free_nodal h) hx ⟨_, h1, Sym2.mem_mk_left _ _⟩
  · rcases side_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact α.isBuilding.floor_le y
    · exact (β.isBuilding.floor_le y).trans_eq ht.symm
  · rcases side_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact α.isBuilding.floor_neg y hx
    · exact β.isBuilding.floor_neg y hx
  · rcases side_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact α.isBuilding.floor_pos y hx
    · exact (β.isBuilding.floor_pos y hx).trans ht.symm
  · rcases side_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases side_cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · rw [agree_sideL.isIface_iff] at hx; exact α.isBuilding.angle_empty y y' hx
    · rfl
    · rfl
    · rw [agree_sideR.isIface_iff] at hx; exact β.isBuilding.angle_empty y y' hx
  · rcases side_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases side_cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact absurd ⟨y', congrFun h0 y'⟩ (hr false ⟨y, congrFun h0 y⟩)
    · exact absurd hx.1 (notMem_nodes_side _ _)
    · exact absurd hx.1 (notMem_nodes_side' _ _)
    · exact absurd ⟨y', congrFun h1 y'⟩ (hr true ⟨y, congrFun h1 y⟩)
  · obtain ⟨y, hy, h3⟩ := α.isBuilding.nontrivial i hi
    exact ⟨sideL α β y, hy, fun h4 => h3 ((agree_sideL.isTrivialCyl_iff side_floor_node y).2 h4)⟩

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

variable (α β) in
/-- **Two buildings of the same height side by side.** -/
def side (ht : α.data.top = β.data.top) : Building H k δ where
  dom := sideDom α β
  data := sideData α β
  isBuilding := isBuilding_side_aux hk hδ ht (fun b => match b with | false => α.data | true => β.data) (fun b => match b with | false => sideL α β | true => sideR α β)
    (fun b => match b with | false => agree_sideL | true => agree_sideR) (fun b => match b with | false => α.isBuilding | true => β.isBuilding) rfl rfl

theorem side_disjoint : Disjoint (range (sideL α β)) (range (sideR α β)) := disjoint_left.2 (by rintro _ ⟨y, rfl⟩ ⟨y', h⟩; exact sideL_ne_sideR _ _ h.symm)

theorem side_union : range (sideL α β) ∪ range (sideR α β) = univ :=
  eq_univ_of_forall fun x => (side_cases x).imp (fun ⟨y, h⟩ => ⟨y, h.symm⟩) fun ⟨y, h⟩ => ⟨y, h.symm⟩

/-- **The invariant of the union is the sum.** -/
theorem inv_side (ht : α.data.top = β.data.top) : (side α β hk hδ ht).inv = α.inv + β.inv := by
  have hB := (side α β hk hδ ht).isBuilding
  rw [← BuildingData.slab_univ, (agree_sideL (α := α) (β := β)).inv_eq hB hk hδ, (agree_sideR (α := α) (β := β)).inv_eq hB hk hδ]
  refine Eq.trans (congrArg (fun W => (sideData α β).slab W 0 α.data.top) (side_union (α := α) (β := β)).symm) ?_
  refine (hB.slab_union hk hδ isEmb_sideL.isClopen_range isEmb_sideR.isClopen_range side_disjoint _ _).trans ?_
  rw [← ht]; rfl

end Side

theorem isHolomorphic_side [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J} {α β : Building H 3 (δ.δ 0).δ} (ht : α.data.top = β.data.top) (hα : α.IsHolomorphic) (hβ : β.IsHolomorphic) :
    (side α β le_rfl (δ.δ 0).pos ht).IsHolomorphic :=
  isHolomorphic_of_cover fun x => by
    rcases side_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨α, _, 0, agree_sideL, hα, y, rfl⟩
    · exact ⟨β, _, 0, agree_sideR, hβ, y, rfl⟩

end Building

/-! ## 2. Trivial cylinders are holomorphic -/

section Cylinder

variable {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}

/-- `d/dt γ(kt) = T R(γ(kt))`. -/
theorem hasMFDerivAt_coverCurve (h : IsReebOrbit H P) (hγ : γ ∈ P.reps) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (coverCurve γ P.k) t ((1 : ℝ →L[ℝ] ℝ).smulRight (P.T • H.reeb (coverCurve γ P.k t)) : ℝ →L[ℝ] E) := by
  have h0 : coverCurve γ P.k = P.traj γ.1 ∘ fun t => P.T * t := by
    funext t
    have h1 := P.minPeriod_pos.ne'
    have h2 : P.T * t / P.minPeriod = P.k * t := by rw [← P.k_mul_minPeriod]; field_simp
    rw [comp_apply, PeriodicOrbit.traj, h2]; rfl
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (P.traj γ.1) (P.T * t) ((1 : ℝ →L[ℝ] ℝ).smulRight (H.reeb (P.traj γ.1 (P.T * t))) : ℝ →L[ℝ] E) :=
    hasMFDerivWithinAt_univ.1 (h.traj hγ _ (mem_univ _))
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => P.T * t) t (P.T • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) :=
    ((hasFDerivAt_id t).const_mul P.T).hasMFDerivAt
  have h3 := h1.comp t h2
  rw [← h0] at h3
  refine h3.congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun s : ℝ => ?_
  change (P.T • s) • H.reeb (P.traj γ.1 (P.T * t)) = s • P.T • H.reeb (coverCurve γ P.k t)
  rw [show coverCurve γ P.k t = P.traj γ.1 (P.T * t) from congrFun h0 t, smul_smul, smul_eq_mul, mul_comm]

/-- **The trivial cylinder `(s, t) ↦ (Ts, γ(kt))` is `J̃`-holomorphic**, on `ℂ ∖ {0}` with `z = e^{-2π(s+it)}`. -/
theorem isHolomorphic_cylinder (J : H.CompatibleJ) (h : IsReebOrbit H P) (hγ : γ ∈ P.reps) {p : S2} (hp : p ∈ zetaS.source) (h0 : zetaS p ≠ 0) (v : E2) :
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun q => P.T * (cyl (zetaS q)).1) p : E2 →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun q => coverCurve γ P.k (cyl (zetaS q)).2) p : E2 →L[ℝ] E)) (jStd.J p v) =
      J.Jtilde (coverCurve γ P.k (cyl (zetaS p)).2)
        (((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun q => P.T * (cyl (zetaS q)).1) p : E2 →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun q => coverCurve γ P.k (cyl (zetaS q)).2) p : E2 →L[ℝ] E)) v) := by
  have hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (zetaS : S2 → ℂ) p := holChart_zetaS.smooth p hp
  obtain ⟨c, hc, he⟩ := exists_local_cyl h0
  have hcd : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (c ∘ zetaS) p := hc.contMDiffAt.comp p hf
  have he' : ∀ᶠ y in 𝓝 p, expPolar (c (zetaS y)) = zetaS y := hf.continuousAt.eventually he
  obtain ⟨D, hD⟩ : ∃ D : E2 →L[ℝ] ℝ × ℝ, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) (c ∘ zetaS) p D := ⟨_, (hcd.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have h1 : (fun q => P.T * (cyl (zetaS q)).1) =ᶠ[𝓝 p] fun q => P.T * (c (zetaS q)).1 := by
    filter_upwards [he'] with y hy
    rw [← per_cyl (G := fun q => P.T * q.1) (fun _ _ => rfl) (c (zetaS y)), hy]
  have h2 : (fun q => coverCurve γ P.k (cyl (zetaS q)).2) =ᶠ[𝓝 p] fun q => coverCurve γ P.k (c (zetaS q)).2 := by
    filter_upwards [he'] with y hy
    rw [← per_cyl (G := fun q => coverCurve γ P.k q.2) (fun _ _ => coverCurve_add_one _ _ _) (c (zetaS y)), hy]
  -- the derivative of the logarithmic coordinates commutes with the complex structures
  have h3 : dC (zetaS : S2 → ℂ) p = (expPolar (c (zetaS p)) • areaPLin).comp D := by
    have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (expPolar ∘ (c ∘ zetaS)) p ((expPolar (c (zetaS p)) • areaPLin).comp D) :=
      (areaP_hasFDerivAt_expPolar (c (zetaS p))).hasMFDerivAt.comp p hD
    exact (h4.congr_of_eventuallyEq (he'.mono fun y hy => hy.symm)).mfderiv
  have h5 := holChart_zetaS.holo p hp v
  rw [h3, he'.self_of_nhds] at h5
  simp only [ContinuousLinearMap.comp_apply, smul_apply, areaPLin_apply, smul_eq_mul] at h5
  have h6 : (((D (jStd.J p v)).1 : ℂ) + (D (jStd.J p v)).2 * Complex.I) = Complex.I * ((D v).1 + (D v).2 * Complex.I) := by
    have h7 : (-2 * Real.pi : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this]
    refine mul_left_cancel₀ (mul_ne_zero h0 h7) ?_
    linear_combination h5
  have h8 : (D (jStd.J p v)).1 = -(D v).2 := by have := congrArg Complex.re h6; simpa using this
  have h9 : (D (jStd.J p v)).2 = (D v).1 := by have := congrArg Complex.im h6; simpa using this
  -- the derivatives of the two maps
  have ha : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun q => P.T * (cyl (zetaS q)).1) p : E2 →L[ℝ] ℝ) = P.T • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp D := by
    have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ((fun q : ℝ × ℝ => P.T * q.1) ∘ (c ∘ zetaS)) p ((P.T • ContinuousLinearMap.fst ℝ ℝ ℝ).comp D) :=
      (HasFDerivAt.const_mul hasFDerivAt_fst P.T).hasMFDerivAt.comp p hD
    exact (h4.congr_of_eventuallyEq h1).mfderiv
  have hb : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun q => coverCurve γ P.k (cyl (zetaS q)).2) p : E2 →L[ℝ] E) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (P.T • H.reeb (coverCurve γ P.k (cyl (zetaS p)).2)) : ℝ →L[ℝ] E).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D) := by
    have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ((fun q : ℝ × ℝ => q.2) ∘ (c ∘ zetaS)) p ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := c (zetaS p))).hasMFDerivAt.comp p hD
    have h7 := (hasMFDerivAt_coverCurve h hγ (c (zetaS p)).2).comp p h4
    refine (h7.congr_of_eventuallyEq h2).mfderiv.trans ?_
    exact congrArg (fun q => ((1 : ℝ →L[ℝ] ℝ).smulRight (P.T • H.reeb q) : ℝ →L[ℝ] E).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D)) h2.self_of_nhds.symm
  rw [ha, hb]
  set R := H.reeb (coverCurve γ P.k (cyl (zetaS p)).2)
  have h10 : ∀ w, ((P.T • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp D).prod (((1 : ℝ →L[ℝ] ℝ).smulRight (P.T • R) : ℝ →L[ℝ] E).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D))) w =
      (P.T * (D w).1, (P.T * (D w).2) • R) := fun w => Prod.ext rfl (by
    change (D w).2 • P.T • R = _
    rw [smul_smul, mul_comm])
  refine (h10 (jStd.J p v)).trans (Eq.trans ?_ (congrArg (J.Jtilde _) (h10 v)).symm)
  rw [h8, h9]
  have h11 := J.Jtilde_eq (coverCurve γ P.k (cyl (zetaS p)).2) (P.T * (D v).1) (P.T * (D v).2) (Submodule.zero_mem (H.xi _))
  rw [add_zero, map_zero, add_zero] at h11
  rw [h11, mul_neg]

end Cylinder

/-! ## 3. Adding trivial cylinders -/

section Add

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

/-- The trivial cylinders of the tower over `P` are holomorphic. -/
theorem isHolomorphicAt_tower (P : orbits H) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) (q₀ : Q) (m : ℕ) {x : (towerSurface m).S} (hx : x ∉ (towerData q₀ m hγ).punct)
    (ht : (towerData q₀ m hγ).IsTrivialCyl x) (v : E2) :
    (towerSurface m).tmap (E := E) (towerData q₀ m hγ).a (towerData q₀ m hγ).u x ((towerSurface m).j.J x v) =
      J.Jtilde ((towerData q₀ m hγ).u x) ((towerSurface m).tmap (E := E) (towerData q₀ m hγ).a (towerData q₀ m hγ).u x v) := by
  obtain ⟨i, p, rfl | rfl⟩ := tower_surj x
  swap
  · exact absurd ht (not_isTrivialCyl_tower q₀ m hγ i p)
  have h0 : p ≠ zeroS := fun h => hx ((tower_punct P γ q₀ m _).2 ⟨i, Or.inl (by rw [h])⟩)
  have h1 : p ≠ inftyS := fun h => hx ((tower_punct P γ q₀ m _).2 ⟨i, Or.inr (by rw [h])⟩)
  have hz : p ∈ zetaS.source := mem_zetaS_source.2 h1
  have ha := mfderiv_sp (I := TowerIndex m) (E := ℝ) (i := (i, false)) (f := (towerData₀ P γ q₀ m).a) (g := fun q => P.1.T * (cyl (zetaS q)).1) (fun _ => rfl) p
  have hb := mfderiv_sp (I := TowerIndex m) (E := E) (i := (i, false)) (f := (towerData₀ P γ q₀ m).u) (g := fun q => coverCurve γ P.1.k (cyl (zetaS q)).2) (fun _ => rfl) p
  have hc : (towerSurface m).tmap (E := E) (towerData q₀ m hγ).a (towerData q₀ m hγ).u (cp i p) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun q => P.1.T * (cyl (zetaS q)).1) p : E2 →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun q => coverCurve γ P.1.k (cyl (zetaS q)).2) p : E2 →L[ℝ] E) :=
    congrArg₂ ContinuousLinearMap.prod ha hb
  rw [hc]
  exact isHolomorphic_cylinder J P.2 hγ hz (zetaS_ne_zero hz h0) v

/-- One orbit. -/
theorem exists_add_cyl_one {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (P : orbits H) :
    ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.data.top = α.data.top ∧ γ.inv = α.inv + Invariants.cyl {some P} := by
  classical
  obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
  have hk : 3 ≤ 3 := le_rfl
  have hδ := (δ.δ 0).pos
  let q₀ : Q := γ.1 0
  let β : Building H 3 (δ.δ 0).δ := towerBuilding q₀ α.data.top hγ hk _
  have htop : α.data.top = β.data.top := rfl
  let σ := side α β hk hδ htop
  have hBσ : σ.data.IsBuilding 3 (δ.δ 0).δ := σ.isBuilding
  set T : Set β.dom.S := {y | β.data.IsTrivialCyl y} with hT
  have hTc : IsClopen T := BuildingData.isClopen_trivialCyl
  set W : Set σ.dom.S := range (sideL α β) ∪ sideR α β '' T with hW
  have hRT : IsClopen (sideR α β '' T) := ⟨(hTc.1.isCompact.image (isEmb_sideR (α := α) (β := β)).continuous).isClosed, (isEmb_sideR (α := α) (β := β)).emb.isOpenMap _ hTc.2⟩
  have hWc : IsClopen W := (isEmb_sideL (α := α) (β := β)).isClopen_range.union hRT
  have hT' : ∀ z ∈ β.data.punct, z ∈ T := fun z hz => by
    obtain ⟨i, rfl | rfl⟩ := (tower_punct P γ q₀ α.data.top z).1 hz <;> exact isTrivialCyl_tower q₀ α.data.top hγ i _
  have hWR : ∀ y, sideR α β y ∈ W ↔ y ∈ T := fun y => by
    refine ⟨?_, fun h => Or.inr ⟨y, h, rfl⟩⟩
    rintro (⟨y', h⟩ | ⟨y', h, h1⟩)
    · exact absurd h (sideL_ne_sideR _ _)
    · rwa [← sideR_injective h1]
  have hpW : ∀ z ∈ σ.data.punct, z ∈ W := fun z hz => by
    rcases side_cases z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨y, rfl⟩
    · exact (hWR y).2 (hT' y ((agree_sideR.punct y).1 hz))
  have hp : σ.data.IsPart W 0 σ.data.top :=
    { clopen := hWc
      node := fun x y h hx => by
        rcases side_cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · obtain ⟨b, rfl⟩ := agree_sideL.node_mem a y h
          exact Or.inl ⟨b, rfl⟩
        · obtain ⟨b, rfl⟩ := agree_sideR.node_mem a y h
          have h1 : β.data.IsNode a b := (agree_sideR.isNode_iff a b).1 h
          exact absurd (((hWR a).1 hx).mem_punct ⟨_, h1.1, Sym2.mem_mk_left _ _⟩) (β.isBuilding.notMem_punct h1)
      le := Nat.zero_le _
      floor_ge := fun _ _ => Nat.zero_le _
      floor_le := fun x _ => hBσ.floor_le x
      neg := fun x hx hn h2 => by
        rcases hn with hn | ⟨y, hy⟩
        · exact hBσ.floor_neg x hn
        · exact absurd (hpW y (Or.inl (Or.inr ⟨x, hy⟩))) (h2 y hy)
      pos := fun x hx hn h2 => by
        rcases hn with hn | ⟨y, hy⟩
        · exact hBσ.floor_pos x hn
        · exact absurd (hpW y (Or.inr (Or.inr ⟨x, hy⟩))) (h2 y hy)
      nontrivial := fun i _ h2 => by
        obtain ⟨y, hy, h3⟩ := α.isBuilding.nontrivial i h2
        exact ⟨sideL α β y, Or.inl ⟨y, rfl⟩, hy, fun h4 => h3 ((agree_sideL.isTrivialCyl_iff side_floor_node y).2 h4)⟩ }
  refine ⟨σ.restrict hk hδ hp, fun y hy hn => ?_, Nat.sub_zero _, ?_⟩
  · have ha := hp.agree
    obtain ⟨h1, h2⟩ := ha.mem_nodalPts hBσ hy hn
    refine (ha.holomorphicAt_iff (α := σ.restrict hk hδ hp) (β := σ) h1 h2).2 ?_
    have h3 : σ.dom.incl hp.clopen y ∈ W := σ.dom.incl_mem hp.clopen y
    generalize σ.dom.incl hp.clopen y = x at h1 h2 h3
    rcases side_cases x with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · obtain ⟨h4, h5⟩ := agree_sideL.notMem_of h1 h2
      exact ((agree_sideL (α := α) (β := β)).holomorphicAt_iff (β := σ) h1 h2).1 (hα y' h4 h5)
    · obtain ⟨h4, h5⟩ := agree_sideR.notMem_of h1 h2
      exact ((agree_sideR (α := α) (β := β)).holomorphicAt_iff (β := σ) h1 h2).1 fun v => isHolomorphicAt_tower P hγ q₀ α.data.top h4 ((hWR y').1 h3) v
  · have h1 : ∀ A : Set σ.dom.S, A ⊆ σ.data.punct → A ∩ range (sideR α β) = A ∩ sideR α β '' T := fun A hA => by
      ext x
      refine and_congr_right fun hx => ⟨?_, fun ⟨y, _, h⟩ => ⟨y, h⟩⟩
      rintro ⟨y, rfl⟩
      exact ⟨y, hT' y ((agree_sideR.punct y).1 (hA hx)), rfl⟩
    have h2 : σ.data.slab (sideR α β '' T) 0 σ.data.top = Invariants.cyl {some P} := by
      have h3 := (agree_sideR (α := α) (β := β)).inv_eq hBσ hk hδ
      have h4 : (σ.data.slab (sideR α β '' T) 0 σ.data.top).2 = β.inv.2 := by
        rw [h3]
        refine Prod.ext ?_ ?_
        · exact congrArg (fun A => labels A σ.data.orbit) (h1 _ fun x hx => Or.inr hx.1).symm
        · exact congrArg (fun A => labels A σ.data.orbit) (h1 _ fun x hx => Or.inl hx.1).symm
      have h5 : σ.data.partInv (sideR α β '' T) = 0 := by
        refine ((agree_sideR (α := α) (β := β)).partInv_eq hBσ β.isBuilding hk hδ hRT (image_subset_range _ _)).symm.trans ?_
        rw [preimage_image_eq _ sideR_injective]
        exact β.isBuilding.partInv_trivial hk hδ hTc fun _ h => h
      refine Prod.ext h5 (h4.trans (Prod.ext ?_ ?_))
      · exact (labels_singleton _ _).trans (congrArg _ (tower_orbit P γ q₀ α.data.top ((tower_punct P γ q₀ _ _).2 ⟨0, Or.inr rfl⟩)))
      · exact (labels_singleton _ _).trans (congrArg _ (tower_orbit P γ q₀ α.data.top ((tower_punct P γ q₀ _ _).2 ⟨Fin.last _, Or.inl rfl⟩)))
    have h6 : Disjoint (range (sideL α β)) (sideR α β '' T) := side_disjoint.mono_right (image_subset_range _ _)
    refine (BuildingData.inv_restrict hp hk hδ).trans ((hBσ.slab_union hk hδ (isEmb_sideL (α := α) (β := β)).isClopen_range hRT h6 _ _).trans ?_)
    exact congrArg₂ (· + ·) ((agree_sideL (α := α) (β := β)).inv_eq hBσ hk hδ).symm h2

/-- **Trivial cylinders over the orbits `s` can be added to a holomorphic building**, on all floors. -/
theorem exists_add_cyl {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (s : Multiset (OrbitsStar H)) (hs : none ∉ s) :
    ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.data.top = α.data.top ∧ γ.inv = α.inv + Invariants.cyl s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨α, hα, rfl, (add_zero _).symm⟩
  | cons o s ih =>
    obtain ⟨γ, h1, h2, h3⟩ := ih fun h => hs (Multiset.mem_cons_of_mem h)
    rcases o with _ | P
    · exact absurd (Multiset.mem_cons_self _ _) hs
    · obtain ⟨γ', h4, h5, h6⟩ := exists_add_cyl_one h1 P
      refine ⟨γ', h4, h5.trans h2, ?_⟩
      rw [h6, h3, add_assoc, ← Invariants.cyl_add, add_comm s, Multiset.singleton_add]

/-- **The sum of the invariants of two holomorphic buildings is the invariant of a holomorphic building, whose height is the sum of the heights.** -/
theorem exists_add {α β : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (hβ : β.IsHolomorphic) :
    ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.data.top = α.data.top + β.data.top + 1 ∧ γ.inv = α.inv + β.inv := by
  obtain ⟨α', h1, h2, h3⟩ := exists_add_cyl hα β.inv.2.1 β.none_notMem_neg
  obtain ⟨β', h4, h5, h6⟩ := exists_add_cyl hβ α.inv.2.2 α.none_notMem_pos
  obtain ⟨M⟩ := exists_matching_of_inv (α := α') (β := β') le_rfl (δ.δ 0).pos (δ.δ 0).lt (by rw [h3, h6]; exact add_comm _ _)
  refine ⟨stack le_rfl (δ.δ 0).pos M, isHolomorphic_stack M h1 h4, by rw [top_stack, h2, h5], ?_⟩
  rw [inv_stack, h3, h6, add_comm β.inv, Invariants.comp_add_cyl]

end Building

end Add

end SFT
