import SFT.Building.PartGlueSurface
import SFT.Building.RestrictMaps
import SFT.Building.GluedTarget
import SFT.Building.SphereSurface
import SFT.Building.Pieces
import SFT.Building.DropCylinderChain

/-!
# The glued building of a part is a part of the glued building

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 2.4 (Definitions 3.1, 3.2), Lecture 8.3 (Definition 8.4), Lectures 3.1 to 3.4; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, (2.4) to (2.6).

Let `C` be a part of the building `B`, with the floors `l, l + 1, …`, by the embedding `e` of the domains, with the discs and the loops of `B`.

* `preVec_core_congr`, `preVec_neck_congr`: the glued maps of two surfaces are equal at points where the maps and the coordinates are equal. They do not use that `C` is a part of `B`.
* `BuildingData.Agree.isPart`: a building which agrees with a part of the floors is a part.
* `Agree.resG`: the restriction of the parameters `(r, a, ũ)` is `(r_{· + l}, a ∘ e, ũ ∘ e)`; `floorIndex_shift`, `gluedShift_shift`: the floors and the shifts.
* `Agree.glueEmb`, **`Agree.glueMap_resG`**: if `r = 0` at the interfaces which separate `C` from the rest of `B`, then the gluing parameters and the glued maps correspond.
* **`Agree.exists_glued_part`**: then the points which come from `C` are a part of the glued building, and this part is isomorphic to the glued building of `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. The glued maps at corresponding points -/

section PreVec

variable {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'} {c : PlumbingPar X} {c' : PlumbingPar X'}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ → ℝ} {U : X.S → F} {U' : X'.S → F}

/-- Off the discs of the glued nodal points. -/
theorem preVec_core_congr {p : X.S} {p' : X'.S} (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) (h' : ∀ x, c'.at' x ≠ 0 → p' ∉ 𝒟'.disk x 1) (hU : U' p' = U p) :
    preVec 𝒟' c' β U' p' = preVec 𝒟 c β U p := by
  rw [preVec_of_notMem h, preVec_of_notMem h', hU]

/-- **On the necks**: at points with the same coordinate `w`, for the same parameter, if the maps are equal at the two points with the coordinates `w` and `a/w`. -/
theorem preVec_neck_congr {x : nodalPts X} {x' : nodalPts X'} (ha : c'.at' x' = c.at' x) (h0 : c.at' x ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) (h1 : U' (𝒟'.pt x' w) = U (𝒟.pt x w))
    (h2 : U' (𝒟'.pt (partner x') (c.at' x / w)) = U (𝒟.pt (partner x) (c.at' x / w))) : preVec 𝒟' c' β U' (𝒟'.pt x' w) = preVec 𝒟 c β U (𝒟.pt x w) := by
  rw [preVec_of_mem h0 (pt_mem_disk hw.le hw), preVec_of_mem (ha.symm ▸ h0) (pt_mem_disk hw.le hw), SmallDiskStructure.trans, SmallDiskStructure.trans, chart_pt hw.le, chart_pt hw.le, ha, h1, h2]

end PreVec

/-! ## 2. The floors and the shifts -/

section Shift

variable {n n' l : ℕ} {r : Fin n → ℝ} {r' : Fin n' → ℝ} (hn : n' + l ≤ n) (hr : ∀ m : Fin n', r' m = r ⟨m + l, by omega⟩)
include hn hr

theorem floorIndex_shift {i : ℕ} (hi : i ≤ n') : floorIndex r (i + l) = floorIndex r' i + floorIndex r l := by
  induction i with
  | zero => rw [floorIndex_zero, zero_add, zero_add]
  | succ i ih =>
    have h1 := ih (by omega)
    have e1 : i + 1 + l = ((⟨i + l, by omega⟩ : Fin n) : ℕ) + 1 := by simp only; omega
    have e2 : i + 1 = ((⟨i, hi⟩ : Fin n') : ℕ) + 1 := rfl
    by_cases h : r ⟨i + l, by omega⟩ = 0
    · rw [e1, floorIndex_succ_of_eq h, e2, floorIndex_succ_of_eq ((hr ⟨i, hi⟩).trans h)]
      simp only at h1 ⊢; omega
    · rw [e1, floorIndex_succ_of_ne h, e2, floorIndex_succ_of_ne fun h2 => h ((hr ⟨i, hi⟩).symm.trans h2)]
      exact h1

/-- **The shifts correspond**, if the interface below the floor `l` is not glued. -/
theorem gluedShift_shift (h0 : ∀ m : Fin n, (m : ℕ) + 1 = l → r m = 0) (i : Fin (n' + 1)) : gluedShift r ⟨i + l, by omega⟩ = gluedShift r' i := by
  induction i using Fin.induction with
  | zero =>
    rw [gluedShift_zero]
    rcases l with _ | j
    · exact gluedShift_zero
    · have h1 := (gluedShift_succ (r := r) ⟨j, by omega⟩).1 (h0 _ rfl)
      refine (congrArg (gluedShift r) (Fin.ext ?_)).trans h1
      simp
  | succ i ih =>
    have h1 := gluedShift_succ (r := r) ⟨i + l, by omega⟩
    have h2 := gluedShift_succ (r := r') i
    have e1 : (⟨(i.succ : ℕ) + l, by omega⟩ : Fin (n + 1)) = (⟨i + l, by omega⟩ : Fin n).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    have e2 : (⟨((i.castSucc : Fin (n' + 1)) : ℕ) + l, by omega⟩ : Fin (n + 1)) = (⟨i + l, by omega⟩ : Fin n).castSucc := Fin.ext rfl
    rw [e2] at ih
    rw [e1]
    by_cases h : r ⟨i + l, by omega⟩ = 0
    · rw [h1.1 h, h2.1 ((hr i).trans h)]
    · rw [h1.2 h, h2.2 fun h3 => h ((hr i).symm.trans h3), ih, hr i]

end Shift

/-! ## 3. Buildings which agree with a part -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The image is a part.** -/
theorem BuildingData.Agree.isPart {X Y : NodedSurface} {C : BuildingData H Y} {B : BuildingData H X} {ι : Y.S → X.S} {s k : ℕ} {δ₁ : OrbitsStar H → ℝ} (h : BuildingData.Agree ι C B s)
    (hC : C.IsBuilding k δ₁) (hB : B.IsBuilding k δ₁) : B.IsPart (range ι) s (s + C.top) where
  clopen := h.emb.isClopen_range
  node := by rintro _ y hxy ⟨x, rfl⟩; exact h.node_mem x y hxy
  le := Nat.le_add_right _ _
  floor_ge := by rintro _ ⟨x, rfl⟩; rw [h.floor]; omega
  floor_le := by rintro _ ⟨x, rfl⟩; rw [h.floor]; have := hC.floor_le x; omega
  neg := by
    rintro _ ⟨x, rfl⟩ h1 h2
    rcases (h.neg x).1 h1 with h3 | ⟨w, h3⟩
    · rw [h.floor, hC.floor_neg x h3, zero_add]
    · exact absurd ⟨w, rfl⟩ (h2 _ ((h.isIface_iff w x).2 h3))
  pos := by
    rintro _ ⟨x, rfl⟩ h1 h2
    rcases (h.pos x).1 h1 with h3 | ⟨w, h3⟩
    · rw [h.floor, hC.floor_pos x h3, add_comm]
    · exact absurd ⟨w, rfl⟩ (h2 _ ((h.isIface_iff x w).2 h3))
  nontrivial i h1 h2 := by
    obtain ⟨y, h3, h4⟩ := hC.nontrivial (i - s) (by omega)
    exact ⟨ι y, ⟨y, rfl⟩, by rw [h.floor, h3]; omega, fun h5 => h4 ((h.isTrivialCyl_iff hB.floor_node y).2 h5)⟩

/-! ## 4. The restriction of the parameters -/

namespace BuildingData.Agree

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {N l : ℕ}
  {δ : WeightSequence J} (hA : BuildingData.Agree e C B l) (hC : C.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ)
include hA

/-- The nodal pairs inside the floors. -/
def resNode (p : FloorNode C) : FloorNode B := ⟨p.1.map e, by
  obtain ⟨p, h1, h2⟩ := p
  induction p using Sym2.ind with
  | _ y y' =>
    refine ⟨(hA.nodes y y').2 h1, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact fun h => h2 y (Sym2.mem_mk_left _ _) ((hA.punct y).1 h)
    · exact fun h => h2 y' (Sym2.mem_mk_right _ _) ((hA.punct y').1 h)⟩

variable (htop : C.top + l ≤ B.top) (hR : C.IsRestr B e)

/-- **The restriction of the parameters** `(r, a, ũ) ↦ (r_{· + l}, a ∘ e, ũ ∘ e)`. -/
def resG (x : (GSp δ hB N) 0) : (GSp δ hC N) 0 := (fun m => x.1 ⟨m + l, by omega⟩, fun p => x.2.1 (hA.resNode p), hR.resZ hC hB 0 x.2.2)

variable {hC hB}

/-- The interface pair of `B`. -/
def resIface (z : IfacePair C) : IfacePair B := ⟨(e z.1.1, e z.1.2), (hA.isIface_iff _ _).2 z.2⟩

theorem ifaceIdx_res (z : IfacePair C) : (⟨(ifaceIdx hC z : ℕ) + l, by have := (ifaceIdx hC z).2; omega⟩ : Fin B.top) = ifaceIdx hB (hA.resIface z) := Fin.ext (hA.floor z.1.1).symm

omit htop in
theorem ifPar_res (z : IfacePair C) (v : (ZSp δ hB N) 0) : ifPar hC z (hR.resZ hC hB 0 v) = ifPar hB (hA.resIface z) v := by
  have h1 : hR.pEnd (.inl z) = .inl (hA.resIface z) := PEnd.pt_injective hB (hR.pt_pEnd _)
  have h2 : hR.pEnd (.inr (.inl z)) = .inr (.inl (hA.resIface z)) := PEnd.pt_injective hB (hR.pt_pEnd _)
  rw [ifPar, IsRestr.resZ, ZSp.par_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (hR.angle_resPar hB 0 _ z (hA.resIface z).2 rfl)))
  · change (hR.pEnd (.inl z)).cst _ = _; rw [h1]; rfl
  · change (hR.pEnd (.inr (.inl z))).cst _ = _; rw [h2]; rfl
  · change (hR.pEnd (.inl z)).phase _ = _; rw [h1]; rfl

/-- **The gluing parameters correspond.** -/
theorem glPar_resG (x : (GSp δ hB N) 0) {y y' : (NodedSurface.sigma Y').S} (h : s(y, y') ∈ (NodedSurface.sigma Y').nodes) :
    glPar (hA.resG hC hB htop hR x) s(y, y') = glPar x s(e y, e y') := by
  have key : ∀ y y', C.IsIface y y' → glPar (hA.resG hC hB htop hR x) s(y, y') = glPar x s(e y, e y') := fun y y' h => by
    have h1 := glPar_iface (hA.resG hC hB htop hR x) ⟨(y, y'), h⟩
    have h2 := glPar_iface x (hA.resIface ⟨(y, y'), h⟩)
    refine h1.trans (Eq.trans ?_ h2.symm)
    have h3 : (hA.resG hC hB htop hR x).1 (ifaceIdx hC ⟨(y, y'), h⟩) = x.1 (ifaceIdx hB (hA.resIface ⟨(y, y'), h⟩)) := congrArg x.1 (hA.ifaceIdx_res htop _)
    have h4 : ifPar hC ⟨(y, y'), h⟩ (hA.resG hC hB htop hR x).2.2 = _ := hA.ifPar_res hR ⟨(y, y'), h⟩ x.2.2
    rw [h3, h4, (perOf_congr (hR.orbit y)).1]
    rfl
  by_cases hy : y ∈ C.punct
  · rcases hC.floor_node y y' h with h1 | h1 | h1
    · exact absurd hy (hC.notMem_punct ⟨h, h1⟩)
    · exact key y y' h1
    · rw [Sym2.eq_swap, key y' y h1, Sym2.eq_swap]
  · have hy' := (notMem_punct_of_node hC h hy).1
    have h1 : ∀ z ∈ s(y, y'), z ∉ C.punct := fun z hz => by
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hy
      · exact hy'
    exact (glPar_node (hA.resG hC hB htop hR x) ⟨s(y, y'), h, h1⟩).trans (glPar_node x (hA.resNode ⟨s(y, y'), h, h1⟩)).symm

theorem resG_mem_glueDom {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) : hA.resG hC hB htop hR x ∈ glueDom hC := by
  refine ⟨⟨fun p => hx.1.1 _, fun m => hx.1.2.1 _, fun z => ?_⟩, fun m => hx.2 _⟩
  have h1 := hx.1.2.2 (hA.resIface z)
  have h3 : (hA.resG hC hB htop hR x).1 (ifaceIdx hC z) = x.1 (ifaceIdx hB (hA.resIface z)) := congrArg x.1 (hA.ifaceIdx_res htop _)
  have h4 : ifPar hC z (hA.resG hC hB htop hR x).2.2 = _ := hA.ifPar_res hR z x.2.2
  rw [h3, h4, (perOf_congr (hR.orbit z.1.1)).1]
  exact h1

theorem gluePar_resG {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {y : (NodedSurface.sigma Y').S} (hy : y ∈ (NodedSurface.sigma Y').nodalPts) :
    (gluePar (hA.resG hC hB htop hR x)).at' y = (gluePar x).at' (e y) := by
  obtain ⟨p, hp, hy⟩ := hy
  obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hy
  rw [gluePar_at_nodes (hA.resG_mem_glueDom htop hR hx) hp, gluePar_at_nodes hx ((hA.nodes _ _).2 hp), hA.glPar_resG htop hR x hp]

/-! ## 5. The gluing data correspond -/

/-- `r = 0` at the interfaces which separate the floors `l, …, l + C.top` from the others. -/
def Uncut (C : BuildingData H (NodedSurface.sigma Y')) (l : ℕ) (r : Fin B.top → ℝ) : Prop := ∀ m : Fin B.top, (m : ℕ) + 1 = l ∨ (m : ℕ) = l + C.top → r m = 0

variable (hW : B.IsPart (range e) l (l + C.top))

omit htop hR in
include hW in
/-- **A nodal pair with one point in the part is not glued**, if the other point is not in the part. -/
theorem at_eq_zero {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (h0 : Uncut C l x.1) {y : (NodedSurface.sigma Y').S} {q : (NodedSurface.sigma Y).S} (h : s(e y, q) ∈ (NodedSurface.sigma Y).nodes)
    (hq : q ∉ range e) : (gluePar x).at' (e y) = 0 := by
  rw [gluePar_at_nodes hx h, gluingConst_eq_zero_iff]
  rcases hB.floor_node _ _ h with h1 | h1 | h1
  · exact absurd (hA.node_mem y q ⟨h, h1⟩) hq
  · refine (glPar_iface_eq_zero_iff hx ⟨(e y, q), h1⟩).2 (h0 _ (Or.inr ?_))
    refine hW.pos _ ⟨y, rfl⟩ (Or.inr ⟨q, h1⟩) fun w hw hw' => hq ?_
    rwa [h1.eq_right hw]
  · rw [Sym2.eq_swap]
    refine (glPar_iface_eq_zero_iff hx ⟨(q, e y), h1⟩).2 (h0 _ (Or.inl ?_))
    have h2 := hW.neg _ ⟨y, rfl⟩ (Or.inr ⟨q, h1⟩) fun w hw hw' => hq (by rwa [h1.eq_left hw])
    exact h1.2.symm.trans h2

variable {𝔅' : BuildingDisks C} {𝔅 : BuildingDisks B} {L' : BaseLoops C N} {L : BaseLoops B N}

omit hA in
/-- The discs at the nodal points. -/
theorem symm_chart_nodal {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (𝔅 : BuildingDisks B) (hB : B.IsBuilding k δ₁) {c : I} (x : nodalPts (Y c)) (w : ℂ) :
    (𝔅.chart ⟨c, x.1⟩).symm w = ⟨c, (𝔅.𝒟 c).pt x w⟩ := by
  have hf : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)
  rw [chart_nodal' x hf, sigmaChart_symm]; rfl

omit hA in
/-- A point of a disc with a coordinate which is not zero is no puncture. -/
theorem pt_notMem {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ) {c : I} (x : nodalPts (Y c)) {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    (⟨c, (𝔅.𝒟 c).pt x w⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := by
  have h1 := pt_notMem_punct 𝔅 x (p := SFT.cyl w) (by
    have h2 : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hw
    change 0 ≤ -(Complex.log w).re / (2 * Real.pi)
    rw [Complex.log_re]; exact div_nonneg (by linarith) (by positivity)) hB
  have h3 : expPolar (SFT.cyl w) = w := by rw [SFT.cyl, SFT.expPolar_log, Complex.exp_log h0]
  rwa [h3] at h1

variable {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}

include hW in
/-- **The data of the gluing correspond.** -/
theorem glueEmb (hD : DiscRestr 𝔅' 𝔅 e) (hho : ∀ (y : (NodedSurface.sigma Y').S) (v : E2), tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y ((k' y.1).J y.2 v) = (k (e y).1).J (e y).2 (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v))
    {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (h0 : Uncut C l x.1) : GlueEmb e 𝔅'.𝒟 𝔅.𝒟 (gluePar (hA.resG hC hB htop hR x)) (gluePar x) k' k where
  emb := hA.emb
  nodes := hA.nodes
  disc c' x' c x₁ h w hw := by
    have h1 := hD ⟨c', x'.1⟩ (Or.inr (mem_nodalPts_sigma.2 x'.2)) w (mem_closedBall_zero_iff.2 hw)
    rwa [symm_chart_nodal 𝔅' hC, h, symm_chart_nodal 𝔅 hB] at h1
  par y hy := hA.gluePar_resG htop hR hx hy
  glued y q h h1 := by
    by_contra h2
    exact h1 (hA.at_eq_zero hW hx h0 h h2)
  holo := hho

omit hR in
include htop in
theorem gluedShift_res {r : Fin B.top → ℝ} (h0 : Uncut C l r) (y : (NodedSurface.sigma Y').S) : gluedShift (fun m : Fin C.top => r ⟨m + l, by omega⟩) (flo hC y) = gluedShift r (flo hB (e y)) :=
  (gluedShift_shift htop (r := r) (fun _ => rfl) (fun m hm => h0 m (Or.inl hm)) (flo hC y)).symm.trans (congrArg (gluedShift r) (Fin.ext (hA.floor y).symm))

/-- **The glued map of the part is the glued map**: `w'[y] = w[e(y)]` off the punctures. -/
theorem glueMap_resG {β : ℝ → ℝ} (hβ : IsCutoff β) (hD : DiscRestr 𝔅' 𝔅 e) (hL : LoopRestr L' L e) (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    {x : (GSp δ hB N) 0} (hg : GlueEmb e 𝔅'.𝒟 𝔅.𝒟 (gluePar (hA.resG hC hB htop hR x)) (gluePar x) k' k) (h0 : Uncut C l x.1) {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar (hA.resG hC hB htop hR x))) (hy' : y ∉ C.punct) :
    glueMap β 𝔅' L' hk' (hA.resG hC hB htop hR x) (MultiDisks.proj 𝔅'.𝒟 (gluePar (hA.resG hC hB htop hR x)) hk' y) = glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e y)) := by
  have hsh : ∀ y ∉ C.punct, shiftedMap 𝔅' L' (hA.resG hC hB htop hR x) y = shiftedMap 𝔅 L x (e y) := fun y hy => by
    rw [shiftedMap_apply 𝔅' L' _ hy, shiftedMap_apply 𝔅 L x fun h => hy ((hR.punct y).1 h)]
    have h1 : mapOf δ 𝔅' L' hC (hA.resG hC hB htop hR x).2.2 y = _ := hR.mapOf_resZ hC hB hD hL 0 x.2.2 hy
    have h2 : gluedShift (hA.resG hC hB htop hR x).1 (flo hC y) = _ := hA.gluedShift_res (hB := hB) htop h0 y
    rw [h1, h2]
  have hed := (hg.mem_dom_iff y).2 hy
  obtain ⟨c', q⟩ := y
  rcases h1 : e ⟨c', q⟩ with ⟨c, p⟩
  rw [h1] at hed
  rw [glueMap_proj 𝔅' L' hk' hβ _ hy, glueMap_proj 𝔅 L hk hβ x hed]
  by_cases h2 : ∃ x₁ : nodalPts (Y' c'), (gluePar (hA.resG hC hB htop hR x) c').at' x₁ ≠ 0 ∧ q ∈ (𝔅'.𝒟 c').disk x₁ 1
  · obtain ⟨x', h3, h4⟩ := h2
    obtain ⟨c₂, x₂, h5, h6, h7⟩ := hg.exists_node c' x'
    obtain ⟨w, hw, rfl⟩ : ∃ w : ℂ, ‖w‖ < 1 ∧ (𝔅'.𝒟 c').pt x' w = q := ⟨_, h4.2, pt_chart h4.1⟩
    have h8 := hg.disc c' x' c₂ x₂ h5 w hw.le
    have h9 := h1.symm.trans h8
    obtain rfl : c = c₂ := congrArg Sigma.fst h9
    obtain rfl : p = (𝔅.𝒟 c).pt x₂ w := sigma_mk_injective (β := fun c => (Y c).S) h9
    have h10 : ‖(gluePar x c).at' x₂‖ < ‖w‖ := by
      have := (mem_dom_iff (pt_mem_cdisk hw.le hw.le)).1 hed (h7 ▸ h3)
      rwa [chart_pt hw.le] at this
    have hw0 : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h10)
    have h11 : ‖(gluePar x c).at' x₂ / w‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h10.le (norm_nonneg _)
    refine preVec_neck_congr h7 (h7 ▸ h3) hw ((hsh _ hy').trans (congrArg _ h8)) ((hsh _ ?_).trans (congrArg _ (hg.disc c' (partner x') c (partner x₂) h6 _ h11)))
    exact pt_notMem 𝔅' hC _ h11 (div_ne_zero (h7 ▸ h3) hw0)
  · refine preVec_core_congr (fun x₂ h3 h4 => h2 ?_) (fun x' h3 h4 => h2 ⟨x', h3, h4⟩) ((hsh _ hy').trans (congrArg _ h1))
    obtain ⟨w, hw, h9⟩ : ∃ w : ℂ, ‖w‖ < 1 ∧ (𝔅.𝒟 c).pt x₂ w = p := ⟨_, h4.2, pt_chart h4.1⟩
    have h1 := h1.trans (congrArg (Sigma.mk c) h9.symm)
    obtain ⟨c₁, x', h5, -, h6⟩ := hg.exists_node_of_mem x₂ h3 hw.le ⟨_, h1⟩
    have h7 := hA.emb.injective (h1.trans (hg.disc c₁ x' c x₂ h5 w hw.le).symm)
    have aux : ∀ s : (NodedSurface.sigma Y').S, s = ⟨c₁, (𝔅'.𝒟 c₁).pt x' w⟩ → ∃ x₁ : nodalPts (Y' s.1), (gluePar (hA.resG hC hB htop hR x) s.1).at' x₁ ≠ 0 ∧ s.2 ∈ (𝔅'.𝒟 s.1).disk x₁ 1 := by
      rintro _ rfl
      exact ⟨x', h6 ▸ h3, pt_mem_disk hw.le hw⟩
    exact aux ⟨c', q⟩ h7

/-! ## 6. The part of the glued building -/

omit hA in
/-- The images of sets in the core. -/
theorem _root_.SFT.GlueEmb.image_iff {𝒟' : MultiDisks Y'} {𝒟 : MultiDisks Y} {a' : MultiPar Y'} {a : MultiPar Y} (hg : GlueEmb e 𝒟' 𝒟 a' a k' k) (hk' : ∀ c, (𝒟' c).AgreesOn (k' c)) (hk : ∀ c, (𝒟 c).AgreesOn (k c))
    {ψ : (𝒟'.glued a' hk').S → (𝒟.glued a hk).S} (hψ : ∀ y ∈ 𝒟'.dom a', ψ (𝒟'.proj a' hk' y) = 𝒟.proj a hk (e y)) {S : Set (NodedSurface.sigma Y).S} {S' : Set (NodedSurface.sigma Y').S} (hS : S ⊆ 𝒟.core a) (hS' : S' ⊆ 𝒟'.dom a')
    (h : ∀ y, e y ∈ S ↔ y ∈ S') (ζ : (𝒟'.glued a' hk').S) : ψ ζ ∈ 𝒟.proj a hk '' S ↔ ζ ∈ 𝒟'.proj a' hk' '' S' := by
  constructor
  · obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rintro ⟨p, hp, h1⟩
    obtain rfl := MultiDisks.eq_of_proj_eq hk (hS hp) ((hg.mem_dom_iff y).2 hy) (h1.trans (hψ y hy))
    exact ⟨y, (h y).1 hp, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, (h y).2 hy, (hψ y (hS' hy)).symm⟩

/-- **The part of the glued building which comes from `C`, and the glued building of `C`.** Let `r = 0` at the interfaces which separate `C` from the rest of `B`. If the glued data of `B` at `x` and of `C` at the restricted
parameters are buildings, and the glued map has values in `Q`, then the points `[e(y)]` are a part of the glued building with the floors `floorIndex r l, …`, and this part is isomorphic to the glued building of `C`. -/
theorem exists_glued_part [T2Space Q] {β : ℝ → ℝ} (hβ : IsCutoff β) (hD : DiscRestr 𝔅' 𝔅 e) (hL : LoopRestr L' L e) (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hg : GlueEmb e 𝔅'.𝒟 𝔅.𝒟 (gluePar (hA.resG hC hB htop hR x)) (gluePar x) k' k) (h0 : Uncut C l x.1)
    (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) (hb' : (glueBuilding β 𝔅' L' hk' (hA.resG hC hB htop hR x)).IsBuilding 3 (δ.δ 0).δ)
    (hv : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb) :
    ∃ hp : (glueBuilding β 𝔅 L hk x).IsPart (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (range e ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x))) (floorIndex x.1 l) (floorIndex x.1 (l + C.top)),
      Nonempty (Building.Iso ((⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ).restrict le_rfl (δ.δ 0).pos hp) (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ)) := by
  set x' := hA.resG hC hB htop hR x with hx'
  set G := glueBuilding β 𝔅 L hk x with hGdef
  set G' := glueBuilding β 𝔅' L' hk' x' with hG'def
  have hxd : x' ∈ glueDom hC := hA.resG_mem_glueDom htop hR hx
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hg.exists_emb hk' hk
  have hs := isShape_withAngles 𝔅 x.2.2
  have hs' := isShape_withAngles 𝔅' x'.2.2
  have ha := admissible_withAngles (𝔅 := 𝔅) hx
  have ha' := admissible_withAngles (𝔅 := 𝔅') hxd
  have hed : ∀ y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x'), e y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := fun y hy => (hg.mem_dom_iff y).2 hy
  have hfl : ∀ ζ, G.floor (ψ ζ) = G'.floor ζ + floorIndex x.1 l := fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [h2 y hy]
    refine (glueBuilding_floor hk hx (hed y hy)).trans (Eq.trans ?_ (congrArg (· + floorIndex x.1 l) (glueBuilding_floor hk' hxd hy)).symm)
    rw [hA.floor]
    exact floorIndex_shift htop (r := x.1) (r' := x'.1) (fun _ => rfl) (hC.floor_le y)
  have hpos : ∀ ζ, ψ ζ ∈ G.posAll ↔ ζ ∈ G'.posAll := fun ζ => by
    have e1 : G.posAll = _ := hs.glue_posAll hk ha (𝔅.free_subset_core _)
    have e2 : G'.posAll = _ := hs'.glue_posAll hk' ha' (𝔅'.free_subset_core _)
    rw [e1, e2]
    exact hg.image_iff hk' hk h2 (fun z hz => hs.punct_subset_core (𝔅.free_subset_core _) ⟨Or.inl hz.1, hz.2⟩) inter_subset_right (fun y => and_congr (hA.pos y) (hg.mem_dom_iff y)) ζ
  have hneg : ∀ ζ, ψ ζ ∈ G.negAll ↔ ζ ∈ G'.negAll := fun ζ => by
    have e1 : G.negAll = _ := hs.glue_negAll hk ha (𝔅.free_subset_core _)
    have e2 : G'.negAll = _ := hs'.glue_negAll hk' ha' (𝔅'.free_subset_core _)
    rw [e1, e2]
    exact hg.image_iff hk' hk h2 (fun z hz => hs.punct_subset_core (𝔅.free_subset_core _) ⟨Or.inr hz.1, hz.2⟩) inter_subset_right (fun y => and_congr (hA.neg y) (hg.mem_dom_iff y)) ζ
  have hpu : ∀ ζ, ψ ζ ∈ G.punct ↔ ζ ∈ G'.punct := fun ζ => or_congr (hpos ζ) (hneg ζ)
  -- the maps
  have hw : ∀ ζ ∉ G'.punct, glueMap β 𝔅' L' hk' x' ζ = glueMap β 𝔅 L hk x (ψ ζ) := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [h2 y hy]
    refine hA.glueMap_resG htop hR hβ hD hL hk' hk hg h0 hy fun h => hζ ?_
    have e2 : G'.punct = _ := glueBuilding_punct hk' hxd
    rw [e2]; exact ⟨y, ⟨h, hy⟩, rfl⟩
  have hu : ∀ ζ ∉ G'.punct, G'.u ζ = G.u (ψ ζ) := fun ζ hζ => by
    obtain ⟨q, hq⟩ := hv (ψ ζ) fun h => hζ ((hpu ζ).1 h)
    have e1 : glueQ β 𝔅 L hk x (ψ ζ) = q := glueQ_eq hk hq.symm
    have e2 : glueQ β 𝔅' L' hk' x' ζ = q := glueQ_eq hk' (by rw [hw ζ hζ, hL.emb]; exact hq.symm)
    exact e2.trans e1.symm
  -- the glued data of `C` with the maps of `G` also at the punctures
  let D : BuildingData H (MultiDisks.glued 𝔅'.𝒟 (gluePar x') hk') := { G' with a := fun ζ => G.a (ψ ζ), u := fun ζ => G.u (ψ ζ) }
  have hrel : G'.Rel D := ⟨rfl, rfl, rfl, rfl, rfl, fun ζ hζ => (hu ζ hζ).symm, 0, fun ζ hζ => ((congrArg Prod.fst (hw ζ hζ)).symm).trans (add_zero _).symm⟩
  have hDb : D.IsBuilding 3 (δ.δ 0).δ := hb'.congr (fun o => ((δ.δ 0).pos o).le) hrel rfl rfl
  have hag : BuildingData.Agree ψ D G (floorIndex x.1 l) := by
    refine ⟨h1, hfl, h4, ?_, ?_, fun ζ => (hpos ζ).trans (by rw [hrel.posAll]), fun ζ => (hneg ζ).trans (by rw [hrel.negAll]), ?_, fun _ => rfl, fun _ => rfl, ?_⟩
    · intro ζ ξ hξ
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
      rw [h2 y hy] at hξ
      obtain ⟨z, z', h6, h7, h8, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 hξ.1
      obtain ⟨hz, hz'⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) h6 h7
      obtain rfl := MultiDisks.eq_of_proj_eq hk hz (hed y hy) h8
      refine (h3 z' (MultiDisks.core_subset_dom hz')).2 ?_
      rcases hB.floor_node _ _ h6 with h9 | h9 | h9
      · exact hA.node_mem y z' ⟨h6, h9⟩
      · exact absurd ((hs.glue_isIface hk ha (a' := G.a) (u' := G.u)).2 ⟨e y, z', h9, h7, rfl, rfl⟩).2 (fun h => Nat.succ_ne_self _ (h.symm.trans hξ.2.symm))
      · exact absurd ((hs.glue_isIface hk ha (a' := G.a) (u' := G.u)).2 ⟨z', e y, h9, ((gluePar x).at_eq_of_mem_nodes h6).symm.trans h7, rfl, rfl⟩).2 (fun h => Nat.succ_ne_self _ (h.symm.trans hξ.2))
    · intro ζ
      exact hg.image_iff hk' hk h2 (fun z hz => 𝔅.free_subset_core _ (Or.inl (Or.inr hz))) (fun z hz => MultiDisks.core_subset_dom (𝔅'.free_subset_core _ (Or.inl (Or.inr hz)))) hA.mark ζ
    · intro ζ
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
      rw [h2 y hy]
      exact (hs'.glue_orbit hk' (𝔅'.free_subset_core _) hy).trans ((hA.orbit y).trans (hs.glue_orbit hk (𝔅.free_subset_core _) (hed y hy)).symm)
    · intro ζ ζ'
      ext w
      have key : ∀ (z z' : (NodedSurface.sigma Y').S) (hz : C.IsIface z z'), angleOf δ 𝔅' hC x'.2.2 z z' = Prod.map (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z') ⁻¹' angleOf δ 𝔅 hB x.2.2 (e z) (e z') := fun z z' hz =>
        hR.angleOf_resZ hC hB hD 0 x.2.2 ⟨(z, z'), hz⟩ ((hA.isIface_iff z z').2 hz) rfl
      constructor
      · rintro ⟨z, z', h6, h7, rfl, rfl, w, h8, rfl⟩
        obtain ⟨hz, hz'⟩ := mem_core_of_nodes (𝒟 := 𝔅'.𝒟) h6.1 h7
        have hz := MultiDisks.core_subset_dom hz
        have hz' := MultiDisks.core_subset_dom hz'
        have h9 : w ∈ angleOf δ 𝔅' hC x'.2.2 z z' := h8
        rw [key z z' h6] at h9
        refine ⟨e z, e z', (hA.isIface_iff z z').2 h6, ((hg.par z h6.mem_nodalPts.1).symm).trans h7, (h2 z hz).symm, (h2 z' hz').symm, _, h9, ?_⟩
        exact Prod.ext (h5 z hz w.1).symm (h5 z' hz' w.2).symm
      · rintro ⟨p, p', h6, h7, h8, h9, v, h10, h11⟩
        obtain ⟨z, hz, rfl⟩ := MultiDisks.exists_rep hk' ζ
        obtain ⟨z', hz', rfl⟩ := MultiDisks.exists_rep hk' ζ'
        obtain ⟨hp, hp'⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) h6.1 h7
        obtain rfl := MultiDisks.eq_of_proj_eq hk hp (hed z hz) (h8.trans (h2 z hz))
        obtain rfl := MultiDisks.eq_of_proj_eq hk hp' (hed z' hz') (h9.trans (h2 z' hz'))
        have h12 : C.IsIface z z' := (hA.isIface_iff z z').1 h6
        obtain ⟨w₁, w₂⟩ := w
        obtain ⟨w₁, rfl⟩ := (MultiDisks.D_bijective hk' hz).2 w₁
        obtain ⟨w₂, rfl⟩ := (MultiDisks.D_bijective hk' hz').2 w₂
        have h13 := (MultiDisks.D_bijective hk (hed z hz)).1 ((congrArg Prod.fst h11).trans (h5 z hz w₁))
        have h14 := (MultiDisks.D_bijective hk (hed z' hz')).1 ((congrArg Prod.snd h11).trans (h5 z' hz' w₂))
        refine ⟨z, z', h12, (hg.par z h12.mem_nodalPts.1).trans h7, rfl, rfl, (w₁, w₂), ?_, rfl⟩
        change (w₁, w₂) ∈ angleOf δ 𝔅' hC x'.2.2 z z'
        rw [key z z' h12]
        have h15 : v = (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z w₁, tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e z' w₂) := Prod.ext h13 h14
        have h16 : v ∈ angleOf δ 𝔅 hB x.2.2 (e z) (e z') := h10
        rw [h15] at h16
        exact h16
  have hrange : range ψ = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (range e ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x)) := by
    ext ξ
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ξ
    refine (h3 p hp).trans ⟨fun h => ⟨p, ⟨h, hp⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨h6, h7⟩, h8⟩
    exact (h3 p hp).1 (h8 ▸ (h3 q h7).2 h6)
  have htp : floorIndex x.1 l + D.top = floorIndex x.1 (l + C.top) := by
    rw [add_comm l]
    exact (add_comm _ _).trans (floorIndex_shift htop (r := x.1) (r' := x'.1) (fun _ => rfl) le_rfl).symm
  have hpart := hag.isPart hDb hb
  rw [hrange, htp] at hpart
  refine ⟨hpart, ?_⟩
  let αD : Building H 3 (δ.δ 0).δ := ⟨_, D, hDb⟩
  let αG : Building H 3 (δ.δ 0).δ := ⟨_, G, hb⟩
  let α' : Building H 3 (δ.δ 0).δ := ⟨_, G', hb'⟩
  have i1 : Building.Iso (αG.restrict le_rfl (δ.δ 0).pos hpart) αD := Building.isoOfAgree (β₁ := αG) (β₂ := αG) (α₁ := αG.restrict le_rfl (δ.δ 0).pos hpart) (α₂ := αD) hpart.agree hag (Building.Iso.refl _) (by
    rw [image_univ]
    exact ((MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).range_incl hpart.clopen).trans hrange.symm)
  have i2 : Building.Iso αD α' := Building.Iso.ofRel (α := αD) (β := α') (NodedSurface.Iso.refl _) (by rw [BuildingData.pull_refl]; exact hrel.symm)
  exact ⟨i1.trans i2⟩

end BuildingData.Agree

end SFT
