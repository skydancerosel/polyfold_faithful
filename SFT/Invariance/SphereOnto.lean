import SFT.Invariance.ConstSphereGeneral
import SFT.Invariance.PerturbationInvariance
import SFT.Invariance.SphereClass
import SFT.Perturbation.ParamOntoClosure
import SFT.Perturbation.ProductPositionOnePart

/-!
# The linearized operator modulo the forms which vanish on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 14.1.

Let the building over `x` have one floor and a marked sphere, and let `Λ` be a multisection which does not perturb on the marked sphere near `x`, with `Λ(∂̄_J̃(x)) > 0`. Then the marked sphere is holomorphic, so it is constant, and the operator of `∂̄_J̃` at a constant sphere is onto. So no perturbation on the
sphere is needed:

* `Building.IsMarked.pieceSet_eq`, `Building.IsMarked.sphereZero_iff_piece`: the marked sphere is a connected piece of the building;
* **`exists_sub_mem_sphereFib`**: every operator of `T(∂̄_J̃, Λ)(x)` is onto modulo the vectors whose form vanishes on the marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold

noncomputable section

namespace SFT

open NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The marked sphere is a piece -/

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The connected piece with a marked point of the sphere is the marked sphere.** -/
theorem IsMarked.pieceSet_eq (h : α.IsMarked) {x : α.dom.S} (hx : x ∈ α.data.sphereMark) {p : α.floorPieces} (hp : x ∈ pieceSet p) : pieceSet p = connectedComponent x := by
  obtain ⟨x₀, -, -, hsp, -, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h0 : x ∈ connectedComponent x₀ := (hsp.symm ▸ hx : x ∈ α.data.special ∩ connectedComponent x₀).2
  rw [← connectedComponent_eq h0]
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x₀) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hq : ∀ y ∈ connectedComponent x₀, y ∉ α.dom.nodalPts := fun y hy h1 => by
    have h2 : y ∈ α.data.special ∩ connectedComponent x₀ := ⟨Or.inr h1, hy⟩
    rw [hsp] at h2
    exact disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inr h2.1)) h1
  refine Subset.antisymm (fun y hy => ?_) ((connectedComponent_eq h0).trans_subset (component_subset (isPart_pieceSet p).clopen hp))
  refine NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) hC (fun a b hab ha => ((hq a ha) ⟨_, (BuildingData.mem_inner_nodes.1 hab).1, Sym2.mem_mk_left _ _⟩).elim) (x := x) ?_ h0
  exact ((mem_pieceSet_iff α p x).1 hp).trans ((mem_pieceSet_iff α p y).1 hy).symm

/-- A piece with the invariant of the marked sphere has a marked point of the sphere. -/
theorem exists_mark_of_inv {p : α.floorPieces} (hi : (α.piece p).inv = sphereInv) : ∃ x ∈ α.data.sphereMark, x ∈ pieceSet p := by
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := (α.piece p).data.sphereMark) (by rw [(isMarked_of_inv hi le_rfl (δ.δ 0).pos).marks]; norm_num)
  exact ⟨_, ((agree_piece α p).sphereMark x).2 hx, (α.dom.range_incl _).subset ⟨x, rfl⟩⟩

/-- **The condition on the marked sphere, on the piece which is the marked sphere.** -/
theorem IsMarked.sphereZero_iff_piece (h : α.IsMarked) {p : α.floorPieces} (hi : (α.piece p).inv = sphereInv) {e : α.Forms} : SphereZero e ↔ ∀ y ∈ pieceSet p, e.down.1 y = 0 := by
  obtain ⟨x, hx, hxp⟩ := exists_mark_of_inv hi
  have h1 := h.pieceSet_eq hx hxp
  rw [sphereZero_iff]
  refine ⟨fun h2 y hy => h2 x hx y (h1 ▸ hy), fun h2 x' hx' y hy => h2 y ?_⟩
  obtain ⟨x₀, -, -, hsp, -, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have h3 : ∀ z ∈ α.data.sphereMark, connectedComponent x₀ = connectedComponent z := fun z hz => connectedComponent_eq (hsp.symm ▸ hz : z ∈ α.data.special ∩ connectedComponent x₀).2
  rw [h1, ← h3 x hx, h3 x' hx']; exact hy

/-- The restriction to a piece where the form is `0`. -/
theorem pieceForm_eq_zero {p : α.floorPieces} {e : α.mu δ 0} (h : ∀ y ∈ pieceSet p, e.1 y = 0) : pieceForm p e = 0 :=
  Subtype.ext (funext fun y => h _ (pval_mem (hU := (isPart_pieceSet p).clopen.1) y))

end Building

/-! ## 2. The operator -/

variable {R : CRRep δ}

theorem inv_eq_of_near {x : R.S.A.Obj} (T : ChartTriv R x) {y₀ : R.S.A.Obj} (hy₀ : y₀ ∈ T.V) : ∀ᶠ y in 𝓝 y₀, (T.bld y).inv = (T.bld y₀).inv := by
  have h1 : ∀ᶠ y in 𝓝 y₀, R.g y ∈ classSet δ (T.bld y₀).cls := (continuous_g R).continuousAt.eventually ((isClopen_classSet _).isOpen.mem_nhds (by
    rw [← buildingClass_bld T hy₀]; exact mem_classSet_iff.2 rfl))
  filter_upwards [h1, T.iso.base.isOpen_source.mem_nhds hy₀] with y h2 hy
  rw [← buildingClass_bld T hy] at h2
  rw [← inv_cls, mem_classSet_iff.1 h2, inv_cls]

theorem _root_.Polyfold.SBLocalization.VarGerm.continuousAt_ptb' {A : SEP} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G) (b : B) : ContinuousAt (𝔤.ptb b) 0 :=
  ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)

/-- **On the marked sphere the vectors of `sphereFib` are `0`**: if the part `y'` is the piece `c` of the building over `y`, and has the invariant of the marked sphere, the vector `0` over `y'` is the restriction of every vector of `sphereFib` over `y`. -/
theorem RestrictsTo.rel_zero {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {y y' : R.S.A.Obj} {c : (T.bld y).floorPieces} {Rel : R.S.A.W → R.S.A.W → Prop} (h : RestrictsTo T T' y y' c Rel) (hy : y ∈ T.V) (hy' : y' ∈ T'.V)
    (hm : (T.bld y).IsMarked) (hi : (T'.bld y').inv = sphereInv) {w : R.S.A.P ⁻¹' {y}} (hw : w ∈ sphereFib R y) : Rel w.1 (0 : R.S.A.P ⁻¹' {y'}).1 := by
  obtain ⟨f, hf⟩ := h
  have hc : ((T.bld y).piece c).inv = sphereInv := (inv_cls _).symm.trans ((congrArg BClass.inv (cls_eq_of_iso f)).symm.trans ((inv_cls _).trans hi))
  have h1 := (hm.sphereZero_iff_piece hc).1 ((mem_sphereVec_iff hy w).1 hw hm)
  have h2 : pieceForm c (T.form y w) = 0 := pieceForm_eq_zero h1
  obtain ⟨w', h3, h4⟩ := hf w
  have h5 : w' = 0 := T'.form_injective hy' (h4.trans ((congrArg _ h2).trans ((map_zero _).trans (map_zero _).symm)))
  exact h5 ▸ h3

/-- Conversely, where the restriction to the marked sphere is `0`, the vector belongs to `sphereFib`. -/
theorem mem_sphereFib_of_pieceSet {x y : R.S.A.Obj} {T : ChartTriv R x} (hy : y ∈ T.V) (hm : (T.bld y).IsMarked) {c : (T.bld y).floorPieces} (hc : ((T.bld y).piece c).inv = sphereInv) {w : R.S.A.P ⁻¹' {y}} (h : ∀ z ∈ pieceSet c, (T.form y w).1 z = 0) : w ∈ sphereFib R y :=
  (mem_sphereVec_iff hy w).2 fun _ => (hm.sphereZero_iff_piece hc).2 h

/-- The zero vector has positive weight for the trivial multisection. -/
theorem zeroMultisection_zero_pos (y : R.S.A.Obj) : 0 < zeroMultisection R.S.A (0 : R.S.A.P ⁻¹' {y}).1 := by
  have h8 : (0 : R.S.A.P ⁻¹' {y}).1 = Polyfold.fiberZero R.S.A.P (R.S.A.P (0 : R.S.A.P ⁻¹' {y}).1) := by rw [show R.S.A.P (0 : R.S.A.P ⁻¹' {y}).1 = y from (0 : R.S.A.P ⁻¹' {y}).2]; rfl
  rw [zeroMultisection, if_pos h8]; exact one_pos

/-- **An object over a zero of the section with the invariant of the marked sphere lies over a constant sphere.** -/
theorem exists_constSphere_of_F_eq (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {y : R.S.A.Obj} (T : ChartTriv R y) (hi : (T.bld y).inv = sphereInv) (hsec : IsSection R.S.A.P R.F) (hF0 : R.F y = (0 : R.S.A.P ⁻¹' {y}).1) {P : Set S2} (hP : P.ncard = 3) :
    ∃ q, R.g y = buildingClass δ (constSphere q hP (δ.δ 0).δ) := by
  have h1 := T.form_section hR T.mem (hsec y)
  have h2 : (⟨R.F y, hsec y⟩ : R.S.A.P ⁻¹' {y}) = 0 := Subtype.ext hF0
  rw [h2, map_zero] at h1
  have hhol : (T.bld y).IsHolomorphic := crSection_eq_zero_iff.1 (congrArg Subtype.val h1).symm
  obtain ⟨z₀, -⟩ := exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
  obtain ⟨f₀⟩ := hhol.exists_iso_constSphere hi hP z₀
  exact ⟨_, (buildingClass_bld T T.mem).symm.trans (buildingClass_eq.2 ⟨f₀⟩)⟩

section Germ

variable {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : SFT.Fredholm.Ambient J Φ}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι}

/-- **Near `0` the vectors of positive weight have the restriction `0` to the marked sphere.** -/
theorem PieceVariations.supports_sphere (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) {Λ : R.S.A.W → ℚ≥0} (hΛ : SphereNear R Λ (R.S.A.X.PObj.levelVal 1 x)) (hm : (T.bld (R.S.A.X.PObj.levelVal 1 x)).IsMarked) {b : 𝒥} (hib : ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))).inv = sphereInv) :
    ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ w : R.S.A.W, R.S.A.P w = 𝔤.c.φ.symm (𝔤.g u) → 0 < Λ w → ∃ w' : R.S.A.W, R.S.A.P w' = (𝔤.cb b).φ.symm (𝔤.gb b u) ∧ 0 < zeroMultisection R.S.A w' ∧ ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2 := by
  have hpt : Tendsto 𝔤.pt (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) := by
    have h2 := 𝔤.continuousAt_pt.tendsto
    rwa [𝔤.pt_zero] at h2
  have hptb : Tendsto (𝔤.ptb b) (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 (xb b))) := by
    have h2 := (𝔤.continuousAt_ptb' b).tendsto
    rwa [𝔤.ptb_zero] at h2
  have hmark : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.g y ∈ markedSet δ := (continuous_g R).continuousAt.eventually (isClopen_markedSet.isOpen.mem_nhds (by
    rw [← buildingClass_bld T T.mem]; exact mem_markedSet.2 hm))
  filter_upwards [𝔤.isOpen.mem_nhds 𝔤.zero_mem, hpt.eventually hΛ, hpt.eventually hmark, hptb.eventually (inv_eq_of_near (Tb b) (Tb b).mem)] with u hu h1 h2 h3 w hw hw0
  have hm' : (T.bld (𝔤.pt u)).IsMarked := by
    rw [← buildingClass_bld T (𝔓.mem_V u hu)] at h2; exact mem_markedSet.1 h2
  obtain ⟨c, hc⟩ := 𝔓.piece b u hu
  exact ⟨_, (0 : R.S.A.P ⁻¹' {𝔤.ptb b u}).2, zeroMultisection_zero_pos _, RestrictsTo.rel_zero hc (𝔓.mem_V u hu) (𝔓.mem_Vb b u hu) hm' (h3.trans hib) (h1 ⟨w, hw⟩ hw0)⟩

set_option maxHeartbeats 1000000 in
/-- **The operator modulo the marked sphere, from a germ of variations together with the pieces**: the marked sphere is the piece `p`, and `x_b` the object over it. -/
theorem PieceVariations.exists_sub_mem (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {Λ : R.S.A.W → ℚ≥0} (hΛ : SphereNear R Λ (R.S.A.X.PObj.levelVal 1 x)) (hpos : 0 < Λ (R.F (R.S.A.X.PObj.levelVal 1 x)))
    (hm : (T.bld (R.S.A.X.PObj.levelVal 1 x)).IsMarked) {p : (T.bld (R.S.A.X.PObj.levelVal 1 x)).floorPieces} (hp : ((T.bld (R.S.A.X.PObj.levelVal 1 x)).piece p).inv = sphereInv) {b : 𝒥}
    (hb : RestrictsTo T (Tb b) (R.S.A.X.PObj.levelVal 1 x) (R.S.A.X.PObj.levelVal 1 (xb b)) p fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b 0 (𝔤.c w).2) :
    ∀ L ∈ (linearization R.F Λ x).support, ∀ (φ : MChart R.S.A.Obj) (hφ : R.S.A.X.PObj.IsChart φ) (hx : R.S.A.X.PObj.levelVal 1 x ∈ φ.source) (m : ℕ) (W : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin m → ℝ)).prod W)), φ.model.C = T 0 ⁻¹' quadrant m W 0 →
      ∀ w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}, ∃ u ∈ reducedTangentFiber hφ hx T, w - L u ∈ sphereFib R (R.S.A.X.PObj.levelVal 1 x) := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hsec : IsSection R.S.A.P R.F := hF.1.1.1
  have hib : ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))).inv = sphereInv := by
    obtain ⟨f, -⟩ := hb
    exact (inv_cls _).symm.trans ((congrArg BClass.inv (cls_eq_of_iso f)).trans ((inv_cls _).trans hp))
  -- the section is zero there, so the sphere is constant, and the operator is onto
  have hF0 : R.F (R.S.A.X.PObj.levelVal 1 (xb b)) = (0 : R.S.A.P ⁻¹' {(R.S.A.X.PObj.levelVal 1 (xb b))}).1 := by
    have h1 : (⟨R.F (R.S.A.X.PObj.levelVal 1 x), hsec (R.S.A.X.PObj.levelVal 1 x)⟩ : R.S.A.P ⁻¹' {(R.S.A.X.PObj.levelVal 1 x)}) ∈ sphereFib R (R.S.A.X.PObj.levelVal 1 x) := hΛ.self_of_nhds ⟨R.F (R.S.A.X.PObj.levelVal 1 x), hsec (R.S.A.X.PObj.levelVal 1 x)⟩ hpos
    have h2 := RestrictsTo.rel_zero hb T.mem (Tb b).mem hm hib h1
    have h3 := hb.section_rel hR hsec T.mem (Tb b).mem
    exact congrArg Subtype.val ((𝔤.cb b).fiberLin_injective (𝔤.memb b) (a₁ := ⟨R.F (R.S.A.X.PObj.levelVal 1 (xb b)), hsec (R.S.A.X.PObj.levelVal 1 (xb b))⟩) (a₂ := 0) (h3.trans h2.symm))
  obtain ⟨P, hP⟩ := exists_ncard_eq_three
  obtain ⟨q, hq⟩ := exists_constSphere_of_F_eq hR (Tb b) hib hsec hF0 hP
  have hzero := nonempty_localLinData_of_hasRepNear ((isScPlusMultisection_zeroMultisection R.S.A).hasRepNear (R.S.A.X.PObj.levelVal 1 (xb b)))
  have hsupp := 𝔓.supports_sphere hΛ hm hib
  have honto : ∀ τ : R.S.A.X.PObj.tangentFiber (xb b), ∃ v : 𝔤.V 0, scDeriv 𝔤.U (𝔤.gb b) 0 v = fiberCoord (𝔤.cb b).isChart (𝔤.memb b) τ := fun τ => by
    obtain ⟨v, hv, -⟩ := 𝔓.onto_pieces (Function.update 0 b τ)
    exact ⟨v, (hv b).trans (by rw [Function.update_self])⟩
  have key := 𝔤.exists_reduced_restrict_eq_zero hF b (𝔓.n_fib b) (fun u hu => 𝔓.n_f hR hsec b hu) hsupp honto hzero fun Lb hLb => surjective_constSphere hR q hP hn hq hLb
  intro L hL φ hφ hx m W T' hT' w
  obtain ⟨u, hu, h1⟩ := key _ hL φ hφ hx m W T' hT' w
  exact ⟨u, hu, mem_sphereFib_of_pieceSet T.mem hm hp fun y hy => PieceVariations.form_eq_zero_of_n _ h1 hb hy⟩

end Germ

set_option maxHeartbeats 1000000 in
/-- **Every operator of `T(∂̄_J̃, Λ)(x)` is onto modulo the vectors whose form vanishes on the marked sphere**, on the reduced tangent space, at a solution `x` with one floor, for a multisection `Λ` without perturbation on the marked sphere near `x`. -/
theorem exists_sub_mem_sphereFib (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {Λ : R.S.A.W → ℚ≥0} {x : R.S.A.X.PObj.Level 1} (hxb : R.S.A.X.PObj.levelVal 1 x ∉ R.S.A.X.PObj.boundary)
    (hΛ : SphereNear R Λ (R.S.A.X.PObj.levelVal 1 x)) (hpos : 0 < Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) :
    ∀ L ∈ (linearization R.F Λ x).support, ∀ (φ : MChart R.S.A.Obj) (hφ : R.S.A.X.PObj.IsChart φ) (hx : R.S.A.X.PObj.levelVal 1 x ∈ φ.source) (m : ℕ) (W : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin m → ℝ)).prod W)), φ.model.C = T 0 ⁻¹' quadrant m W 0 →
      ∀ w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}, ∃ u ∈ reducedTangentFiber hφ hx T, w - L u ∈ sphereFib R (R.S.A.X.PObj.levelVal 1 x) := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  have hsec : IsSection R.S.A.P R.F := hF.1.1.1
  intro L hL
  obtain ⟨d⟩ : Nonempty (LocalLinData R.S.A Λ x) := by
    by_contra hd
    rw [linearization, dif_neg hd] at hL
    simp at hL
  have hs := mem_smoothSet_of_pos hF d hpos
  obtain ⟨N, Φ, ⟨𝒜⟩⟩ := exists_ambient_some J
  obtain ⟨𝒥, _, T, xb, Tb, 𝔤, -, h𝔓⟩ := exists_faceGerm' 𝒜 hR hsec hs
  by_cases hm : (T.bld (R.S.A.X.PObj.levelVal 1 x)).IsMarked
  swap
  · intro φ hφ hx m W T' _ w
    refine ⟨0, Submodule.zero_mem _, (mem_sphereVec_iff T.mem _).2 fun h => (hm h).elim⟩
  have htop : (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.top = 0 := by
    have h1 := fun h => hxb ((mem_boundary_iff R).2 h)
    rw [← buildingClass_bld T T.mem] at h1
    exact Nat.lt_one_iff.1 (not_le.1 h1)
  have 𝔓 := h𝔓 fun z hz => (hm.not_isTrivialCyl le_rfl (δ.δ 0).pos htop z hz).elim
  obtain ⟨p, -, hp⟩ := hm.exists_piece_sphere
  obtain ⟨b, hb⟩ := 𝔓.cover p
  exact 𝔓.exists_sub_mem hn hR hΛ hpos hm hp hb L hL

end SFT
