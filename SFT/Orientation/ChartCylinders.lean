import SFT.Orientation.FloorCylinderOr
import SFT.Orientation.ChartFloors
import SFT.Orientation.CentreDeco
import SFT.Orientation.CentreGlue
import SFT.Orientation.CylinderClause

/-!
# The trivial cylinders of the floors of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The hypotheses of `exists_cylinderChoice` and `exists_glue_floorSurfOr_cylinders` for the floors (or unions of floors) of the building at the centre of a chart.

* `holFields_of_emb`: holomorphic fields on an open and closed part.
* `OrbitData.IsCylOf.restr`: the hypothesis on a cylinder passes to a part of the surface.
* **`ChartData.isCylOf`**: a trivial cylinder of the building with the exact form `(T s + c, γ (k t))` (`IsOrbitCyl`), whose markers lie on one line, satisfies `IsCylOf`.
* `ChartData.exists_pt_cyl`: a chart has a point with a constraint on every trivial cylinder, because its surface is stable.
* **`ChartData.exists_isCylOf_part`**, `ChartData.special_cyl_part`, `ChartData.exists_pt_cyl_part`: `ChartData.points_part`: the hypotheses for the parts of the building.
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

open BuildingDisks NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 0. Holomorphic fields on a part -/

/-- **Without holomorphic fields on a surface there are none on an open and closed part**: a field on the part is continued by `0`. -/
theorem holFields_of_emb {X X' : NodalSurface 0} {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 X'.S} (e : HolEmb k' k) (hc : IsClosed (range e.f)) {Z : Set X.S} {Z' : Set X'.S} (hZ : ∀ y, e.f y ∈ Z → y ∈ Z') (h : holFields k Z = ⊥) : holFields k' Z' = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => funext fun y => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hξ
  let η : X.S → E2 := fun x => if x ∈ range e.f then tf e.f (e.g x) (ξ (e.g x)) else 0
  have hη : ∀ y, η (e.f y) = tf e.f y (ξ y) := fun y => (if_pos ⟨y, rfl⟩).trans (by rw [e.left])
  have near : ∀ x, x ∉ range e.f → η =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with z hz using if_neg hz
  have g1 : SmoothVectorField η := fun x => by
    by_cases hx : x ∈ range e.f
    · obtain ⟨y, rfl⟩ := hx
      have a1 : SmoothVFAt ξ (e.g (e.f y)) := h1 _
      refine SmoothVFAt.congr (smoothVFAt_conj (f := e.g) (g := e.f) (e.smooth_g y) (e.smooth _) (e.right y) a1) ?_
      filter_upwards [e.emb.isOpen_range.mem_nhds ⟨y, rfl⟩] with z hz using if_pos hz
    · exact SmoothVFAt.congr (smoothVectorField_zero (M := X.S) x) (near x hx)
  have g2 : e.pullV η = ξ := funext fun y => (congrArg (tf e.g (e.f y)) (hη y)).trans (e.tg_tf y _)
  have g3 : IsDbar k η fun _ => 0 := isDbar_of_charts g1 fun x => by
    obtain ⟨ψ, b1, b2⟩ := exists_holChart X k x
    refine ⟨ψ, b1, b2, fun v => ?_⟩
    by_cases hx : x ∈ range e.f
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨φ, a1, a2, a3, a4⟩ := e.holChart_comp b1 b2
      obtain ⟨-, c2⟩ := e.dbar_read g1 b1 a3 (fun z hz => (a4 z).1 hz) a2
      have h4 := h3 φ a1 y a2 (tf e.g (e.f y) v)
      rw [← e.holo_g, ← g2, c2, c2, e.tf_tg, e.tf_tg] at h4
      refine Eq.trans ?_ h4
      simp only [ContinuousLinearMap.zero_apply, map_zero]
    · have c1 : dC (readVF ψ η) x = dC (readVF ψ fun _ => 0) x := Filter.EventuallyEq.mfderiv_eq ((near x hx).mono fun y hy => by simp only [readVF, hy])
      rw [c1]; exact isDbar_zero ψ b1 x b2 v
  have h5 : η = 0 := (Submodule.eq_bot_iff _).1 h _ ⟨⟨g1, fun x hx => by
    by_cases hx' : x ∈ range e.f
    · obtain ⟨y, rfl⟩ := hx'
      rw [hη, h2 y (hZ y hx), map_zero]
    · exact if_neg hx'⟩, g3⟩
  exact e.tf_inj y ((hη y).symm.trans ((congrFun h5 _).trans (map_zero _).symm))

/-! ## 1. Parts of a surface -/

section Part

variable {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {I : Type} [Fintype I] (𝒰 : W.Partition I) {i : I}

/-- The components of a part, as spaces. -/
def compPart (y : (𝒰.surf i).S) : connectedComponent y ≃ₜ connectedComponent (𝒰.val i y) :=
  (isOpenEmbedding_pval.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (ext fun x => by
    constructor
    · rintro ⟨w, hw, rfl⟩; exact mem_connectedComponent_part.1 hw
    · intro hx
      obtain ⟨w, rfl⟩ := exists_pval (hU := 𝒰.closed i) (IsClopen.connectedComponent_subset ⟨𝒰.closed i, (𝒰.U i).isOpen⟩ (pval_mem y) hx)
      exact ⟨w, mem_connectedComponent_part.2 hx, rfl⟩))

theorem simplyConnected_surf {y : (𝒰.surf i).S} (h : SimplyConnectedSpace (connectedComponent (𝒰.val i y))) : SimplyConnectedSpace (connectedComponent y) := (compPart 𝒰 y).toHomotopyEquiv.simplyConnectedSpace

theorem ncard_part (Z : Set X.S) (y : (𝒰.surf i).S) : (𝒰.val i ⁻¹' Z ∩ connectedComponent y).ncard = (Z ∩ connectedComponent (𝒰.val i y)).ncard := by
  rw [← ncard_image_of_injective _ (pval_injective (hU := 𝒰.closed i))]
  refine congrArg ncard (ext fun x => ⟨?_, fun hx => ?_⟩)
  · rintro ⟨w, hw, rfl⟩; exact ⟨hw.1, mem_connectedComponent_part.1 hw.2⟩
  · obtain ⟨w, rfl⟩ := exists_pval (hU := 𝒰.closed i) (IsClopen.connectedComponent_subset ⟨𝒰.closed i, (𝒰.U i).isOpen⟩ (pval_mem y) hx.2)
    exact ⟨w, ⟨hx.1, mem_connectedComponent_part.2 hx.2⟩, rfl⟩

/-- **The hypothesis on a cylinder passes to a part of the surface.** -/
theorem OrbitData.IsCylOf.restr {𝒪 : OrbitData W J a u} {p n' : W.Γ} (h : 𝒪.IsCylOf p n') {p₁ n₁ : (𝒰.sys i).Γ} (e1 : Partition.IsSplit.pt 𝒰 i p₁ = p) (e2 : Partition.IsSplit.pt 𝒰 i n₁ = n') : (𝒰.orbits 𝒪 i).IsCylOf p₁ n₁ := by
  subst e1 e2
  have hne : p₁ ≠ n₁ := fun e => h.ne (congrArg _ e)
  refine ⟨hne, mem_connectedComponent_part.2 h.neg, fun y hy hy' => ?_, ?_, h.weight, fun hb => (h.mark hb).restr 𝒰 rfl rfl h.neg hne⟩
  · exact (h.pts _ ((pts_restr (𝒰.sat i)).1 hy) (mem_connectedComponent_part.1 hy')).imp (fun e => pval_injective (hU := 𝒰.closed i) e) fun e => pval_injective (hU := 𝒰.closed i) e
  · obtain ⟨φ, φ', h1, γ, hγ, c, h2⟩ := h.cyl
    obtain ⟨k1, k2⟩ := NodedSurface.IsCylCoord.down (hU := 𝒰.closed i) h1 h.neg fun e => hne (Subtype.ext e)
    exact ⟨_, _, k1, γ, hγ, c, fun r => ⟨(congrArg a (k2 r)).trans (h2 r).1, (congrArg u (k2 r)).trans (h2 r).2⟩⟩

/-- The cylinders of `IsCylUnion` satisfy `IsCylOf`; so by `exists_isCylUnion` the hypotheses of `IsCylOf` can be satisfied, for every orbit. -/
theorem IsCylUnion.isCylOf {𝒪 : OrbitData W J a u} {C : Type} {p n' : C → W.Γ} {z : C → X.S} (hC : IsCylUnion 𝒪 p n' z) (q : C) : 𝒪.IsCylOf (p q) (n' q) := by
  refine ⟨hC.ne q, hC.neg q, fun y hy hy' => ?_, hC.cyl q, hC.weight q, hC.mark q⟩
  obtain ⟨q', h⟩ := hC.pts y hy
  have h1 : y ∈ connectedComponent (p q').1 := by
    rcases h with h | h
    · exact h ▸ mem_connectedComponent
    · exact h ▸ hC.neg q'
  obtain rfl := hC.eq_of_mem h1 hy'
  exact h

end Part

/-! ## 2. The building at the centre of a chart -/

attribute [local instance] ChartData.finEnds

namespace ChartData

variable {δ : WeightSequence J} {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u}

/-- **A trivial cylinder of the exact form with markers on one line.** -/
theorem isCylOf {ray : X.Srf.S → E2} (hm : 𝒪.Marked ray) (hO : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (𝒪.at_ y)) {p q : (endSystem δ X.hB).Γ} (hc : X.B.IsCylPair q.1 p.1) (ho : X.B.IsOrbitCyl p.1 q.1)
    (hr : (ray q.1, ray p.1) ∈ X.Srf.cylAngle q.1 p.1) : 𝒪.IsCylOf p q := by
  have hcc : connectedComponent q.1 = connectedComponent p.1 := connectedComponent_eq hc.2.2.1
  obtain ⟨φ, φ', h1, P, hP, γ, hγ, c, h2⟩ := ho
  have e : 𝒪.at_ p = P := Option.some.inj ((hO p).symm.trans hP)
  have e' : 𝒪.P p = P.1 := congrArg Subtype.val e
  refine ⟨fun h => hc.ne X.hB (congrArg Subtype.val h), hcc ▸ mem_connectedComponent, fun y hy hy' => ?_, ⟨φ, φ', h1, γ, e' ▸ hγ, c, fun r => by rw [e']; exact h2 r⟩, fun m => ?_, fun _ => OrbitData.isAligned_of_marked hm hr⟩
  · obtain ⟨-, z, hz, z', hz', -, hs, -⟩ := id hc.2.2.2
    have h3 : ∀ w ∈ X.B.special, w ∈ connectedComponent p.1 → w = z ∨ w = z' := fun w hw hw' => hs.subset ⟨hw, hcc ▸ hw'⟩
    have hd := disjoint_left.1 X.hB.disjoint_punct
    have hzp : z = p.1 := ((h3 _ (BuildingData.punct_subset_special (Or.inl hc.2.1)) mem_connectedComponent).resolve_right fun h => hd hc.2.1 (h ▸ hz')).symm
    have hzq : z' = q.1 := ((h3 _ (BuildingData.punct_subset_special (Or.inr hc.1)) (hcc ▸ mem_connectedComponent)).resolve_left fun h => hd (h ▸ hz) hc.1).symm
    rw [← hzp, ← hzq]
    refine h3 y ?_ hy'
    exact ((mem_pts_iff X.hB).1 hy).elim (fun h => BuildingData.punct_subset_special h) Or.inr
  · change (δ.δ m).δ (X.B.orbit p.1) = (δ.δ m).δ (X.B.orbit q.1)
    rw [hc.orbit_eq X.hB]

/-- A trivial cylinder has two special points. -/
theorem ncard_special_cyl {y : X.Srf.S} (hy : X.B.IsTrivialCyl y) : (X.B.special ∩ connectedComponent y).ncard = 2 := by
  obtain ⟨-, z, -, z', -, hne, hs, -⟩ := hy
  rw [hs, ncard_pair hne]

/-- **There is a point with a constraint on every trivial cylinder**, because the surface of the chart is stable. -/
theorem exists_pt_cyl {y : X.Srf.S} (hy : X.B.IsTrivialCyl y) : ∃ z : X.K.pts, (z : X.Srf.S) ∈ connectedComponent y := by
  by_contra! h0
  obtain ⟨c, y⟩ := y
  refine X.stable c y (Or.inl ⟨simplyConnected_piece.2 hy.1, ?_⟩)
  have h1 := ncard_piece X.Y (X.B.special ∪ X.P) c y
  refine (h1.trans (Eq.trans (congrArg ncard (ext fun x => ⟨?_, fun hx => ⟨Or.inl (Or.inl hx.1), hx.2⟩⟩)) (ncard_special_cyl hy))).le
  rintro ⟨(hx | hx) | hx, hx'⟩
  · exact ⟨hx, hx'⟩
  · exact absurd hx' (h0 ⟨x, X.pts_eq.symm.subset hx⟩)
  · exact ⟨Or.inr hx, hx'⟩

/-! ## 3. The floors -/

variable {I : Type} [Fintype I] {𝒰 : (endSystem δ X.hB).Partition I} {ϖ : Fin (X.B.top + 1) → I} (hϖ : ∀ x i, x ∈ 𝒰.U i ↔ ϖ (X.floorLev.fl x) = i) (i : I)

/-- **The cylinders of a part of the building.** -/
theorem exists_isCylOf_part {ray : X.Srf.S → E2} (hm : 𝒪.Marked ray) (hO : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (𝒪.at_ y)) (ho : ∀ q p, X.B.IsCylPair q p → X.B.IsOrbitCyl p q) (hr : ∀ q p, X.B.IsCylPair q p → (ray q, ray p) ∈ X.Srf.cylAngle q p) :
    ∀ y ∈ (X.floorLev.restr hϖ i).cyl, ∃ p n' : (𝒰.sys i).Γ, y ∈ connectedComponent p.1 ∧ (𝒰.orbits 𝒪 i).IsCylOf p n' ∧ X.B.IsCylPair (𝒰.val i n'.1) (𝒰.val i p.1) := fun y hy => by
  have hy' : X.B.IsTrivialCyl (𝒰.val i y) := hy
  obtain ⟨z, hz, -, -, h1, -⟩ := BuildingData.IsTrivialCyl.exists_punct X.hB hy'
  have hcc := connectedComponent_eq h1
  obtain ⟨z', hz'⟩ := BuildingData.exists_cylPair_left X.hB hz ((BuildingData.isTrivialCyl_congr hcc).1 hy')
  have hU : ∀ x ∈ connectedComponent (𝒰.val i y), x ∈ 𝒰.U i := fun x hx => IsClopen.connectedComponent_subset ⟨𝒰.closed i, (𝒰.U i).isOpen⟩ (pval_mem y) hx
  obtain ⟨p, rfl⟩ := exists_pval (hU := 𝒰.closed i) (hU _ h1)
  have h2 : z' ∈ connectedComponent (𝒰.val i y) := by
    rw [hcc]; exact (connectedComponent_eq hz'.2.2.1).subset mem_connectedComponent
  obtain ⟨n', rfl⟩ := exists_pval (hU := 𝒰.closed i) (hU _ h2)
  let p₁ : (𝒰.sys i).Γ := ⟨p, show _ ∈ X.B.punct from Or.inl hz'.2.1⟩
  let n₁ : (𝒰.sys i).Γ := ⟨n', show _ ∈ X.B.punct from Or.inr hz'.1⟩
  exact ⟨p₁, n₁, mem_connectedComponent_part.2 (hcc.subset mem_connectedComponent), (isCylOf hm hO hz' (ho _ _ hz') (hr _ _ hz')).restr 𝒰 rfl rfl, hz'⟩

/-- Every positive end of a trivial cylinder of the part is one of the points `pp q`. -/
theorem exists_eq_pos [DecidableEq I] [∀ j, Fintype ((X.floorLev.restr hϖ i).cylPart.sys j).Γ] {C : Type} {pp nn : C → ((X.floorLev.restr hϖ i).cylPart.sys false).Γ} {z : C → ((X.floorLev.restr hϖ i).cylPart.surf false).S} (hC : IsCylUnion ((X.floorLev.restr hϖ i).cylPart.orbits (𝒰.orbits 𝒪 i) false) pp nn z)
    (hc : ∀ q, X.B.IsCylPair (𝒰.val i ((X.floorLev.restr hϖ i).cylPart.val false (nn q).1)) (𝒰.val i ((X.floorLev.restr hϖ i).cylPart.val false (pp q).1))) {q' r : X.Srf.S} (hr : X.B.IsCylPair q' r) (hi : r ∈ 𝒰.U i) : ∃ q, 𝒰.val i ((X.floorLev.restr hϖ i).cylPart.val false (pp q).1) = r := by
  obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed i) hi
  have h1 : y ∈ (X.floorLev.restr hϖ i).cyl := show X.B.IsTrivialCyl _ from (BuildingData.isTrivialCyl_congr (connectedComponent_eq hr.2.2.1)).1 hr.2.2.2
  obtain ⟨w, rfl⟩ := exists_pval (hU := (X.floorLev.restr hϖ i).cylPart.closed false) ((X.floorLev.restr hϖ i).mem_cylPart_false.2 h1)
  have hw : w ∈ (((X.floorLev.restr hϖ i).cylPart.sys false).Γ : Set _) := show _ ∈ X.B.punct from Or.inl hr.2.1
  obtain ⟨q, h | h⟩ := hC.pts w (Or.inl hw)
  · exact ⟨q, h ▸ rfl⟩
  · subst h
    exact (disjoint_left.1 X.hB.disjoint_punct hr.2.1 (hc q).1).elim

/-- The special points on the cylinders of a part. -/
theorem special_cyl_part : ∀ y ∈ (X.floorLev.restr hϖ i).cyl, SimplyConnectedSpace (connectedComponent y) ∧ (𝒰.val i ⁻¹' X.B.special ∩ connectedComponent y).ncard = 2 := fun y hy =>
  ⟨simplyConnected_surf 𝒰 (show X.B.IsTrivialCyl (𝒰.val i y) from hy).1, (ncard_part 𝒰 _ y).trans (ncard_special_cyl hy)⟩

/-- The points with constraints on the cylinders of a part. -/
theorem exists_pt_cyl_part [∀ i, Fintype (𝒰.sys i).Γ] (𝒜 : Ambient J (SFT.Filler.emC X.L)) : ∀ y ∈ (X.floorLev.restr hϖ i).cyl, ∃ q, ((X.pointCon 𝒜).restr hϖ i).pt q ∈ connectedComponent y := fun y hy => by
  obtain ⟨z, hz⟩ := exists_pt_cyl (X := X) hy
  have h1 : (z : X.Srf.S) ∈ 𝒰.U i := IsClopen.connectedComponent_subset ⟨𝒰.closed i, (𝒰.U i).isOpen⟩ (pval_mem y) hz
  refine ⟨⟨z, (hϖ _ i).1 h1⟩, mem_connectedComponent_part.2 ?_⟩
  exact (congrArg (· ∈ connectedComponent (𝒰.val i y)) ((X.pointCon 𝒜).restr_pt hϖ i ⟨z, (hϖ _ i).1 h1⟩)).mpr hz

/-- **The points of a part**: the special points and the points with constraints of the part are finitely many, disjoint, and there are no holomorphic fields which vanish there. -/
theorem points_part [∀ i, Fintype (𝒰.sys i).Γ] (𝒜 : Ambient J (SFT.Filler.emC X.L)) (p : ∀ i, (𝒰.surf i).S) : (𝒰.val i ⁻¹' X.B.special).Finite ∧ 𝒰.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} = 𝒰.val i ⁻¹' X.B.special ∪ range ((X.pointCon 𝒜).restr hϖ i).pt ∧
    (∀ q, ((X.pointCon 𝒜).restr hϖ i).pt q ∉ 𝒰.val i ⁻¹' X.B.special) ∧ holFields (𝒰.surf i).j (𝒰.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) = ⊥ ∧ (𝒰.sys i).pts ⊆ 𝒰.val i ⁻¹' X.B.special := by
  have e : ∀ q, 𝒰.val i (((X.pointCon 𝒜).restr hϖ i).pt q) = q.1.1 := fun q => (X.pointCon 𝒜).restr_pt hϖ i q
  refine ⟨(X.finite_marked.subset subset_union_left).preimage (pval_injective (hU := 𝒰.closed i)).injOn, ext fun y => mem_marked_iff.trans (or_congr Iff.rfl ⟨fun hy => ?_, ?_⟩), fun q hq => (X.con _ q.1.2).1 ((e q) ▸ hq), ?_, fun y hy => ?_⟩
  · have hy' : 𝒰.val i y ∈ X.K.pts := X.pts_eq.symm.subset hy
    exact ⟨⟨⟨_, hy'⟩, (hϖ _ i).1 (pval_mem y)⟩, pval_injective (hU := 𝒰.closed i) (e _)⟩
  · rintro ⟨q, rfl⟩
    exact X.pts_eq.subset ((e q).symm ▸ q.1.2)
  · have : Nonempty X.Srf.S := ⟨𝒰.val i (p i)⟩
    have : Nonempty (𝒰.surf i).S := ⟨p i⟩
    refine holFields_of_emb (X := X.Srf.conn) (X' := (𝒰.surf i).conn) (𝒰.emb p i) ?_ (fun _ h => h) (holFields_marked' X)
    exact (Subtype.range_coe (s := (𝒰.U i : Set X.Srf.S))).symm ▸ 𝒰.closed i
  · exact ((mem_pts_iff X.hB).1 ((pts_restr (𝒰.sat i)).1 hy)).elim (fun h => BuildingData.punct_subset_special h) Or.inr

end ChartData

end SFT
