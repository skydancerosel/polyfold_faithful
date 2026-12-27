import SFT.Invariance.BlockJoin
import SFT.Orientation.NeckMarkers
import SFT.Hamiltonian.DecoOrder
import SFT.Building.InterleaveAngles
import SFT.Perturbation.PieceLimitsPull
import SFT.Perturbation.SameShapeClass

/-!
# The decoration of a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 1.9; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2 and Lecture 14.

`join v u M` has `v` below and `u` above, joined at the punctures of the partial matching `M`; at the other punctures there are trivial cylinders. Let `d`, `d'` be decorations of `v` and `u` whose markers fit to `M`. The joined building has a decoration `e` which belongs to them:

* the negative free ends stand in the order `N_u' N_v`, the positive ones in the order `P_u P_v'`; here `N_u'`, `P_v'` are the punctures which `M` does not match, and in their places stand the free ends of the trivial cylinders;
* the markers at the images of the punctures of `v` and `u` are the images of the markers of `d` and `d'`;
* at each interface pair, also at a pair with an end of a trivial cylinder, the two markers form the matching angle;
* on each of the added cylinders the two markers lie on one line `t = const`;
* along all the markers, also at the interface, the map converges to the base point of the orbit.

The statements are for every building `β` with an isomorphism `f` from `join v u M` to `β`.

* **`Building.IsJoinDeco`**: these properties of `e`. **`Building.exists_isJoinDeco`**: there is such a decoration.
* **`Building.IsJoinDeco.map_orbit_N`**, **`Building.IsJoinDeco.map_orbit_P`**: the orbits at the free ends.
* `Building.IsJoinDeco.cylAngle`: if `v` and `u` have no trivial cylinders, the markers lie on one line on every trivial cylinder of `β`.
* **`Building.IsJoinDeco.exists_int`**: in a chart with the joined building at the centre, the integers `j` of all interface pairs, for the markers of `e`.
* `NodedSurface.IsEmb.exists_isCylCoord`, `Building.IsStd.isOrbitCyl`: coordinates of an embedded cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open CylEnd NodedSurface

/-! ## 1. Embedded cylinders -/

/-- Coordinates on a sphere with two points, pushed forward by an embedding. -/
theorem NodedSurface.IsEmb.exists_isCylCoord {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {z z' : Y.S} {φ φ' : OpenPartialHomeomorph Y.S ℂ} (hc : Y.IsCylCoord z z' φ φ') :
    ∃ ψ ψ', X.IsCylCoord (ι z) (ι z') ψ ψ' ∧ ∀ w, ψ.symm w = ι (φ.symm w) := by
  obtain ⟨ψ, h1, -, h3, h4⟩ := h.exists_push hc.pos
  obtain ⟨ψ', k1, -, k3, k4⟩ := h.exists_push hc.neg
  refine ⟨ψ, ψ', ⟨h1, k1, h3.trans hc.target, k3.trans hc.target', ?_, fun w hw => by rw [k4, h4, hc.inv w hw]⟩, h4⟩
  have e1 : ψ.source = ι '' φ.source := by
    rw [← ψ.symm_image_target_eq_source, ← φ.symm_image_target_eq_source, h3, image_image]
    exact image_congr fun w _ => h4 w
  rw [e1, hc.source, image_sdiff h.injective, image_singleton, h.image_component]

/-- A ray at one end of a cylinder determines a ray at the other end, on the same line. -/
theorem NodedSurface.exists_cylAngle_left {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord z z' φ φ') {r : E2} (hr : r ≠ 0) : ∃ w, w ≠ 0 ∧ (w, r) ∈ X.cylAngle z' z := by
  have hA : X.IsAngle z' z (X.cylAngle z' z) := (isAngle_iff_chart hc.neg hc.pos).2 ⟨1, one_ne_zero, hc.cylAngle_eq⟩
  obtain ⟨w, hw⟩ := hA.exists_left hr
  exact ⟨w, hA.ne_zero hw, hw⟩

theorem NodedSurface.exists_cylAngle_right {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord z z' φ φ') {r : E2} (hr : r ≠ 0) : ∃ w, w ≠ 0 ∧ (r, w) ∈ X.cylAngle z' z := by
  have hA : X.IsAngle z' z (X.cylAngle z' z) := (isAngle_iff_chart hc.neg hc.pos).2 ⟨1, one_ne_zero, hc.cylAngle_eq⟩
  obtain ⟨w, hw⟩ := hA.exists_right hr
  refine ⟨w, ?_, hw⟩
  obtain ⟨s, hs, e⟩ := hc.cylAngle_eq ▸ hw
  rintro rfl
  change _ * X.dφ φ z 0 = _ at e
  rw [map_zero, mul_zero, mul_one] at e
  exact hs.ne (Complex.ofReal_eq_zero.1 e.symm).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

/-- **A standard trivial cylinder is an orbit cylinder.** -/
theorem IsStd.isOrbitCyl [T2Space Q] {k : ℕ} {δ : OrbitsStar H → ℝ} {α : Building H k δ} {P : orbits H} {γ : EmbeddedLoop E Q} {c : ℝ} {κ : CylEnd.Sp.S → α.dom.S} (h : IsStd α P γ c κ) (hγ : γ ∈ P.1.reps) : α.data.IsOrbitCyl (κ p0) (κ pI) := by
  obtain ⟨ψ, ψ', hc, h1⟩ := h.emb.exists_isCylCoord isCylCoord_sp
  have h2 : ∀ p, α.dom.polar ψ p = κ (pt p) := fun p => (h1 _).trans (congrArg κ (polar_z p))
  refine ⟨ψ, ψ', hc, P, h.orbit_pos, γ, hγ, c, fun p => ⟨?_, ?_⟩⟩
  · rw [h2, h.a, cylA_pt]
  · rw [h2, h.u, cylU_pt, coverCurve]

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {bp : orbits H → Q}
  {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}

/-! ## 2. The statement -/

/-- **The decoration `e` of a joined building `f : join v u M ≅ β` which belongs to the decorations `d` of `v` and `d'` of `u`.** -/
structure IsJoinDeco (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (d : Deco bp v) (d' : Deco bp u) (e : Deco bp β) : Prop where
  /-- The negative free ends: the free ends of the cylinders at the punctures of `u` which are not matched, then the ends of `v`. -/
  N_eq : ∃ b : u.dom.S → β.dom.S, e.N = (freeNeg M d').map b ++ d.N.map (fun x => f.φ.φ (joinLow hv hu M x)) ∧ ∀ y ∈ freeNeg M d', ∃ p, β.data.IsCylPair (b y) p ∧ β.data.IsIface p (f.φ.φ (joinUpp hv hu M y))
  /-- The positive free ends: the ends of `u`, then the free ends of the cylinders at the punctures of `v` which are not matched. -/
  P_eq : ∃ b : v.dom.S → β.dom.S, e.P = d'.P.map (fun y => f.φ.φ (joinUpp hv hu M y)) ++ (freePos M d).map b ∧ ∀ x ∈ freePos M d, ∃ q, β.data.IsCylPair q (b x) ∧ β.data.IsIface (f.φ.φ (joinLow hv hu M x)) q
  ray_low : ∀ x, e.ray (f.φ.φ (joinLow hv hu M x)) = f.φ.D (joinLow hv hu M x) (d.ray x)
  ray_upp : ∀ y, e.ray (f.φ.φ (joinUpp hv hu M y)) = f.φ.D (joinUpp hv hu M y) (d'.ray y)
  /-- The markers at an interface pair form the matching angle. -/
  iface : ∀ z z', β.data.IsIface z z' → (e.ray z, e.ray z') ∈ β.data.angle z z'
  /-- The markers of an added cylinder lie on one line. -/
  cyl : ∀ q p, β.data.IsCylPair q p → (∀ x, q ≠ f.φ.φ (joinLow hv hu M x)) → (∀ y, q ≠ f.φ.φ (joinUpp hv hu M y)) → (e.ray q, e.ray p) ∈ β.dom.cylAngle q p
  lim : ∀ z ∈ β.data.posAll ∪ β.data.negAll, ∀ o, β.data.orbit z = some o → β.dom.IsDirLimit β.data.u z (e.ray z) (bp o)

/-! ## 3. The parts of a joined building -/

section Parts

variable (hv hu M)

/-- The point `y` of the trivial cylinder `s` below. -/
def lowCylPt (s : M.LowS) (y : CylEnd.Sp.S) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low (cyl M.lowP le_rfl (δ.δ 0).pos hv s y)

/-- The point `y` of the trivial cylinder `s` above. -/
def uppCylPt (s : M.UppS) (y : CylEnd.Sp.S) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp (cyl M.uppP le_rfl (δ.δ 0).pos hu s y)

/-- The points of a joined building. -/
theorem join_pt_cases (x : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S) : (∃ y, x = joinLow hv hu M y) ∨ (∃ y, x = joinUpp hv hu M y) ∨ (∃ s y, x = lowCylPt hv hu M s y) ∨ ∃ s y, x = uppCylPt hv hu M s y := by
  rcases (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cases x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨s, y, rfl⟩))
  · exact Or.inr (Or.inl ⟨y, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨s, y, rfl⟩))

theorem agree_lowCylPt (s : M.LowS) : BuildingData.Agree (lowCylPt hv hu M s) (cylD (M.lowP s)) (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data 0 := agree_lowCyl _ s

theorem agree_uppCylPt (s : M.UppS) : BuildingData.Agree (uppCylPt hv hu M s) (cylD (M.uppP s)) (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data 1 := agree_uppCyl _ s

theorem isDirLimit_joinLow_iff {x : v.dom.S} {w : E2} {q : Q} : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (joinLow hv hu M x) w q ↔ v.dom.IsDirLimit v.data.u x w q := by
  have h1 := (agree_old M.lowP le_rfl (δ.δ 0).pos hv).isDirLimit_iff (y := x) (v := w) (q := q)
  rw [tm_old] at h1
  have h2 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_low.isDirLimit_iff (y := old M.lowP le_rfl (δ.δ 0).pos hv x) (v := w) (q := q)
  rw [Matching.tm_low] at h2
  exact (h1.trans h2).symm

theorem isDirLimit_joinUpp_iff {x : u.dom.S} {w : E2} {q : Q} : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (joinUpp hv hu M x) w q ↔ u.dom.IsDirLimit u.data.u x w q := by
  have h1 := (agree_old M.uppP le_rfl (δ.δ 0).pos hu).isDirLimit_iff (y := x) (v := w) (q := q)
  rw [tm_old] at h1
  have h2 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_upp.isDirLimit_iff (y := old M.uppP le_rfl (δ.δ 0).pos hu x) (v := w) (q := q)
  rw [Matching.tm_upp] at h2
  exact (h1.trans h2).symm

theorem isOrbitCyl_lowCylPt (s : M.LowS) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsOrbitCyl (lowCylPt hv hu M s p0) (lowCylPt hv hu M s pI) :=
  IsStd.isOrbitCyl (IsStd.push (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_low (isStd_cyl s)) (par_mem _)

theorem isOrbitCyl_uppCylPt (s : M.UppS) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsOrbitCyl (uppCylPt hv hu M s p0) (uppCylPt hv hu M s pI) :=
  IsStd.isOrbitCyl (IsStd.push (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_upp (isStd_cyl s)) (par_mem _)

theorem isCylPair_lowCylPt (s : M.LowS) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair (lowCylPt hv hu M s pI) (lowCylPt hv hu M s p0) := by
  have hA := agree_lowCylPt hv hu M s
  have := connected_Sp
  refine ⟨(hA.neg pI).2 (Or.inl rfl), (hA.pos p0).2 (Or.inl rfl), ?_, ?_⟩
  · exact hA.emb.continuous.image_connectedComponent_subset pI (mem_image_of_mem _ (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))
  · exact ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_low.isTrivialCyl_iff (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floor_node _).1 (isTrivialCyl_cyl' s pI)

theorem isCylPair_uppCylPt (s : M.UppS) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair (uppCylPt hv hu M s pI) (uppCylPt hv hu M s p0) := by
  have hA := agree_uppCylPt hv hu M s
  have := connected_Sp
  refine ⟨(hA.neg pI).2 (Or.inl rfl), (hA.pos p0).2 (Or.inl rfl), ?_, ?_⟩
  · exact hA.emb.continuous.image_connectedComponent_subset pI (mem_image_of_mem _ (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))
  · exact ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).agree_upp.isTrivialCyl_iff (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floor_node _).1 (isTrivialCyl_cyl' s pI)

/-- The angle at an interface pair is the angle of the completed matching. -/
theorem angle_join (z : (plus M.lowP le_rfl (δ.δ 0).pos hv).data.pos) :
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.angle ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low z.1) ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e z).1) = (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).angle z := by
  ext w
  refine ⟨fun ⟨z', h1, _, h2⟩ => ?_, fun h => ⟨z, rfl, rfl, h⟩⟩
  rwa [Subtype.ext h1]

theorem isIface_join_e (z : (plus M.lowP le_rfl (δ.δ 0).pos hv).data.pos) :
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low z.1) ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e z).1) :=
  (Matching.isIface_cross _ _ _).2 ⟨z, rfl, rfl⟩

end Parts

/-! ## 4. The markers of the cylinders -/

/-- **The two markers of a trivial cylinder below**, determined by the marker of `u` at the puncture to which the cylinder is joined. -/
theorem exists_rays_low (d' : Deco bp u) (s : M.LowS) : ∃ r w : E2, r ≠ 0 ∧ w ≠ 0 ∧ (∀ y : u.data.neg, (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (cylP s) = oldN y → (r, d'.ray y.1) ∈ (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).angle (cylP s)) ∧
    (w, r) ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.cylAngle (lowCylPt hv hu M s pI) (lowCylPt hv hu M s p0) ∧
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (lowCylPt hv hu M s p0) r (bp (M.lowP s)) ∧
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (lowCylPt hv hu M s pI) w (bp (M.lowP s)) := by
  obtain ⟨y, hy⟩ := (isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e_cyl s
  have hi := isIface_join_e hv hu M (cylP s)
  have ha := angle_join hv hu M (cylP s)
  rw [hy] at hi ha
  have hB := (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isBuilding
  have hA := hB.angle_iface _ _ hi
  obtain ⟨r, hr⟩ := hA.exists_left (d'.ray_ne y.1)
  have hr0 := hA.ne_zero hr
  obtain ⟨w, hw0, hw⟩ := exists_cylAngle_left (isOrbitCyl_lowCylPt hv hu M s).choose_spec.choose_spec.1 hr0
  have ho : u.data.orbit y.1 = some (M.lowP s) := by
    have h1 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).orbit (cylP s)
    rw [hy] at h1
    exact h1.symm.trans (orbit_p0 s)
  obtain ⟨q, h1, h2⟩ := hB.angle_match _ _ _ hr
  have h3 := dirLimit_unique (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt u (Or.inr y.2) (d'.ray_ne y.1) ((isDirLimit_joinUpp_iff hv hu M).1 h2) (d'.lim y.1 (Or.inr y.2) _ ho)
  subst h3
  obtain ⟨q₀, hq⟩ := (isOrbitCyl_lowCylPt hv hu M s).isDirLimit_iff hw
  exact ⟨r, w, hr0, hw0, fun y' hy' => by rw [← oldN_inj (hy.symm.trans hy'), ← ha]; exact hr, hw, h1, (hq _).1.2 ((hq _).2.1 h1)⟩

/-- **The two markers of a trivial cylinder above**, determined by the marker of `v` at the puncture to which the cylinder is joined. -/
theorem exists_rays_upp (d : Deco bp v) (s : M.UppS) : ∃ r w : E2, r ≠ 0 ∧ w ≠ 0 ∧ (∀ z : v.data.pos, (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (oldP z) = cylN s → (d.ray z.1, r) ∈ (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).angle (oldP z)) ∧
    (r, w) ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.cylAngle (uppCylPt hv hu M s pI) (uppCylPt hv hu M s p0) ∧
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (uppCylPt hv hu M s pI) r (bp (M.uppP s)) ∧
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u (uppCylPt hv hu M s p0) w (bp (M.uppP s)) := by
  obtain ⟨z, hz⟩ := (isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).exists_oldP s
  have hi := isIface_join_e hv hu M (oldP z)
  have ha := angle_join hv hu M (oldP z)
  rw [hz] at hi ha
  have hB := (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isBuilding
  have hA := hB.angle_iface _ _ hi
  obtain ⟨r, hr⟩ := hA.exists_right (d.ray_ne z.1)
  obtain ⟨φ, hφ⟩ := NodedSurface.exists_isHolChart (X := (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom) ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low (oldP z).1)
  obtain ⟨ψ, hψ⟩ := NodedSurface.exists_isHolChart (X := (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom) ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp (cylN s).1)
  have hr0 : r ≠ 0 := by
    obtain ⟨c, hc, e⟩ := (isAngle_iff_chart hφ hψ).1 hA
    obtain ⟨t, ht, e1⟩ := e ▸ hr
    rintro rfl
    change _ * NodedSurface.dφ _ ψ _ 0 = _ at e1
    rw [map_zero, mul_zero] at e1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') hc e1.symm
  obtain ⟨w, hw0, hw⟩ := exists_cylAngle_right (isOrbitCyl_uppCylPt hv hu M s).choose_spec.choose_spec.1 hr0
  have ho : v.data.orbit z.1 = some (M.uppP s) := by
    have h1 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).orbit (oldP z)
    rw [hz] at h1
    exact h1.trans (orbit_pI s)
  obtain ⟨q, h1, h2⟩ := hB.angle_match _ _ _ hr
  have h3 := dirLimit_unique (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt v (Or.inl z.2) (d.ray_ne z.1) ((isDirLimit_joinLow_iff hv hu M).1 h1) (d.lim z.1 (Or.inl z.2) _ ho)
  subst h3
  obtain ⟨q₀, hq⟩ := (isOrbitCyl_uppCylPt hv hu M s).isDirLimit_iff hw
  exact ⟨r, w, hr0, hw0, fun z' hz' => by rw [← oldP_inj ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e.injective (hz.trans hz'.symm)), ← ha]; exact hr, hw, h2, (hq _).2.2 ((hq _).1.1 h2)⟩

/-- **The markers at all punctures of `join v u M`.** -/
theorem exists_joinRay {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') : ∃ ray : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S → E2, (∀ x, ray x ≠ 0) ∧ (∀ x, ray (joinLow hv hu M x) = d.ray x) ∧ (∀ y, ray (joinUpp hv hu M y) = d'.ray y) ∧
    (∀ z z', (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface z z' → (ray z, ray z') ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.angle z z') ∧
    (∀ q p, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair q p → (∀ x, q ≠ joinLow hv hu M x) → (∀ y, q ≠ joinUpp hv hu M y) → (ray q, ray p) ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.cylAngle q p) ∧
    ∀ z ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.posAll ∪ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.negAll, ∀ o, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.orbit z = some o →
      (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.IsDirLimit (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u z (ray z) (bp o) := by
  have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  choose r w r0 w0 r1 r2 r3 r4 using exists_rays_low (hv := hv) (hu := hu) (M := M) d'
  choose r' w' r0' w0' r1' r2' r3' r4' using exists_rays_upp (hv := hv) (hu := hu) (M := M) d
  have n1 : ∀ x y, joinLow hv hu M x ≠ joinUpp hv hu M y := fun x y => Matching.low_ne_upp _ _ _
  have n2 : ∀ x s y, joinLow hv hu M x ≠ lowCylPt hv hu M s y := fun x s y h => old_ne_cyl _ _ _ (Matching.low_injective _ h)
  have n3 : ∀ x s y, joinLow hv hu M x ≠ uppCylPt hv hu M s y := fun x s y => Matching.low_ne_upp _ _ _
  have n4 : ∀ x s y, joinUpp hv hu M x ≠ uppCylPt hv hu M s y := fun x s y h => old_ne_cyl _ _ _ (Matching.upp_injective _ h)
  have n5 : ∀ s y x, lowCylPt hv hu M s y ≠ joinUpp hv hu M x := fun s y x => Matching.low_ne_upp _ _ _
  have n6 : ∀ s y s' y', lowCylPt hv hu M s y ≠ uppCylPt hv hu M s' y' := fun s y s' y' => Matching.low_ne_upp _ _ _
  have i1 : ∀ {x x'}, joinLow hv hu M x = joinLow hv hu M x' → x = x' := fun h => old_inj (Matching.low_injective _ h)
  have i2 : ∀ {x x'}, joinUpp hv hu M x = joinUpp hv hu M x' → x = x' := fun h => old_inj (Matching.upp_injective _ h)
  have i3 : ∀ {s y s' y'}, lowCylPt hv hu M s y = lowCylPt hv hu M s' y' → s = s' ∧ y = y' := fun h => by
    have h1 := Matching.low_injective _ h
    obtain rfl := cyl_fst h1
    exact ⟨rfl, cyl_inj h1⟩
  have i4 : ∀ {s y s' y'}, uppCylPt hv hu M s y = uppCylPt hv hu M s' y' → s = s' ∧ y = y' := fun h => by
    have h1 := Matching.upp_injective _ h
    obtain rfl := cyl_fst h1
    exact ⟨rfl, cyl_inj h1⟩
  have key : ∀ x : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S, ∃ t : E2, t ≠ 0 ∧ (∀ y, x = joinLow hv hu M y → t = d.ray y) ∧ (∀ y, x = joinUpp hv hu M y → t = d'.ray y) ∧
      (∀ s, x = lowCylPt hv hu M s p0 → t = r s) ∧ (∀ s, x = lowCylPt hv hu M s pI → t = w s) ∧ (∀ s, x = uppCylPt hv hu M s pI → t = r' s) ∧ ∀ s, x = uppCylPt hv hu M s p0 → t = w' s := fun x => by
    obtain ⟨t₀, ht₀⟩ := exists_ne (0 : E2)
    rcases join_pt_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
    · exact ⟨d.ray y, d.ray_ne y, fun y' h => by rw [i1 h], fun y' h => (n1 _ _ h).elim, fun s h => (n2 _ _ _ h).elim, fun s h => (n2 _ _ _ h).elim, fun s h => (n3 _ _ _ h).elim, fun s h => (n3 _ _ _ h).elim⟩
    · exact ⟨d'.ray y, d'.ray_ne y, fun y' h => (n1 _ _ h.symm).elim, fun y' h => by rw [i2 h], fun s h => (n5 _ _ _ h.symm).elim, fun s h => (n5 _ _ _ h.symm).elim, fun s h => (n4 _ _ _ h).elim, fun s h => (n4 _ _ _ h).elim⟩
    · by_cases h0 : y = p0
      · subst h0
        exact ⟨r s, r0 s, fun y' h => (n2 _ _ _ h.symm).elim, fun y' h => (n5 _ _ _ h).elim, fun s' h => by rw [(i3 h).1], fun s' h => (p0_ne_pI (i3 h).2).elim, fun s h => (n6 _ _ _ _ h).elim, fun s h => (n6 _ _ _ _ h).elim⟩
      by_cases hI : y = pI
      · subst hI
        exact ⟨w s, w0 s, fun y' h => (n2 _ _ _ h.symm).elim, fun y' h => (n5 _ _ _ h).elim, fun s' h => (h0 (i3 h).2).elim, fun s' h => by rw [(i3 h).1], fun s h => (n6 _ _ _ _ h).elim, fun s h => (n6 _ _ _ _ h).elim⟩
      · exact ⟨t₀, ht₀, fun y' h => (n2 _ _ _ h.symm).elim, fun y' h => (n5 _ _ _ h).elim, fun s' h => (h0 (i3 h).2).elim, fun s' h => (hI (i3 h).2).elim, fun s h => (n6 _ _ _ _ h).elim, fun s h => (n6 _ _ _ _ h).elim⟩
    · by_cases h0 : y = p0
      · subst h0
        exact ⟨w' s, w0' s, fun y' h => (n3 _ _ _ h.symm).elim, fun y' h => (n4 _ _ _ h.symm).elim, fun s' h => (n6 _ _ _ _ h.symm).elim, fun s' h => (n6 _ _ _ _ h.symm).elim, fun s h => (p0_ne_pI (i4 h).2).elim, fun s h => by rw [(i4 h).1]⟩
      by_cases hI : y = pI
      · subst hI
        exact ⟨r' s, r0' s, fun y' h => (n3 _ _ _ h.symm).elim, fun y' h => (n4 _ _ _ h.symm).elim, fun s' h => (n6 _ _ _ _ h.symm).elim, fun s' h => (n6 _ _ _ _ h.symm).elim, fun s h => by rw [(i4 h).1], fun s h => (h0 (i4 h).2).elim⟩
      · exact ⟨t₀, ht₀, fun y' h => (n3 _ _ _ h.symm).elim, fun y' h => (n4 _ _ _ h.symm).elim, fun s' h => (n6 _ _ _ _ h.symm).elim, fun s' h => (n6 _ _ _ _ h.symm).elim, fun s h => (hI (i4 h).2).elim, fun s h => (h0 (i4 h).2).elim⟩
  choose ray h0 h1 h2 h3 h4 h5 h6 using key
  have o1 : ∀ (P₀ : orbits H), (cylD (H := H) P₀).orbit p0 = some P₀ := fun P₀ => if_pos (Or.inl rfl)
  have o2 : ∀ (P₀ : orbits H), (cylD (H := H) P₀).orbit pI = some P₀ := fun P₀ => if_pos (Or.inr rfl)
  refine ⟨ray, h0, fun x => h1 _ _ rfl, fun y => h2 _ _ rfl, fun z z' hz => ?_, fun q p hc hq1 hq2 => ?_, fun z hz o ho => ?_⟩
  · obtain ⟨x, rfl, rfl⟩ := Orientation.exists_core_pair hz
    rw [angle_join]
    rcases pos_cases x with ⟨y, rfl⟩ | ⟨s, rfl⟩
    · by_cases hy : y ∈ M.dom
      · rw [hM.angle ⟨y, hy⟩, hM.e_old ⟨y, hy⟩]
        change (ray (joinLow hv hu M y.1), ray (joinUpp hv hu M (M.e ⟨y, hy⟩).1)) ∈ _
        rw [h1 _ y.1 rfl, h2 _ (M.e ⟨y, hy⟩).1 rfl]
        exact hd ⟨y, hy⟩
      · obtain ⟨s, hs⟩ := hM.e_free y hy
        have a1 := r1' s y hs
        rw [hs]
        change (ray (joinLow hv hu M y.1), ray (uppCylPt hv hu M s pI)) ∈ _
        rw [h1 _ y.1 rfl, h5 _ s rfl]
        exact a1
    · obtain ⟨y, hy⟩ := hM.e_cyl s
      have a1 := r1 s y hy
      rw [hy]
      change (ray (lowCylPt hv hu M s p0), ray (joinUpp hv hu M y.1)) ∈ _
      rw [h3 _ s rfl, h2 _ y.1 rfl]
      exact a1
  · obtain ⟨c1, c2, c3, -⟩ := hc
    rcases join_pt_cases hv hu M q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
    · exact (hq1 _ rfl).elim
    · exact (hq2 _ rfl).elim
    · have hA := agree_lowCylPt hv hu M s
      obtain ⟨y', rfl⟩ := hA.emb.isClopen_range.connectedComponent_subset ⟨y, rfl⟩ c3
      have e1 := (hA.neg _).1 c1
      have e2 := (hA.pos _).1 c2
      rw [(isFlat_cylD _).negAll] at e1
      rw [(isFlat_cylD _).posAll] at e2
      obtain rfl : y = pI := e1
      obtain rfl : y' = p0 := e2
      rw [h4 _ s rfl, h3 _ s rfl]
      exact r2 s
    · have hA := agree_uppCylPt hv hu M s
      obtain ⟨y', rfl⟩ := hA.emb.isClopen_range.connectedComponent_subset ⟨y, rfl⟩ c3
      have e1 := (hA.neg _).1 c1
      have e2 := (hA.pos _).1 c2
      rw [(isFlat_cylD _).negAll] at e1
      rw [(isFlat_cylD _).posAll] at e2
      obtain rfl : y = pI := e1
      obtain rfl : y' = p0 := e2
      rw [h5 _ s rfl, h6 _ s rfl]
      exact r2' s
  · rcases join_pt_cases hv hu M z with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
    · have hA := agree_joinLow hv hu M
      rw [h1 _ y rfl]
      refine (isDirLimit_joinLow_iff hv hu M).2 (d.lim y (hz.imp (fun h => ?_) fun h => ?_) o ((hA.orbit y).trans ho))
      · rw [← (v.isBuilding.isFlat hv).posAll]; exact (hA.pos y).1 h
      · rw [← (v.isBuilding.isFlat hv).negAll]; exact (hA.neg y).1 h
    · have hA := agree_joinUpp hv hu M
      rw [h2 _ y rfl]
      refine (isDirLimit_joinUpp_iff hv hu M).2 (d'.lim y (hz.imp (fun h => ?_) fun h => ?_) o ((hA.orbit y).trans ho))
      · rw [← (u.isBuilding.isFlat hu).posAll]; exact (hA.pos y).1 h
      · rw [← (u.isBuilding.isFlat hu).negAll]; exact (hA.neg y).1 h
    · have hA := agree_lowCylPt hv hu M s
      have ho' := (hA.orbit y).trans ho
      rcases hz with hz | hz
      · have e1 := (hA.pos _).1 hz
        rw [(isFlat_cylD _).posAll] at e1
        obtain rfl : y = p0 := e1
        obtain rfl := Option.some.inj ((o1 _).symm.trans ho')
        rw [h3 _ s rfl]; exact r3 s
      · have e1 := (hA.neg _).1 hz
        rw [(isFlat_cylD _).negAll] at e1
        obtain rfl : y = pI := e1
        obtain rfl := Option.some.inj ((o2 _).symm.trans ho')
        rw [h4 _ s rfl]; exact r4 s
    · have hA := agree_uppCylPt hv hu M s
      have ho' := (hA.orbit y).trans ho
      rcases hz with hz | hz
      · have e1 := (hA.pos _).1 hz
        rw [(isFlat_cylD _).posAll] at e1
        obtain rfl : y = p0 := e1
        obtain rfl := Option.some.inj ((o1 _).symm.trans ho')
        rw [h6 _ s rfl]; exact r4' s
      · have e1 := (hA.neg _).1 hz
        rw [(isFlat_cylD _).negAll] at e1
        obtain rfl : y = pI := e1
        obtain rfl := Option.some.inj ((o2 _).symm.trans ho')
        rw [h5 _ s rfl]; exact r3' s

/-! ## 5. The order of the free ends -/

/-- The list of the negative free ends of `join v u M`. -/
theorem exists_joinN (d : Deco bp v) (d' : Deco bp u) : ∃ b : u.dom.S → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S, ((freeNeg M d').map b ++ d.N.map (joinLow hv hu M)).Nodup ∧
    (∀ x, x ∈ (freeNeg M d').map b ++ d.N.map (joinLow hv hu M) ↔ x ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.neg) ∧
    ∀ y ∈ freeNeg M d', ∃ p, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair (b y) p ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface p (joinUpp hv hu M y) := by
  classical
  have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have hf : ∀ y, y ∈ freeNeg M d' ↔ ∃ h : y ∈ u.data.neg, (⟨y, h⟩ : u.data.neg) ∉ range M.e := fun y => by
    rw [freeNeg, List.mem_filter, d'.memN, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, fun ⟨z, hz⟩ => h.2 z (congrArg Subtype.val hz)⟩, fun ⟨h, h'⟩ => ⟨h, fun z hz => h' ⟨z, Subtype.ext hz⟩⟩⟩
  have hs : ∀ y : u.dom.S, ∃ x, ∀ hy : y ∈ freeNeg M d', ∃ (h : y ∈ u.data.neg) (s : M.LowS), (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (cylP s) = oldN ⟨y, h⟩ ∧ x = lowCylPt hv hu M s pI := fun y => by
    by_cases hy : y ∈ freeNeg M d'
    · obtain ⟨h, h'⟩ := (hf y).1 hy
      obtain ⟨s, hs⟩ := hM.exists_cylP h'
      exact ⟨_, fun _ => ⟨h, s, hs, rfl⟩⟩
    · exact ⟨joinUpp hv hu M y, fun h => (hy h).elim⟩
  choose b hb using hs
  refine ⟨b, List.nodup_append.2 ⟨List.Nodup.map_on (fun y hy y' hy' e => ?_) (d'.nodupN.filter _), d.nodupN.map fun x x' h => old_inj (Matching.low_injective _ h), ?_⟩, fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨h, s, h1, h2⟩ := hb y hy
    obtain ⟨h', s', h1', h2'⟩ := hb y' hy'
    obtain rfl := cyl_fst (Matching.low_injective _ (h2.symm.trans (e.trans h2')))
    exact congrArg Subtype.val (oldN_inj (h1.symm.trans h1'))
  · intro x hx x' hx' e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', -, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨h, s, h1, h2⟩ := hb y hy
    exact old_ne_cyl _ _ _ (Matching.low_injective _ (e.symm.trans h2))
  · rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · obtain ⟨h, s, h1, h2⟩ := hb y hy
        rw [h2]
        exact (mem_neg_cyl s pI).2 rfl
      · exact (d.memN y).1 hy
    · intro hx
      rcases join_pt_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
      · exact Or.inr ⟨y, (d.memN y).2 hx, rfl⟩
      · exact (hx : False).elim
      · obtain rfl := (mem_neg_cyl s y).1 hx
        obtain ⟨y, hy⟩ := hM.e_cyl s
        have hy' := (hf y.1).2 ⟨y.2, hM.notMem_range hy⟩
        obtain ⟨h, s', h1, h2⟩ := hb y.1 hy'
        exact Or.inl ⟨y.1, hy', by rw [h2, cylP_inj ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e.injective (h1.trans hy.symm))]⟩
      · exact (hx : False).elim
  · obtain ⟨h, s, h1, h2⟩ := hb y hy
    have hi := isIface_join_e hv hu M (cylP s)
    rw [h1] at hi
    exact ⟨_, h2 ▸ isCylPair_lowCylPt hv hu M s, hi⟩

/-- The list of the positive free ends of `join v u M`. -/
theorem exists_joinP (d : Deco bp v) (d' : Deco bp u) : ∃ b : v.dom.S → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S, (d'.P.map (joinUpp hv hu M) ++ (freePos M d).map b).Nodup ∧
    (∀ x, x ∈ d'.P.map (joinUpp hv hu M) ++ (freePos M d).map b ↔ x ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.pos) ∧
    ∀ x ∈ freePos M d, ∃ q, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair q (b x) ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface (joinLow hv hu M x) q := by
  classical
  have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have hf : ∀ y, y ∈ freePos M d ↔ ∃ h : y ∈ v.data.pos, (⟨y, h⟩ : v.data.pos) ∉ M.dom := fun y => by
    rw [freePos, List.mem_filter, d.memP, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, fun hz => h.2 ⟨_, hz⟩ rfl⟩, fun ⟨h, h'⟩ => ⟨h, fun z hz => h' (by rw [← show z.1 = ⟨y, h⟩ from Subtype.ext hz]; exact z.2)⟩⟩
  have hs : ∀ y : v.dom.S, ∃ x, ∀ hy : y ∈ freePos M d, ∃ (h : y ∈ v.data.pos) (s : M.UppS), (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (oldP ⟨y, h⟩) = cylN s ∧ x = uppCylPt hv hu M s p0 := fun y => by
    by_cases hy : y ∈ freePos M d
    · obtain ⟨h, h'⟩ := (hf y).1 hy
      obtain ⟨s, hs⟩ := hM.e_free _ h'
      exact ⟨_, fun _ => ⟨h, s, hs, rfl⟩⟩
    · exact ⟨joinLow hv hu M y, fun h => (hy h).elim⟩
  choose b hb using hs
  refine ⟨b, List.nodup_append.2 ⟨d'.nodupP.map fun x x' h => old_inj (Matching.upp_injective _ h), List.Nodup.map_on (fun y hy y' hy' e => ?_) (d.nodupP.filter _), ?_⟩, fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨h, s, h1, h2⟩ := hb y hy
    obtain ⟨h', s', h1', h2'⟩ := hb y' hy'
    obtain rfl := cyl_fst (Matching.upp_injective _ (h2.symm.trans (e.trans h2')))
    exact congrArg Subtype.val (oldP_inj ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e.injective (h1.trans h1'.symm)))
  · intro x hx x' hx' e
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx'
    obtain ⟨h, s, h1, h2⟩ := hb y' hy'
    exact old_ne_cyl _ _ _ (Matching.upp_injective _ (e.trans h2))
  · rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact (d'.memP y).1 hy
      · obtain ⟨h, s, h1, h2⟩ := hb y hy
        rw [h2]
        exact (mem_pos_cyl s p0).2 rfl
    · intro hx
      rcases join_pt_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
      · exact (hx : False).elim
      · exact Or.inl ⟨y, (d'.memP y).2 hx, rfl⟩
      · exact (hx : False).elim
      · obtain rfl := (mem_pos_cyl s y).1 hx
        obtain ⟨z, hz⟩ := hM.exists_oldP s
        have hz' := (hf z.1).2 ⟨z.2, hM.notMem_dom hz⟩
        obtain ⟨h, s', h1, h2⟩ := hb z.1 hz'
        exact Or.inr ⟨z.1, hz', by rw [h2, cylN_inj (h1.symm.trans hz)]⟩
  · obtain ⟨h, s, h1, h2⟩ := hb y hy
    have hi := isIface_join_e hv hu M (oldP ⟨y, h⟩)
    rw [h1] at hi
    exact ⟨_, h2 ▸ isCylPair_uppCylPt hv hu M s, hi⟩

/-! ## 6. The decoration -/

/-- **The decoration of a joined building.** Let the markers of the decorations `d` of `v` and `d'` of `u` fit to the partial matching `M`, and let `f` be an isomorphism from `join v u M` to `β`. Then `β` has a decoration which belongs to `d` and `d'`. All partial matchings are allowed, also `M = ∅`, and `v` and `u` may contain trivial cylinders. -/
theorem exists_isJoinDeco (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') : ∃ e : Deco bp β, IsJoinDeco f d d' e := by
  obtain ⟨ray, r0, r1, r2, r3, r4, r5⟩ := exists_joinRay (hv := hv) (hu := hu) hd
  obtain ⟨b, b1, b2, b3⟩ := exists_joinN (hv := hv) (hu := hu) (M := M) d d'
  obtain ⟨c, c1, c2, c3⟩ := exists_joinP (hv := hv) (hu := hu) (M := M) d d'
  let e₀ : Deco bp (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := ⟨_, _, b1, c1, b2, c2, ray, r0, fun x hx => r5 x (hx.imp Or.inl Or.inl)⟩
  have hr : ∀ x, (e₀.map f).ray (f.φ.φ x) = f.φ.D x (ray x) := fun x => by
    change f.φ.D (f.φ.φ.symm (f.φ.φ x)) (ray (f.φ.φ.symm (f.φ.φ x))) = _
    rw [f.φ.φ.symm_apply_apply]
  have hs : ∀ y : β.dom.S, ∃ x, f.φ.φ x = y := f.φ.φ.surjective
  refine ⟨e₀.map f, ⟨fun y => f.φ.φ (b y), ?_, fun y hy => ?_⟩, ⟨fun y => f.φ.φ (c y), ?_, fun y hy => ?_⟩, fun x => ?_, fun x => ?_, fun z z' hz => ?_, fun q p hc h1 h2 => ?_, fun z hz o ho => ?_⟩
  · change List.map f.φ.φ ((freeNeg M d').map b ++ d.N.map (joinLow hv hu M)) = _
    rw [List.map_append, List.map_map, List.map_map]; rfl
  · obtain ⟨p, h1, h2⟩ := b3 y hy
    exact ⟨f.φ.φ p, (f.isCylPair_iff _ _).2 h1, (f.iface_iff _ _).2 h2⟩
  · change List.map f.φ.φ (d'.P.map (joinUpp hv hu M) ++ (freePos M d).map c) = _
    rw [List.map_append, List.map_map, List.map_map]; rfl
  · obtain ⟨p, h1, h2⟩ := c3 y hy
    exact ⟨f.φ.φ p, (f.isCylPair_iff _ _).2 h1, (f.iface_iff _ _).2 h2⟩
  · rw [hr, r1]
  · rw [hr, r2]
  · obtain ⟨z, rfl⟩ := hs z
    obtain ⟨z', rfl⟩ := hs z'
    rw [hr, hr, f.angle]
    exact ⟨_, r3 z z' ((f.iface_iff _ _).1 hz), rfl⟩
  · obtain ⟨q, rfl⟩ := hs q
    obtain ⟨p, rfl⟩ := hs p
    rw [hr, hr]
    exact (mem_cylAngle_iso f.φ (v := (ray q, ray p))).1 (r4 q p ((f.isCylPair_iff _ _).1 hc) (fun x hx => h1 x (congrArg _ hx)) fun y hy => h2 y (congrArg _ hy))
  · obtain ⟨z, rfl⟩ := hs z
    rw [hr]
    exact f.isDirLimit_iff.2 (r5 z (hz.imp (f.posAll_iff z).1 (f.negAll_iff z).1) o ((f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt z).symm.trans ho))

/-! ## 7. The orbits, and all trivial cylinders -/

variable {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u} {e : Deco bp β}

theorem orbit_joinLow (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (x : v.dom.S) : β.data.orbit (f.φ.φ (joinLow hv hu M x)) = v.data.orbit x := f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt _

theorem orbit_joinUpp (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (y : u.dom.S) : β.data.orbit (f.φ.φ (joinUpp hv hu M y)) = u.data.orbit y := f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt _

/-- **The orbits at the negative free ends**: those of the punctures of `u` which are not matched, then those of `v`. -/
theorem IsJoinDeco.map_orbit_N (h : IsJoinDeco f d d' e) : e.N.map β.data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit := by
  obtain ⟨b, h1, h2⟩ := h.N_eq
  rw [h1, List.map_append, List.map_map, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun y hy => ?_) (List.map_congr_left fun x _ => orbit_joinLow f x)
  obtain ⟨p, h3, h4⟩ := h2 y hy
  exact ((h3.orbit_eq β.isBuilding).symm.trans (β.isBuilding.orbit_iface _ _ h4)).trans (orbit_joinUpp f y)

/-- **The orbits at the positive free ends**: those of `u`, then those of the punctures of `v` which are not matched. -/
theorem IsJoinDeco.map_orbit_P (h : IsJoinDeco f d d' e) : e.P.map β.data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit := by
  obtain ⟨b, h1, h2⟩ := h.P_eq
  rw [h1, List.map_append, List.map_map, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun x _ => orbit_joinUpp f x) (List.map_congr_left fun y hy => ?_)
  obtain ⟨q, h3, h4⟩ := h2 y hy
  exact ((h3.orbit_eq β.isBuilding).trans (β.isBuilding.orbit_iface _ _ h4).symm).trans (orbit_joinLow f y)

/-- If `v` and `u` have no trivial cylinders, the markers lie on one line on every trivial cylinder of the joined building. -/
theorem IsJoinDeco.cylAngle (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (h : IsJoinDeco f d d' e) {q p : β.dom.S} (hc : β.data.IsCylPair q p) : (e.ray q, e.ray p) ∈ β.dom.cylAngle q p := by
  refine h.cyl q p hc (fun x hx => ?_) fun y hy => ?_
  · refine nv x (((agree_joinLow hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node x).2 ((isTrivialCyl_iso f _).1 ?_))
    rw [← hx]; exact hc.2.2.2
  · refine nu y (((agree_joinUpp hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 ((isTrivialCyl_iso f _).1 ?_))
    rw [← hy]; exact hc.2.2.2

/-! ## 8. The markers at the interface in the coordinates of a chart -/

section Chart

open SFT.Orientation EndSystem EndBundle BuildingDisks SFT.Filler ChartData BuildingData SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

/-- **The integers `j` at all interface pairs**, for the markers of `e`. Let the joined building be the centre of the chart `X`, and let the base point of the orbit at the pair `z` be `γ(c_z)`, `γ` the loop of the chart. Then for one integer `j_z` the marker of `e` at the first point of `z` is positive real in the coordinate rotated by `-(m + j_z - c_z)/k`, and the marker at the second point in the coordinate rotated by `(m + j_z - c_z)/k + ϑ`. This includes the pairs with an end of a trivial cylinder. -/
theorem IsJoinDeco.exists_int {X : ChartData δ} (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)} {e : Deco bp (bld X.hB)} (h : IsJoinDeco f d d' e) (c : IfacePair X.B → ℝ)
    (hc : ∀ z P, X.B.orbit z.1.1 = some P → X.L.γ z.1.1 (c z : S¹) = bp P) :
    ∃ jj : IfacePair X.B → ℤ, ∀ z P, X.B.orbit z.1.1 = some P →
      (∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + jj z - c z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1)) z.1.1 (e.ray z.1.1) = r) ∧
        ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + jj z - c z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2)) z.1.2 (e.ray z.1.2) = r := by
  have key : ∀ z : IfacePair X.B, ∃ j : ℤ, ∀ P, X.B.orbit z.1.1 = some P →
      (∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart (-((((ZSp.par X.v₀).1 z).2.2.1 + j - c z) / P.1.k)) (X.𝓕.𝔅.chart z.1.1)) z.1.1 (e.ray z.1.1) = r) ∧
        ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma X.Y).dφ (rotChart ((((ZSp.par X.v₀).1 z).2.2.1 + j - c z) / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (X.𝓕.𝔅.chart z.1.2)) z.1.2 (e.ray z.1.2) = r := fun z => by
    obtain ⟨P, hP⟩ := X.hB.exists_orbit (iface_punct z).1
    have hl : (NodedSurface.sigma X.Y).IsDirLimit X.B.u z.1.1 (e.ray z.1.1) (X.L.γ z.1.1 (c z : S¹)) := by
      rw [hc z P hP]
      exact h.lim z.1.1 (Or.inl (Or.inr ⟨_, z.2⟩)) P hP
    obtain ⟨j, hj⟩ := exists_int_of_angle hB z hP (c z) (e.ray_ne z.1.1) hl (h.iface z.1.1 z.1.2 z.2)
    exact ⟨j, fun P' hP' => by obtain rfl := Option.some.inj (hP.symm.trans hP'); exact hj⟩
  choose jj h1 using key
  exact ⟨jj, h1⟩

end Chart

end Building

end SFT
