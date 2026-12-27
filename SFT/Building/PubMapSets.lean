import SFT.Building.PubLimSides
import SFT.Building.NeckSets

/-!
# The images of small discs under the maps of a convergent sequence

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5.  `φ` is a map with the conditions `PubMap`, and `𝒟` consists of discs of radius `16` at the nodal points.

* `PubMap.limC`: the limits of `φ` at a nodal point, a curve or a point.
* `PubMap.isOpen_rays`: the image of an open set together with the limits is open.
* `PubMap.isOpen_neckSet`, `PubMap.isOpen_pointSet`, `PubMap.isOpen_image`: the special cases for the discs at a pair of nodal points, at one nodal point, and off the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure

noncomputable section

namespace SFT

/-- **Disjoint discs of radius `16` at the nodal points**, in coordinates `l χ_x`. -/
structure WideDisks {X : NodalSurface 0} (χ : X.S → OpenPartialHomeomorph X.S ℂ) (𝒟 : SmallDiskStructure X) (F : Set X.S) (l : SphereScale) : Prop where
  chart : ∀ x, 𝒟.chart x = scl l (χ x.1)
  target : ∀ x, closedBall 0 16 ⊆ (𝒟.chart x).target
  disj : ∀ x y z w, ‖z‖ ≤ 16 → ‖w‖ ≤ 16 → 𝒟.pt x z = 𝒟.pt y w → x = y
  notMem : ∀ x z, ‖z‖ ≤ 16 → 𝒟.pt x z ∉ F

namespace WideDisks

variable {X : NodalSurface 0} {χ : X.S → OpenPartialHomeomorph X.S ℂ} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} (w : WideDisks χ 𝒟 F l)
include w

theorem pt_eq (x : General.nodalPts X) (z : ℂ) : 𝒟.pt x z = (χ x.1).symm (z / l.1) := by
  rw [SmallDiskStructure.pt, w.chart]; exact scl_symm z

theorem inj {x y : General.nodalPts X} {z z' : ℂ} (hz : ‖z‖ ≤ 16) (hz' : ‖z'‖ ≤ 16) (h : 𝒟.pt x z = 𝒟.pt y z') : x = y ∧ z = z' := by
  obtain rfl := w.disj x y z z' hz hz' h
  exact ⟨rfl, (𝒟.chart x).symm.injOn (w.target x (mem_closedBall_zero_iff.2 hz)) (w.target x (mem_closedBall_zero_iff.2 hz')) h⟩

omit w in
theorem pt_zero (x : General.nodalPts X) : 𝒟.pt x 0 = x.1 := by
  have h := (𝒟.chart x).left_inv (𝒟.mem x)
  rwa [𝒟.zero] at h

theorem eq_of_nodal {x y : General.nodalPts X} {z : ℂ} (hz : ‖z‖ ≤ 16) (h : 𝒟.pt x z = y.1) : x = y ∧ z = 0 :=
  w.inj hz (by simp) (h.trans (pt_zero y).symm)

theorem notMem_nodal {x : General.nodalPts X} {z : ℂ} (h0 : 0 < ‖z‖) (hz : ‖z‖ ≤ 16) : 𝒟.pt x z ∉ General.nodalPts X := fun h => norm_pos_iff.1 h0 (w.eq_of_nodal (y := ⟨_, h⟩) hz rfl).2

theorem isOpen_image (x : General.nodalPts X) {κ : ℝ} (hκ : κ ≤ 16) : IsOpen (𝒟.pt x '' ball 0 κ) :=
  (𝒟.chart x).symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans (closedBall_subset_closedBall hκ)).trans (w.target x))

theorem isClosed_image (x : General.nodalPts X) {κ : ℝ} (hκ : κ ≤ 16) : IsClosed (𝒟.pt x '' closedBall 0 κ) :=
  ((isCompact_closedBall _ _).image_of_continuousOn ((𝒟.chart x).continuousOn_symm.mono ((closedBall_subset_closedBall hκ).trans (w.target x)))).isClosed

theorem compl_mem_nhds {x y : General.nodalPts X} (h : y ≠ x) {κ : ℝ} (hκ : κ ≤ 16) : (𝒟.pt x '' ball 0 κ)ᶜ ∈ 𝓝 y.1 := by
  refine mem_of_superset ((w.isClosed_image x hκ).isOpen_compl.mem_nhds ?_) (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  rintro ⟨z, hz, h1⟩
  exact h (w.eq_of_nodal ((mem_closedBall_zero_iff.1 hz).trans hκ) h1).1.symm

end WideDisks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m}
  {X Z : NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {B' : BuildingData H (NodedSurface.ofNodal Z)} {χ : X.S → OpenPartialHomeomorph X.S ℂ} {r : X.S → X.S → Circle} {φ : X.S → Z.S}
  {gl : X.S → X.S → Prop} {Γ : X.S → X.S → Circle → Z.S} {pt : X.S → Z.S} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale}

namespace PubMap

theorem pair (x : General.nodalPts X) : s(x.1, (partner x).1) ∈ (NodedSurface.ofNodal X).nodes := pair_mem x

section

variable (h : PubMap (Z := NodedSurface.ofNodal Z) B B' χ r φ gl Γ pt)
include h

theorem continuousOn : ContinuousOn φ (General.nodalPts X)ᶜ := fun q hq => (h.smooth q hq).continuousAt.continuousWithinAt

theorem gl_partner {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : gl (partner x).1 (partner (partner x)).1 := by
  rw [partner_partner]; exact h.gl_symm _ _ hx

theorem curveAt {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : CurveAt (X := NodedSurface.ofNodal X) (Z := NodedSurface.ofNodal Z) (χ x.1) (χ (partner x).1) (r x.1 (partner x).1) φ (Γ x.1 (partner x).1) := h.curve _ _ (pair x) hx

theorem sideAt {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) : ∃ ψ h, SideAt (X := NodedSurface.ofNodal X) (Z := NodedSurface.ofNodal Z) (χ x.1) φ (pt x.1) ψ h := by
  obtain ⟨ψ, -, k, -, h1, -⟩ := h.node _ _ (pair x) hx
  exact ⟨ψ, k, h1⟩

theorem pt_mem {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) : pt x.1 ∈ General.nodalPts Z :=
  ⟨_, (h.nodes_iff _).2 ⟨_, _, pair x, hx, rfl⟩, Sym2.mem_mk_left _ _⟩

end

open Classical in
/-- **The limits of `φ` at a nodal point `x`**: the curve, or the point. -/
def limC (gl : X.S → X.S → Prop) (Γ : X.S → X.S → Circle → Z.S) (pt : X.S → Z.S) (x : General.nodalPts X) : Circle → Z.S := if gl x.1 (partner x).1 then Γ x.1 (partner x).1 else fun _ => pt x.1

theorem limC_of {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : limC gl Γ pt x = Γ x.1 (partner x).1 := if_pos hx
theorem limC_of_not {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) : limC gl Γ pt x = fun _ => pt x.1 := if_neg hx

variable (h : PubMap (Z := NodedSurface.ofNodal Z) B B' χ r φ gl Γ pt)
include h

theorem rayLim_chart (x : General.nodalPts X) : RayLim (fun z => φ ((χ x.1).symm z)) (limC gl Γ pt x) := by
  by_cases hx : gl x.1 (partner x).1
  · rw [limC_of hx]; exact (h.curveAt hx).lim
  · rw [limC_of_not hx]; obtain ⟨ψ, k, h1⟩ := h.sideAt hx; exact h1.lim

theorem continuous_limC (x : General.nodalPts X) : Continuous (limC gl Γ pt x) := by
  by_cases hx : gl x.1 (partner x).1
  · rw [limC_of hx]; exact (h.curveAt hx).continuous
  · rw [limC_of_not hx]; exact continuous_const

theorem limC_partner {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : limC gl Γ pt (partner x) = fun θ => Γ x.1 (partner x).1 (r x.1 (partner x).1 * θ⁻¹) :=
  (h.rayLim_chart (partner x)).unique (h.curveAt hx).lim'

theorem range_partner {x : General.nodalPts X} (hx : gl x.1 (partner x).1) : range (limC gl Γ pt (partner x)) = range (limC gl Γ pt x) := by
  rw [h.limC_partner hx, limC_of hx]
  refine Subset.antisymm (range_subset_iff.2 fun θ => mem_range_self _) (range_subset_iff.2 fun θ => ⟨θ⁻¹ * r x.1 (partner x).1, ?_⟩)
  show Γ _ _ (r x.1 (partner x).1 * (θ⁻¹ * r x.1 (partner x).1)⁻¹) = _
  congr 1; group

theorem notMem_limC {q : X.S} (hq : q ∉ General.nodalPts X) (x : General.nodalPts X) : φ q ∉ range (limC gl Γ pt x) := by
  by_cases hx : gl x.1 (partner x).1
  · rw [limC_of hx]; rintro ⟨θ, hθ⟩; exact h.image_curve q hq _ _ (pair x) hx θ hθ.symm
  · rw [limC_of_not hx]; rintro ⟨θ, hθ⟩
    exact h.image_notMem q hq ((show pt x.1 = φ q from hθ) ▸ h.pt_mem hx)

theorem disjoint_limC {x y : General.nodalPts X} (h1 : y ≠ x) (h2 : y = partner x → ¬ gl x.1 (partner x).1) : Disjoint (range (limC gl Γ pt x)) (range (limC gl Γ pt y)) := by
  refine disjoint_left.2 ?_
  rintro p ⟨θ, h3⟩ ⟨θ', h4⟩
  by_cases hx : gl x.1 (partner x).1 <;> by_cases hy : gl y.1 (partner y).1
  · rw [limC_of hx] at h3; rw [limC_of hy] at h4
    have h5 := h.curve_curve _ _ _ _ (pair x) hx (pair y) hy θ θ' (h3.trans h4.symm)
    have h6 : y.1 ∈ s(x.1, (partner x).1) := h5 ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 h6 with h6 | h6
    · exact h1 (Subtype.ext h6)
    · exact h2 (Subtype.ext h6) hx
  · rw [limC_of hx] at h3; rw [limC_of_not hy] at h4
    exact (h.curveAt hx).notMem θ (h3.trans h4.symm ▸ h.pt_mem hy)
  · rw [limC_of_not hx] at h3; rw [limC_of hy] at h4
    exact (h.curveAt hy).notMem θ' (h4.trans h3.symm ▸ h.pt_mem hx)
  · rw [limC_of_not hx] at h3; rw [limC_of_not hy] at h4
    exact h1 (Subtype.ext (h.pt_inj _ _ _ _ (pair x) hx (pair y) hy (h3.trans h4.symm)).symm)

theorem cover_limC (p : Z.S) : (∃ q ∉ General.nodalPts X, φ q = p) ∨ ∃ x, p ∈ range (limC gl Γ pt x) := by
  have key : ∀ x y, s(x, y) ∈ X.nodes → ∃ x' : General.nodalPts X, x'.1 = x ∧ (partner x').1 = y := fun x y hxy =>
    ⟨⟨x, (mem_nodalPts_of_mem_nodes hxy).1⟩, rfl, congrArg Subtype.val (mem_nodes_iff (x := ⟨x, (mem_nodalPts_of_mem_nodes hxy).1⟩) (y := ⟨y, (mem_nodalPts_of_mem_nodes hxy).2⟩) |>.1 hxy).symm⟩
  rcases h.cover p with ⟨e, he, hp⟩ | h1 | ⟨x, y, hxy, hg, θ, hθ⟩
  · obtain ⟨x, y, hxy, hg, rfl⟩ := (h.nodes_iff e).1 he
    right
    rcases Sym2.mem_iff.1 (show p ∈ s(pt x, pt y) from hp) with h9 | h9
    · obtain ⟨x', rfl, rfl⟩ := key x y hxy
      exact ⟨x', by rw [limC_of_not hg]; exact ⟨1, h9.symm⟩⟩
    · obtain ⟨x', rfl, rfl⟩ := key y x (Sym2.eq_swap (a := x) (b := y) ▸ hxy)
      exact ⟨x', by rw [limC_of_not fun h' => hg (h.gl_symm _ _ h')]; exact ⟨1, h9.symm⟩⟩
  · exact Or.inl h1
  · obtain ⟨x', rfl, rfl⟩ := key x y hxy
    exact Or.inr ⟨x', by rw [limC_of hg]; exact ⟨θ, hθ⟩⟩

/-- **The image of an open set, together with the limits, is open.** -/
theorem isOpen_rays (hχ : ∀ x ∈ General.nodalPts X, (NodedSurface.ofNodal X).IsHolChart (χ x) x) {U : Set X.S} (hU : IsOpen U) (hUD : ∀ x ∈ General.nodalPts X, x ∉ U → Uᶜ ∈ 𝓝 x)
    (hsat : ∀ x : General.nodalPts X, x.1 ∈ U → gl x.1 (partner x).1 → (partner x).1 ∈ U) : IsOpen (φ '' (U \ General.nodalPts X) ∪ ⋃ x : {x : General.nodalPts X // x.1 ∈ U}, range (limC gl Γ pt x.1)) := by
  classical
  let q : X.S → Circle → Z.S := fun x => if hx : x ∈ General.nodalPts X then limC gl Γ pt ⟨x, hx⟩ else fun _ => φ x
  have hq : ∀ x : General.nodalPts X, q x.1 = limC gl Γ pt x := fun x => dif_pos x.2
  have h1 := isOpen_rayImage (φ := φ) (χ := χ) (q := q) (General.finite_nodalPts X) h.continuousOn (fun x hx => ⟨(hχ x hx).1, (hχ x hx).2.1⟩) (fun x hx => by rw [hq ⟨x, hx⟩]; exact h.continuous_limC _)
    (fun x hx => by rw [hq ⟨x, hx⟩]; exact h.rayLim_chart ⟨x, hx⟩) h.injOn (fun y hy x hx => by rw [hq ⟨x, hx⟩]; exact h.notMem_limC hy _)
    (fun p => (h.cover_limC p).imp id fun ⟨x, hx⟩ => ⟨x.1, x.2, by rw [hq]; exact hx⟩) hU hUD
    fun x hx y hy hxU hyU => by
      rw [hq ⟨x, hx⟩, hq ⟨y, hy⟩]
      exact h.disjoint_limC (fun e => hyU (by have h2 : y = x := congrArg Subtype.val e; rw [h2]; exact hxU)) fun e hg => hyU (by have := hsat ⟨x, hx⟩ hxU hg; rw [← e] at this; exact this)
  convert h1 using 2
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x.1.1, ⟨x.1.2, x.2⟩, by rw [hq]; exact hx⟩
  · rintro ⟨x, ⟨hx, hxU⟩, hp⟩; exact ⟨⟨⟨x, hx⟩, hxU⟩, by rw [← hq]; exact hp⟩

/-- The image of an open set whose closure contains no nodal point is open. -/
theorem isOpen_image (hχ : ∀ x ∈ General.nodalPts X, (NodedSurface.ofNodal X).IsHolChart (χ x) x) {U : Set X.S} (hU : IsOpen U) (hUD : ∀ x ∈ General.nodalPts X, x ∉ closure U) : IsOpen (φ '' U) := by
  have h0 : ∀ x ∈ General.nodalPts X, x ∉ U := fun x hx h' => hUD x hx (subset_closure h')
  have h1 := h.isOpen_rays hχ hU (fun x hx _ => mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds (hUD x hx)) (compl_subset_compl.2 subset_closure)) fun x hx _ => absurd hx (h0 _ x.2)
  have e1 : U \ General.nodalPts X = U := sdiff_eq_left.2 (disjoint_left.2 fun x hx hx' => h0 x hx' hx)
  have e2 : (⋃ x : {x : General.nodalPts X // x.1 ∈ U}, range (limC gl Γ pt x.1)) = ∅ := by
    rw [iUnion_eq_empty]; exact fun x => absurd x.2 (h0 _ x.1.2)
  rwa [e1, e2, union_empty] at h1

variable (w : WideDisks χ 𝒟 F l)
include w

theorem rayLim (x : General.nodalPts X) : RayLim (fun z => φ (𝒟.pt x z)) (limC gl Γ pt x) := by
  simp only [w.pt_eq]
  exact (h.rayLim_chart x).scale l.pos

theorem continuousOn_side (x : General.nodalPts X) : ContinuousOn (fun z => φ (𝒟.pt x z)) {z | 0 < ‖z‖ ∧ ‖z‖ < 16} :=
  h.continuousOn.comp ((𝒟.chart x).continuousOn_symm.mono fun _ hz => w.target x (mem_closedBall_zero_iff.2 hz.2.le)) fun _ hz => w.notMem_nodal hz.1 hz.2.le

theorem inj_side {x y : General.nodalPts X} {z z' : ℂ} (h1 : 0 < ‖z‖) (h2 : ‖z‖ < 16) (h3 : 0 < ‖z'‖) (h4 : ‖z'‖ < 16) (he : φ (𝒟.pt x z) = φ (𝒟.pt y z')) : x = y ∧ z = z' :=
  w.inj h2.le h4.le (h.injOn (w.notMem_nodal h1 h2.le) (w.notMem_nodal h3 h4.le) he)

theorem sides_of_mem {x : General.nodalPts X} {κ : ℝ} (hκ : κ ≤ 16) :
    φ '' (𝒟.pt x '' ball 0 κ \ General.nodalPts X) = (fun z => φ (𝒟.pt x z)) '' {z | 0 < ‖z‖ ∧ ‖z‖ < κ} := by
  ext p; constructor
  · rintro ⟨_, ⟨⟨z, hz, rfl⟩, h1⟩, rfl⟩
    refine ⟨z, ⟨norm_pos_iff.2 fun h0 => h1 (by rw [h0, WideDisks.pt_zero]; exact x.2), mem_ball_zero_iff.1 hz⟩, rfl⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, ⟨⟨z, mem_ball_zero_iff.2 h2, rfl⟩, w.notMem_nodal h1 (h2.le.trans hκ)⟩, rfl⟩

/-- **The image of the disc at a nodal point which is mapped to a nodal point.** -/
theorem isOpen_pointSet (hχ : ∀ x ∈ General.nodalPts X, (NodedSurface.ofNodal X).IsHolChart (χ x) x) {x : General.nodalPts X} (hx : ¬ gl x.1 (partner x).1) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 16) :
    IsOpen (pointSet (fun z => φ (𝒟.pt x z)) (pt x.1) κ) := by
  have hm : ∀ y : General.nodalPts X, y.1 ∈ 𝒟.pt x '' ball 0 κ ↔ y = x := fun y => by
    constructor
    · rintro ⟨z, hz, h1⟩; exact (w.eq_of_nodal ((mem_ball_zero_iff.1 hz).le.trans hκ) h1).1.symm
    · rintro rfl; exact ⟨0, mem_ball_self hκ0, WideDisks.pt_zero _⟩
  have h1 := h.isOpen_rays hχ (w.isOpen_image x hκ) (fun y hy hyU => w.compl_mem_nhds (y := ⟨y, hy⟩) (fun e => hyU ((hm ⟨y, hy⟩).2 e)) hκ) fun y hy hg => absurd ((hm y).1 hy ▸ hg) hx
  rw [h.sides_of_mem w hκ] at h1
  have e : (⋃ y : {y : General.nodalPts X // y.1 ∈ 𝒟.pt x '' ball 0 κ}, range (limC gl Γ pt y.1)) = range fun _ : Circle => pt x.1 := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨y, hy⟩, hp⟩
      obtain rfl := (hm y).1 hy
      rwa [limC_of_not hx] at hp
    · rintro hp; exact ⟨⟨x, (hm x).2 rfl⟩, by rw [limC_of_not hx]; exact hp⟩
  rw [e] at h1; exact h1

/-- **The image of the discs at a pair which is replaced by a curve.** -/
theorem isOpen_neckSet (hχ : ∀ x ∈ General.nodalPts X, (NodedSurface.ofNodal X).IsHolChart (χ x) x) {x : General.nodalPts X} (hx : gl x.1 (partner x).1) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 16) :
    IsOpen (neckSet ![fun z => φ (𝒟.pt x z), fun z => φ (𝒟.pt (partner x) z)] (Γ x.1 (partner x).1) κ) := by
  have hm : ∀ x y : General.nodalPts X, y.1 ∈ 𝒟.pt x '' ball 0 κ ↔ y = x := fun x y => by
    constructor
    · rintro ⟨z, hz, h1⟩; exact (w.eq_of_nodal ((mem_ball_zero_iff.1 hz).le.trans hκ) h1).1.symm
    · rintro rfl; exact ⟨0, mem_ball_self hκ0, WideDisks.pt_zero _⟩
  have h1 := h.isOpen_rays hχ ((w.isOpen_image x hκ).union (w.isOpen_image (partner x) hκ))
    (fun y hy hyU => by
      rw [compl_union]
      exact inter_mem (w.compl_mem_nhds (y := ⟨y, hy⟩) (fun e => hyU (Or.inl ((hm _ ⟨y, hy⟩).2 e))) hκ) (w.compl_mem_nhds (y := ⟨y, hy⟩) (fun e => hyU (Or.inr ((hm _ ⟨y, hy⟩).2 e))) hκ))
    fun y hy _ => by
      rcases hy with hy | hy
      · rw [(hm _ y).1 hy]; exact Or.inr ((hm _ _).2 rfl)
      · rw [(hm _ y).1 hy, partner_partner]; exact Or.inl ((hm _ _).2 rfl)
  rw [union_sdiff_distrib, image_union, h.sides_of_mem w hκ, h.sides_of_mem w hκ] at h1
  have e : (⋃ y : {y : General.nodalPts X // y.1 ∈ 𝒟.pt x '' ball 0 κ ∪ 𝒟.pt (partner x) '' ball 0 κ}, range (limC gl Γ pt y.1)) = range (Γ x.1 (partner x).1) := by
    ext p
    rw [mem_iUnion, ← limC_of (Γ := Γ) (pt := pt) hx]
    constructor
    · rintro ⟨⟨y, hy⟩, hp⟩
      rcases hy with hy | hy
      · obtain rfl := (hm _ y).1 hy; exact hp
      · obtain rfl := (hm _ y).1 hy; rwa [h.range_partner hx] at hp
    · rintro hp; exact ⟨⟨x, Or.inl ((hm x x).2 rfl)⟩, hp⟩
  rw [e] at h1
  have e' : neckSet ![fun z => φ (𝒟.pt x z), fun z => φ (𝒟.pt (partner x) z)] (Γ x.1 (partner x).1) κ =
      ((fun z => φ (𝒟.pt x z)) '' {z | 0 < ‖z‖ ∧ ‖z‖ < κ} ∪ (fun z => φ (𝒟.pt (partner x) z)) '' {z | 0 < ‖z‖ ∧ ‖z‖ < κ}) ∪ range (Γ x.1 (partner x).1) := by
    rw [neckSet]; congr 1; ext p; rw [mem_iUnion, Fin.exists_fin_two]; rfl
  rw [e']; exact h1

end PubMap

end SFT
