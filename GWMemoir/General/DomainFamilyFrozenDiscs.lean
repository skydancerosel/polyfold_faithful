import GWMemoir.General.DomainFamilyTwist
import GWMemoir.General.DomainCompactnessGluing

/-!
# The noded surface with frozen necks and its discs

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20.

Let `Y` be a noded surface isomorphic to `S_{c₀}`, with structure `k₀`.  Its nodal points are the images of
the nodal points of `S` with `c₀ = 0`, and the discs of a small disk structure of `S` at these points give a
small disk structure of `Y`.

## Main definitions and results

* `FrozenBase X Y`: a surface `S` with a small disk structure, `c₀`, `k₀`, and the isomorphism `S_{c₀} → Y`;
  `FrozenBase.q`: the projection `S° → Y`; `FrozenBase.sec`: its local inverses.
* `FrozenBase.up`: the nodal point of `S` over a nodal point of `Y`.
* **`FrozenBase.discs`**: the small disk structure of `Y`; `FrozenBase.discs_cdisk`.
* `FrozenBase.par`: the parameters `d(c)` at the nodal pairs of `Y`; `FrozenBase.relAt_iff`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {m : ℕ} {X Y Z : NodalSurface m}

/-- A holomorphic chart transported by an isomorphism. -/
lemma holChart_iso (g : Z.Iso Y) {φ : OpenPartialHomeomorph Z.S ℂ} (h : P1soHolChart Z φ) :
    P1soHolChart Y (g.φ.toHomeomorph.symm.transOpenPartialHomeomorph φ) where
  smooth y hy := (h.smooth _ hy).comp y g.φ.symm.contMDiffAt
  smooth_symm z hz := g.φ.contMDiffAt.comp z (h.smooth_symm z hz)
  holo y hy v := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm.φ y :=
      g.symm.φ.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (g.symm.φ y) := (h.smooth _ hy).mdifferentiableAt (by simp)
    have h3 := (h2.hasMFDerivAt.comp y h1.hasMFDerivAt).mfderiv
    have h4 : ∀ w : E2, Y.areaMD (g.φ.toHomeomorph.symm.transOpenPartialHomeomorph φ) y w =
        Z.areaMD φ (g.symm.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm.φ y : E2 →L[ℝ] E2) w) := fun w =>
      congrArg (fun T : E2 →L[ℝ] ℂ => T w) h3
    rw [h4, h4]
    have h5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm.φ y : E2 →L[ℝ] E2) (Y.j.J y v) =
        Z.j.J (g.symm.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm.φ y : E2 →L[ℝ] E2) v) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (g.symm.holo y)
    rw [h5]
    exact h.holo _ hy _

variable (X Y) in
/-- **A glued surface as a fixed noded surface**: the noded surface `Y` is isomorphic to `S_{c₀}` with the
structure `k₀`.  The structure `k₀` agrees with `j` on the domains of the coordinates of `𝒟`. -/
structure FrozenBase where
  𝒟 : SmallDiskStructure X
  c₀ : PlumbingPar X
  k₀ : AlmostComplexStructure E2 X.S
  agrees : 𝒟.AgreesOn k₀
  std : ∀ x, ∀ p ∈ (𝒟.chart x).source, k₀.J p = X.j.J p
  ψ : (𝒟.glueC c₀ k₀ agrees).Iso Y

namespace FrozenBase

variable (B : FrozenBase X Y)

/-- The projection `S° → Y`. -/
def q (p : X.S) : Y.S := B.ψ.φ (B.𝒟.proj B.c₀ p)

/-- The points outside of the discs at the frozen pairs. -/
def Free (p : X.S) : Prop := ∀ x, B.c₀.at' x ≠ 0 → p ∉ B.𝒟.cdisk x 1

variable {B} {p s : X.S} {x : nodalPts X} {y : nodalPts Y}

lemma Free.mem_dom (h : B.Free p) : p ∈ B.𝒟.dom B.c₀ := fun x hx hp =>
  h x hx (cdisk_mono (B.c₀.norm_lt x).le hp)

variable (B) in
lemma isOpen_free : IsOpen {p | B.Free p} := by
  have : {p | B.Free p} = ⋂ x, {p | B.c₀.at' x ≠ 0 → p ∉ B.𝒟.cdisk x 1} := by ext p; simp [Free]
  rw [this]
  refine isOpen_iInter_of_finite fun x => ?_
  by_cases h : B.c₀.at' x = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_true_left]
    exact (isClosed_cdisk x le_rfl).isOpen_compl

lemma free_of_mem_cdisk (hx : B.c₀.at' x = 0) (h : p ∈ B.𝒟.cdisk x 1) : B.Free p := fun y hy h1 =>
  hy (by rwa [eq_of_mem h1 h])

lemma free_nodal (hx : B.c₀.at' x = 0) : B.Free x.1 := free_of_mem_cdisk hx (self_mem_cdisk x zero_le_one)

lemma free_marked (i : Fin m) : B.Free (X.marked i) := fun x _ => marked_not_mem x i

lemma q_eq_iff (hp : p ∈ B.𝒟.dom B.c₀) (hs : s ∈ B.𝒟.dom B.c₀) :
    B.q p = B.q s ↔ p = s ∨ ∃ x, B.𝒟.RelAt B.c₀ x p s :=
  B.ψ.φ.injective.eq_iff.trans (proj_eq_iff hp hs)

/-- Over the image of a free point there is no other point. -/
lemma eq_of_q_eq (hp : p ∈ B.𝒟.dom B.c₀) (hs : B.Free s) (h : B.q p = B.q s) : p = s := by
  rcases (q_eq_iff hp hs.mem_dom).1 h with h | ⟨x, h⟩
  · exact h
  · exact absurd (disk_subset_cdisk _ _ h.2.2.1) (hs _ (by rw [B.c₀.at_partner]; exact h.1))

variable (B) in
lemma exists_q (z : Y.S) : ∃ p ∈ B.𝒟.dom B.c₀, B.q p = z := by
  obtain ⟨p, hp, h⟩ := GluingRel.exists_rep (G := B.𝒟.plumb B.c₀) (B.ψ.φ.symm z)
  exact ⟨p, hp, by rw [q]; exact (congrArg B.ψ.φ h).trans (B.ψ.φ.apply_symm_apply z)⟩

lemma contMDiffAt_q (hp : p ∈ B.𝒟.dom B.c₀) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ B.q p :=
  B.ψ.φ.contMDiffAt.comp p (GluingRel.contMDiffAt_proj (G := B.𝒟.plumb B.c₀) hp)

lemma q_marked (i : Fin m) : B.q (X.marked i) = Y.marked i := B.ψ.marked i

variable (B) in
lemma mem_nodes_iff {e : Sym2 Y.S} :
    e ∈ Y.nodes ↔ ∃ x : nodalPts X, B.c₀.at' x = 0 ∧ e = s(B.q x.1, B.q (partner x).1) := by
  rw [← B.ψ.nodes]
  constructor
  · rintro ⟨_, ⟨x, h0, rfl⟩, rfl⟩; exact ⟨x, h0, rfl⟩
  · rintro ⟨x, h0, rfl⟩; exact ⟨_, ⟨x, h0, rfl⟩, rfl⟩

lemma q_mem_nodalPts (hx : B.c₀.at' x = 0) : B.q x.1 ∈ nodalPts Y :=
  ⟨_, (B.mem_nodes_iff).2 ⟨x, hx, rfl⟩, Sym2.mem_mk_left _ _⟩

variable (B) in
lemma exists_up (y : nodalPts Y) : ∃ x : nodalPts X, B.c₀.at' x = 0 ∧ B.q x.1 = y.1 := by
  obtain ⟨x, h0, h1⟩ := (B.mem_nodes_iff).1 (nodeOf y).2
  have h2 := mem_nodeOf y
  rw [h1, Sym2.mem_iff] at h2
  rcases h2 with h2 | h2
  · exact ⟨x, h0, h2.symm⟩
  · exact ⟨partner x, by rwa [B.c₀.at_partner], h2.symm⟩

variable (B) in
/-- **The nodal point of `S` over a nodal point of `Y`.** -/
def up (y : nodalPts Y) : nodalPts X := (B.exists_up y).choose

variable (B) in
lemma up_eq_zero (y : nodalPts Y) : B.c₀.at' (B.up y) = 0 := (B.exists_up y).choose_spec.1

variable (B) in
@[simp] lemma q_up (y : nodalPts Y) : B.q (B.up y).1 = y.1 := (B.exists_up y).choose_spec.2

lemma eq_up (hx : B.c₀.at' x = 0) (h : B.q x.1 = y.1) : x = B.up y :=
  Subtype.ext (eq_of_q_eq (free_nodal hx).mem_dom (free_nodal (B.up_eq_zero y)) (h.trans (B.q_up y).symm))

lemma exists_eq_up (hx : B.c₀.at' x = 0) : ∃ y, x = B.up y := ⟨⟨_, q_mem_nodalPts hx⟩, eq_up hx rfl⟩

lemma up_injective : Injective B.up := fun y y' h => Subtype.ext (by rw [← B.q_up y, h, B.q_up])

lemma up_partner (y : nodalPts Y) : B.up (partner y) = partner (B.up y) := by
  have h1 : s(B.q (B.up y).1, B.q (partner (B.up y)).1) ∈ Y.nodes :=
    (B.mem_nodes_iff).2 ⟨_, B.up_eq_zero y, rfl⟩
  have h2 : B.c₀.at' (partner (B.up y)) = 0 := by rw [B.c₀.at_partner, B.up_eq_zero]
  have h3 : (⟨B.q (partner (B.up y)).1, q_mem_nodalPts h2⟩ : nodalPts Y) = partner y := by
    refine GWMemoir.General.mem_nodes_iff.1 ?_
    rw [← B.q_up y]; exact h1
  exact (eq_up h2 (congrArg Subtype.val h3)).symm

/-! ### The local inverses of the projection -/

variable (B) in
/-- The inverse of the projection near the image of `p`. -/
def sec (hp : p ∈ B.𝒟.dom B.c₀) (y : Y.S) : X.S := (GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).symm (B.ψ.φ.symm y)

lemma sec_q (hp : p ∈ B.𝒟.dom B.c₀) : B.sec hp (B.q p) = p := by
  rw [sec, q, B.ψ.φ.symm_apply_apply]; exact GluingRel.loc_symm_proj (G := B.𝒟.plumb B.c₀) hp

lemma contMDiffAt_sec (hp : p ∈ B.𝒟.dom B.c₀) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (B.sec hp) (B.q p) := by
  refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) _ ?_ B.ψ.φ.symm.contMDiffAt
  rw [q, B.ψ.φ.symm_apply_apply]
  exact GluingRel.contMDiffAt_loc_symm (G := B.𝒟.plumb B.c₀) hp

lemma eventually_sec (hp : p ∈ B.𝒟.dom B.c₀) :
    ∀ᶠ y in 𝓝 (B.q p), B.sec hp y ∈ B.𝒟.dom B.c₀ ∧ B.𝒟.proj B.c₀ (B.sec hp y) = B.ψ.φ.symm y := by
  have h1 : ∀ᶠ ζ in 𝓝 (B.ψ.φ.symm (B.q p)), ζ ∈ (GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).target := by
    rw [q, B.ψ.φ.symm_apply_apply]
    exact (GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).open_target.mem_nhds
      ((GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).map_source (GluingRel.mem_loc_source hp))
  filter_upwards [B.ψ.φ.symm.continuous.continuousAt.eventually h1] with y hy
  exact ⟨GluingRel.loc_source_subset (G := B.𝒟.plumb B.c₀) hp
    ((GluingRel.loc (G := B.𝒟.plumb B.c₀) hp).map_target hy), GluingRel.proj_loc_symm hp hy⟩

lemma eventually_q_sec (hp : p ∈ B.𝒟.dom B.c₀) : ∀ᶠ y in 𝓝 (B.q p), B.q (B.sec hp y) = y := by
  filter_upwards [eventually_sec hp] with y hy
  rw [q, hy.2, B.ψ.φ.apply_symm_apply]

/-! ### The discs -/

variable (B) in
/-- The coordinate at `y`, on `S`. -/
def upChart (y : nodalPts Y) : OpenPartialHomeomorph X.S ℂ :=
  (B.𝒟.chart (B.up y)).restrOpen {p | B.Free p} B.isOpen_free

lemma mem_upChart_source : p ∈ (B.upChart y).source ↔ p ∈ (B.𝒟.chart (B.up y)).source ∧ B.Free p := by
  rw [upChart, OpenPartialHomeomorph.restrOpen_source]; rfl

lemma upChart_dom : (B.upChart y).source ⊆ B.𝒟.dom B.c₀ := fun _ h => (mem_upChart_source.1 h).2.mem_dom

lemma upChart_injOn : InjOn (B.𝒟.proj B.c₀) (B.upChart y).source := fun _ hp _ hs h =>
  eq_of_q_eq (upChart_dom hp) (mem_upChart_source.1 hs).2 (congrArg B.ψ.φ h)

lemma cdisk_subset_upChart : B.𝒟.cdisk (B.up y) 1 ⊆ (B.upChart y).source := fun _ h =>
  mem_upChart_source.2 ⟨h.1, free_of_mem_cdisk (B.up_eq_zero y) h⟩

variable (B) in
/-- The coordinate at `y`. -/
def discChart (y : nodalPts Y) : OpenPartialHomeomorph Y.S ℂ :=
  B.ψ.φ.toHomeomorph.symm.transOpenPartialHomeomorph (pushChart (B.upChart y) upChart_dom upChart_injOn)

lemma mem_discChart_source {z : Y.S} :
    z ∈ (B.discChart y).source ↔ ∃ p ∈ (B.upChart y).source, B.q p = z := by
  change B.ψ.φ.symm z ∈ (pushChart (B.upChart y) upChart_dom upChart_injOn).source ↔ _
  rw [pushChart_source]
  constructor
  · rintro ⟨p, hp, h⟩; exact ⟨p, hp, by rw [q, h, B.ψ.φ.apply_symm_apply]⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, by rw [q, B.ψ.φ.symm_apply_apply]⟩

lemma discChart_q (hp : p ∈ (B.upChart y).source) : B.discChart y (B.q p) = B.𝒟.chart (B.up y) p := by
  change pushChart (B.upChart y) upChart_dom upChart_injOn (B.ψ.φ.symm (B.ψ.φ (B.𝒟.proj B.c₀ p))) = _
  rw [B.ψ.φ.symm_apply_apply]
  exact pushChart_proj _ _ hp

lemma discChart_symm (z : ℂ) : (B.discChart y).symm z = B.q (B.𝒟.pt (B.up y) z) := rfl

lemma discChart_target {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ (B.discChart y).target := by
  have h1 : B.𝒟.pt (B.up y) z ∈ (B.upChart y).source := cdisk_subset_upChart (pt_mem_cdisk hz hz)
  have h2 := (B.discChart y).map_source (mem_discChart_source.2 ⟨_, h1, rfl⟩)
  rwa [discChart_q h1, chart_pt hz] at h2

lemma discChart_image : (B.discChart y).symm '' closedBall 0 1 = B.q '' B.𝒟.cdisk (B.up y) 1 := by
  rw [cdisk_eq_image le_rfl, image_image]; rfl

variable (B) in
/-- **The small disk structure of `Y`**, given by the discs of `S` at the nodal pairs with `c₀ = 0`. -/
def discs : SmallDiskStructure Y where
  chart := B.discChart
  hol y := holChart_iso B.ψ (pushChart_hol _ _ B.agrees (holChart_withJ (P1soHolChart_restrOpen (B.𝒟.hol _) _)
    fun p hp => B.std _ p hp.1))
  mem y := mem_discChart_source.2 ⟨_, cdisk_subset_upChart (self_mem_cdisk _ zero_le_one), B.q_up y⟩
  zero y := by
    conv_lhs => rw [← B.q_up y]
    rw [discChart_q (cdisk_subset_upChart (self_mem_cdisk _ zero_le_one))]
    exact B.𝒟.zero _
  target y z hz := discChart_target (by simpa using hz)
  disjoint y y' h := by
    rw [discChart_image, discChart_image, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨s, hs, hsp⟩
    have h1 := eq_of_q_eq (free_of_mem_cdisk (B.up_eq_zero _) hs).mem_dom
      (free_of_mem_cdisk (B.up_eq_zero _) hp) hsp
    exact h (up_injective (eq_of_mem hp (h1 ▸ hs)))
  marked y i := by
    rw [discChart_image, ← B.q_marked i]
    rintro ⟨p, hp, h⟩
    have h1 := eq_of_q_eq (free_of_mem_cdisk (B.up_eq_zero _) hp).mem_dom (free_marked i) h
    exact marked_not_mem _ i (h1 ▸ hp)

lemma mem_discs_cdisk {z : Y.S} {r : ℝ} (hr : r ≤ 1) :
    z ∈ B.discs.cdisk y r ↔ ∃ p ∈ B.𝒟.cdisk (B.up y) r, B.q p = z := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, rfl⟩ := mem_discChart_source.1 h1
    exact ⟨p, ⟨(mem_upChart_source.1 hp).1, by rw [← discChart_q hp]; exact h2⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have h1 : p ∈ (B.upChart y).source := cdisk_subset_upChart (cdisk_mono hr hp)
    exact ⟨mem_discChart_source.2 ⟨p, h1, rfl⟩, (congrArg norm (discChart_q h1)).trans_le hp.2⟩

theorem discs_cdisk {r : ℝ} (hr : r ≤ 1) : B.discs.cdisk y r = B.q '' B.𝒟.cdisk (B.up y) r :=
  Set.ext fun _ => mem_discs_cdisk hr

lemma q_mem_discs_cdisk {r : ℝ} (hr : r ≤ 1) (hp : p ∈ B.𝒟.dom B.c₀) :
    B.q p ∈ B.discs.cdisk y r ↔ p ∈ B.𝒟.cdisk (B.up y) r := by
  rw [mem_discs_cdisk hr]
  refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  rwa [eq_of_q_eq hp (free_of_mem_cdisk (B.up_eq_zero y) (cdisk_mono hr hs)) h.symm]

lemma discs_chart (hp : p ∈ B.𝒟.cdisk (B.up y) 1) : B.discs.chart y (B.q p) = B.𝒟.chart (B.up y) p :=
  discChart_q (cdisk_subset_upChart hp)

lemma q_mem_discs_disk (hp : p ∈ B.𝒟.dom B.c₀) :
    B.q p ∈ B.discs.disk y 1 ↔ p ∈ B.𝒟.disk (B.up y) 1 := by
  constructor
  · intro h
    have h1 := (q_mem_discs_cdisk le_rfl hp).1 (disk_subset_cdisk _ _ h)
    exact ⟨h1.1, by rw [← discs_chart h1]; exact h.2⟩
  · intro h
    have h1 := disk_subset_cdisk _ _ h
    exact ⟨((q_mem_discs_cdisk le_rfl hp).2 h1).1, by rw [discs_chart h1]; exact h.2⟩

/-! ### The parameters -/

lemma up_node (y y' : nodalPts Y) (h : nodeOf y = nodeOf y') (c : PlumbingPar X) :
    c.at' (B.up y) = c.at' (B.up y') := by
  rcases nodeOf_eq_iff.1 h with rfl | h
  · rfl
  · first
    | rw [h, up_partner, c.at_partner]
    | rw [← h, up_partner, c.at_partner]

variable (B) in
/-- The nodal pair of `S` over a nodal pair of `Y`. -/
def upEdge (e : Y.nodes) : X.nodes := nodeOf (B.up (exists_nodeOf e).choose)

variable (B) in
/-- **The parameters `d(c)`** at the nodal pairs of `Y`. -/
def par (c : PlumbingPar X) : PlumbingPar Y := ⟨fun e => c.1 (B.upEdge e), fun e => c.2 _⟩

@[simp] lemma par_at (c : PlumbingPar X) (y : nodalPts Y) : (B.par c).at' y = c.at' (B.up y) :=
  up_node _ y (exists_nodeOf (nodeOf y)).choose_spec c

lemma par_relAt {c : PlumbingPar X} (hp : p ∈ B.𝒟.dom B.c₀) (hs : s ∈ B.𝒟.dom B.c₀) :
    B.discs.RelAt (B.par c) y (B.q p) (B.q s) ↔ B.𝒟.RelAt c (B.up y) p s := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [par_at, q_mem_discs_disk hp, q_mem_discs_disk hs, up_partner]
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [discs_chart (disk_subset_cdisk _ _ h1), discs_chart (by rw [up_partner]; exact disk_subset_cdisk _ _ h2),
    up_partner]

end FrozenBase

end GWMemoir.General
