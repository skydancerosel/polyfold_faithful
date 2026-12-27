import SFT.Building.BundleTransitionCore
import SFT.Perturbation.DiscCombination

/-!
# Buildings with the same domain which agree to a given depth

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3, §18.1.

Two buildings *have the same domain* if there is an isomorphism `e` of the surfaces (with the structures `j` and the nodes) which preserves the marked points, the punctures with their orbits, the floors, and the angles at the interface pairs. They *agree to depth `L`* if moreover the maps are equal, up to shifts
of the floors, off the parts `{s > L}` of discs at given punctures, `z = e^{-2π(s+it)}`.

* **`BuildingData.AgreesAlong e B B' S`**: `e` is an isomorphism of the domains in this sense, and the maps of `B` and `B' ∘ e` agree off the set `S` up to shifts of the floors; `refl`, `symm`, `trans`, `mono`, `of_rel`, `rel` (for `S = ∅` this is an isomorphism of buildings).
* `discPart d Z L`: the parts `{s > L}` of the discs `d_z`, `z ∈ Z`, with the points of `Z`.
* `ChartData.deep p S`: the points of the glued surface `Ψ(p)` all representatives of which lie in `S`. For the discs at an interface pair and `S = {s > ℓ} ∪ {s' > ℓ}` this is the part `ℓ < s < R - ℓ` of the neck, and at a free puncture it is `{s > ℓ}`.
* **`ChartData.AgreesOff S p p'`**: `Ψ(p)` and `Ψ(p')` have the same domain, by the isomorphism `[y] ↦ [y]`, and agree off `deep p S`; **`ChartData.AgreesToDepth d L p p'`**: the case of the discs `d` at the free punctures; `ChartData.AgreesToDepthNeck d L p p'`: all punctures, so that the necks at the interfaces are
  included.
* **`exists_depth_sub_le`**: `|s_φ - s_φ'| ≤ C` near the point for two holomorphic coordinates; **`exists_discPart_subset`**, **`AgreesToDepth.change`**: for two systems of discs there is a constant `C` such that agreement to depth `L + C` for one of them implies agreement to depth `L` for the other. The constant
  does not depend on the point of the chart, since the discs at the free punctures are not changed by the gluing.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. The part of large depth -/

section Discs

variable {X : NodedSurface} {x : X.S}

/-- The depth `s` of a point in the coordinate `φ = e^{-2π(s+it)}`. -/
def depth (φ : OpenPartialHomeomorph X.S ℂ) (y : X.S) : ℝ := -Real.log ‖φ y‖ / (2 * Real.pi)

/-- **The parts `{s > L}` of the discs `d_z`, `z ∈ Z`**, together with the points `z`. -/
def discPart (d : X.S → OpenPartialHomeomorph X.S ℂ) (Z : Set X.S) (L : ℝ) : Set X.S := {y | ∃ z ∈ Z, y ∈ (d z).source ∧ ‖d z y‖ < Real.exp (-2 * Real.pi * L)}

theorem discPart_anti (d : X.S → OpenPartialHomeomorph X.S ℂ) (Z : Set X.S) {L L' : ℝ} (h : L ≤ L') : discPart d Z L' ⊆ discPart d Z L := fun _ ⟨z, hz, h1, h2⟩ =>
  ⟨z, hz, h1, h2.trans_le (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))⟩

theorem discPart_mono (d : X.S → OpenPartialHomeomorph X.S ℂ) {Z Z' : Set X.S} (h : Z ⊆ Z') (L : ℝ) : discPart d Z L ⊆ discPart d Z' L := fun _ ⟨z, hz, h1⟩ => ⟨z, h hz, h1⟩

theorem subset_discPart {d : X.S → OpenPartialHomeomorph X.S ℂ} {Z : Set X.S} (hd : ∀ z ∈ Z, X.IsHolChart (d z) z) (L : ℝ) : Z ⊆ discPart d Z L := fun z hz =>
  ⟨z, hz, (hd z hz).1, by rw [(hd z hz).2.1, norm_zero]; exact Real.exp_pos _⟩

theorem isOpen_discPart (d : X.S → OpenPartialHomeomorph X.S ℂ) (Z : Set X.S) (L : ℝ) : IsOpen (discPart d Z L) := by
  have e : discPart d Z L = ⋃ z ∈ Z, (d z).source ∩ d z ⁻¹' ball 0 (Real.exp (-2 * Real.pi * L)) := by
    ext y
    simp only [discPart, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_ball_zero_iff, exists_prop]
  rw [e]
  exact isOpen_biUnion fun z _ => (d z).isOpen_inter_preimage isOpen_ball

/-- Off the point `z`, `discPart` is the set of the points of depth `> L`. -/
theorem norm_lt_exp_iff {φ : OpenPartialHomeomorph X.S ℂ} {y : X.S} (h : φ y ≠ 0) (L : ℝ) : ‖φ y‖ < Real.exp (-2 * Real.pi * L) ↔ L < depth φ y := by
  rw [← Real.log_lt_iff_lt_exp (norm_pos_iff.2 h), depth, lt_div_iff₀ (by positivity)]
  constructor <;> intro h1 <;> linarith

/-- **Two holomorphic coordinates are comparable**: `e^{-2πC} |φ'| ≤ |φ| ≤ e^{2πC} |φ'|` near the point. -/
theorem exists_norm_le (φ φ' : OpenPartialHomeomorph X.S ℂ) (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖φ y‖ ≤ Real.exp (2 * Real.pi * C) * ‖φ' y‖ ∧ ‖φ' y‖ ≤ Real.exp (2 * Real.pi * C) * ‖φ y‖ := by
  have key : ∀ φ φ' : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ x → X.IsHolChart φ' x → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖φ y‖ ≤ Real.exp (2 * Real.pi * C) * ‖φ' y‖ := fun φ φ' h h' => by
    obtain ⟨h1, h2, -⟩ := h.analytic_change h'
    obtain ⟨K, hK⟩ := h1.differentiableAt.isBigO_sub.bound
    refine ⟨max K 0, le_max_right _ _, ?_⟩
    filter_upwards [(Perturbation.tendsto_chart h').eventually hK, Perturbation.eventually_left_inv h'] with y a b
    rw [h2, sub_zero, sub_zero, b] at a
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h3 := Real.add_one_le_exp (2 * Real.pi * max K 0)
    have h4 := le_max_left K 0
    have h5 := le_max_right K 0
    nlinarith [Real.pi_gt_three]
  obtain ⟨C, hC, h1⟩ := key φ φ' hφ hφ'
  obtain ⟨C', hC', h2⟩ := key φ' φ hφ' hφ
  refine ⟨max C C', hC.trans (le_max_left _ _), ?_⟩
  filter_upwards [h1, h2] with y a b
  have hm : ∀ {c}, c ≤ max C C' → Real.exp (2 * Real.pi * c) ≤ Real.exp (2 * Real.pi * max C C') := fun h => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (by positivity))
  exact ⟨a.trans (mul_le_mul_of_nonneg_right (hm (le_max_left _ _)) (norm_nonneg _)), b.trans (mul_le_mul_of_nonneg_right (hm (le_max_right _ _)) (norm_nonneg _))⟩

/-- **The depths in two holomorphic coordinates differ by a bounded function**: `|s_φ - s_φ'| ≤ C` near the point. -/
theorem exists_depth_sub_le {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ≠ x → |depth φ y - depth φ' y| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_norm_le φ φ' hφ hφ'
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, φ.open_source.mem_nhds hφ.1, φ'.open_source.mem_nhds hφ'.1] with y a b c hy
  have h1 : 0 < ‖φ y‖ := norm_pos_iff.2 fun h => hy (φ.injOn b hφ.1 (h.trans hφ.2.1.symm))
  have h2 : 0 < ‖φ' y‖ := norm_pos_iff.2 fun h => hy (φ'.injOn c hφ'.1 (h.trans hφ'.2.1.symm))
  have h3 := Real.log_le_log h1 a.1
  have h4 := Real.log_le_log h2 a.2
  rw [Real.log_mul (Real.exp_ne_zero _) h2.ne', Real.log_exp] at h3
  rw [Real.log_mul (Real.exp_ne_zero _) h1.ne', Real.log_exp] at h4
  have hp : 0 < 2 * Real.pi := by positivity
  rw [depth, depth, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> linarith

/-- The parts `{s > L}` of a disc form a basis of neighbourhoods. -/
theorem exists_disc_subset {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {U : Set X.S} (hU : U ∈ 𝓝 x) : ∃ L₀ : ℝ, ∀ y ∈ φ.source, ‖φ y‖ < Real.exp (-2 * Real.pi * L₀) → y ∈ U := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (Perturbation.tendsto_chart_symm hφ hU)
  refine ⟨-Real.log r / (2 * Real.pi), fun y hy h1 => ?_⟩
  have e : -2 * Real.pi * (-Real.log r / (2 * Real.pi)) = Real.log r := by field_simp
  rw [e, Real.exp_log hr] at h1
  have h2 := h (mem_ball_zero_iff.2 h1)
  rwa [mem_preimage, φ.left_inv hy] at h2

/-- **Two systems of discs at finitely many points**: there is `C ≥ 0` with `{s_d > L + C} ⊆ {s_d' > L}` and conversely, for all `L ≥ 0`. -/
theorem exists_discPart_subset {Z : Set X.S} (hZ : Z.Finite) {d d' : X.S → OpenPartialHomeomorph X.S ℂ} (hd : ∀ z ∈ Z, X.IsHolChart (d z) z) (hd' : ∀ z ∈ Z, X.IsHolChart (d' z) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → discPart d Z (L + C) ⊆ discPart d' Z L ∧ discPart d' Z (L + C) ⊆ discPart d Z L := by
  have key : ∀ d d' : X.S → OpenPartialHomeomorph X.S ℂ, (∀ z ∈ Z, X.IsHolChart (d z) z) → (∀ z ∈ Z, X.IsHolChart (d' z) z) → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → discPart d Z (L + C) ⊆ discPart d' Z L := fun d d' hd hd' => by
    have h1 : ∀ z : Z, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → ∀ y ∈ (d z).source, ‖d z y‖ < Real.exp (-2 * Real.pi * (L + C)) → y ∈ (d' z).source ∧ ‖d' z y‖ < Real.exp (-2 * Real.pi * L) := fun z => by
      obtain ⟨C, hC, h⟩ := exists_norm_le (d z) (d' z) (hd z z.2) (hd' z z.2)
      obtain ⟨L₀, h0⟩ := exists_disc_subset (hd z z.2) (Filter.inter_mem h ((d' z).open_source.mem_nhds (hd' z z.2).1))
      refine ⟨max C L₀, hC.trans (le_max_left _ _), fun L hL y hy hyn => ?_⟩
      have hp := Real.pi_pos
      have e1 : Real.exp (-2 * Real.pi * (L + max C L₀)) ≤ Real.exp (-2 * Real.pi * L₀) := Real.exp_le_exp.2 (by nlinarith [le_max_right C L₀])
      have e2 : Real.exp (-2 * Real.pi * (L + max C L₀)) ≤ Real.exp (-2 * Real.pi * (L + C)) := Real.exp_le_exp.2 (by nlinarith [le_max_left C L₀])
      obtain ⟨a, b⟩ := h0 y hy (hyn.trans_le e1)
      refine ⟨b, a.2.trans_lt ?_⟩
      calc Real.exp (2 * Real.pi * C) * ‖d z y‖ < Real.exp (2 * Real.pi * C) * Real.exp (-2 * Real.pi * (L + C)) := mul_lt_mul_of_pos_left (hyn.trans_le e2) (Real.exp_pos _)
        _ = Real.exp (-2 * Real.pi * L) := by rw [← Real.exp_add]; congr 1; ring
    choose C hC h using h1
    have := hZ.to_subtype
    obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
    refine ⟨max M 0, le_max_right _ _, fun L hL y hy => ?_⟩
    obtain ⟨z, hz, h2, h3⟩ := hy
    exact ⟨z, hz, h ⟨z, hz⟩ L hL y h2 (h3.trans_le (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, (hM ⟨⟨z, hz⟩, rfl⟩).trans (le_max_left M 0)])))⟩
  obtain ⟨C, hC, h⟩ := key d d' hd hd'
  obtain ⟨C', hC', h'⟩ := key d' d hd' hd
  exact ⟨max C C', hC.trans (le_max_left _ _), fun L hL => ⟨(discPart_anti d Z (by linarith [le_max_left C C'])).trans (h L hL), (discPart_anti d' Z (by linarith [le_max_right C C'])).trans (h' L hL)⟩⟩

end Discs

/-! ## 2. Buildings with the same domain -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace BuildingData

variable {X Y Z : NodedSurface}

/-- **The same domain, and the same map off `S`.** The isomorphism `e` of the surfaces (with their complex structures and nodes) preserves the marked points, the punctures, the floors, the orbits and the angles, and off `S` and the punctures the maps agree up to a shift on every floor. -/
structure AgreesAlong (e : X.Iso Y) (B : BuildingData H X) (B' : BuildingData H Y) (S : Set X.S) : Prop where
  neg : ∀ x, e.φ x ∈ B'.neg ↔ x ∈ B.neg
  mark : ∀ x, e.φ x ∈ B'.mark ↔ x ∈ B.mark
  pos : ∀ x, e.φ x ∈ B'.pos ↔ x ∈ B.pos
  floor : ∀ x, B'.floor (e.φ x) = B.floor x
  orbit : ∀ x, B'.orbit (e.φ x) = B.orbit x
  angle : ∀ z z', B'.angle (e.φ z) (e.φ z') = Prod.map (e.D z) (e.D z') '' B.angle z z'
  comm_u : ∀ x, x ∉ B.punct → x ∉ S → B'.u (e.φ x) = B.u x
  comm_a : ∃ c : ℕ → ℝ, ∀ x, x ∉ B.punct → x ∉ S → B'.a (e.φ x) = B.a x + c (B.floor x)

namespace AgreesAlong

variable {e : X.Iso Y} {f : Y.Iso Z} {B : BuildingData H X} {B' : BuildingData H Y} {B'' : BuildingData H Z} {S S' : Set X.S} {T : Set Y.S}

theorem mono (h : AgreesAlong e B B' S) (hS : S ⊆ S') : AgreesAlong e B B' S' :=
  { h with
    comm_u := fun x h1 h2 => h.comm_u x h1 fun h3 => h2 (hS h3)
    comm_a := let ⟨c, hc⟩ := h.comm_a; ⟨c, fun x h1 h2 => hc x h1 fun h3 => h2 (hS h3)⟩ }

theorem isIface (h : AgreesAlong e B B' S) (z z' : X.S) : B'.IsIface (e.φ z) (e.φ z') ↔ B.IsIface z z' := by
  unfold IsIface
  rw [h.floor, h.floor, ← e.nodes, ← Sym2.map_mk, (Sym2.map.injective e.injective).mem_set_image]

theorem punct (h : AgreesAlong e B B' S) (x : X.S) : e.φ x ∈ B'.punct ↔ x ∈ B.punct := by
  have h1 : ∀ x, (∃ z', B'.IsIface (e.φ x) z') ↔ ∃ z', B.IsIface x z' := fun x => (e.surjective.exists).trans (exists_congr fun z => h.isIface x z)
  have h2 : ∀ x, (∃ z, B'.IsIface z (e.φ x)) ↔ ∃ z, B.IsIface z x := fun x => (e.surjective.exists).trans (exists_congr fun z => h.isIface z x)
  exact or_congr (or_congr (h.pos x) (h1 x)) (or_congr (h.neg x) (h2 x))

theorem refl (B : BuildingData H X) (S : Set X.S) : AgreesAlong (NodedSurface.Iso.refl X) B B S where
  neg _ := Iff.rfl
  mark _ := Iff.rfl
  pos _ := Iff.rfl
  floor _ := rfl
  orbit _ := rfl
  angle z z' := by
    have h1 : ∀ z, (NodedSurface.Iso.refl X).D z = ContinuousLinearMap.id ℝ E2 := fun z => mfderiv_id
    rw [h1, h1]
    exact (image_id _).symm
  comm_u _ _ _ := rfl
  comm_a := ⟨0, fun _ _ _ => (add_zero _).symm⟩

theorem trans (h : AgreesAlong e B B' S) (h' : AgreesAlong f B' B'' T) : AgreesAlong (e.trans f) B B'' (S ∪ e.φ ⁻¹' T) where
  neg x := (h'.neg _).trans (h.neg x)
  mark x := (h'.mark _).trans (h.mark x)
  pos x := (h'.pos _).trans (h.pos x)
  floor x := (h'.floor _).trans (h.floor x)
  orbit x := (h'.orbit _).trans (h.orbit x)
  angle z z' := by
    change B''.angle (f.φ (e.φ z)) (f.φ (e.φ z')) = _
    rw [h'.angle, h.angle, image_image, NodedSurface.Iso.D_trans, NodedSurface.Iso.D_trans]
    rfl
  comm_u x h1 h2 := (h'.comm_u _ (fun h3 => h1 ((h.punct x).1 h3)) fun h3 => h2 (Or.inr h3)).trans (h.comm_u x h1 fun h3 => h2 (Or.inl h3))
  comm_a := by
    obtain ⟨c, hc⟩ := h.comm_a
    obtain ⟨c', hc'⟩ := h'.comm_a
    refine ⟨c + c', fun x h1 h2 => ?_⟩
    have h3 := hc' _ (fun h3 => h1 ((h.punct x).1 h3)) fun h3 => h2 (Or.inr h3)
    refine h3.trans ?_
    rw [hc x h1 fun h3 => h2 (Or.inl h3), h.floor, Pi.add_apply, add_assoc]

theorem symm (h : AgreesAlong e B B' S) : AgreesAlong e.symm B' B (e.φ.symm ⁻¹' S) := by
  have key : ∀ y, e.φ (e.φ.symm y) = y := e.φ.apply_symm_apply
  have hp : ∀ y, y ∉ B'.punct → e.φ.symm y ∉ B.punct := fun y hy h1 => hy (by rw [← key y]; exact (h.punct _).2 h1)
  have hinv : ∀ y : Y.S, (e.symm.D y).comp (e.D (e.φ.symm y)) = ContinuousLinearMap.id ℝ E2 := fun y => by
    refine ContinuousLinearMap.ext fun v => e.D_injective (e.φ.symm y) ?_
    have h1 := e.D_apply_symm (e.φ.symm y) (e.D (e.φ.symm y) v)
    rw [key] at h1
    exact h1
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun z z' => ?_, fun y h1 h2 => ?_, ?_⟩
  · exact (h.neg _).symm.trans (by rw [show e.φ (e.symm.φ y) = y from key y])
  · exact (h.mark _).symm.trans (by rw [show e.φ (e.symm.φ y) = y from key y])
  · exact (h.pos _).symm.trans (by rw [show e.φ (e.symm.φ y) = y from key y])
  · exact (h.floor _).symm.trans (congrArg _ (key y))
  · exact (h.orbit _).symm.trans (congrArg _ (key y))
  · have h1 := h.angle (e.φ.symm z) (e.φ.symm z')
    rw [key, key] at h1
    rw [h1, image_image]
    change B.angle (e.φ.symm z) (e.φ.symm z') = _
    have h2 : ∀ w : E2 × E2, Prod.map (e.symm.D z) (e.symm.D z') (Prod.map (e.D (e.φ.symm z)) (e.D (e.φ.symm z')) w) = w := fun w =>
      Prod.ext (DFunLike.congr_fun (hinv z) w.1) (DFunLike.congr_fun (hinv z') w.2)
    simp only [h2, image_id']
  · exact ((h.comm_u _ (hp y h1) h2).symm.trans (congrArg _ (key y)))
  · obtain ⟨c, hc⟩ := h.comm_a
    refine ⟨-c, fun y h1 h2 => ?_⟩
    have h3 := hc _ (hp y h1) h2
    have h4 := h.floor (e.φ.symm y)
    rw [key] at h3 h4
    rw [h4, Pi.neg_apply]
    change B.a (e.φ.symm y) = _
    linarith

/-- For `S = ∅` the map `e` is an isomorphism of buildings. -/
theorem rel (h : AgreesAlong e B B' ∅) : B.Rel (B'.pull e) where
  neg := Set.ext h.neg
  mark := Set.ext h.mark
  pos := Set.ext h.pos
  floor := funext h.floor
  angle := funext fun z => funext fun z' => by
    refine Eq.trans ?_ (preimage_image_eq _ ((e.D_injective z).prodMap (e.D_injective z')))
    rw [← h.angle]; rfl
  comm_u x hx := h.comm_u x hx (notMem_empty x)
  comm_a := let ⟨c, hc⟩ := h.comm_a; ⟨c, fun x hx => hc x hx (notMem_empty x)⟩

end AgreesAlong

end BuildingData

/-- **An isomorphism of buildings** is an isomorphism of the domains along which the maps agree everywhere. -/
theorem Building.Iso.agreesAlong [T2Space Q] {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α β : Building H k δ₀} (f : α.Iso β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ₀ o) (hδ' : ∀ o, δ₀ o < 2 * Real.pi) (S : Set α.dom.S) : BuildingData.AgreesAlong f.φ α.data β.data S where
  neg x := by rw [← f.neg]; exact f.φ.injective.mem_set_image
  mark x := by rw [← f.mark]; exact f.φ.injective.mem_set_image
  pos x := by rw [← f.pos]; exact f.φ.injective.mem_set_image
  floor := f.floor
  orbit := f.orbit hk hδ hδ'
  angle := f.angle
  comm_u x h1 _ := f.comm_u x h1
  comm_a := let ⟨c, hc⟩ := f.comm_a; ⟨c, fun x h1 _ => hc x h1⟩

/-! ## 3. The points of a chart -/

namespace ChartData

variable [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

/-- **The points of `Ψ(p)` all representatives of which lie in `S`.** -/
def deep (p : X.Sp 0) (S : Set X.Srf.S) : Set (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S := {ζ | ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), pr p y = ζ → y ∈ S}

theorem deep_mono (p : X.Sp 0) {S S' : Set X.Srf.S} (h : S ⊆ S') : deep p S ⊆ deep p S' := fun _ hζ y hy e => h (hζ y hy e)

/-- **`Ψ(p)` and `Ψ(p')` have the same domain, by `[y] ↦ [y]`, and agree off `S`.** -/
def AgreesOff (S : Set X.Srf.S) (p p' : X.O) : Prop := MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1) = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p'.1.1) ∧
  ∃ e : (glued p.1 p.2).dom.Iso (glued p'.1 p'.2).dom, (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), e.φ (pr p.1 y) = pr p'.1 y) ∧ BuildingData.AgreesAlong e (glued p.1 p.2).data (glued p'.1 p'.2).data (deep p.1 S)

/-- **`Ψ(p)` and `Ψ(p')` have the same domain and agree to depth `L`** at the free punctures, for the discs `d`. -/
def AgreesToDepth (d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ) (L : ℝ) : X.O → X.O → Prop := AgreesOff (discPart d (X.B.neg ∪ X.B.pos) L)

/-- The same with the necks at the interfaces: the maps agree off the parts `{s > L}` at the free punctures and `{L < s < R - L}` in the necks at the interfaces of the centre. -/
def AgreesToDepthNeck (d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ) (L : ℝ) : X.O → X.O → Prop := AgreesOff (discPart d X.B.punct L)

theorem AgreesOff.mono {S S' : Set X.Srf.S} {p p' : X.O} (h : AgreesOff S p p') (hS : S ⊆ S') : AgreesOff S' p p' := let ⟨h1, e, h2, h3⟩ := h; ⟨h1, e, h2, h3.mono (deep_mono _ hS)⟩

theorem AgreesOff.refl (S : Set X.Srf.S) (p : X.O) : AgreesOff S p p := ⟨rfl, NodedSurface.Iso.refl _, fun _ _ => rfl, BuildingData.AgreesAlong.refl _ _⟩

theorem AgreesOff.symm {S : Set X.Srf.S} {p p' : X.O} (h : AgreesOff S p p') : AgreesOff S p' p := by
  obtain ⟨h1, e, h2, h3⟩ := h
  have h4 : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p'.1.1), e.φ.symm (pr p'.1 y) = pr p.1 y := fun y hy => by
    rw [← h2 y (h1 ▸ hy)]; exact e.φ.symm_apply_apply _
  exact ⟨h1.symm, e.symm, h4, h3.symm.mono fun ζ hζ y hy hyζ => hζ y (h1 ▸ hy) (by rw [← hyζ, h4 y hy])⟩

theorem AgreesOff.trans {S : Set X.Srf.S} {p p' p'' : X.O} (h : AgreesOff S p p') (h' : AgreesOff S p' p'') : AgreesOff S p p'' := by
  obtain ⟨h1, e, h2, h3⟩ := h
  obtain ⟨h1', e', h2', h3'⟩ := h'
  refine ⟨h1.trans h1', e.trans e', fun y hy => (congrArg e'.φ (h2 y hy)).trans (h2' y (h1 ▸ hy)), (h3.trans h3').mono ?_⟩
  rintro ζ (hζ | hζ)
  · exact hζ
  · exact fun y hy hyζ => hζ y (h1 ▸ hy) (by rw [← h2 y hy, hyζ])

/-- **Agreement off the empty set is an isomorphism of buildings** which is given by the identity on representatives. -/
theorem AgreesOff.exists_iso {p p' : X.O} (h : AgreesOff ∅ p p') : ∃ Φ : Building.Iso (glued p.1 p.2) (glued p'.1 p'.2), ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1), Φ.φ.φ (pr p.1 y) = pr p'.1 y := by
  obtain ⟨-, e, h2, h3⟩ := h
  have e0 : deep p.1 (∅ : Set X.Srf.S) = ∅ := eq_empty_of_forall_notMem fun ζ hζ => by
    obtain ⟨y, hy, hy'⟩ := exists_pr p.1 ζ
    exact hζ y hy hy'
  rw [e0] at h3
  exact ⟨Building.Iso.ofRel e h3.rel, h2⟩

/-- A smaller depth is a weaker condition. -/
theorem AgreesToDepth.anti {d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ} {L L' : ℝ} (hL : L ≤ L') {p p' : X.O} (h : AgreesToDepth d L' p p') : AgreesToDepth d L p p' := AgreesOff.mono h (discPart_anti d _ hL)

theorem AgreesToDepthNeck.agreesToDepth_of_free {d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ} {L : ℝ} {p p' : X.O} (h : AgreesToDepth d L p p') : AgreesToDepthNeck d L p p' :=
  AgreesOff.mono h (discPart_mono d (union_subset (fun _ hz => Or.inr (Or.inl hz)) fun _ hz => Or.inl (Or.inl hz)) L)

/-- **The choice of the discs at the free punctures does not matter** (D1.1): there is `C ≥ 0` such that, for all points `p, p'` of the chart and `L ≥ 0`, agreement to depth `L + C` for one of the systems of discs implies agreement to depth `L` for the other. -/
theorem AgreesToDepth.change {d d' : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ} (hd : ∀ z ∈ X.B.neg ∪ X.B.pos, X.Srf.IsHolChart (d z) z) (hd' : ∀ z ∈ X.B.neg ∪ X.B.pos, X.Srf.IsHolChart (d' z) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → discPart d (X.B.neg ∪ X.B.pos) (L + C) ⊆ discPart d' (X.B.neg ∪ X.B.pos) L ∧ discPart d' (X.B.neg ∪ X.B.pos) (L + C) ⊆ discPart d (X.B.neg ∪ X.B.pos) L ∧
      ∀ p p' : X.O, (AgreesToDepth d (L + C) p p' → AgreesToDepth d' L p p') ∧ (AgreesToDepth d' (L + C) p p' → AgreesToDepth d L p p') := by
  obtain ⟨C, hC, h⟩ := exists_discPart_subset (X.hB.finite_neg.union X.hB.finite_pos) hd hd'
  exact ⟨C, hC, fun L hL => ⟨(h L hL).1, (h L hL).2, fun p p' => ⟨fun h1 => AgreesOff.mono h1 (h L hL).1, fun h1 => AgreesOff.mono h1 (h L hL).2⟩⟩⟩

/-- The discs of the chart itself are a system of discs at all punctures. -/
theorem isHolChart_discs (X : ChartData δ) (z : X.Srf.S) : X.Srf.IsHolChart (X.𝓕.𝔅.chart z) z := BuildingDisks.chart_hol z

end ChartData

end SFT
