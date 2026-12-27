import SFT.Building.PolarSets

/-!
# Two descriptions of the neighbourhoods of a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5.  A neck is described by the images of small punctured discs under maps `f_0`, `f_1`, together with a curve `Γ`, or by a
coordinate `V` with `z w = c`.  If the two are near to each other on the circles `|z| = const`, then the neighbourhoods which they define are the same up to a factor `2` of the radii.

* `NeckPair.neckSet_subset_coord`, `NeckPair.coord_subset_neckSet`: the case of a curve.
* `PointPair.pointSet_subset_coord`, `PointPair.coord_subset_pointSet`: the case of a point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric

noncomputable section

namespace SFT

variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem isPreconnected_openAnnulus {a b : ℝ} (ha : 0 ≤ a) : IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have hc : IsPreconnected (univ : Set Circle) := by
    have : range Circle.exp = univ := Circle.exp_surjective.range_eq
    rw [← this]; exact isPreconnected_range Circle.exp.continuous
  have h := ((isPreconnected_Ioo (a := a) (b := b)).prod hc).image (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) (by fun_prop)
  convert h using 1
  ext z; constructor
  · rintro ⟨h1, h2⟩
    have h0 : 0 < ‖z‖ := ha.trans_lt h1
    have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    refine ⟨(‖z‖, ⟨z / ‖z‖, by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self h0.ne']⟩), ⟨⟨h1, h2⟩, trivial⟩, mul_div_cancel₀ z hz⟩
  · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
    have h3 : ‖(ρ : ℂ) * (θ : ℂ)‖ = ρ := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (ha.trans h1.le)]
    exact ⟨h3.symm ▸ h1, h3.symm ▸ h2⟩

/-- A closed disc in the coordinate contains the closure of the open one. -/
theorem closure_symm_image {V : OpenPartialHomeomorph S ℂ} {B K : Set ℂ} (hBK : B ⊆ K) (hK : IsCompact K) (hKt : K ⊆ V.target) : closure (V.symm '' B) ⊆ V.symm '' K :=
  closure_minimal (image_mono hBK) (hK.image_of_continuousOn (V.continuousOn_symm.mono hKt)).isClosed

/-! ## 1. A curve -/

section Curve

variable {f : Fin 2 → ℂ → S} {Γ : Circle → S} {r : Circle} {c : ℂ} {V : Fin 2 → OpenPartialHomeomorph S ℂ} {κ : ℝ}

/-- The images of the punctured discs of radius `s`, and the curve. -/
def neckSet (f : Fin 2 → ℂ → S) (Γ : Circle → S) (s : ℝ) : Set S := (⋃ e, f e '' {z | 0 < ‖z‖ ∧ ‖z‖ < s}) ∪ range Γ

/-- The neck in the coordinate. -/
def coordSet (V : OpenPartialHomeomorph S ℂ) (c : ℂ) (s : ℝ) : Set S := {t | t ∈ V.source ∧ ‖V t‖ < s ∧ ‖c‖ < s * ‖V t‖}

theorem neckSet_eq (f : Fin 2 → ℂ → S) (Γ : Circle → S) (r : Circle) (s : ℝ) :
    neckSet f Γ s = (f 0 '' {z | 0 < ‖z‖ ∧ ‖z‖ < s} ∪ range Γ) ∪ (f 1 '' {z | 0 < ‖z‖ ∧ ‖z‖ < s} ∪ range fun θ => Γ (r * θ⁻¹)) := by
  have e : (range fun θ => Γ (r * θ⁻¹)) = range Γ := by
    refine Subset.antisymm (range_subset_iff.2 fun θ => mem_range_self _) (range_subset_iff.2 fun θ => ⟨θ⁻¹ * r, ?_⟩)
    show Γ (r * (θ⁻¹ * r)⁻¹) = Γ θ
    congr 1; group
  rw [e, neckSet]
  ext t
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two]
  tauto

/-- The conditions on the two descriptions of a neck. -/
structure NeckPair (f : Fin 2 → ℂ → S) (Γ : Circle → S) (r : Circle) (c : ℂ) (V : Fin 2 → OpenPartialHomeomorph S ℂ) (κ : ℝ) : Prop where
  cont : ∀ e, ContinuousOn (f e) {z | 0 < ‖z‖ ∧ ‖z‖ < 16}
  inj : ∀ e e' z z', 0 < ‖z‖ → ‖z‖ < 16 → 0 < ‖z'‖ → ‖z'‖ < 16 → f e z = f e' z' → e = e' ∧ z = z'
  curve : Continuous Γ
  notMem : ∀ e z, 0 < ‖z‖ → ‖z‖ < 16 → f e z ∉ range Γ
  lim : RayLim (f 0) Γ
  lim' : RayLim (f 1) fun θ => Γ (r * θ⁻¹)
  c_ne : c ≠ 0
  target : ∀ e, (V e).target = {z | ‖c‖ / 2 < ‖z‖ ∧ ‖z‖ < 2}
  symm : ∀ z, ‖c‖ / 2 < ‖z‖ → ‖z‖ < 2 → (V 0).symm z = (V 1).symm (c / z)
  pos : 0 < κ
  le : κ ≤ 1 / 2
  small : ‖c‖ < κ ^ 2 / 4
  app : ∀ e z, κ / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 - κ / 2 → f e z ∈ (V e).source ∧ ‖V e (f e z) - z‖ ≤ κ / 4
  inv : ∀ e z, κ / 2 ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ κ / 4 ∧ (V e).symm z = f e z'

namespace NeckPair

variable (P : NeckPair f Γ r c V κ)
include P

theorem c_pos : 0 < ‖c‖ := norm_pos_iff.2 P.c_ne

theorem partner {t : S} (ht : t ∈ (V 0).source) : t ∈ (V 1).source ∧ V 1 t = c / V 0 t := by
  have h1 := (V 0).map_source ht
  rw [P.target] at h1
  have hc := P.c_pos
  have h0 : 0 < ‖V 0 t‖ := by linarith [h1.1]
  have h2 : c / V 0 t ∈ (V 1).target := by
    rw [P.target, mem_setOf_eq, norm_div, div_lt_div_iff₀ two_pos h0, div_lt_iff₀ h0]
    exact ⟨by nlinarith [h1.2], by linarith [h1.1]⟩
  have h3 := P.symm _ h1.1 h1.2
  rw [(V 0).left_inv ht] at h3
  have h4 := (V 1).map_target h2
  have h5 := (V 1).right_inv h2
  rw [← h3] at h4 h5
  exact ⟨h4, h5⟩

theorem notMem_neckSet {e : Fin 2} {z : ℂ} (h1 : κ ≤ ‖z‖) (h2 : ‖z‖ < 16) : f e z ∉ neckSet f Γ κ := by
  rintro (h | h)
  · obtain ⟨e', z', ⟨h3, h4⟩, h5⟩ := mem_iUnion.1 h
    have hκ := P.le
    have := (P.inj e' e z' z h3 (by linarith) (P.pos.trans_le h1) h2 h5).2
    rw [this] at h4; linarith
  · exact P.notMem e z (P.pos.trans_le h1) h2 h

theorem isPreconnected_neckSet {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 16) : IsPreconnected (neckSet f Γ s) := by
  have hc : Continuous fun θ : Circle => Γ (r * θ⁻¹) := P.curve.comp (continuous_const.mul continuous_inv)
  rw [neckSet_eq f Γ r s]
  exact IsPreconnected.union (Γ 1) (Or.inr ⟨1, rfl⟩) (Or.inr ⟨r, by simp⟩) (P.lim.isPreconnected P.curve (P.cont 0) h0 h1) (P.lim'.isPreconnected hc (P.cont 1) h0 h1)

theorem closure_neckSet {s : ℝ} (h0 : 0 < s) (h1 : s < 16) : closure (neckSet f Γ s) ⊆ (⋃ e, f e '' {z | 0 < ‖z‖ ∧ ‖z‖ ≤ s}) ∪ range Γ := by
  have hc : Continuous fun θ : Circle => Γ (r * θ⁻¹) := P.curve.comp (continuous_const.mul continuous_inv)
  have h2 := (P.lim.isCompact P.curve (P.cont 0) h0.le h1).union (P.lim'.isCompact hc (P.cont 1) h0.le h1)
  have hm : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < s} ⊆ {z | 0 < ‖z‖ ∧ ‖z‖ ≤ s} := fun z hz => ⟨hz.1, hz.2.le⟩
  refine (closure_minimal ?_ h2.isClosed).trans ?_
  · rw [neckSet_eq f Γ r s]
    exact union_subset_union (union_subset_union_left _ (image_mono hm)) (union_subset_union_left _ (image_mono hm))
  · rintro p ((h | h) | (h | ⟨θ, rfl⟩))
    · exact Or.inl (mem_iUnion.2 ⟨0, h⟩)
    · exact Or.inr h
    · exact Or.inl (mem_iUnion.2 ⟨1, h⟩)
    · exact Or.inr (mem_range_self _)

theorem half_mem : f 0 ((κ / 2 : ℝ) : ℂ) ∈ neckSet f Γ κ ∧ f 0 ((κ / 2 : ℝ) : ℂ) ∈ coordSet (V 0) c κ := by
  have h0 := P.pos
  have h1 := P.le
  have hn : ‖((κ / 2 : ℝ) : ℂ)‖ = κ / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨h2, h3⟩ := P.app 0 ((κ / 2 : ℝ) : ℂ) hn.ge (by rw [hn]; linarith)
  have h4 := norm_sub_norm_le (V 0 (f 0 ((κ / 2 : ℝ) : ℂ))) ((κ / 2 : ℝ) : ℂ)
  have h5 := norm_sub_norm_le ((κ / 2 : ℝ) : ℂ) (V 0 (f 0 ((κ / 2 : ℝ) : ℂ)))
  rw [norm_sub_rev] at h5
  rw [hn] at h4 h5
  refine ⟨Or.inl (mem_iUnion.2 ⟨0, _, ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, rfl⟩), h2, by linarith, ?_⟩
  have := P.small
  nlinarith

theorem coordSet_eq {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 2) : coordSet (V 0) c s = (V 0).symm '' {z | ‖c‖ / s < ‖z‖ ∧ ‖z‖ < s} := by
  ext t; constructor
  · rintro ⟨h2, h3, h4⟩
    exact ⟨V 0 t, ⟨by rw [div_lt_iff₀ h0]; linarith, h3⟩, (V 0).left_inv h2⟩
  · rintro ⟨z, ⟨h2, h3⟩, rfl⟩
    have h4 : z ∈ (V 0).target := by
      rw [P.target]; exact ⟨(div_le_div_of_nonneg_left (norm_nonneg _) h0 h1).trans_lt h2, by linarith⟩
    refine ⟨(V 0).map_target h4, ?_, ?_⟩ <;> rw [(V 0).right_inv h4]
    · exact h3
    · rw [div_lt_iff₀ h0] at h2; linarith

/-- **The images of small discs lie in the neck of the coordinate.** -/
theorem neckSet_subset_coord : neckSet f Γ κ ⊆ coordSet (V 0) c (2 * κ) := by
  have h0 := P.pos
  have h1 := P.le
  have ht : {z : ℂ | ‖c‖ / (2 * κ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * κ} ⊆ (V 0).target := fun z hz => by
    rw [P.target]; refine ⟨lt_of_lt_of_le ?_ hz.1, by linarith [hz.2]⟩
    exact div_lt_div_of_pos_left P.c_pos (by linarith) (by linarith)
  have hcp : IsCompact {z : ℂ | ‖c‖ / (2 * κ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * κ} :=
    (isCompact_closedBall (0 : ℂ) (2 * κ)).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hE := P.coordSet_eq (s := 2 * κ) (by linarith) (by linarith)
  refine subset_of_frontier (P.isPreconnected_neckSet h0 (by linarith)) ?_ ?_ ⟨_, P.half_mem.1, P.half_mem.2.1, by linarith [P.half_mem.2.2.1], ?_⟩
  · rw [hE]
    exact (V 0).symm.isOpen_image_of_subset_source ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) fun z hz => ht ⟨hz.1.le, hz.2.le⟩
  · rw [hE]
    intro p hp hp'
    obtain ⟨z, ⟨h2, h3⟩, rfl⟩ := closure_symm_image (fun z (hz : ‖c‖ / (2 * κ) < ‖z‖ ∧ ‖z‖ < 2 * κ) => (⟨hz.1.le, hz.2.le⟩ : ‖c‖ / (2 * κ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * κ)) hcp ht hp
    have key : ∃ e w, ‖w‖ = 2 * κ ∧ (V 0).symm z = (V e).symm w := by
      rcases h3.eq_or_lt with h3 | h3
      · exact ⟨0, z, h3, rfl⟩
      · have h4 : ‖z‖ = ‖c‖ / (2 * κ) := by_contra fun h => hp' ⟨z, ⟨lt_of_le_of_ne h2 (Ne.symm h), h3⟩, rfl⟩
        have h5 := ht ⟨h2, h3.le⟩
        rw [P.target] at h5
        refine ⟨1, c / z, ?_, P.symm z h5.1 h5.2⟩
        have := P.c_pos
        rw [norm_div, h4]; field_simp
    obtain ⟨e, w, hw, h4⟩ := key
    obtain ⟨z', h5, h6⟩ := P.inv e w (by linarith) (by linarith)
    have h7 := norm_sub_norm_le w z'
    have h8 := norm_sub_norm_le z' w
    rw [norm_sub_rev] at h7
    rw [h4, h6]
    exact P.notMem_neckSet (by linarith) (by linarith)
  · have := P.half_mem.2.2.2
    nlinarith [norm_nonneg (V 0 (f 0 ((κ / 2 : ℝ) : ℂ)))]

/-- **The neck of the coordinate lies in the images of small discs.** -/
theorem coord_subset_neckSet (hop : IsOpen (neckSet f Γ (2 * κ))) : coordSet (V 0) c κ ⊆ neckSet f Γ (2 * κ) := by
  have h0 := P.pos
  have h1 := P.le
  refine subset_of_frontier ?_ hop ?_ ⟨_, P.half_mem.2, ?_⟩
  · rw [P.coordSet_eq h0 (by linarith)]
    refine (isPreconnected_openAnnulus (by positivity)).image _ ((V 0).continuousOn_symm.mono fun z hz => ?_)
    show z ∈ (V 0).target
    rw [P.target]; exact ⟨(div_le_div_of_nonneg_left (norm_nonneg _) h0 (by linarith)).trans_lt hz.1, by linarith [hz.2]⟩
  · rintro p hp hp' ⟨h2, h3, h4⟩
    rcases P.closure_neckSet (by linarith) (by linarith) hp with h | h
    · obtain ⟨e, z, ⟨h5, h6⟩, rfl⟩ := mem_iUnion.1 h
      have h7 : ‖z‖ = 2 * κ := by_contra fun h => hp' (Or.inl (mem_iUnion.2 ⟨e, z, ⟨h5, lt_of_le_of_ne h6 h⟩, rfl⟩))
      obtain ⟨h8, h9⟩ := P.app e z (by linarith) (by linarith)
      have h10 := norm_sub_norm_le z (V e (f e z))
      rw [norm_sub_rev] at h10
      have h13 : 0 < ‖V 0 (f e z)‖ := by
        by_contra h
        have := P.c_pos
        have h' := le_antisymm (not_lt.1 h) (norm_nonneg _)
        rw [h'] at h4; linarith
      have h12 : ‖V 1 (f e z)‖ < κ := by rw [(P.partner h2).2, norm_div, div_lt_iff₀ h13]; exact h4
      have h11 : ∀ e', ‖V e' (f e z)‖ < κ := Fin.forall_fin_two.2 ⟨h3, h12⟩
      linarith [h11 e]
    · exact hp' (Or.inr h)
  · rcases P.half_mem.1 with h | h
    · obtain ⟨e, z, ⟨h5, h6⟩, h7⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨e, z, ⟨h5, by linarith⟩, h7⟩)
    · exact Or.inr h

end NeckPair

end Curve

/-! ## 2. A point -/

/-- The conditions on the two descriptions of a disc. -/
structure PointPair (f : ℂ → S) (y : S) (V : OpenPartialHomeomorph S ℂ) (κ : ℝ) : Prop where
  cont : ContinuousOn f {z | 0 < ‖z‖ ∧ ‖z‖ < 16}
  inj : ∀ z z', 0 < ‖z‖ → ‖z‖ < 16 → 0 < ‖z'‖ → ‖z'‖ < 16 → f z = f z' → z = z'
  notMem : ∀ z, 0 < ‖z‖ → ‖z‖ < 16 → f z ≠ y
  lim : RayLim f fun _ => y
  target : V.target = {z | ‖z‖ < 2}
  pos : 0 < κ
  le : κ ≤ 1 / 2
  app : ∀ z, κ / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 - κ / 2 → f z ∈ V.source ∧ ‖V (f z) - z‖ ≤ κ / 4
  inv : ∀ z, κ / 2 ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ κ / 4 ∧ V.symm z = f z'

/-- The image of the punctured disc of radius `s`, and the point. -/
def pointSet (f : ℂ → S) (y : S) (s : ℝ) : Set S := f '' {z | 0 < ‖z‖ ∧ ‖z‖ < s} ∪ range fun _ : Circle => y

namespace PointPair

variable {f : ℂ → S} {y : S} {V : OpenPartialHomeomorph S ℂ} {κ : ℝ} (P : PointPair f y V κ)
include P

theorem half_mem : f ((κ / 2 : ℝ) : ℂ) ∈ pointSet f y κ ∧ f ((κ / 2 : ℝ) : ℂ) ∈ V.source ∧ ‖V (f ((κ / 2 : ℝ) : ℂ))‖ < κ := by
  have h0 := P.pos
  have h1 := P.le
  have hn : ‖((κ / 2 : ℝ) : ℂ)‖ = κ / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨h2, h3⟩ := P.app ((κ / 2 : ℝ) : ℂ) hn.ge (by rw [hn]; linarith)
  have h4 := norm_sub_norm_le (V (f ((κ / 2 : ℝ) : ℂ))) ((κ / 2 : ℝ) : ℂ)
  rw [hn] at h4
  exact ⟨Or.inl ⟨_, ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, rfl⟩, h2, by linarith⟩

theorem set_eq {s : ℝ} (h1 : s ≤ 2) : {t | t ∈ V.source ∧ ‖V t‖ < s} = V.symm '' ball 0 s := by
  ext t; constructor
  · rintro ⟨h2, h3⟩
    exact ⟨V t, mem_ball_zero_iff.2 h3, V.left_inv h2⟩
  · rintro ⟨z, h2, rfl⟩
    have h3 : z ∈ V.target := by rw [P.target]; exact (mem_ball_zero_iff.1 h2).trans_le h1
    exact ⟨V.map_target h3, by rw [V.right_inv h3]; exact mem_ball_zero_iff.1 h2⟩

/-- **The image of a small disc lies in the disc of the coordinate.** -/
theorem pointSet_subset_coord : pointSet f y κ ⊆ {t | t ∈ V.source ∧ ‖V t‖ < 2 * κ} := by
  have h0 := P.pos
  have h1 := P.le
  have ht : closedBall (0 : ℂ) (2 * κ) ⊆ V.target := fun z hz => by rw [P.target]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) (by linarith)
  have hE := P.set_eq (s := 2 * κ) (by linarith)
  refine subset_of_frontier (P.lim.isPreconnected continuous_const P.cont h0 (by linarith)) ?_ ?_ ⟨_, P.half_mem.1, P.half_mem.2.1, by linarith [P.half_mem.2.2]⟩
  · rw [hE]; exact V.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans ht)
  · rw [hE]
    intro p hp hp'
    obtain ⟨z, h3, rfl⟩ := closure_symm_image ball_subset_closedBall (isCompact_closedBall _ _) ht hp
    have hw : ‖z‖ = 2 * κ := by_contra fun h => hp' ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 h3) h), rfl⟩
    obtain ⟨z', h5, h6⟩ := P.inv z (by linarith) (by linarith)
    have h7 := norm_sub_norm_le z z'
    have h8 := norm_sub_norm_le z' z
    rw [norm_sub_rev] at h7
    rw [h6]
    rintro (⟨w, ⟨h9, h10⟩, h11⟩ | ⟨_, h⟩)
    · have := P.inj w z' h9 (by linarith) (by linarith) (by linarith) h11
      rw [this] at h10; linarith
    · exact P.notMem z' (by linarith) (by linarith) h.symm

/-- **The disc of the coordinate lies in the image of a small disc.** -/
theorem coord_subset_pointSet (hop : IsOpen (pointSet f y (2 * κ))) : {t | t ∈ V.source ∧ ‖V t‖ < κ} ⊆ pointSet f y (2 * κ) := by
  have h0 := P.pos
  have h1 := P.le
  refine subset_of_frontier ?_ hop ?_ ⟨_, P.half_mem.2, ?_⟩
  · rw [P.set_eq (by linarith)]
    refine (convex_ball (0 : ℂ) κ).isPreconnected.image _ (V.continuousOn_symm.mono fun z hz => ?_)
    show z ∈ V.target
    rw [P.target]; exact (mem_ball_zero_iff.1 hz).trans (by linarith)
  · rintro p hp hp' ⟨h2, h3⟩
    have hcl := closure_minimal (union_subset_union_left _ (image_mono fun z (hz : 0 < ‖z‖ ∧ ‖z‖ < 2 * κ) => (⟨hz.1, hz.2.le⟩ : 0 < ‖z‖ ∧ ‖z‖ ≤ 2 * κ))) (P.lim.isCompact continuous_const P.cont (κ := 2 * κ) (by linarith) (by linarith)).isClosed hp
    rcases hcl with ⟨z, ⟨h5, h6⟩, rfl⟩ | h
    · have h7 : ‖z‖ = 2 * κ := by_contra fun h => hp' (Or.inl ⟨z, ⟨h5, lt_of_le_of_ne h6 h⟩, rfl⟩)
      have h9 := (P.app z (by linarith) (by linarith)).2
      have h10 := norm_sub_norm_le z (V (f z))
      rw [norm_sub_rev] at h10
      linarith
    · exact hp' (Or.inr h)
  · rcases P.half_mem.1 with ⟨z, ⟨h5, h6⟩, h7⟩ | h
    · exact Or.inl ⟨z, ⟨h5, by linarith⟩, h7⟩
    · exact Or.inr h

end PointPair

end SFT
