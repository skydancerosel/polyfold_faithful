import GWMemoir.NodeSecFamily

/-!
# The nodal constant map into a general target `Q`, read in the chart at `q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (2), (3),
Definition 3.9 and Proposition 3.12 (pp. 65–70), at the constant map `u ≡ q` from two spheres
joined at a node (`twoSpheres`), for a finite-dimensional manifold `Q` (Mathlib's
`IsManifold 𝓘(ℝ, E) ∞ Q`) which need not be covered by one chart.

The family of `GWMemoir.NodeUnif` uses a bijection `ψ : Q ≃ V`; here `ψ` is the chart
`φ_q = extChartAt q` at `q`, a bijection of its source onto its (open) target only.  For
sections `η` with `‖η‖ < r_q` (`NodeQSmall`), `r_q` the radius of a ball about `φ_q(q)` in the
target (`nodeQ_r`), every value of the glued sections lies in that ball, and the glued maps into
`Q` are `φ_q⁻¹` of the glued maps into `E` of `GWMemoir.NodeUnif` with `ψ = id`, `q' = φ_q(q)`.

* `nodeQ_exp`: `exp_q(v) = φ_q⁻¹(φ_q(q) + v)`; `nodeQ_exp_eq`: it is `φ_q⁻¹ ∘ nodeU_exp id q'`;
  `nodeQ_chart_exp`, `nodeQ_exp_inj`: on `‖v‖ < r_q` it is injective with inverse `φ_q - φ_q(q)`.
* The section spaces at `u ≡ q`: the disc and neck representatives of `GWMemoir.SectionSpaces`
  do not involve `Q` (the tangent coordinate changes are the identity, `T_qQ = E`):
  `nodeQ_discRep_const`, `nodeQ_neckRep_const`, `nodeQ_isContSection_const`.
* `nodeQ_glued0`, `nodeQ_glued`: the glued maps `⊕_a exp_u(η)` into `Q`;
  `nodeQ_glued_centre`, `nodeQ_glued_neck`: `exp_u(η)` on the core and `exp_q(⊕_a η)` on `Z_a`
  (Proposition 2.51 at `u ≡ q`); `nodeQ_chart_glued`: for small `η`, `φ_q` of the glued map into
  `Q` is the glued map into `E`.
* `nodeQ_IsFam`: a stable map into `Q` represents `α_{(a,η)}` (Definition 3.9).
* **`memoir_proposition_3_12_nodeQ`**: Proposition 3.12 at the nodal constant map into `Q`, for
  `(a, η), (a', η') ∈ K` with `η, η'` small.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The exponential map in the chart at `q` -/

section Exp

variable (q : Q)

/-- The centre `φ_q(q)` of the chart at `q`. -/
abbrev nodeQ_c : E := extChartAt 𝓘(ℝ, E) q q

lemma nodeQ_exists_r : ∃ r > 0, ball (nodeQ_c q) r ⊆ (extChartAt 𝓘(ℝ, E) q).target :=
  Metric.isOpen_iff.1 (isOpen_extChartAt_target q) _ (mem_extChartAt_target q)

variable (E) in
/-- A radius `r_q > 0` with `B(φ_q(q), r_q)` in the target of the chart at `q`. -/
def nodeQ_r : ℝ := (nodeQ_exists_r (E := E) q).choose

lemma nodeQ_r_pos : 0 < nodeQ_r E q := (nodeQ_exists_r (E := E) q).choose_spec.1

lemma nodeQ_ball_subset :
    ball (nodeQ_c q) (nodeQ_r E q) ⊆ (extChartAt 𝓘(ℝ, E) q).target :=
  (nodeQ_exists_r (E := E) q).choose_spec.2

/-- **The exponential map in the chart**: `exp_q(v) = φ_q⁻¹(φ_q(q) + v)`. -/
def nodeQ_exp (v : E) : Q := (extChartAt 𝓘(ℝ, E) q).symm (nodeQ_c q + v)

/-- `exp_q = φ_q⁻¹ ∘ exp_{q'}`, `exp_{q'}` the exponential map of `GWMemoir.NodeUnif` on `E`
with `ψ = id` at `q' = φ_q(q)`. -/
lemma nodeQ_exp_eq (v : E) :
    nodeQ_exp q v = (extChartAt 𝓘(ℝ, E) q).symm (nodeU_exp (Equiv.refl E) (nodeQ_c q) v) := rfl

lemma nodeQ_exp_zero : nodeQ_exp q (0 : E) = q := by
  rw [nodeQ_exp, add_zero, extChartAt_to_inv]

variable {q}

lemma nodeQ_add_mem {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    nodeQ_c q + v ∈ (extChartAt 𝓘(ℝ, E) q).target :=
  nodeQ_ball_subset q (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv)

lemma nodeQ_chart_exp {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    extChartAt 𝓘(ℝ, E) q (nodeQ_exp q v) = nodeQ_c q + v :=
  (extChartAt 𝓘(ℝ, E) q).right_inv (nodeQ_add_mem hv)

lemma nodeQ_exp_mem_source {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    nodeQ_exp q v ∈ (extChartAt 𝓘(ℝ, E) q).source :=
  (extChartAt 𝓘(ℝ, E) q).map_target (nodeQ_add_mem hv)

/-- **`exp_q` is injective on the ball `‖v‖ < r_q`.** -/
lemma nodeQ_exp_inj {v w : E} (hv : ‖v‖ < nodeQ_r E q) (hw : ‖w‖ < nodeQ_r E q)
    (h : nodeQ_exp q v = nodeQ_exp q w) : v = w := by
  have := congrArg (extChartAt 𝓘(ℝ, E) q) h
  rw [nodeQ_chart_exp hv, nodeQ_chart_exp hw] at this
  exact add_left_cancel this

/-- `exp_q` is smooth on the ball `‖v‖ < r_q`. -/
lemma nodeQ_contMDiffAt_exp {v : E} (hv : ‖v‖ < nodeQ_r E q) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (nodeQ_exp q) v := by
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) q).symm (nodeQ_c q + v) :=
    ((contMDiffOn_extChartAt_symm q) _ (nodeQ_add_mem hv)).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (nodeQ_add_mem hv))
  have ha : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun w : E => nodeQ_c q + w) v :=
    (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  exact hs.comp v ha

end Exp

/-! ## 2. The section spaces at the constant map -/

section Sections

variable {m : ℕ} {X : NodalSurface m} {q : Q} (A : SectionAtlas (E := E) X (fun _ => q))

/-- At `u ≡ q` the disc representatives read the section directly: `T_qQ = E`. -/
theorem nodeQ_discRep_const (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X) :
    discRep A i k η = fun p => discCut p * crd k (η (X.discPt (A.center i) (A.ε i) p)) := by
  funext p
  simp only [discRep]
  rw [tangentCoordChange_self (mem_extChartAt_source q)]

/-- At `u ≡ q` the neck representatives read the section directly. -/
theorem nodeQ_neckRep_const (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (η : Section E X) :
    neckRep A j k η = fun p => Real.smoothTransition p.1 *
      (crd k (η (X.polar (A.hol j) (p.1 + A.s0 j, p.2))) - neckConst A j k η) := by
  funext p
  simp only [neckRep]
  rw [tangentCoordChange_self (mem_extChartAt_source q)]

variable (q) in
/-- At `u ≡ q` a section is continuous in the tangent coordinates iff it is continuous. -/
theorem nodeQ_isContSection_const (η : Section E X) :
    IsContSection (fun _ : X.S => q) η ↔ Continuous η := by
  have h : ∀ y, tangentCoordChange 𝓘(ℝ, E) q q q (η y) = η y := fun y =>
    tangentCoordChange_self (mem_extChartAt_source q)
  simp only [IsContSection, h]
  exact continuous_iff_continuousAt.symm

end Sections

/-! ## 3. The glued maps into `Q` -/

section Glued

variable (q : Q) (D : nodeU_Disks) (β : ℝ → ℝ)

/-- The sections whose values lie in the ball `‖v‖ < r_q`. -/
def NodeQSmall (η : twoSpheres.S → E) : Prop := ∀ z, ‖η z‖ < nodeQ_r E q

/-- **The family over `a = 0`**: `exp_u(η) = exp_q ∘ η` on `twoSpheres`. -/
def nodeQ_glued0 (η : twoSpheres.S → E) : twoSpheres.S → Q := fun z => nodeQ_exp q (η z)

/-- **The family over `a ≠ 0`** (Definition 3.9): `φ_q⁻¹` of the glued map of
`GWMemoir.NodeUnif` into `E` (`ψ = id`, centre `φ_q(q)`). -/
def nodeQ_glued (a : ℂ) (η : twoSpheres.S → E) : nodeU_Sa D (glLength a) → Q := fun z =>
  (extChartAt 𝓘(ℝ, E) q).symm (nodeU_glued (Equiv.refl E) (nodeQ_c q) D β a η z)

lemma nodeQ_glued0_eq (η : twoSpheres.S → E) :
    nodeQ_glued0 q η = fun z =>
      (extChartAt 𝓘(ℝ, E) q).symm (nodeU_glued0 (Equiv.refl E) (nodeQ_c q) η z) := rfl

/-- On the core the glued map is `exp_u(η)`. -/
theorem nodeQ_glued_centre (a : ℂ) (η : twoSpheres.S → E) (z) :
    nodeQ_glued q D β a η (Sum.inl z) = nodeQ_exp q (η z.1) := rfl

/-- **Proposition 2.51 at the constant map into `Q`**: on `Z_a`, `⊕_a exp_u(η) = exp_q(⊕_a η)`. -/
theorem nodeQ_glued_neck (a : ℂ) (η : twoSpheres.S → E) (z : Zcyl (glLength a)) :
    nodeQ_glued q D β a η (Sum.inr z) =
      nodeQ_exp q (glue β (glLength a) (glTwist a) (nodeU_pair D η) z) := by
  simp only [nodeQ_glued]
  rw [memoir_glued_neck_node]
  rfl

/-- The family is centred at the constant map `u ≡ q`. -/
theorem nodeQ_glued_zero (a : ℂ) : nodeQ_glued q D β a (0 : twoSpheres.S → E) = fun _ => q := by
  funext z
  have h := congrFun (memoir_glued_centre_node (Equiv.refl E) (nodeQ_c q) D (β := β) a).1 z
  simp only [nodeQ_glued, h]
  exact extChartAt_to_inv q

variable {q D β}

/-- The glued sections take their values in a convex set containing the values of `η`. -/
lemma nodeQ_glue_mem (hβ : IsCutoff β) {C : Set E} (hC : Convex ℝ C) {η : twoSpheres.S → E}
    (hη : ∀ z, η z ∈ C) (R ϑ : ℝ) (z : Zcyl R) : glue β R ϑ (nodeU_pair D η) z ∈ C := by
  simp only [glue, extP, extN, nodeU_pair, Function.comp]
  exact hC (hη _) (hη _) (hβ.mem _).1 (sub_nonneg.2 (hβ.mem _).2) (add_sub_cancel _ _)

/-- For small `η` the glued map into `E` takes its values in `B(φ_q(q), r_q)`. -/
lemma nodeQ_gluedE_mem (hβ : IsCutoff β) {a : ℂ} {η : twoSpheres.S → E} (hs : NodeQSmall q η)
    (z : nodeU_Sa D (glLength a)) :
    nodeU_glued (Equiv.refl E) (nodeQ_c q) D β a η z ∈ ball (nodeQ_c q) (nodeQ_r E q) := by
  have hb : ∀ v : E, ‖v‖ < nodeQ_r E q → nodeQ_c q + v ∈ ball (nodeQ_c q) (nodeQ_r E q) :=
    fun v hv => by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv
  rcases z with z | z
  · exact hb _ (hs _)
  · rw [memoir_glued_neck_node]
    refine hb _ ?_
    have h := nodeQ_glue_mem (D := D) hβ (convex_ball (0 : E) (nodeQ_r E q))
      (fun z => mem_ball_zero_iff.2 (hs z)) (glLength a) (glTwist a) z
    exact mem_ball_zero_iff.1 h

/-- **The identification with the case `Q = E`**: for small `η`, `φ_q` of the glued map into `Q`
is the glued map into `E`. -/
theorem nodeQ_chart_glued (hβ : IsCutoff β) {a : ℂ} {η : twoSpheres.S → E}
    (hs : NodeQSmall q η) (z : nodeU_Sa D (glLength a)) :
    extChartAt 𝓘(ℝ, E) q (nodeQ_glued q D β a η z) =
      nodeU_glued (Equiv.refl E) (nodeQ_c q) D β a η z :=
  (extChartAt 𝓘(ℝ, E) q).right_inv (nodeQ_ball_subset q (nodeQ_gluedE_mem hβ hs z))

/-- **The family into `Q` is injective on a fibre of the core** (Proposition 3.12 for `a ≠ 0`,
once `φ = 1_a`), for small sections. -/
theorem nodeQ_uniformizer_injective (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0)
    {η η' : twoSpheres.S → E} (h : (a, η) ∈ nodeU_K D β) (h' : (a, η') ∈ nodeU_K D β)
    (hs : NodeQSmall q η) (hs' : NodeQSmall q η')
    (he : nodeQ_glued q D β a η = nodeQ_glued q D β a η') : η = η' := by
  have hE : nodeU_glued (Equiv.refl E) (nodeQ_c q) D β a η =
      nodeU_glued (Equiv.refl E) (nodeQ_c q) D β a η' := funext fun z => by
    rw [← nodeQ_chart_glued hβ hs z, ← nodeQ_chart_glued hβ hs' z, he]
  exact memoir_uniformizer_injective_node (Equiv.refl E) (nodeQ_c q) D hβ ha0 h h' hE

end Glued

/-! ## 4. Proposition 3.12 -/

section Prop312

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ} (q : Q) (β : ℝ → ℝ)

/-- **`α` represents `α_{(a,η)}` for `0 < |a| < 1/2`**: its domain is `S_a` and its map composed
with `Ψ_a : S_a → S²` is the glued map `⊕_a exp_u(η)` into `Q`. -/
def nodeQ_IsUnif (α : StableMap om 4 k δ) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (η : twoSpheres.S → E) : Prop :=
  ∃ h : α.dom = nodeSa_surf a ha0 ha, ∀ z,
    α.u (cast (congrArg NodalSurface.S h.symm) (nodeSa_Psi a z)) =
      nodeQ_glued q nodeU_stdDisks β a η z

/-- **`α` represents `α_{(0,η)} = (twoSpheres, exp_u(η))`.** -/
def nodeQ_IsUnif0 (α : StableMap om 4 k δ) (η : twoSpheres.S → E) : Prop :=
  ∃ h : α.dom = twoSpheres, ∀ z, α.u (cast (congrArg NodalSurface.S h.symm) z) = nodeQ_glued0 q η z

/-- **`α` represents `α_{(a,η)}`, `|a| < 1/2`** (Definition 3.9, target `Q`). -/
def nodeQ_IsFam (α : StableMap om 4 k δ) (a : ℂ) (ha : ‖a‖ < 1 / 2) (η : twoSpheres.S → E) :
    Prop :=
  if h : a = 0 then nodeQ_IsUnif0 q α η else nodeQ_IsUnif q β α a h ha η

variable {q β}

theorem nodeQ_proposition_3_12_zero {α α' : StableMap om 4 k δ} {η η' : twoSpheres.S → E}
    (hs : NodeQSmall q η) (hs' : NodeQSmall q η') (hα : nodeQ_IsUnif0 q α η)
    (hα' : nodeQ_IsUnif0 q α' η') (f : StableMap.Iso α α') : η = η' ∧ α = α' := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u z = nodeQ_glued0 q η z := hu
  replace hu' : ∀ z, u' z = nodeQ_glued0 q η' z := hu'
  have huu : ∀ x, u' x = u x := fun x =>
    (congrArg u' (nodeU_iso_apply f.φ x)).symm.trans (f.comm x)
  have hη : η = η' := funext fun z => nodeQ_exp_inj (hs z) (hs' z)
    ((hu z).symm.trans ((huu z).symm.trans (hu' z)))
  have hu'' : u' = u := funext huu
  subst hu''
  exact ⟨hη, rfl⟩

theorem nodeQ_proposition_3_12_sa (hβ : IsCutoff β) {α α' : StableMap om 4 k δ}
    {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
    {η η' : twoSpheres.S → E} (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β)
    (hK' : (a', η') ∈ nodeU_K nodeU_stdDisks β) (hs : NodeQSmall q η) (hs' : NodeQSmall q η')
    (hα : nodeQ_IsUnif q β α a ha0 ha η) (hα' : nodeQ_IsUnif q β α' a' ha0' ha' η')
    (f : StableMap.Iso α α') : a = a' ∧ η = η' ∧ α = α' := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u (nodeSa_Psi a z) = nodeQ_glued q nodeU_stdDisks β a η z := hu
  replace hu' : ∀ z, u' (nodeSa_Psi a' z) = nodeQ_glued q nodeU_stdDisks β a' η' z := hu'
  obtain ⟨rfl, hid⟩ := nodeSa_iso_eq (ha0 := ha0) (ha := ha) (ha0' := ha0') (ha' := ha') f.φ
  have huu : ∀ x, u' x = u x := fun x => (congrArg u' (hid x)).symm.trans (f.comm x)
  have hg : nodeQ_glued q nodeU_stdDisks β a η = nodeQ_glued q nodeU_stdDisks β a η' :=
    funext fun z => (hu z).symm.trans ((huu (nodeSa_Psi a z)).symm.trans (hu' z))
  have hη := nodeQ_uniformizer_injective hβ ha0 hK hK' hs hs' hg
  have hu'' : u' = u := funext huu
  subst hu''
  exact ⟨rfl, hη, rfl⟩

/-- **Proposition 3.12 at the nodal constant map into `Q`** (Memoir p. 69): for `(a, η),
(a', η') ∈ K` with sections in the ball `‖v‖ < r_q` of the chart at `q`, if `α` represents
`α_{(a,η)}`, `α'` represents `α_{(a',η')}` and `α ≅ α'`, then `(a', η') = (a, η)` and
`α' = α`; every isomorphism `α → α` is the identity. -/
theorem memoir_proposition_3_12_nodeQ (hβ : IsCutoff β) {α α' : StableMap om 4 k δ}
    {a a' : ℂ} (ha : ‖a‖ < 1 / 2) (ha' : ‖a'‖ < 1 / 2) {η η' : twoSpheres.S → E}
    (hK : (a, η) ∈ nodeU_K nodeU_stdDisks β) (hK' : (a', η') ∈ nodeU_K nodeU_stdDisks β)
    (hs : NodeQSmall q η) (hs' : NodeQSmall q η')
    (hα : nodeQ_IsFam q β α a ha η) (hα' : nodeQ_IsFam q β α' a' ha' η') :
    (Nonempty (StableMap.Iso α α') → a = a' ∧ η = η' ∧ α = α') ∧
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  unfold nodeQ_IsFam at hα hα'
  by_cases h0 : a = 0 <;> by_cases h0' : a' = 0
  · rw [dif_pos h0] at hα
    rw [dif_pos h0'] at hα'
    refine ⟨fun ⟨f⟩ => ?_, nodeSa_aut_of_dom0 hα.1⟩
    obtain ⟨hη, hαα⟩ := nodeQ_proposition_3_12_zero hs hs' hα hα' f
    exact ⟨h0.trans h0'.symm, hη, hαα⟩
  · rw [dif_pos h0] at hα
    rw [dif_neg h0'] at hα'
    exact ⟨fun ⟨f⟩ => (nodeSa_not_iso_of_dom hα'.1 hα.1 f.symm).elim, nodeSa_aut_of_dom0 hα.1⟩
  · rw [dif_neg h0] at hα
    rw [dif_pos h0'] at hα'
    exact ⟨fun ⟨f⟩ => (nodeSa_not_iso_of_dom hα.1 hα'.1 f).elim, nodeSa_aut_of_dom hα.1⟩
  · rw [dif_neg h0] at hα
    rw [dif_neg h0'] at hα'
    exact ⟨fun ⟨f⟩ => nodeQ_proposition_3_12_sa hβ hK hK' hs hs' hα hα' f,
      nodeSa_aut_of_dom hα.1⟩

end Prop312

end GWMemoir
