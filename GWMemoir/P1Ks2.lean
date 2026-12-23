import GWMemoir.P1Ks1
import GWMemoir.P1Kh5

/-!
# The bundle of the `(0,1)`-forms for `J` over the space of all stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8), for
genus `0`, three marked points, the target `(S², J)` and the class `[ℙ¹]`.  Let
`ψ : (S², jStd) → (S², J)` be biholomorphic.

* `p1ks_sph`: every stable map of the class is isomorphic to one on a surface of spheres;
* `p1ksPost U α`: the bijection `ξ ↦ dψ ∘ ξ` from the forms along `u` to those along `ψ ∘ u`, `u`
  the map of `α`; it carries `∂̄ u` to `∂̄_J (ψ ∘ u)`, commutes with isomorphisms of stable maps,
  and carries `ξ ↦ -ξ ∘ j` to `ζ ↦ J ∘ ζ` on `(0,1)`-forms;
* **`p1ks_class_post`**: it preserves the class `(2, δ₀)`, in both directions;
* **`p1ksFibEquiv`**: the linear bijection of the spaces of the forms of class `(2, δ₀)`;
* **`p1ksObj`, `p1ksOrb`**: `u ↦ ψ ∘ u` as a bijection of the set of all stable maps of the class
  and of the set `Z` of their isomorphism classes;
* **`P1ksAll J`**: the set `W_J` of the classes `[β, ζ]` of all stable maps `β` of the class with a
  form `ζ` of class `(2, δ₀)` for `J`; `p1ksPr`, `p1ksSec`: its projection to `Z` and its section
  `[β] ↦ [β, ∂̄_J β]`;
* **`p1ksAllEquiv`**: `[α, ξ] ↦ [ψ ∘ α, dψ ∘ ξ]` is a bijection onto `W_J`, over `p1ksOrb`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The domains -/

/-- The domains of the objects of the charts consist of spheres. -/
theorem p1ks_sph_fam {B : P1hiBase} {Q : P1hiExt B} : ∀ (i : P1hiIdx B Q)
    (x : (p1hiFam i).O), P1WiSph (((p1hiFam i).obj x).1).dom
  | .sm _ _ _, _ => p1kh_sph_sphere
  | .N _ h _ _, x => p1kh_N_sph h (ULift.down x)
  | .T _ h _ _, x => p1kh_T_sph B.T_hle B.T_hE h (ULift.down x)
  | .C _ h _ _ _, x => p1kh_C_sph h (ULift.down x)

/-- **Every stable map of genus `0` with three marked points and class `[ℙ¹]` is isomorphic to a
stable map whose domain consists of spheres.** -/
theorem p1ks_sph (α : StableMap omS2 3 3 p1zfd) (hα : α ∈ ⋃ i, p1hmZOb i) :
    ∃ β : StableMap omS2 3 3 p1zfd, Nonempty (α.Iso β) ∧ P1WiSph β.dom := by
  obtain ⟨i, x, h⟩ := p1hi_cov p1hiBase0 (p1kcExt0) ⟨α, hα⟩
  exact ⟨_, h, p1ks_sph_fam i x⟩

/-! ## 2. The forms -/

section Post

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-- **`ξ ↦ dψ ∘ ξ`**, from the forms along the map `u` of `α` to the forms along `ψ ∘ u`. -/
def p1ksPost (α : StableMap omS2 3 3 p1zfd) :
    Form E2 α.dom ≃ₗ[ℝ] Form E2 (p1hqPush U hJ α).dom where
  toFun ξ y := (p1jcD U.ψ (α.u y)).comp (ξ y)
  invFun ζ y := (p1jcD U.ψ.symm (U.ψ (α.u y))).comp (ζ y)
  map_add' ξ ζ := funext fun y => ContinuousLinearMap.comp_add _ _ _
  map_smul' r ξ := funext fun y => ContinuousLinearMap.comp_smul _ _ _
  left_inv ξ := funext fun y => ContinuousLinearMap.ext fun v => U.D_symm _ _
  right_inv ζ := funext fun y => ContinuousLinearMap.ext fun v => by
    have h := U.D_symm' (U.ψ (α.u y)) (ζ y v)
    rw [U.ψ.symm_apply_apply] at h
    exact h

theorem p1ksPost_apply (α : StableMap omS2 3 3 p1zfd) (ξ : Form E2 α.dom) (y : α.dom.S) :
    p1ksPost U hJ α ξ y = (p1jcD U.ψ (α.u y)).comp (ξ y) := rfl

/-- **`dψ ∘ ∂̄ u = ∂̄_J (ψ ∘ u)`.** -/
theorem p1ksPost_dbar (α : StableMap omS2 3 3 p1zfd) :
    p1ksPost U hJ α (α.dbar jStd) = (p1hqPush U hJ α).dbar J := (p1hqPush_dbar U hJ α).symm

/-- The same with the value `0` at the nodal points. -/
theorem p1ksPost_off (α : StableMap omS2 3 3 p1zfd) :
    p1ksPost U hJ α (p1wiOff α.dom (α.dbar jStd)) =
      p1wiOff (p1hqPush U hJ α).dom ((p1hqPush U hJ α).dbar J) := by
  funext y
  change (p1jcD U.ψ (α.u y)).comp (p1wiOff α.dom (α.dbar jStd) y) = _
  by_cases hy : y ∈ α.dom.nodalPts
  · rw [p1wi_off_zero _ hy, ContinuousLinearMap.comp_zero]
    exact (p1wi_off_zero (X := (p1hqPush U hJ α).dom) _ hy).symm
  · rw [p1wi_off_eq _ hy]
    exact (U.dbar α.u y).symm.trans (p1wi_off_eq (X := (p1hqPush U hJ α).dom) _ hy).symm

/-- The isomorphism `ψ ∘ α ≅ ψ ∘ β` given by an isomorphism `α ≅ β`. -/
abbrev p1ksIso {α β : StableMap omS2 3 3 p1zfd} (f : α.Iso β) :
    (p1hqPush U hJ α).Iso (p1hqPush U hJ β) :=
  U.isoEquiv hJ le_rfl p1hq_d_pos p1hq_d_le α β f

/-- **`ξ ↦ dψ ∘ ξ` commutes with the isomorphisms**: `dψ ∘ (ξ ∘ Tf⁻¹) = (dψ ∘ ξ) ∘ Tf⁻¹`. -/
theorem p1ksPost_pull {α β : StableMap omS2 3 3 p1zfd} (f : α.Iso β) (ξ : Form E2 α.dom) :
    p1ksPost U hJ β (f.symm.φ.pullbackForm ξ) =
      (p1ksIso U hJ f).symm.φ.pullbackForm (p1ksPost U hJ α ξ) := by
  funext y
  have e : β.u y = α.u (f.symm.φ.φ y) := (f.symm.comm y).symm
  change (p1jcD U.ψ (β.u y)).comp ((ξ (f.symm.φ.φ y)).comp (f.symm.φ.T y)) =
    ((p1jcD U.ψ (α.u (f.symm.φ.φ y))).comp (ξ (f.symm.φ.φ y))).comp (f.symm.φ.T y)
  rw [e, ContinuousLinearMap.comp_assoc]

/-- `∂̄_J` with the value `0` at the nodal points commutes with the isomorphisms. -/
theorem p1ks_off_iso {α β : StableMap omS2 3 3 p1zfd} (f : α.Iso β) :
    f.symm.φ.pullbackForm (p1wiOff α.dom (α.dbar J)) = p1wiOff β.dom (β.dbar J) := by
  funext y
  have hn : f.symm.φ.φ y ∈ α.dom.nodalPts ↔ y ∈ β.dom.nodalPts := p1wi_nodal_iso f.symm.φ y
  change (p1wiOff α.dom (α.dbar J) (f.symm.φ.φ y)).comp (f.symm.φ.T y) = _
  by_cases hy : y ∈ β.dom.nodalPts
  · rw [p1wi_off_zero _ hy, p1wi_off_zero _ (hn.2 hy), ContinuousLinearMap.zero_comp]
  · rw [p1wi_off_eq _ hy, p1wi_off_eq _ fun h => hy (hn.1 h)]
    exact congrFun (f.symm.pullbackForm_dbar J) y

/-- `dψ` carries the anti-linear maps for `jStd` to those for `J`. -/
theorem p1ksPost_anti (α : StableMap omS2 3 3 p1zfd) (ξ : Form E2 α.dom) (y : α.dom.S) :
    p1ksPost U hJ α ξ y ∈ (p1hqPush U hJ α).dom.antiLinearForms J ((p1hqPush U hJ α).u y) y ↔
      ξ y ∈ α.dom.antiLinearForms jStd (α.u y) y := by
  refine (NodalSurface.mem_antiLinearForms J (p1hqPush U hJ α).dom).trans (Iff.trans
    (forall_congr' fun v => ?_) (NodalSurface.mem_antiLinearForms jStd α.dom).symm)
  change J.J (U.ψ (α.u y)) (p1jcD U.ψ (α.u y) (ξ y v)) =
    -(p1jcD U.ψ (α.u y) (ξ y (α.dom.j.J y v))) ↔ jStdMap (α.u y) (ξ y v) = -(ξ y (α.dom.j.J y v))
  rw [← U.holo, ← map_neg]
  exact (U.D_inj _).eq_iff

/-- **`ξ ↦ dψ ∘ ξ` carries the structure `ξ ↦ -ξ ∘ j` to `ζ ↦ J ∘ ζ`** on the anti-linear forms. -/
theorem p1ksPost_J (α : StableMap omS2 3 3 p1zfd) {ξ : Form E2 α.dom}
    (h : ∀ y, ξ y ∈ α.dom.antiLinearForms jStd (α.u y) y) :
    p1ksPost U hJ α (p1hpNj ξ) =
      fun y => (J.J (U.ψ (α.u y))).comp (p1ksPost U hJ α ξ y) := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := (NodalSurface.mem_antiLinearForms _ _).1 (h y) v
  change p1jcD U.ψ (α.u y) (-(ξ y (α.dom.j.J y v))) = J.J (U.ψ (α.u y)) (p1jcD U.ψ (α.u y) (ξ y v))
  rw [← U.holo]
  exact congrArg (p1jcD U.ψ (α.u y)) h1.symm

/-- The class `(2, δ₀)` for a surface of spheres. -/
theorem p1ks_class_post_sph {α : StableMap omS2 3 3 p1zfd} (hα : P1WiSph α.dom)
    (ξ : Form E2 α.dom) : P1WiClass α.dom α.u p1zfd ξ ↔
      P1ksClass J (p1hqPush U hJ α).dom (p1hqPush U hJ α).u p1zfd (p1ksPost U hJ α ξ) := by
  obtain ⟨ι, c, hC, hj⟩ := hα
  have hB : P1WiBase c α.u := p1wi_base_of_stable p1hq_d_pos.le hC hj
  rw [← p1ks_class_jStd, p1ks_class_iff, p1ks_class_iff]
  refine and_congr (forall_congr' fun y => forall_congr' fun _ =>
    (p1ksPost_anti U hJ α ξ y).symm) ⟨fun h => ?_, fun h => ?_⟩
  · exact p1ks_reg_map hC hj hB p1hq_d_pos.le U.smooth h
  · have hB' : P1WiBase c (U.ψ ∘ α.u) := hB.map U.smooth
    have h1 := p1ks_reg_map hC hj hB' p1hq_d_pos.le U.smooth_symm h
    have e1 : U.ψ.symm ∘ U.ψ ∘ α.u = α.u := funext fun y => U.ψ.symm_apply_apply _
    have e2 : (fun y => (p1jcD U.ψ.symm ((U.ψ ∘ α.u) y)).comp (p1ksPost U hJ α ξ y)) = ξ :=
      (p1ksPost U hJ α).symm_apply_apply ξ
    rw [e1, e2] at h1
    exact h1

/-- **`ξ` is of class `(2, δ₀)` along `u` for `jStd` if and only if `dψ ∘ ξ` is of class `(2, δ₀)`
along `ψ ∘ u` for `J`**, for all stable maps of genus `0` with three marked points and class
`[ℙ¹]`. -/
theorem p1ks_class_post {α : StableMap omS2 3 3 p1zfd} (hα : α ∈ ⋃ i, p1hmZOb i)
    (ξ : Form E2 α.dom) : P1WiClass α.dom α.u p1zfd ξ ↔
      P1ksClass J (p1hqPush U hJ α).dom (p1hqPush U hJ α).u p1zfd (p1ksPost U hJ α ξ) := by
  obtain ⟨β, ⟨f⟩, hβ⟩ := p1ks_sph α hα
  have h1 := p1ks_class_post_sph U hJ hβ (f.symm.φ.pullbackForm ξ)
  rw [p1ksPost_pull] at h1
  constructor
  · intro h
    have h2 := (h1.1 (h.iso f)).iso (p1ksIso U hJ f).symm
    rwa [pullbackForm_symm_trans] at h2
  · intro h
    have h2 := (h1.2 (h.iso (p1ksIso U hJ f))).iso f.symm
    rwa [pullbackForm_symm_trans] at h2

variable (J) in
/-- **The `(0,1)`-forms of class `(2, δ₀)` for `J` along `β`**, as a linear space: the span of the
set of the forms with `P1ksClass J`.  For the stable maps of the class `[ℙ¹]` this set is itself a
linear space (`p1ks_mem_fib`). -/
def p1ksFib (β : StableMap omS2 3 3 p1zfd) : Submodule ℝ (Form E2 β.dom) :=
  Submodule.span ℝ {ζ | P1ksClass J β.dom β.u p1zfd ζ}

/-- **For the stable maps of the class `[ℙ¹]` the elements of `p1wiFib α` are the forms of class
`(2, δ₀)` for `jStd`.** -/
theorem p1ks_mem_std {α : StableMap omS2 3 3 p1zfd} (hα : α ∈ ⋃ i, p1hmZOb i)
    (ξ : Form E2 α.dom) : ξ ∈ p1wiFib α ↔ P1WiClass α.dom α.u p1zfd ξ := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨i, x, ⟨f⟩⟩ := p1hi_cov p1hiBase0 (p1kcExt0) ⟨α, hα⟩
  have h1 := (p1wi_mem_of_at (α := ((p1hiFam i).obj x).1) (p1khBd_cls i x).cls _).1
    (p1kh_pull_mem f h)
  have h2 := h1.iso f.symm
  rwa [pullbackForm_symm_trans] at h2

/-- `dψ` maps the space of the forms for `jStd` onto the space of the forms for `J`. -/
theorem p1ks_fib_map {α : StableMap omS2 3 3 p1zfd} (hα : α ∈ ⋃ i, p1hmZOb i) :
    (p1wiFib α).map (p1ksPost U hJ α).toLinearMap = p1ksFib J (p1hqPush U hJ α) := by
  unfold p1wiFib p1ksFib
  rw [Submodule.map_span]
  congr 1
  ext ζ
  constructor
  · rintro ⟨ξ, h, rfl⟩
    exact (p1ks_class_post U hJ hα ξ).1 h
  · intro h
    refine ⟨(p1ksPost U hJ α).symm ζ, (p1ks_class_post U hJ hα _).2 ?_,
      (p1ksPost U hJ α).apply_symm_apply ζ⟩
    rw [LinearEquiv.apply_symm_apply]; exact h

/-- **The linear bijection `ξ ↦ dψ ∘ ξ`** from the space of the forms of class `(2, δ₀)` along `u`
for `jStd` to the space of the forms of class `(2, δ₀)` along `ψ ∘ u` for `J`. -/
def p1ksFibEquiv {α : StableMap omS2 3 3 p1zfd} (hα : α ∈ ⋃ i, p1hmZOb i) :
    p1wiFib α ≃ₗ[ℝ] p1ksFib J (p1hqPush U hJ α) :=
  ((p1ksPost U hJ α).submoduleMap (p1wiFib α)).trans
    (LinearEquiv.ofEq _ _ (p1ks_fib_map U hJ hα))

theorem p1ksFibEquiv_coe {α : StableMap omS2 3 3 p1zfd} (hα : α ∈ ⋃ i, p1hmZOb i)
    (ξ : p1wiFib α) : (p1ksFibEquiv U hJ hα ξ).1 = p1ksPost U hJ α ξ.1 := rfl

/-- `ψ ∘ α` is of genus `0` and class `[ℙ¹]` if `α` is. -/
theorem p1ks_push_mem {α : StableMap omS2 3 3 p1zfd} (hα : α ∈ ⋃ i, p1hmZOb i) :
    p1hqPush U hJ α ∈ ⋃ i, p1hmZOb i :=
  p1hmZ_mem.2 ⟨(p1hmZ_mem.1 hα).1, (U.class_iff hJ le_rfl p1hq_d_pos p1hq_d_le α).2
    (p1hmZ_mem.1 hα).2⟩

/-- The stable map `ψ⁻¹ ∘ β`. -/
def p1ksPull (β : StableMap omS2 3 3 p1zfd) : StableMap omS2 3 3 p1zfd :=
  U.pull hJ le_rfl p1hq_d_pos p1hq_d_le β

theorem p1ks_push_pull (β : StableMap omS2 3 3 p1zfd) :
    p1hqPush U hJ (p1ksPull U hJ β) = β := U.push_pull hJ le_rfl p1hq_d_pos p1hq_d_le β

theorem p1ks_pull_push (α : StableMap omS2 3 3 p1zfd) :
    p1ksPull U hJ (p1hqPush U hJ α) = α := U.pull_push hJ le_rfl p1hq_d_pos p1hq_d_le α

theorem p1ks_pull_mem {β : StableMap omS2 3 3 p1zfd} (hβ : β ∈ ⋃ i, p1hmZOb i) :
    p1ksPull U hJ β ∈ ⋃ i, p1hmZOb i :=
  p1hmZ_mem.2 ⟨(p1hmZ_mem.1 hβ).1, (U.class_iff hJ le_rfl p1hq_d_pos p1hq_d_le _).1 (by
    have h := (p1hmZ_mem.1 hβ).2
    have e := p1ks_push_pull U hJ β
    unfold p1hqPush at e
    rw [e]; exact h)⟩

/-- **`α ↦ ψ ∘ α` as a bijection of the set of all stable maps** of genus `0` with three marked
points and class `[ℙ¹]`. -/
def p1ksObj : p1hmZCat.Obj ≃ p1hmZCat.Obj where
  toFun α := ⟨p1hqPush U hJ α.1, p1ks_push_mem U hJ α.2⟩
  invFun β := ⟨p1ksPull U hJ β.1, p1ks_pull_mem U hJ β.2⟩
  left_inv α := Subtype.ext (p1ks_pull_push U hJ α.1)
  right_inv β := Subtype.ext (p1ks_push_pull U hJ β.1)

/-- Two stable maps are isomorphic if and only if their compositions with `ψ` are. -/
theorem p1ks_iso_iff (α β : StableMap omS2 3 3 p1zfd) :
    Nonempty ((p1hqPush U hJ α).Iso (p1hqPush U hJ β)) ↔ Nonempty (α.Iso β) :=
  ⟨fun ⟨f⟩ => ⟨(U.isoEquiv hJ le_rfl p1hq_d_pos p1hq_d_le α β).symm f⟩,
    fun ⟨f⟩ => ⟨p1ksIso U hJ f⟩⟩

/-- **`[α] ↦ [ψ ∘ α]` as a bijection of the set `Z` of the isomorphism classes of all stable maps**
of genus `0` with three marked points and class `[ℙ¹]`. -/
def p1ksOrb : p1hmZCat.OrbitSpace ≃ p1hmZCat.OrbitSpace :=
  Quotient.congr (p1ksObj U hJ) fun α β => by
    have h1 := p1hm_iso_iff (α := α) (β := β)
    have h2 := p1hm_iso_iff (α := p1ksObj U hJ α) (β := p1ksObj U hJ β)
    exact h1.trans ((p1ks_iso_iff U hJ α.1 β.1).symm.trans h2.symm)

theorem p1ksOrb_π (α : p1hmZCat.Obj) :
    p1ksOrb U hJ (p1hmZCat.π α) = p1hmZCat.π (p1ksObj U hJ α) := rfl

/-- **Every stable map of genus `0` with three marked points and class `[ℙ¹]` is isomorphic to
`ψ ∘ α`** for a stable map `α` of this kind, unique up to isomorphisms. -/
theorem p1ks_exists_push (β : p1hmZCat.Obj) : ∃ α : p1hmZCat.Obj,
    Nonempty (β.1.Iso (p1hqPush U hJ α.1)) ∧ ∀ α' : p1hmZCat.Obj,
      Nonempty (β.1.Iso (p1hqPush U hJ α'.1)) → Nonempty (α.1.Iso α'.1) := by
  refine ⟨(p1ksObj U hJ).symm β, ?_, fun α' ⟨g⟩ => ?_⟩
  · have e := p1ks_push_pull U hJ β.1
    refine ⟨?_⟩
    change β.1.Iso (p1hqPush U hJ (p1ksPull U hJ β.1))
    rw [e]; exact StableMap.Iso.refl _
  · refine (p1ks_iso_iff U hJ _ _).1 ⟨?_⟩
    change (p1hqPush U hJ (p1ksPull U hJ β.1)).Iso _
    rw [p1ks_push_pull]; exact g

end Post

/-! ## 3. The bundle `W_J` -/

section All

variable (J : AlmostComplexStructure E2 S2)

/-- For the stable maps of the class `[ℙ¹]` the spaces of the forms for `J` correspond under
isomorphisms. -/
theorem p1ks_pull_fib {α β : StableMap omS2 3 3 p1zfd} (f : α.Iso β) {ξ : Form E2 α.dom}
    (hξ : ξ ∈ p1ksFib J α) : f.symm.φ.pullbackForm ξ ∈ p1ksFib J β := by
  refine Submodule.span_induction (p := fun ξ _ => f.symm.φ.pullbackForm ξ ∈ p1ksFib J β)
    (fun ζ h => Submodule.subset_span (P1ksClass.iso f h)) (p1ksFib J β).zero_mem
    (fun _ _ _ _ h1 h2 => (p1ksFib J β).add_mem h1 h2)
    (fun r _ _ h => (p1ksFib J β).smul_mem r h) hξ

/-- The equivalence of the pairs `(β, ζ)`: `(β, ζ) ~ (γ, η)` if `η ∘ Tf = ζ` for an isomorphism
`f : β ≅ γ`. -/
def p1ksAllSetoid : Setoid (Σ β : p1hmZCat.Obj, p1ksFib J β.1) where
  r p q := ∃ f : p.1.1.Iso q.1.1, f.symm.φ.pullbackForm p.2.1 = q.2.1
  iseqv :=
    { refl := fun p => ⟨StableMap.Iso.refl _, p1hp_refl_pull _⟩
      symm := by
        rintro p q ⟨f, hf⟩
        exact ⟨f.symm, hf ▸ pullbackForm_symm_trans f.symm p.2.1⟩
      trans := by
        rintro p q r ⟨f, hf⟩ ⟨g, hg⟩
        exact ⟨f.trans g, by rw [pullbackForm_trans_symm', hf, hg]⟩ }

/-- **The set `W_J` of the classes `[β, ζ]`** of all stable maps `β` of genus `0` with three marked
points and class `[ℙ¹]` with a `(0,1)`-form `ζ` of class `(2, δ₀)` for `J` along `β`. -/
def P1ksAll : Type 1 := Quotient (p1ksAllSetoid J)

variable {J}

/-- The class `[β, ζ]`. -/
def p1ksMk (β : p1hmZCat.Obj) (ζ : p1ksFib J β.1) : P1ksAll J :=
  Quotient.mk (p1ksAllSetoid J) ⟨β, ζ⟩

theorem p1ksMk_iff {β γ : p1hmZCat.Obj} {ζ : p1ksFib J β.1} {η : p1ksFib J γ.1} :
    p1ksMk β ζ = p1ksMk γ η ↔ ∃ f : β.1.Iso γ.1, f.symm.φ.pullbackForm ζ.1 = η.1 :=
  Quotient.eq (r := p1ksAllSetoid J)

/-- **The projection `W_J → Z`, `[β, ζ] ↦ [β]`.** -/
def p1ksPr : P1ksAll J → p1hmZCat.OrbitSpace :=
  Quotient.lift (fun p => p1hmZCat.π p.1) fun _ _ ⟨f, _⟩ => p1hm_π_iff.2 ⟨f⟩

@[simp] theorem p1ksPr_mk (β : p1hmZCat.Obj) (ζ : p1ksFib J β.1) :
    p1ksPr (p1ksMk β ζ) = p1hmZCat.π β := rfl

variable (U : P1jcUnif J) (hJ : P1jcTame J)

/-- **For the stable maps of the class `[ℙ¹]` the elements of `p1ksFib J β` are the forms of class
`(2, δ₀)` for `J`.** -/
theorem p1ks_mem_fib {β : StableMap omS2 3 3 p1zfd} (hJ : P1jcTame J) (hβ : β ∈ ⋃ i, p1hmZOb i)
    (ζ : Form E2 β.dom) : ζ ∈ p1ksFib J β ↔ P1ksClass J β.dom β.u p1zfd ζ := by
  obtain ⟨U⟩ := p1jc_exists_unif J
  obtain ⟨α, hα, rfl⟩ : ∃ α, α ∈ ⋃ i, p1hmZOb i ∧ p1hqPush U hJ α = β :=
    ⟨p1ksPull U hJ β, p1ks_pull_mem U hJ hβ, p1ks_push_pull U hJ β⟩
  obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ α).surjective ζ
  rw [← p1ks_class_post U hJ hα, ← p1ks_mem_std hα, ← p1ks_fib_map U hJ hα]
  refine (Submodule.mem_map_equiv (e := p1ksPost U hJ α) _).trans ?_
  rw [LinearEquiv.symm_apply_apply]

/-- **`∂̄_J β`**, with the value `0` at the nodal points, is of class `(2, δ₀)` for `J`. -/
theorem p1ks_dbar_mem (hJ : P1jcTame J) (β : p1hmZCat.Obj) :
    p1wiOff β.1.dom (β.1.dbar J) ∈ p1ksFib J β.1 := by
  obtain ⟨U⟩ := p1jc_exists_unif J
  obtain ⟨⟨α, hα⟩, rfl⟩ := (p1ksObj U hJ).surjective β
  obtain ⟨i, x, ⟨f⟩⟩ := p1hi_cov p1hiBase0 (p1kcExt0) ⟨α, hα⟩
  have h1 : P1WiClass _ _ _ _ := (p1khBd_cls i x).db.iso (α := ((p1hiFam i).obj x).1) f.symm
  have h2 := (p1ks_class_post U hJ hα _).1 h1
  rw [p1ksPost_off] at h2
  exact Submodule.subset_span h2

/-- **The section `[β] ↦ [β, ∂̄_J β]` of `W_J → Z`**, the form with the value `0` at the nodal
points. -/
def p1ksSec (hJ : P1jcTame J) : p1hmZCat.OrbitSpace → P1ksAll J :=
  Quotient.lift (fun β => p1ksMk β ⟨_, p1ks_dbar_mem hJ β⟩) fun β γ h => by
    obtain ⟨f⟩ := p1hm_iso_iff.1 h
    exact p1ksMk_iff.2 ⟨f, p1ks_off_iso f⟩

theorem p1ksSec_π (hJ : P1jcTame J) (β : p1hmZCat.Obj) :
    p1ksSec hJ (p1hmZCat.π β) = p1ksMk β ⟨_, p1ks_dbar_mem hJ β⟩ := rfl

theorem p1ksPr_sec (hJ : P1jcTame J) (z : p1hmZCat.OrbitSpace) : p1ksPr (p1ksSec hJ z) = z := by
  obtain ⟨β, rfl⟩ := p1hmZCat.toGroupoidStr.surjective_π z
  rfl

/-- **`[α, ξ] ↦ [ψ ∘ α, dψ ∘ ξ]`**: the bijection of the classes for `jStd` with the classes for
`J`. -/
def p1ksAllEquiv : P1khAll p1hmZOb p1hmZ_haut ≃ P1ksAll J :=
  Quotient.congr ((p1ksObj U hJ).sigmaCongr fun α => (p1ksFibEquiv U hJ α.2).toEquiv)
    fun p q => by
      constructor
      · rintro ⟨f, hf⟩
        refine ⟨p1ksIso U hJ f, ?_⟩
        exact (p1ksPost_pull U hJ f p.2.1).symm.trans (congrArg (p1ksPost U hJ q.1.1) hf)
      · rintro ⟨g, hg⟩
        obtain ⟨f, rfl⟩ := (U.isoEquiv hJ le_rfl p1hq_d_pos p1hq_d_le p.1.1 q.1.1).surjective g
        exact ⟨f, (p1ksPost U hJ q.1.1).injective ((p1ksPost_pull U hJ f p.2.1).trans hg)⟩

theorem p1ksAllEquiv_mk (α : p1hmZCat.Obj) (ξ : p1wiFib α.1) :
    p1ksAllEquiv U hJ (p1khAllMk α ξ) =
      p1ksMk (p1ksObj U hJ α) (p1ksFibEquiv U hJ α.2 ξ) := rfl

end All

end GWMemoir
