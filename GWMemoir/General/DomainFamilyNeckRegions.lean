import GWMemoir.General.DomainFamilyLiftedStructures
import GWMemoir.General.DomainFamilyVanishing
import GWMemoir.General.TransitionNeckMap

/-!
# Effective families which are constant near the frozen necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 15–20.

The frozen surface `Y ≅ (S_{c₀}, k₀)`, with the discs `|z_x| ≤ 1/l`, has an effective family of structures which are
equal to the one of `Y` near the frozen necks and on the discs at the nodal points of `Y`.

## Main results

* `node_eq_of_proj_eq`: points of discs at different nodal pairs are not identified.
* `FrozenBase.neckChart`, `FrozenBase.neckOpen`, `FrozenBase.neckCompact`.
* **`FrozenBase.neckSet_iUnion`**, **`FrozenBase.exists_effectiveFamily_neck`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface

section Glued

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {x x' : nodalPts X} {p p' : X.S}

/-- Points of discs at different nodal pairs are not identified. -/
lemma node_eq_of_proj_eq (hp : p ∈ 𝒟.dom c) (hp' : p' ∈ 𝒟.dom c) (hx : p ∈ 𝒟.cdisk x 1) (hx' : p' ∈ 𝒟.cdisk x' 1)
    (h : 𝒟.proj c p = 𝒟.proj c p') : nodeOf x = nodeOf x' := by
  rcases (proj_eq_iff hp hp').1 h with rfl | ⟨y, h⟩
  · rw [eq_of_mem hx hx']
  · obtain rfl := eq_of_mem hx (disk_subset_cdisk _ _ h.2.1)
    obtain rfl := eq_of_mem hx' (disk_subset_cdisk _ _ h.2.2.1)
    exact nodeOf_eq_iff.2 (Or.inr rfl)

end Glued

/-- An effective family has a bijective Kodaira differential. -/
theorem bijective_ks_of_represents {m : ℕ} {Y : NodalSurface m} {Z : Set Y.S} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : E → AlmostComplexStructure E2 Y.S} {h : SmoothJ J 0} (hr : Represents Z (ksHalf J h)) :
    Bijective (ks J Z h) := by
  have hc : (-(Complex.I / 2) : ℂ) ≠ 0 := by simp
  refine ⟨(injective_iff_map_eq_zero _).2 fun e he => hr.inj e ?_, fun a => ?_⟩
  · exact (imDbar (J 0) Z).smul_mem _ ((Submodule.Quotient.mk_eq_zero _).1 he)
  · obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective (imDbar (J 0) Z) a
    obtain ⟨e, he⟩ := hr.surj ((-(Complex.I / 2) : ℂ) • A)
    refine ⟨e, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    change (-(Complex.I / 2) : ℂ) • A - (-(Complex.I / 2) : ℂ) • KSfield J h e ∈ _ at he
    rw [← smul_sub] at he
    exact ((imDbar (J 0) Z).smul_mem_iff hc).1 he

namespace FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {l : SphereScale} {c₀ : PlumbingPar X}
  {k₀ : AlmostComplexStructure E2 X.S} (h₀ : IsShort l c₀) {hk₀ : 𝒟.AgreesOn k₀} (ψ : (𝒟.glueC c₀ k₀ hk₀).Iso Y)
  (x : nodalPts X) {y : Y.S} {p : X.S}

/-- The coordinate of a neck of `Y`. -/
def neckChart : OpenPartialHomeomorph Y.S ℂ := ψ.φ.toHomeomorph.symm.transOpenPartialHomeomorph (𝒟.annulusChart c₀ x)

lemma neckChart_hol : HolChart Y.j (neckChart ψ x) :=
  have h := holChart_iso ψ (annulusChart_hol (x := x) hk₀)
  ⟨h.smooth, h.smooth_symm, h.holo⟩

lemma neckChart_apply (hp : p ∈ 𝒟.dom c₀) (hx : p ∈ 𝒟.disk x 1) :
    ψ.φ (𝒟.proj c₀ p) ∈ (neckChart ψ x).source ∧ neckChart ψ x (ψ.φ (𝒟.proj c₀ p)) = 𝒟.chart x p := by
  have e : ψ.φ.symm (ψ.φ (𝒟.proj c₀ p)) = 𝒟.proj c₀ p := ψ.φ.symm_apply_apply _
  constructor
  · change ψ.φ.symm (ψ.φ (𝒟.proj c₀ p)) ∈ (𝒟.annulusChart c₀ x).source
    rw [e, annulusChart_source]; exact ⟨p, ⟨hp, hx⟩, rfl⟩
  · change 𝒟.annulusChart c₀ x (ψ.φ.symm (ψ.φ (𝒟.proj c₀ p))) = _
    rw [e, annulusChart_proj hp hx]

lemma exists_of_mem_neckChart (hy : y ∈ (neckChart ψ x).source) :
    ∃ p ∈ 𝒟.dom c₀, p ∈ 𝒟.disk x 1 ∧ ψ.φ (𝒟.proj c₀ p) = y := by
  change ψ.φ.symm y ∈ (𝒟.annulusChart c₀ x).source at hy
  rw [annulusChart_source] at hy
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := hy
  exact ⟨p, h1, h2, by rw [h3]; exact ψ.φ.apply_symm_apply _⟩

lemma neckChart_target (h0 : c₀.at' x ≠ 0) : (neckChart ψ x).target = {z | ‖c₀.at' x‖ < ‖z‖ ∧ ‖z‖ < 1} :=
  annulusChart_target h0

/-- An open neighbourhood of the frozen neck, contained in `neckCompact`. -/
def neckOpen : Set Y.S := (neckChart ψ x).source ∩ neckChart ψ x ⁻¹' {z | 4 / 3 * ‖c₀.at' x‖ < ‖z‖ ∧ ‖z‖ < 3 / 4}

/-- A compact part of the neck. -/
def neckCompact : Set Y.S := (neckChart ψ x).symm '' {z | 4 / 3 * ‖c₀.at' x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 4}

lemma isOpen_neckOpen : IsOpen (neckOpen ψ x) :=
  (neckChart ψ x).isOpen_inter_preimage
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

lemma neckOpen_subset : neckOpen ψ x ⊆ neckCompact ψ x := fun _ h =>
  ⟨_, ⟨h.2.1.le, h.2.2.le⟩, (neckChart ψ x).left_inv h.1⟩

variable {x} (h0 : c₀.at' x ≠ 0)

include h0 in
lemma annulus_subset_target : {z : ℂ | 4 / 3 * ‖c₀.at' x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 4} ⊆ (neckChart ψ x).target := fun z hz => by
  rw [neckChart_target ψ x h0]
  have := norm_pos_iff.2 h0
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

include h0 in
lemma isCompact_neckCompact : IsCompact (neckCompact ψ x) := by
  refine IsCompact.image_of_continuousOn ?_ ((neckChart ψ x).continuousOn_symm.mono (annulus_subset_target ψ h0))
  refine (isCompact_closedBall (0 : ℂ) (3 / 4)).of_isClosed_subset ?_ fun z hz => mem_closedBall_zero_iff.2 hz.2
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

include h0 in
lemma neckCompact_subset : neckCompact ψ x ⊆ (neckChart ψ x).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (neckChart ψ x).map_target (annulus_subset_target ψ h0 hz)

/-- The frozen pairs. -/
abbrev Frozen (c₀ : PlumbingPar X) : Type := {e : X.nodes // c₀.1 e ≠ 0}

/-- A nodal point of a frozen pair. -/
def Frozen.pt (e : Frozen c₀) : nodalPts X := (exists_nodeOf e.1).choose

lemma Frozen.nodeOf_pt (e : Frozen c₀) : nodeOf e.pt = e.1 := (exists_nodeOf e.1).choose_spec

lemma Frozen.ne (e : Frozen c₀) : c₀.at' e.pt ≠ 0 := by
  rw [PlumbingPar.at', e.nodeOf_pt]; exact e.2

include h₀ in
/-- Points of the frozen necks, for the smaller discs, lie in the open sets. -/
lemma mem_neckOpen_of (hl : l = twoScale) (h0 : c₀.at' x ≠ 0) (hp : p ∈ (inner 𝒟 l).dom (innerPar l c₀))
    (hx : p ∈ (inner 𝒟 l).cdisk x 1) : 2 * ‖c₀.at' x‖ < ‖𝒟.chart x p‖ ∧ ‖𝒟.chart x p‖ ≤ 1 / 2 := by
  subst hl
  have e : ((twoScale.1 : ℝ) : ℂ) = 2 := by simp [twoScale]
  have h1 : (innerPar twoScale c₀).at' x ≠ 0 := fun h => h0 ((innerPar_eq_zero_iff h₀ x).1 h)
  have h2 := hx.2
  rw [inner_chart, e, norm_mul] at h2
  have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h3] at h2
  have h4 : ¬ ‖(inner 𝒟 twoScale).chart x p‖ ≤ ‖(innerPar twoScale c₀).at' x‖ := fun h => hp x h1 ⟨hx.1, h⟩
  rw [inner_chart, innerPar_at h₀, e, norm_mul, norm_mul, norm_pow, h3, not_le] at h4
  exact ⟨by linarith, by linarith⟩

/-- **The open neighbourhoods of the frozen necks.** -/
theorem neckSet_iUnion (h₀ : IsShort twoScale c₀) :
    (ofIso twoScale h₀ hk₀ ψ).NeckSet (⋃ e : Frozen c₀, neckOpen ψ e.pt) where
  isOpen := isOpen_iUnion fun e => isOpen_neckOpen ψ e.pt
  mem x hx p hp hpx := by
    have h0 : c₀.at' x ≠ 0 := fun h => hx ((innerPar_eq_zero_iff h₀ x).2 h)
    have hq : (ofIso twoScale h₀ hk₀ ψ).q p = ψ.φ (𝒟.proj c₀ p) := ofIso_q h₀ hk₀ ψ hp
    have hd : p ∈ 𝒟.dom c₀ := inner_dom_subset h₀ hp
    have hd1 : p ∈ 𝒟.disk x 1 := inner_cdisk_subset x hpx
    obtain ⟨h1, h2⟩ := mem_neckOpen_of h₀ rfl h0 hp hpx
    have hc := norm_pos_iff.2 h0
    let e : Frozen c₀ := ⟨nodeOf x, h0⟩
    refine mem_iUnion.2 ⟨e, ?_⟩
    rw [hq]
    rcases nodeOf_eq_iff.1 e.nodeOf_pt with h | h
    · have h : e.pt = x := h.symm
      rw [h]
      obtain ⟨a1, a2⟩ := neckChart_apply ψ x hd hd1
      refine ⟨a1, ?_⟩
      change _ < ‖neckChart ψ x _‖ ∧ ‖neckChart ψ x _‖ < _
      rw [a2]; constructor <;> linarith
    · have h' : e.pt = partner x := by rw [h, partner_partner]
      rw [h']
      have hs : 𝒟.proj c₀ p ∈ (𝒟.annulusChart c₀ x).source := by
        rw [annulusChart_source]; exact ⟨p, ⟨hd, hd1⟩, rfl⟩
      have hm := annulusChart_mul h0 hs
      rw [annulusChart_proj hd hd1] at hm
      have e1 : ψ.φ.symm (ψ.φ (𝒟.proj c₀ p)) = 𝒟.proj c₀ p := ψ.φ.symm_apply_apply _
      have a2 : neckChart ψ (partner x) (ψ.φ (𝒟.proj c₀ p)) = 𝒟.annulusChart c₀ (partner x) (𝒟.proj c₀ p) :=
        congrArg (𝒟.annulusChart c₀ (partner x)) e1
      constructor
      · change ψ.φ.symm (ψ.φ (𝒟.proj c₀ p)) ∈ (𝒟.annulusChart c₀ (partner x)).source
        rw [e1, annulusChart_partner_source h0]; exact hs
      · change _ < ‖neckChart ψ (partner x) _‖ ∧ ‖neckChart ψ (partner x) _‖ < _
        rw [a2, c₀.at_partner]
        have h3 := congrArg norm hm
        rw [norm_mul] at h3
        have h4 : (0 : ℝ) < ‖𝒟.chart x p‖ := by linarith
        constructor <;> nlinarith [norm_nonneg (𝒟.annulusChart c₀ (partner x) (𝒟.proj c₀ p))]

/-- **An effective family which is constant near the frozen necks and on the discs.** -/
theorem exists_effectiveFamily_neck (h₀ : IsShort twoScale c₀) {Z : Set Y.S} (hZ : Z.Finite)
    (hker : ∀ V ∈ Gamma0 Z, IsDbar Y.j V (0 : Omega01 Y.j).val → V = 0) :
    ∃ (d : ℕ) (J : (Fin d → ℝ) → AlmostComplexStructure E2 Y.S) (hJ : ∀ᶠ v in 𝓝 0, SmoothJ J v),
      J 0 = Y.j ∧ Bijective (ks J Z hJ.self_of_nhds) ∧
        (∀ v, ∀ y ∈ ⋃ e : Frozen c₀, neckOpen ψ e.pt, (J v).J y = Y.j.J y) ∧
          ∀ v, (ofIso twoScale h₀ hk₀ ψ).discs.AgreesOn (J v) := by
  classical
  set B := ofIso twoScale h₀ hk₀ ψ with hB
  let φ : Frozen c₀ ⊕ nodalPts Y → OpenPartialHomeomorph Y.S ℂ :=
    Sum.elim (fun e => neckChart ψ e.pt) fun y => B.discs.chart y
  let C : Frozen c₀ ⊕ nodalPts Y → Set Y.S := Sum.elim (fun e => neckCompact ψ e.pt) fun y => B.discs.cdisk y 1
  have hdisc : ∀ (y : nodalPts Y) (z : Y.S), z ∈ B.discs.cdisk y 1 → ∃ p ∈ 𝒟.dom c₀, p ∈ 𝒟.cdisk (B.up y) 1 ∧
      ψ.φ (𝒟.proj c₀ p) = z := fun y z hz => by
    obtain ⟨p, hp, rfl⟩ := (mem_discs_cdisk le_rfl).1 hz
    have h1 : p ∈ (inner 𝒟 twoScale).dom (innerPar twoScale c₀) :=
      (free_of_mem_cdisk (B := B) (B.up_eq_zero y) hp).mem_dom
    exact ⟨p, inner_dom_subset h₀ h1, disk_subset_cdisk _ _ (inner_cdisk_subset _ hp), (ofIso_q h₀ hk₀ ψ h1).symm⟩
  have hneck : ∀ (e : Frozen c₀) (z : Y.S), z ∈ neckCompact ψ e.pt → ∃ p ∈ 𝒟.dom c₀, p ∈ 𝒟.cdisk e.pt 1 ∧
      ψ.φ (𝒟.proj c₀ p) = z := fun e z hz => by
    obtain ⟨p, h1, h2, h3⟩ := exists_of_mem_neckChart ψ e.pt (neckCompact_subset ψ e.ne hz)
    exact ⟨p, h1, disk_subset_cdisk _ _ h2, h3⟩
  have key : ∀ {x x' : nodalPts X} {z : Y.S}, (∃ p ∈ 𝒟.dom c₀, p ∈ 𝒟.cdisk x 1 ∧ ψ.φ (𝒟.proj c₀ p) = z) →
      (∃ p ∈ 𝒟.dom c₀, p ∈ 𝒟.cdisk x' 1 ∧ ψ.φ (𝒟.proj c₀ p) = z) → nodeOf x = nodeOf x' := by
    rintro x x' z ⟨p, a1, a2, a3⟩ ⟨p', b1, b2, b3⟩
    exact node_eq_of_proj_eq a1 b1 a2 b2 (ψ.φ.injective (a3.trans b3.symm))
  have hmix : ∀ (e : Frozen c₀) (y : nodalPts Y), Disjoint (neckCompact ψ e.pt) (B.discs.cdisk y 1) := fun e y =>
    disjoint_left.2 fun z hz hz' => by
      have h1 := key (hneck e z hz) (hdisc y z hz')
      have h2 : c₀.at' (B.up y) = 0 := (innerPar_eq_zero_iff h₀ _).1 (B.up_eq_zero y)
      refine e.ne ?_
      rw [PlumbingPar.at', h1]; exact h2
  obtain ⟨d, J, hJ, h1, h2, -, h4⟩ := exists_effectiveFamily_off Y hZ hker φ
    (by
      rintro (e | y)
      · exact neckChart_hol ψ e.pt
      · exact ⟨(B.discs.hol y).smooth, (B.discs.hol y).smooth_symm, (B.discs.hol y).holo⟩) C
    (by
      rintro (e | y)
      · exact isCompact_neckCompact ψ e.ne
      · exact B.discs.isCompact_cdisk y le_rfl)
    (by
      rintro (e | y)
      · exact neckCompact_subset ψ e.ne
      · exact fun _ h => h.1)
    (by
      rintro (e | y) (e' | y') h
      · refine disjoint_left.2 fun z hz hz' => h ?_
        have h1 := key (hneck e z hz) (hneck e' z hz')
        rw [e.nodeOf_pt, e'.nodeOf_pt] at h1
        exact congrArg Sum.inl (Subtype.ext h1)
      · exact hmix e y'
      · exact (hmix e' y).symm
      · exact disjoint_left.2 fun z hz hz' => h (congrArg Sum.inr (eq_of_mem hz hz')))
  refine ⟨d, J, hJ, h1, bijective_ks_of_represents h2, fun v y hy => ?_, fun v y p hp => ?_⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hy
    exact (h4 v (Sum.inl e)).self_of_nhdsSet _ (neckOpen_subset ψ e.pt he)
  · exact (h4 v (Sum.inr y)).self_of_nhdsSet _ hp

end FrozenBase

end GWMemoir.General
