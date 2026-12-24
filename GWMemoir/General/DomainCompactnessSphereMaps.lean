import GWMemoir.General.DomainCompactnessExtension
import GWMemoir.General.DomainCompactnessPullback
import GWMemoir.General.HolomorphicIsomorphism

/-!
# Maps to the sphere and the pulled back complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

* `SphereMap Y f B D`: `f : S → ℂ ∪ ∞` is, over `ℂ \ B`, a local holomorphic coordinate, with at most
  `D` sheets; `SphereMap.planeCover`.
* `PlaneModel.reg`, `PlaneModel.eventually_reg`: the model maps `Ψ_n` are local diffeomorphisms outside
  the middle parts of the necks.
* **`exists_structures`**: the structures `κ_n = (Ψ_n ∘ q)^* i` on a fixed surface, and `κ_n → κ_∞`.
* **`holMapAt_of_lift`**: maps between the surfaces over the model plane are holomorphic for `κ_n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open Complex (I)

noncomputable section

namespace GWMemoir.General

variable {m : ℕ}

/-! ## 1. Maps to the sphere -/

/-- **A map to the sphere** which over `ℂ \ B` is a local holomorphic coordinate with at most `D`
sheets; the marked and the nodal points lie over `B ∪ ∞`. -/
structure SphereMap (Y : NodalSurface m) (f : Y.S → OnePoint ℂ) (B : Set ℂ) (D : ℕ) : Prop where
  cont : Continuous f
  finite : ∀ z, (f ⁻¹' {z}).Finite
  card : ∀ z ∈ ((↑) : ℂ → OnePoint ℂ) '' Bᶜ, (f ⁻¹' {z}).ncard ≤ D
  chart : ∀ (y : Y.S) (w : ℂ), f y = w → w ∉ B → ∃ φ : OpenPartialHomeomorph Y.S ℂ,
    P1soHolChart Y φ ∧ y ∈ φ.source ∧ ∀ x ∈ φ.source, f x = φ x
  marked : ∀ i, f (Y.marked i) ∉ ((↑) : ℂ → OnePoint ℂ) '' Bᶜ
  nodes : ∀ x ∈ nodalPts Y, f x ∉ ((↑) : ℂ → OnePoint ℂ) '' Bᶜ

lemma SphereMap.planeCover {Y : NodalSurface m} {f : Y.S → OnePoint ℂ} {B : Set ℂ} {D : ℕ}
    (h : SphereMap Y f B D) : PlaneCover f B D := by
  refine ⟨h.cont, IsCoveringMapOn.of_isLocalHomeomorphOn h.cont ?_, h.finite, h.card⟩
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  rintro x ⟨w, hw, hx⟩
  obtain ⟨φ, -, hxφ, hφ⟩ := h.chart x w hx.symm hw
  refine ⟨φ.source, φ.open_source.mem_nhds hxφ, ?_⟩
  have h1 : IsOpenEmbedding (φ.source.domRestrict φ) := φ.isOpenEmbedding_restrict
  have h2 := OnePoint.isOpenEmbedding_coe.comp h1
  convert h2 using 1
  funext y
  exact hφ y.1 y.2

/-! ## 2. The model plane -/

namespace PlaneModel

variable {I : Type} {b : ℕ → I → ℂ} (M : PlaneModel b)

/-- The middle part of a neck. -/
def mid (e : Fin M.K) : Set ℂ := {z | 2 * (M.neck e).t' ≤ ‖z - (M.neck e).p‖ ∧ ‖z - (M.neck e).p‖ ≤ (M.neck e).t / 2}

/-- The complement of the middle parts of the necks. -/
def reg : Set ℂ := {z | ∀ e, z ∉ M.mid e}

/-- The compact set outside of which, in `reg`, the maps are affine. -/
def cpt : Set ℂ := {z | ‖z‖ ≤ M.R ∧ (∀ i, M.ε ≤ ‖z - M.F i‖) ∧ ∀ e, z ∉ (M.neck e).opn}

lemma isClosed_mid (e : Fin M.K) : IsClosed (M.mid e) :=
  (isClosed_le (f := fun _ => 2 * (M.neck e).t') (g := fun z : ℂ => ‖z - (M.neck e).p‖) continuous_const
    (by fun_prop)).inter (isClosed_le (f := fun z : ℂ => ‖z - (M.neck e).p‖) (g := fun _ => (M.neck e).t / 2)
      (by fun_prop) continuous_const)

lemma isOpen_opn (e : Fin M.K) : IsOpen (M.neck e).opn :=
  (isOpen_lt (f := fun _ => (M.neck e).t') (g := fun z : ℂ => ‖z - (M.neck e).p‖) continuous_const
    (by fun_prop)).inter (isOpen_lt (f := fun z : ℂ => ‖z - (M.neck e).p‖) (g := fun _ => (M.neck e).t)
      (by fun_prop) continuous_const)

lemma mid_subset_opn (e : Fin M.K) : M.mid e ⊆ (M.neck e).opn := fun z hz =>
  ⟨by have := (M.neck e).pos; linarith [hz.1], by
    have := (M.neck e).pos; have := (M.neck e).lt; linarith [hz.2]⟩

lemma isOpen_reg : IsOpen M.reg := by
  have : M.reg = ⋂ e, (M.mid e)ᶜ := by ext z; simp [reg]
  rw [this]; exact isOpen_iInter_of_finite fun e => (M.isClosed_mid e).isOpen_compl

lemma isClosed_cpt : IsClosed M.cpt := by
  have : M.cpt = {z | ‖z‖ ≤ M.R} ∩ ((⋂ i, {z | M.ε ≤ ‖z - M.F i‖}) ∩ ⋂ e, (M.neck e).opnᶜ) := by
    ext z; simp [cpt]
  rw [this]
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun e => (M.isOpen_opn e).isClosed_compl))

lemma isCompact_cpt : IsCompact M.cpt :=
  Metric.isCompact_of_isClosed_isBounded M.isClosed_cpt
    (Metric.isBounded_closedBall.subset fun _ hz => mem_closedBall_zero_iff.2 hz.1)

lemma cpt_subset_reg : M.cpt ⊆ M.reg := fun _ hz e h => hz.2.2 e (M.mid_subset_opn e h)

lemma not_mem_F_of_cpt {z : ℂ} (hz : z ∈ M.cpt) : z ∉ range M.F := by
  rintro ⟨i, rfl⟩
  have := hz.2.1 i
  rw [sub_self, norm_zero] at this
  exact absurd M.ε_pos (not_lt.2 this)

/-- Outside the compact set the maps are affine. -/
lemma affine_off {z : ℂ} (hz : z ∈ M.reg) (hz' : z ∉ M.cpt) : ∃ (a : ℕ → ℝ) (c : ℕ → ℂ),
    (∀ n, 0 < a n) ∧ ∀ᶠ w in 𝓝 z, ∀ n, M.Ψ n w = a n * w + c n := by
  have hn : ∀ p : ℂ, Continuous fun w : ℂ => ‖w - p‖ := fun p => by fun_prop
  by_cases h1 : ‖z‖ ≤ M.R
  · by_cases h2 : ∀ i, M.ε ≤ ‖z - M.F i‖
    · have h3 : ∃ e, z ∈ (M.neck e).opn := by
        by_contra h; push Not at h; exact hz' ⟨h1, h2, h⟩
      obtain ⟨e, he⟩ := h3
      have hp := (M.neck e).pos
      have hlt := (M.neck e).lt
      by_cases h4 : 2 * (M.neck e).t' ≤ ‖z - (M.neck e).p‖
      · have h5 : (M.neck e).t / 2 < ‖z - (M.neck e).p‖ := by
          by_contra h; exact hz e ⟨h4, not_lt.1 h⟩
        refine ⟨(M.neck e).a, fun n => (M.neck e).P n - (M.neck e).a n * (M.neck e).p,
          (M.neck e).a_pos, ?_⟩
        filter_upwards [(hn _).continuousAt.eventually (lt_mem_nhds h5),
          (hn _).continuousAt.eventually (gt_mem_nhds he.2)] with w hw hw' n
        have := (M.neck e).outer n (w - (M.neck e).p) hw.le (by linarith [show 0 < (M.neck e).t by linarith])
        rw [add_sub_cancel] at this
        rw [this]; ring
      · refine ⟨(M.neck e).a', fun n => (M.neck e).P n - (M.neck e).a' n * (M.neck e).p,
          (M.neck e).a'_pos, ?_⟩
        filter_upwards [(hn _).continuousAt.eventually (gt_mem_nhds (not_le.1 h4)),
          (hn _).continuousAt.eventually (lt_mem_nhds he.1)] with w hw hw' n
        have := (M.neck e).inner n (w - (M.neck e).p) (by linarith) hw.le
        rw [add_sub_cancel] at this
        rw [this]; ring
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      refine ⟨fun n => M.α n i, fun n => b n i - M.α n i * M.F i, fun n => M.α_pos n i, ?_⟩
      filter_upwards [(hn _).continuousAt.eventually (gt_mem_nhds hi)] with w hw n
      have := M.near n i (w - M.F i) hw.le
      rw [add_sub_cancel] at this
      rw [this]; ring
  · refine ⟨M.A, M.B, M.A_pos, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.1 h1))] with w hw n
    rw [M.far n w hw.le, add_comm]

lemma planeConv_reg {z : ℂ} (hz : z ∈ M.reg) : PlaneConv (fun n => M.Ψ n) z := by
  by_cases h : z ∈ M.cpt
  · exact M.conv z h.2.2
  · obtain ⟨a, c, ha, h1⟩ := M.affine_off hz h
    refine ⟨fun n => (a n)⁻¹, fun n => -((a n)⁻¹ * c n), fun n => inv_pos.2 (ha n), ?_⟩
    refine (PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_id)).congr ?_ EventuallyEq.rfl
    filter_upwards [eventually_snd (l := atTop) h1] with p hp
    have : (a p.1 : ℂ) ≠ 0 := by exact_mod_cast (ha p.1).ne'
    rw [hp]; push_cast; field_simp; simp

lemma reg_off {z : ℂ} (hz : z ∈ M.reg) (hz' : z ∉ M.cpt) (n : ℕ) :
    PlaneReg (M.Ψ n) z ∧ pullI (M.Ψ n) z = nodeBel_Jc := by
  obtain ⟨a, c, ha, h1⟩ := M.affine_off hz hz'
  exact planeReg_of_affine (ha n).ne' (h1.mono fun w hw => hw n)

/-- **For large `n` the maps are local diffeomorphisms outside the middle parts of the necks.** -/
theorem eventually_reg : ∀ᶠ n in atTop, ∀ z ∈ M.reg, PlaneReg (M.Ψ n) z := by
  have h1 : {p : ℕ × ℂ | PlaneReg (M.Ψ p.1) p.2} ∈ (atTop : Filter ℕ) ×ˢ 𝓝ˢ M.cpt :=
    M.isCompact_cpt.mem_prod_nhdsSet_of_forall fun z hz => (M.conv z hz.2.2).eventually_reg
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h1
  filter_upwards [hs] with n hn z hz
  by_cases h : z ∈ M.cpt
  · exact hst (mk_mem_prod hn (subset_of_mem_nhdsSet ht h))
  · exact (M.reg_off hz h n).1

end PlaneModel

/-! ## 3. The structures -/

/-- The finite value. -/
def finVal (z : OnePoint ℂ) : ℂ := Option.elim (show Option ℂ from z) 0 id

@[simp] lemma finVal_coe (w : ℂ) : finVal (w : OnePoint ℂ) = w := rfl

/-- The map to the model plane. -/
def toModel (Ψ : ℂ ≃ₜ ℂ) {V : Type} (f : V → OnePoint ℂ) : V → OnePoint ℂ := Ψ.onePointCongr.symm ∘ f

lemma toModel_eq_coe {Ψ : ℂ ≃ₜ ℂ} {V : Type} {f : V → OnePoint ℂ} {y : V} {z : ℂ} :
    toModel Ψ f y = z ↔ f y = (Ψ z : ℂ) := by
  change Ψ.onePointCongr.toEquiv.symm (f y) = z ↔ _
  rw [Equiv.symm_apply_eq]; rfl

lemma toModel_eq_infty {Ψ : ℂ ≃ₜ ℂ} {V : Type} {f : V → OnePoint ℂ} {y : V} :
    toModel Ψ f y = OnePoint.infty ↔ f y = OnePoint.infty := by
  change Ψ.onePointCongr.toEquiv.symm (f y) = OnePoint.infty ↔ _
  rw [Equiv.symm_apply_eq]; rfl

section Structures

variable {I : Type} [Finite I] {b : ℕ → I → ℂ} (M : PlaneModel b) {D : ℕ}

lemma SphereMap.planeCover_model {Y : NodalSurface m} {f : Y.S → OnePoint ℂ} {n : ℕ}
    (h : SphereMap Y f (range (b n)) D) : PlaneCover (toModel (M.Ψ n) f) (range M.F) D :=
  h.planeCover.comp_homeomorph (M.Ψ n) (by
    rw [← range_comp]; exact congrArg range (funext fun i => M.map_F n i))

/-- The part of the surface over the regular part of the model plane. -/
def PlaneModel.over {V : Type} (q : V → OnePoint ℂ) : Set V := {y | ∃ z ∈ M.reg, z ∉ range M.F ∧ q y = z}

/-- The part of the surface over the compact set. -/
def PlaneModel.overCpt {V : Type} (q : V → OnePoint ℂ) : Set V := {y | ∃ z ∈ M.cpt, q y = z}

lemma PlaneModel.overCpt_subset {V : Type} (q : V → OnePoint ℂ) : M.overCpt q ⊆ M.over q := by
  rintro y ⟨z, hz, hy⟩; exact ⟨z, M.cpt_subset_reg hz, M.not_mem_F_of_cpt hz, hy⟩

lemma PlaneModel.isOpen_over {V : Type} [TopologicalSpace V] {q : V → OnePoint ℂ} (hq : Continuous q) :
    IsOpen (M.over q) := by
  have : M.over q = q ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' (M.reg ∩ (range M.F)ᶜ)) := by
    ext y
    constructor
    · rintro ⟨z, h1, h2, h3⟩; exact ⟨z, ⟨h1, h2⟩, h3.symm⟩
    · rintro ⟨z, ⟨h1, h2⟩, h3⟩; exact ⟨z, h1, h2, h3.symm⟩
  rw [this]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _
    (M.isOpen_reg.inter (finite_range M.F).isClosed.isOpen_compl)).preimage hq

lemma PlaneModel.isClosed_overCpt {V : Type} [TopologicalSpace V] {q : V → OnePoint ℂ} (hq : Continuous q) :
    IsClosed (M.overCpt q) := by
  have : M.overCpt q = q ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' M.cpt) := by
    ext y
    constructor
    · rintro ⟨z, h1, h3⟩; exact ⟨z, h1, h3.symm⟩
    · rintro ⟨z, h1, h3⟩; exact ⟨z, h1, h3.symm⟩
  rw [this]
  exact ((M.isCompact_cpt.image OnePoint.continuous_coe).isClosed).preimage hq

variable {M} {Y : NodalSurface m} {f : Y.S → OnePoint ℂ} {o : ℕ}

/-- Near a point over the regular part, the map to the model plane is a smooth chart. -/
lemma exists_readsAs (hf : SphereMap Y f (range (b o)) D) (hΨ : ∀ z ∈ M.reg, PlaneReg (M.Ψ o) z) {y : Y.S}
    (hy : y ∈ M.over (toModel (M.Ψ o) f)) :
    ∃ φ, ReadsAs (fun y => finVal (toModel (M.Ψ o) f y)) φ y ∧
      readE φ Y.j.J (φ y) = pullI (M.Ψ o) (finVal (toModel (M.Ψ o) f y)) ∧
      ∀ x ∈ φ.source, toModel (M.Ψ o) f x = φ x := by
  obtain ⟨z, hz, hzF, hyz⟩ := hy
  have h1 := toModel_eq_coe.1 hyz
  have h2 : M.Ψ o z ∉ range (b o) := by
    rintro ⟨i, hi⟩
    exact hzF ⟨i, (M.Ψ o).injective (by rw [M.map_F, hi])⟩
  obtain ⟨φ₀, hφ₀, hyφ, h3⟩ := hf.chart y _ h1 h2
  have hφ₀' : HolChart Y.j φ₀ := ⟨hφ₀.smooth, hφ₀.smooth_symm, hφ₀.holo⟩
  have h4 : φ₀ y = M.Ψ o z := OnePoint.coe_injective ((h3 y hyφ).symm.trans h1)
  have hm : y ∈ (φ₀.trans (planeChart (M.Ψ o) M.isOpen_reg).symm).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hyφ, (mem_planeChart_target M.isOpen_reg).2 ?_⟩
    rw [h4, Homeomorph.symm_apply_apply]; exact hz
  have h5 : ∀ x ∈ (φ₀.trans (planeChart (M.Ψ o) M.isOpen_reg).symm).source,
      toModel (M.Ψ o) f x = ((φ₀.trans (planeChart (M.Ψ o) M.isOpen_reg).symm) x : ℂ) := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    rw [toModel_eq_coe, h3 x hx.1]
    exact congrArg _ ((M.Ψ o).apply_symm_apply _).symm
  refine ⟨_, ⟨hφ₀'.smoothChart.trans_plane_symm M.isOpen_reg hΨ, hm, fun x hx => ?_⟩, ?_, h5⟩
  · change finVal (toModel (M.Ψ o) f x) = _
    rw [h5 x hx]; rfl
  · rw [h5 y hm]
    exact hφ₀'.readE_trans_plane_symm M.isOpen_reg hΨ hm

/-- **The structures** `κ_n = (Ψ_n ∘ q)^* i` and their limit `q^* i`, equal to the given structure
outside a compact set over the regular part. -/
theorem exists_structures (hf : SphereMap Y f (range (b o)) D)
    (hΨ : ∀ n, ∀ z ∈ M.reg, PlaneReg (M.Ψ n) z) :
    ∃ (κ : ℕ → AlmostComplexStructure E2 Y.S) (κ' : AlmostComplexStructure E2 Y.S),
      (∀ n, ∀ y ∈ M.over (toModel (M.Ψ o) f), ∀ φ,
        ReadsAs (fun y => finVal (toModel (M.Ψ o) f y)) φ y →
          readE φ (κ n).J (φ y) = pullI (M.Ψ n) (finVal (toModel (M.Ψ o) f y))) ∧
      (∀ n, ∀ y ∉ M.overCpt (toModel (M.Ψ o) f), (κ n).J y = Y.j.J y) ∧
      (∀ y ∉ M.overCpt (toModel (M.Ψ o) f), κ'.J y = Y.j.J y) ∧ Tendsto κ atTop (𝓝 κ') := by
  set q := toModel (M.Ψ o) f with hq
  have hqc : Continuous q := (hf.planeCover_model M).cont
  have hO := M.isOpen_over hqc
  have hA := M.isClosed_overCpt hqc
  have hAO := M.overCpt_subset q
  have hch : ∀ y ∈ M.over q, ∃ φ, ReadsAs (fun y => finVal (q y)) φ y := fun y hy => by
    obtain ⟨φ, h, -⟩ := exists_readsAs hf (hΨ o) hy; exact ⟨φ, h⟩
  have hval : ∀ y ∈ M.over q, finVal (q y) ∈ M.reg := by
    rintro y ⟨z, hz, -, h⟩; rw [h]; exact hz
  have hoff : ∀ y ∈ M.over q, y ∉ M.overCpt q → ∀ n, pullI (M.Ψ n) (finVal (q y)) = nodeBel_Jc := by
    rintro y ⟨z, hz, -, h⟩ hy n
    rw [h]
    exact (M.reg_off hz (fun hc => hy ⟨z, hc, h⟩) n).2
  have hj : ∀ y ∈ M.over q, y ∉ M.overCpt q → ∀ φ, ReadsAs (fun y => finVal (q y)) φ y →
      readE φ Y.j.J (φ y) = nodeBel_Jc := by
    intro y hy hy' φ hφ
    obtain ⟨ψ, h1, h2, -⟩ := exists_readsAs hf (hΨ o) hy
    rw [hφ.readE_eq h1, h2]; exact hoff y hy hy' o
  have h1 : ∀ n, ∃ κ : AlmostComplexStructure E2 Y.S, (∀ y ∈ M.over q, ∀ φ,
      ReadsAs (fun y => finVal (q y)) φ y → readE φ κ.J (φ y) = pullI (M.Ψ n) (finVal (q y))) ∧
      ∀ y ∉ M.overCpt q, κ.J y = Y.j.J y := fun n =>
    exists_pullStructure Y.j hO hA hAO hch (fun y hy => (hΨ n _ (hval y hy)).contDiffAt_pullI)
      (fun y hy v => (hΨ n _ (hval y hy)).pullI_sq v)
      fun y hy hy' φ hφ => (hj y hy hy' φ hφ).trans (hoff y hy hy' n).symm
  obtain ⟨κ', h2, h3⟩ := exists_pullStructure Y.j hO hA hAO hch (L := fun _ => nodeBel_Jc)
    (fun y hy => contDiffAt_const) (fun y hy v => nodeBel_Jc_sq v) hj
  choose κ hκ hκ' using h1
  refine ⟨κ, κ', hκ, hκ', h3, tendsto_pullStructure (L' := fun _ => nodeBel_Jc) hO hA hAO hch hκ h2
    (fun n y hy => (hκ' n y hy).trans (h3 y hy).symm) fun y hy => ?_⟩
  exact (M.planeConv_reg (hval y hy)).pullI

/-- **A continuous map over the model plane is holomorphic for the pulled back structure.** -/
theorem holMapAt_of_lift (hf : SphereMap Y f (range (b o)) D)
    (hΨ : ∀ n, ∀ z ∈ M.reg, PlaneReg (M.Ψ n) z) {n : ℕ} {κ : AlmostComplexStructure E2 Y.S}
    (hκ : ∀ y ∈ M.over (toModel (M.Ψ o) f), ∀ φ, ReadsAs (fun y => finVal (toModel (M.Ψ o) f y)) φ y →
      readE φ κ.J (φ y) = pullI (M.Ψ n) (finVal (toModel (M.Ψ o) f y)))
    {Z : NodalSurface m} {g : Z.S → OnePoint ℂ} (hg : SphereMap Z g (range (b n)) D) {h : Y.S → Z.S}
    {y : Y.S} (hy : y ∈ M.over (toModel (M.Ψ o) f)) (hc : ContinuousAt h y)
    (hh : ∀ᶠ x in 𝓝 y, toModel (M.Ψ n) g (h x) = toModel (M.Ψ o) f x) :
    HolMapAt (withJ Y κ) Z h y := by
  have hqc : Continuous (toModel (M.Ψ o) f) := (hf.planeCover_model M).cont
  obtain ⟨φ₀, hφ₀, -, h5⟩ := exists_readsAs hf (hΨ o) hy
  have hO := M.isOpen_over hqc
  -- restrict the chart to the part over the regular set
  set φ := φ₀.restrOpen _ hO with hφdef
  have hs : ∀ x, x ∈ φ.source ↔ x ∈ φ₀.source ∧ x ∈ M.over (toModel (M.Ψ o) f) := fun x => by
    rw [hφdef, OpenPartialHomeomorph.restrOpen_source]; rfl
  have hφ : SmoothChart φ := ⟨fun x hx => hφ₀.smooth.smooth x ((hs x).1 hx).1, fun z hz =>
    hφ₀.smooth.smooth_symm z (by
      have h1 := φ.map_target hz
      have h2 := φ₀.map_source ((hs _).1 h1).1
      have h3 : φ₀ (φ.symm z) = z := φ.right_inv hz
      rwa [h3] at h2)⟩
  have h6 : ∀ x ∈ φ.source, toModel (M.Ψ o) f x = φ x := fun x hx => h5 x ((hs x).1 hx).1
  have hR : ∀ x ∈ φ.source, ReadsAs (fun y => finVal (toModel (M.Ψ o) f y)) φ x := fun x hx =>
    ⟨hφ, hx, fun x' hx' => by change finVal (toModel (M.Ψ o) f x') = _; rw [h6 x' hx']; rfl⟩
  have hyφ : y ∈ φ.source := (hs y).2 ⟨hφ₀.mem, hy⟩
  have hreg : φ y ∈ M.reg := by
    obtain ⟨z, hz, -, h7⟩ := hy
    rwa [OnePoint.coe_injective ((h6 y hyφ).symm.trans h7)]
  have hψ : HolChart κ (φ.trans (planeChart (M.Ψ n) M.isOpen_reg)) :=
    holChart_trans_plane M.isOpen_reg hφ (hΨ n) fun x hx _ => by
      rw [hκ x ((hs x).1 hx).2 φ (hR x hx), h6 x hx]; rfl
  set ψ := φ.trans (planeChart (M.Ψ n) M.isOpen_reg) with hψdef
  have hyψ : y ∈ ψ.source := by
    rw [hψdef, OpenPartialHomeomorph.trans_source]
    exact ⟨hyφ, (mem_planeChart_source M.isOpen_reg).2 hreg⟩
  -- the coordinate of the target
  have h7 : g (h y) = (ψ y : ℂ) := by
    have h8 := hh.self_of_nhds
    rw [h6 y hyφ] at h8
    exact toModel_eq_coe.1 h8
  have h9 : ψ y ∉ range (b n) := by
    rintro ⟨i, hi⟩
    obtain ⟨z, hz, hzF, h10⟩ := hy
    have h11 : φ y = z := OnePoint.coe_injective ((h6 y hyφ).symm.trans h10)
    refine hzF ⟨i, (M.Ψ n).injective ?_⟩
    rw [M.map_F, hi, ← h11]; rfl
  obtain ⟨χ, hχ, hyχ, h12⟩ := hg.chart (h y) _ h7 h9
  have hψ' : P1soHolChart (withJ Y κ) ψ := hψ.toP1so (X := Y)
  have hsc : ContinuousAt ψ.symm (ψ y) := ψ.continuousAt_symm (ψ.map_source hyψ)
  have hsi : ψ.symm (ψ y) = y := ψ.left_inv hyψ
  refine ⟨ψ, hψ', hyψ, ContinuousAt.comp (g := h) (by rwa [hsi]) hsc, χ, hχ, by
    change h (ψ.symm (ψ y)) ∈ χ.source; rwa [hsi], ?_⟩
  refine analyticAt_id.congr ?_
  have h13 : Tendsto ψ.symm (𝓝 (ψ y)) (𝓝 y) := by have := hsc.tendsto; rwa [hsi] at this
  filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hyψ), h13.eventually hh,
    h13.eventually (hc.eventually (χ.open_source.mem_nhds hyχ))] with w hw hw1 hw2
  have hws : ψ.symm w ∈ φ.source := by
    have := ψ.map_target hw
    rw [hψdef, OpenPartialHomeomorph.trans_source] at this; exact this.1
  rw [h6 _ hws, toModel_eq_coe, h12 _ hw2] at hw1
  exact ((OnePoint.coe_injective hw1).trans (ψ.right_inv hw)).symm

end Structures

end GWMemoir.General
