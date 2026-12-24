import GWMemoir.General.DomainFamilyHolderSpace
import GWMemoir.General.DeformationFinite
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Cauchy–Riemann operator between Hölder spaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the linearized equation.

For a closed surface with a complex structure `k` and a finite set `Z` let `𝒜` be an atlas of holomorphic
discs.  The vector fields of class `C^{1,1/2}` which vanish on `Z` and the antilinear fields of class
`C^{0,1/2}` are realized as closed subspaces of products of Hölder spaces of the closed disc: the closures of
the readings of the smooth ones.

## Main results

* `DiscAtlas.jet`, `DiscAtlas.formRead`: the readings of `(V, DV)` and of `A` in the discs of the atlas.
* `DiscAtlas.FieldSpace`, `DiscAtlas.FormSpace`: the Banach spaces.
* `dbarSum`: `(V, e) ↦ ∂̄V + s(e)`, a linear bijection if `s : E → Ω^{0,1}` represents `H¹`.
* **`DiscAtlas.linearCR`**: its extension to an isomorphism `FieldSpace × E ≃ FormSpace`; `linearCR_jet`,
  and `linearCR_read`, its formula in the discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S} {Z : Set X.S}

/-! ## 1. The operator on smooth fields -/

variable (Z) in
/-- `Γ₀(Z)` as a real vector space. -/
def gammaSub : Submodule ℝ (X.S → E2) where
  carrier := Gamma0 Z
  zero_mem' := ⟨smoothVectorField_zero, fun _ _ => rfl⟩
  add_mem' {V W} hV hW := ⟨hV.1.add hW.1, fun x hx => by
    change V x + W x = 0
    rw [hV.2 x hx, hW.2 x hx, add_zero]⟩
  smul_mem' r V hV := ⟨hV.1.smul r, fun x hx => by
    change r • V x = 0
    rw [hV.2 x hx, smul_zero]⟩

/-- `∂̄V` as an element of `Ω^{0,1}`. -/
def dbarForm (k : AlmostComplexStructure E2 X.S) (V : gammaSub Z) : Omega01 k :=
  (exists_isDbar k V.2.1).choose

lemma dbarForm_spec (V : gammaSub Z) : IsDbar k V.1 (dbarForm k V).val :=
  (exists_isDbar k V.2.1).choose_spec

lemma dbarForm_eq (V : gammaSub Z) {A : Omega01 k} (h : IsDbar k V.1 A.val) : dbarForm k V = A :=
  Subtype.ext ((dbarForm_spec V).unique h)

lemma real_smul_omega (r : ℝ) (A : Omega01 k) : r • A = (r : ℂ) • A := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(V, e) ↦ ∂̄V + s(e)`. -/
def dbarSum (Z : Set X.S) (s : E →ₗ[ℝ] Omega01 k) : gammaSub Z × E →ₗ[ℝ] Omega01 k where
  toFun p := dbarForm k p.1 + s p.2
  map_add' p q := by
    rw [show dbarForm k (p + q).1 = dbarForm k p.1 + dbarForm k q.1 from
      dbarForm_eq _ ((dbarForm_spec p.1).add p.1.2.1 q.1.2.1 (dbarForm_spec q.1)), Prod.snd_add, map_add]
    abel
  map_smul' r p := by
    rw [show dbarForm k (r • p).1 = r • dbarForm k p.1 from
      dbarForm_eq _ (isDbar_real_smul p.1.2.1 (dbarForm_spec p.1) r), Prod.smul_snd, map_smul,
      RingHom.id_apply, smul_add]

/-- `s : E → Ω^{0,1}` **represents `H¹`**, and `∂̄` is injective on `Γ₀`. -/
structure Represents (Z : Set X.S) (s : E →ₗ[ℝ] Omega01 k) : Prop where
  ker : ∀ V ∈ Gamma0 Z, IsDbar k V (0 : Omega01 k).val → V = 0
  inj : ∀ e, s e ∈ imDbar k Z → e = 0
  surj : ∀ A : Omega01 k, ∃ e, A - s e ∈ imDbar k Z

theorem Represents.bijective {s : E →ₗ[ℝ] Omega01 k} (h : Represents Z s) :
    Bijective (dbarSum Z s) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨V, e⟩ hp => ?_, fun A => ?_⟩
  · have h1 : dbarForm k V + s e = 0 := hp
    have he : e = 0 := h.inj e (by
      rw [eq_neg_of_add_eq_zero_right h1]
      exact (imDbar k Z).neg_mem ⟨V.1, V.2, dbarForm_spec V⟩)
    subst he
    rw [map_zero, add_zero] at h1
    have h2 := dbarForm_spec (k := k) V
    rw [h1] at h2
    exact Prod.ext (Subtype.ext (h.ker V.1 V.2 h2)) rfl
  · obtain ⟨e, V, hV, hd⟩ := h.surj A
    refine ⟨(⟨V, hV⟩, e), ?_⟩
    change dbarForm k ⟨V, hV⟩ + s e = A
    rw [dbarForm_eq ⟨V, hV⟩ hd, sub_add_cancel]

/-! ## 2. The Banach spaces -/

namespace DiscAtlas

variable (𝒜 : DiscAtlas k Z)

lemma closedBall_subset_target (i : 𝒜.ι) : closedBall (0 : ℂ) 1 ⊆ (𝒜.ψ i).target :=
  (closedBall_subset_closedBall one_le_two).trans (𝒜.target i)

lemma readV_differentiableAt {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) {z : ℂ}
    (hz : z ∈ Disc) : DifferentiableAt ℝ (readV (𝒜.ψ i) V) z :=
  ((hV.contDiffOn (𝒜.smooth i)).contDiffAt
    ((𝒜.ψ i).open_target.mem_nhds (𝒜.closedBall_subset_target i hz))).differentiableAt (by simp)

lemma exists_holOn_readV {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) :
    ∃ b, HolOn Disc (readV (𝒜.ψ i) V) b := by
  obtain ⟨b, -, h⟩ := exists_holOn_of_contDiffOn (𝒜.ψ i).open_target one_le_two
    (𝒜.closedBall_subset_target i) (hV.contDiffOn (𝒜.smooth i))
  exact ⟨b, h⟩

lemma exists_holOn_fderiv {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) :
    ∃ b, HolOn Disc (fderiv ℝ (readV (𝒜.ψ i) V)) b := by
  obtain ⟨b, -, h⟩ := exists_holOn_of_contDiffOn (𝒜.ψ i).open_target one_le_two
    (𝒜.closedBall_subset_target i)
    ((hV.contDiffOn (𝒜.smooth i)).fderiv_of_isOpen (m := ∞) (𝒜.ψ i).open_target (by simp))
  exact ⟨b, h⟩

lemma exists_holOn_readE {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) (i : 𝒜.ι) :
    ∃ b, HolOn Disc (readE (𝒜.ψ i) A) b := by
  obtain ⟨b, -, h⟩ := 𝒜.exists_holE hA
  exact ⟨b, h i⟩

/-- The space of the tuples `(V_i, DV_i)`. -/
abbrev JetAmb : Type := 𝒜.ι → HolderSpace ℂ × HolderSpace (ℂ →L[ℝ] ℂ)

/-- The space of the tuples `A_i`. -/
abbrev FormAmb : Type := 𝒜.ι → HolderSpace (ℂ →L[ℝ] ℂ)

/-- The reading of a smooth vector field. -/
def jetV {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) : HolderSpace ℂ :=
  HolderSpace.mk _ (𝒜.exists_holOn_readV hV i)

/-- The reading of the derivative of a smooth vector field. -/
def jetD {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) : HolderSpace (ℂ →L[ℝ] ℂ) :=
  HolderSpace.mk _ (𝒜.exists_holOn_fderiv hV i)

lemma jetV_fn {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝒜.jetV hV i).fn z = readV (𝒜.ψ i) V z := HolderSpace.fn_mk (𝒜.exists_holOn_readV hV i) hz

lemma jetD_fn {V : X.S → E2} (hV : SmoothVectorField V) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝒜.jetD hV i).fn z = fderiv ℝ (readV (𝒜.ψ i) V) z :=
  HolderSpace.fn_mk (𝒜.exists_holOn_fderiv hV i) hz

/-- **The readings of `V` and of its derivative.** -/
def jet : gammaSub Z →ₗ[ℝ] 𝒜.JetAmb where
  toFun V i := (𝒜.jetV V.2.1 i, 𝒜.jetD V.2.1 i)
  map_add' V W := funext fun i => Prod.ext
    (HolderSpace.ext fun z hz => by
      change (𝒜.jetV (V + W).2.1 i).fn z = (𝒜.jetV V.2.1 i + 𝒜.jetV W.2.1 i).fn z
      rw [HolderSpace.fn_add, jetV_fn _ _ _ hz, jetV_fn _ _ _ hz, jetV_fn _ _ _ hz]
      exact map_add _ _ _)
    (HolderSpace.ext fun z hz => by
      change (𝒜.jetD (V + W).2.1 i).fn z = (𝒜.jetD V.2.1 i + 𝒜.jetD W.2.1 i).fn z
      rw [HolderSpace.fn_add, jetD_fn _ _ _ hz, jetD_fn _ _ _ hz, jetD_fn _ _ _ hz,
        ← fderiv_add (𝒜.readV_differentiableAt V.2.1 i hz) (𝒜.readV_differentiableAt W.2.1 i hz)]
      congr 1
      exact funext fun z => map_add _ _ _)
  map_smul' r V := funext fun i => Prod.ext
    (HolderSpace.ext fun z hz => by
      change (𝒜.jetV (r • V).2.1 i).fn z = (r • 𝒜.jetV V.2.1 i).fn z
      rw [HolderSpace.fn_smul, jetV_fn _ _ _ hz, jetV_fn _ _ _ hz]
      exact (dc (𝒜.ψ i) ((𝒜.ψ i).symm z)).map_smul r _)
    (HolderSpace.ext fun z hz => by
      change (𝒜.jetD (r • V).2.1 i).fn z = (r • 𝒜.jetD V.2.1 i).fn z
      rw [HolderSpace.fn_smul, jetD_fn _ _ _ hz, jetD_fn _ _ _ hz,
        ← fderiv_const_smul (𝒜.readV_differentiableAt V.2.1 i hz)]
      congr 1
      exact funext fun z => (dc (𝒜.ψ i) ((𝒜.ψ i).symm z)).map_smul r _)

lemma jet_fst (V : gammaSub Z) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝒜.jet V i).1.fn z = readV (𝒜.ψ i) V.1 z := 𝒜.jetV_fn V.2.1 i hz

lemma jet_snd (V : gammaSub Z) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝒜.jet V i).2.fn z = fderiv ℝ (readV (𝒜.ψ i) V.1) z := 𝒜.jetD_fn V.2.1 i hz

/-- The readings of a smooth field of endomorphisms. -/
def fieldRead {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) : 𝒜.FormAmb := fun i =>
  HolderSpace.mk _ (𝒜.exists_holOn_readE hA i)

lemma fieldRead_fn {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝒜.fieldRead hA i).fn z = readE (𝒜.ψ i) A z :=
  HolderSpace.fn_mk (𝒜.exists_holOn_readE hA i) hz

lemma norm_fieldRead_le {A : X.S → E2 →L[ℝ] E2} (hA : SmoothField A) {b : ℝ} (hb : 0 ≤ b) :
    ‖𝒜.fieldRead hA‖ ≤ b ↔ 𝒜.HolE A b := by
  rw [pi_norm_le_iff_of_nonneg hb]
  refine forall_congr' fun i => ?_
  rw [HolderSpace.norm_le_iff _ hb]
  exact ⟨fun h => h.congr fun z hz => (𝒜.fieldRead_fn hA i hz).symm,
    fun h => h.congr fun z hz => 𝒜.fieldRead_fn hA i hz⟩

/-- **The readings of an antilinear field.** -/
def formRead : Omega01 k →ₗ[ℝ] 𝒜.FormAmb where
  toFun A := 𝒜.fieldRead A.smooth
  map_add' A B := funext fun i => HolderSpace.ext fun z hz => by
    change (𝒜.fieldRead (A + B).smooth i).fn z = (𝒜.fieldRead A.smooth i + 𝒜.fieldRead B.smooth i).fn z
    rw [HolderSpace.fn_add, 𝒜.fieldRead_fn _ i hz, 𝒜.fieldRead_fn _ i hz, 𝒜.fieldRead_fn _ i hz,
      readE_add]
  map_smul' r A := funext fun i => HolderSpace.ext fun z hz => by
    change (𝒜.fieldRead (r • A).smooth i).fn z = (r • 𝒜.fieldRead A.smooth i).fn z
    rw [HolderSpace.fn_smul, 𝒜.fieldRead_fn _ i hz, 𝒜.fieldRead_fn _ i hz]
    refine ContinuousLinearMap.ext fun w => ?_
    set x := (𝒜.ψ i).symm z
    change dc (𝒜.ψ i) x ((r • A).val x (dci (𝒜.ψ i) x w)) =
      r • dc (𝒜.ψ i) x (A.val x (dci (𝒜.ψ i) x w))
    rw [real_smul_omega, Omega01.smul_apply]
    simp

lemma formRead_fn (A : Omega01 k) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝒜.formRead A i).fn z = readE (𝒜.ψ i) A.val z := 𝒜.fieldRead_fn A.smooth i hz

/-- **The vector fields of class `C^{1,1/2}` which vanish on `Z`.** -/
def FieldSpace : Submodule ℝ 𝒜.JetAmb := (LinearMap.range 𝒜.jet).topologicalClosure

/-- **The antilinear fields of class `C^{0,1/2}`.** -/
def FormSpace : Submodule ℝ 𝒜.FormAmb := (LinearMap.range 𝒜.formRead).topologicalClosure

instance : CompleteSpace 𝒜.FieldSpace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance : CompleteSpace 𝒜.FormSpace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A smooth field as an element of the space. -/
def toField : gammaSub Z →ₗ[ℝ] 𝒜.FieldSpace :=
  𝒜.jet.codRestrict _ fun V => Submodule.le_topologicalClosure _ ⟨V, rfl⟩

/-- A smooth form as an element of the space. -/
def toForm : Omega01 k →ₗ[ℝ] 𝒜.FormSpace :=
  𝒜.formRead.codRestrict _ fun V => Submodule.le_topologicalClosure _ ⟨V, rfl⟩

lemma denseRange_codRestrict {A U : Type*} [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup U]
    [NormedSpace ℝ U] (f : A →ₗ[ℝ] U) :
    DenseRange (f.codRestrict (LinearMap.range f).topologicalClosure
      fun V => Submodule.le_topologicalClosure _ ⟨V, rfl⟩) := by
  intro x
  rw [closure_subtype]
  have h : ((↑) '' range (f.codRestrict (LinearMap.range f).topologicalClosure
      fun V => Submodule.le_topologicalClosure _ ⟨V, rfl⟩) : Set U) = LinearMap.range f := by
    ext y
    constructor
    · rintro ⟨-, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩
  rw [h]
  exact x.2

lemma denseRange_toField : DenseRange 𝒜.toField := denseRange_codRestrict 𝒜.jet

lemma denseRange_toForm : DenseRange 𝒜.toForm := denseRange_codRestrict 𝒜.formRead

/-- The product `(V, e)`. -/
def toFieldSum (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    gammaSub Z × E →ₗ[ℝ] 𝒜.FieldSpace × E := 𝒜.toField.prodMap LinearMap.id

lemma denseRange_toFieldSum : DenseRange (𝒜.toFieldSum E) :=
  𝒜.denseRange_toField.prodMap denseRange_id

/-! ## 3. The operator in the discs -/

/-- `D ↦ ½ (D + i D i)`, the antilinear part. -/
def antiPart : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (ContinuousLinearMap.mul ℝ ℂ I)).comp
      ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (ContinuousLinearMap.mul ℝ ℂ I)))

lemma antiPart_apply (D : ℂ →L[ℝ] ℂ) (w : ℂ) :
    antiPart D w = (2⁻¹ : ℝ) • (D w + I * D (I * w)) := rfl

/-- **`∂̄V` in a disc of the atlas** is the antilinear part of the derivative. -/
lemma readE_dbarForm (V : gammaSub Z) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    readE (𝒜.ψ i) (dbarForm k V).val z = antiPart (fderiv ℝ (readV (𝒜.ψ i) V.1) z) := by
  have ht := 𝒜.closedBall_subset_target i hz
  have hx := (𝒜.ψ i).map_target ht
  have h1 := (isDbar_iff_coeff V.2.1 _).1 (dbarForm_spec (k := k) V) _ (𝒜.hol i) _ hx
  rw [(𝒜.ψ i).right_inv ht] at h1
  refine ContinuousLinearMap.ext fun w => ?_
  rw [readE_antilinear (𝒜.hol i) _ ht, ← h1]
  set D := fderiv ℝ (readV (𝒜.ψ i) V.1) z with hD
  have h2 := antilinear_apply (L := antiPart D) (fun w => by
    rw [antiPart_apply, antiPart_apply, ← mul_assoc, I_mul_I, neg_one_mul, map_neg, real_smul,
      real_smul]
    linear_combination ((2⁻¹ : ℝ) : ℂ) * D (I * w) * I_mul_I) w
  rw [h2, antiPart_apply, mul_one]
  congr 1
  rw [GWMemoir.dbar, nodeKS_J_apply, one_div]

/-- The operator `(V, e) ↦ ∂̄V + s(e)` on the tuples. -/
def crAmb [FiniteDimensional ℝ E] (s : E →ₗ[ℝ] Omega01 k) : 𝒜.JetAmb × E →L[ℝ] 𝒜.FormAmb :=
  (ContinuousLinearMap.pi fun i => (HolderSpace.map antiPart).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj i))).comp
      (ContinuousLinearMap.fst ℝ _ _) +
  (LinearMap.toContinuousLinearMap (𝒜.formRead.comp s)).comp (ContinuousLinearMap.snd ℝ _ _)

lemma crAmb_jet [FiniteDimensional ℝ E] (s : E →ₗ[ℝ] Omega01 k) (V : gammaSub Z) (e : E) :
    𝒜.crAmb s (𝒜.jet V, e) = 𝒜.formRead (dbarSum Z s (V, e)) := by
  change _ = 𝒜.formRead (dbarForm k V + s e)
  rw [map_add]
  refine congrArg (· + 𝒜.formRead (s e)) (funext fun i => HolderSpace.ext fun z hz => ?_)
  change (HolderSpace.map antiPart (𝒜.jet V i).2).fn z = _
  rw [HolderSpace.map_fn _ _ hz, 𝒜.jet_snd V i hz, 𝒜.formRead_fn _ i hz, 𝒜.readE_dbarForm V i hz]

/-! ## 4. The isomorphism -/

/-- **The estimate** for the inverse. -/
theorem exists_inverse_bound [Nonempty X.S] [FiniteDimensional ℝ E] {s : E →ₗ[ℝ] Omega01 k}
    (h : Represents Z s) : ∃ C, 0 ≤ C ∧ ∀ (V : gammaSub Z) (e : E),
      ‖(𝒜.jet V, e)‖ ≤ C * ‖𝒜.formRead (dbarSum Z s (V, e))‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := 𝒜.exists_apriori h.ker s.toAddMonoidHom (fun r e => s.map_smul r e) h.inj
  obtain ⟨C₂, hC₂, h2⟩ := 𝒜.exists_regularity
  set K := ‖LinearMap.toContinuousLinearMap (𝒜.formRead.comp s)‖ with hK
  refine ⟨C₁ + C₂ * (1 + K * C₁ + C₁), by positivity, fun V e => ?_⟩
  set b := ‖𝒜.formRead (dbarSum Z s (V, e))‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  have h3 : 𝒜.HolE (dbarForm k V + s e).val b :=
    (𝒜.norm_fieldRead_le (dbarForm k V + s e).smooth hb0).1 le_rfl
  obtain ⟨h4, h5⟩ := h1 V.1 V.2 _ (dbarForm_spec V) e b hb0 h3.bddE
  have h6 : ‖𝒜.formRead (s e)‖ ≤ K * (C₁ * b) :=
    ((LinearMap.toContinuousLinearMap (𝒜.formRead.comp s)).le_opNorm e).trans
      (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
  have h7 : ‖𝒜.formRead (dbarForm k V)‖ ≤ (1 + K * C₁ + C₁) * b := by
    have e1 : 𝒜.formRead (dbarForm k V) = 𝒜.formRead (dbarSum Z s (V, e)) - 𝒜.formRead (s e) := by
      rw [← map_sub]; congr 1; exact (add_sub_cancel_right _ _).symm
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl h6).trans ?_)
    have : 0 ≤ C₁ * b := by positivity
    linarith
  have hK0 : 0 ≤ K := norm_nonneg _
  have h8 := h2 V.1 (dbarForm k V) ((1 + K * C₁ + C₁) * b) V.2.1 (dbarForm_spec V)
    (fun i z hz => (h4 i z hz).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [mul_nonneg hK0 hC₁]) hb0))
    ((𝒜.norm_fieldRead_le (dbarForm k V).smooth (by positivity)).1 h7)
  have hq : 0 ≤ C₂ * ((1 + K * C₁ + C₁) * b) := by positivity
  have h9 : ‖𝒜.jet V‖ ≤ C₂ * ((1 + K * C₁ + C₁) * b) := by
    rw [pi_norm_le_iff_of_nonneg hq]
    intro i
    refine max_le ((HolderSpace.norm_le_iff _ hq).2 ?_) ((HolderSpace.norm_le_iff _ hq).2 ?_)
    · exact (h8 i).1.congr fun z hz => 𝒜.jet_fst V i hz
    · exact (h8 i).2.congr fun z hz => 𝒜.jet_snd V i hz
  have h10 : 0 ≤ C₁ * b := by positivity
  refine max_le (h9.trans ?_) (h5.trans ?_)
  · calc _ = C₂ * (1 + K * C₁ + C₁) * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hb0
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb0

lemma linearCR_bounds [Nonempty X.S] [FiniteDimensional ℝ E] {s : E →ₗ[ℝ] Omega01 k}
    (h : Represents Z s) :
    (∃ C, ∀ p, ‖𝒜.toForm (LinearEquiv.ofBijective _ h.bijective p)‖ ≤ C * ‖𝒜.toFieldSum E p‖) ∧
    ∃ C, ∀ A, ‖𝒜.toFieldSum E ((LinearEquiv.ofBijective _ h.bijective).symm A)‖ ≤
      C * ‖𝒜.toForm A‖ := by
  refine ⟨⟨‖𝒜.crAmb s‖, fun ⟨V, e⟩ => ?_⟩, ?_⟩
  · change ‖𝒜.formRead (dbarSum Z s (V, e))‖ ≤ _
    rw [← crAmb_jet]
    exact (𝒜.crAmb s).le_opNorm (𝒜.jet V, e)
  · obtain ⟨C, -, hC⟩ := 𝒜.exists_inverse_bound h
    refine ⟨C, fun A => ?_⟩
    obtain ⟨p, rfl⟩ := (LinearEquiv.ofBijective _ h.bijective).surjective A
    rw [LinearEquiv.symm_apply_apply]
    exact hC p.1 p.2

/-- **The Cauchy–Riemann operator as an isomorphism** `(V, e) ↦ ∂̄V + s(e)`. -/
def linearCR [Nonempty X.S] [FiniteDimensional ℝ E] {s : E →ₗ[ℝ] Omega01 k} (h : Represents Z s) :
    (𝒜.FieldSpace × E) ≃L[ℝ] 𝒜.FormSpace :=
  have := FiniteDimensional.complete ℝ E
  (LinearEquiv.ofBijective _ h.bijective).extend (𝒜.toFieldSum E) 𝒜.toForm 𝒜.denseRange_toFieldSum
    (𝒜.linearCR_bounds h).1 𝒜.denseRange_toForm (𝒜.linearCR_bounds h).2

lemma linearCR_jet [Nonempty X.S] [FiniteDimensional ℝ E] {s : E →ₗ[ℝ] Omega01 k}
    (h : Represents Z s) (V : gammaSub Z) (e : E) :
    𝒜.linearCR h (𝒜.toField V, e) = 𝒜.toForm (dbarSum Z s (V, e)) := by
  have := FiniteDimensional.complete ℝ E
  exact LinearEquiv.extend_eq (LinearEquiv.ofBijective _ h.bijective) (𝒜.toFieldSum E) 𝒜.toForm
    𝒜.denseRange_toFieldSum (𝒜.linearCR_bounds h).1 𝒜.denseRange_toForm (𝒜.linearCR_bounds h).2 (V, e)

/-- **The formula in the discs.** -/
theorem linearCR_read [Nonempty X.S] [FiniteDimensional ℝ E] {s : E →ₗ[ℝ] Omega01 k}
    (h : Represents Z s) (p : 𝒜.FieldSpace × E) :
    (𝒜.linearCR h p : 𝒜.FormAmb) = 𝒜.crAmb s (p.1.1, p.2) := by
  refine 𝒜.denseRange_toFieldSum.induction_on (p := fun p : 𝒜.FieldSpace × E =>
    (𝒜.linearCR h p : 𝒜.FormAmb) = 𝒜.crAmb s (p.1.1, p.2)) p ?_ fun ⟨V, e⟩ => ?_
  · exact isClosed_eq (continuous_subtype_val.comp (𝒜.linearCR h).continuous)
      ((𝒜.crAmb s).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd))
  · change (𝒜.linearCR h (𝒜.toField V, e) : 𝒜.FormAmb) = 𝒜.crAmb s (𝒜.jet V, e)
    rw [linearCR_jet, crAmb_jet]; rfl

end DiscAtlas

end GWMemoir.General
