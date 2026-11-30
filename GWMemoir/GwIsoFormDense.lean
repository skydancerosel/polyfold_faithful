import GWMemoir.GwIsoFormDenseRep
import GWMemoir.GwIsoKDenseWit

/-!
# The smooth forms are dense in the fibre at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7, the fibre of
`(0,1)`-forms of class `(2+m, δ_m)` along `u`), §2.4 (p. 51), at a constant map `u ≡ q` from the
self-node `sphereNode`: the fibre is an sc-subspace of its block space, for every atlas with the
stereographic neck charts and `gwIsoKI_Far`.

The argument is that of `GWMemoir.LevelsNodesDense` on every level `M`.  The operator `Φ` of
`GWMemoir.GwIsoFormDenseCoef` is the identity on the fibre (`gwIsoFD_phi_eq_self_fibre`) and
commutes with the inclusions of the levels; it maps a tuple of test functions to the
representative of the anti-linear part of `∑ ρ_i · testForm φ i + ∑ χ_j · ξN_j`, `ξN_j` the
neck form of the coefficient of the neck blocks (`gwIsoFD_neckForm`).  These tuples are dense
on every level and lie over one another, so their images are smooth points of the fibre.

* `gwIsoFD_neckForm`, `gwIsoFD_isGlueRep`: the forms read by a tuple of test functions.
* `gwIsoFD_phi_test_mem`, **`gwIsoFD_phi_mem`**: `Φ` maps every tuple of blocks into the fibre.
* `gwIsoFD_polar_offNode`: at the self-node the polar coordinates avoid the nodal points.
* **`gwIsoFD_formsDense`**: `FormsDense J A δ h0 hmono` at the self-node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Tuples of test functions -/

section Tuples

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The tuple of test functions `φ` (disc blocks) and `γ` (neck blocks) on level `M`. -/
def gwIsoFD_tuple (M : ℕ) (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, IsTest (φ o))
    (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (hγ : ∀ jk, IsTest (γ jk)) :
    (fibreBlocks A δ h0 hmono) M :=
  (fun o => toH (2 + M) (Neck.δ_nonneg δ h0 hmono M) (hφ o),
    fun jk => toH (2 + M) (Neck.δ_nonneg δ h0 hmono M) (hγ jk))

/-- The tuples of test functions lie over one another. -/
lemma gwIsoFD_toBase_tuple (M : ℕ) (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, IsTest (φ o))
    (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (hγ : ∀ jk, IsTest (γ jk)) :
    (fibreBlocks A δ h0 hmono).toBase M (gwIsoFD_tuple δ h0 hmono M φ hφ γ hγ) =
      gwIsoFD_tuple δ h0 hmono 0 φ hφ γ hγ :=
  fibre_ext_val δ h0 hmono
    (fun o => (val_fibre_toBase M _ o).trans
      (val_toH_eq (k := 2 + M) (hd := Neck.δ_nonneg δ h0 hmono M) (l := 2 + 0)
        (he := Neck.δ_nonneg δ h0 hmono 0) (hφ o)))
    (fun jk => (val_fibreNeck_toBase δ h0 hmono M _ jk).trans
      (val_toH_eq (k := 2 + M) (hd := Neck.δ_nonneg δ h0 hmono M) (l := 2 + 0)
        (he := Neck.δ_nonneg δ h0 hmono 0) (hγ jk)))

variable (A) in
/-- The tuples of test functions on level `M`. -/
def gwIsoFD_tests (M : ℕ) : Set ((fibreBlocks A δ h0 hmono) M) :=
  (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) M |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + M) (Neck.δ_nonneg δ h0 hmono M) hφ}) ×ˢ
    (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) M |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + M) (Neck.δ_nonneg δ h0 hmono M) hφ})

lemma gwIsoFD_dense_tests (M : ℕ) : Dense (gwIsoFD_tests A δ h0 hmono M) :=
  (dense_pi univ fun _ _ => dense_test (2 + M) (Neck.δ_nonneg δ h0 hmono M)).prod
    (dense_pi univ fun _ _ => dense_test (2 + M) (Neck.δ_nonneg δ h0 hmono M))

lemma gwIsoFD_eq_tuple {M : ℕ} {w : (fibreBlocks A δ h0 hmono) M}
    (hw : w ∈ gwIsoFD_tests A δ h0 hmono M) : ∃ φ : Ix A → ℝ × ℝ → ℝ, ∃ hφ : ∀ o, IsTest (φ o),
      ∃ γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ, ∃ hγ : ∀ jk, IsTest (γ jk),
        w = gwIsoFD_tuple δ h0 hmono M φ hφ γ hγ := by
  choose φ hφ hwφ using fun o => hw.1 o (mem_univ _)
  choose γ hγ hwγ using fun jk => hw.2 jk (mem_univ _)
  exact ⟨φ, hφ, γ, hγ, Prod.ext (funext hwφ) (funext hwγ)⟩

variable (A) in
/-- The neck form `ξN_j` read by the neck blocks `γ_{j,·}`: the neck form, in the chart
`A.hol j`, of the coefficient `conj((-2πζ)⁻¹) · ∑_k (ε/β⁺)(s) γ_{j,k}(log ζ) e_k`. -/
def gwIsoFD_neckForm (J₀ : E →L[ℝ] E) (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (j : Fin A.nn) : Form E X :=
  neckFormN J₀ (A.hol j) (neckCoef J₀ (neckVal E (A.s0 j) fun k => γ (j, k)))

variable (hT : ChartsOnto X) (hC : gwIsoKD_Charts A) (J : AlmostComplexStructure E Q)

include hT hC in
/-- **A tuple of test functions reads the glued form** of `testForm φ` in the discs and of the
neck forms `gwIsoFD_neckForm` on the necks. -/
theorem gwIsoFD_isGlueRep (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, IsTest (φ o))
    (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (hγ : ∀ jk, IsTest (γ jk)) :
    IsGlueRep J (gwIsoFD_tuple δ h0 hmono 0 φ hφ γ hγ) (testForm A φ)
      (gwIsoFD_neckForm A (J.J q) γ) := by
  refine ⟨fun i d k => ⟨φ (i, d, k), MemLp.coeFn_toLp ((hφ _).memLp 2),
      fun p hp => (formDiscRep_testForm hT (fun _ => rfl) A φ i d k hp).symm⟩,
    fun j k => ⟨γ (j, k), MemLp.coeFn_toLp ((hγ _).memLp 2), fun x hx => ?_⟩,
    fun j x _ => neckFormN_mem J (A.isHol j) _ _⟩
  have hFp : ∀ s t, neckVal E (A.s0 j) (fun k => γ (j, k)) (s, t + 1) =
      neckVal E (A.s0 j) (fun k => γ (j, k)) (s, t) :=
    neckVal_periodic _ fun k => (hγ (j, k)).periodic
  symm
  simp only [formNeckRep, gwIsoFD_neckForm]
  rw [formInPolar_neckFormN (A.isHol j) (hC.target j) (hC.smooth_symm j),
    cmulL_neckCoef (acs_sq J q) hFp x]
  change Real.smoothTransition (x.1 - A.s0 j) * crd k (neckVal E (A.s0 j) (fun k => γ (j, k)) x) =
    γ (j, k) x
  rw [crd_neckVal, ← mul_assoc, smoothTransition_mul_neckWt hx, one_mul]

variable (F : FormGlueN A)

include hT hC in
/-- **`Φ` maps a tuple of test functions to the representative of an anti-linear form.** -/
theorem gwIsoFD_phi_test_mem (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, IsTest (φ o))
    (γ : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (hγ : ∀ jk, IsTest (γ jk)) :
    gwIsoFD_phi hT hC F (J.J q) δ h0 hmono (gwIsoFD_tuple δ h0 hmono 0 φ hφ γ hγ) ∈
      formsSub J A δ h0 hmono :=
  ⟨_, fun y _ => projF_mem J q _ y,
    gwIsoFD_isFormRep_phi hT hC F J (gwIsoFD_isGlueRep δ h0 hmono hT hC J φ hφ γ hγ)⟩

include hT hC in
/-- **`Φ` maps every tuple of blocks into the fibre**: the tuples of test functions are dense. -/
theorem gwIsoFD_phi_mem (y : (fibreBlocks A δ h0 hmono) 0) :
    gwIsoFD_phi hT hC F (J.J q) δ h0 hmono y ∈ fibreSpace J A δ h0 hmono := by
  have hsub : gwIsoFD_phi hT hC F (J.J q) δ h0 hmono '' gwIsoFD_tests A δ h0 hmono 0 ⊆
      (fibreSpace J A δ h0 hmono : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨φ, hφ, γ, hγ, rfl⟩ := gwIsoFD_eq_tuple δ h0 hmono hw
    exact formsSub_le J A δ h0 hmono (gwIsoFD_phi_test_mem δ h0 hmono hT hC J F φ hφ γ hγ)
  exact closure_minimal hsub (isClosed_fibreSpace J A δ h0 hmono)
    (image_closure_subset_closure_image (gwIsoFD_phi hT hC F (J.J q) δ h0 hmono).continuous
      ⟨y, gwIsoFD_dense_tests δ h0 hmono 0 y, rfl⟩)

end Tuples

/-! ## 2. The self-node -/

section SelfNode

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u}

omit [FiniteDimensional ℝ E] in
/-- **The polar coordinates avoid the nodal points**: a nodal point is a point `x_{j'}` of the
atlas; off the source of the chart `j` when `j' ≠ j`, and sent to `0 ≠ e^{-2π(s+it)}` by it
when `j' = j`. -/
lemma gwIsoFD_polar_offNode (hF : gwIsoKI_Far A) (j : Fin A.nn) (x : ℝ × ℝ) :
    ∀ p ∈ sphereNode.nodes, sphereNode.polar (A.hol j) x ∉ p := by
  intro p hp hx
  obtain ⟨j', hj'⟩ := A.nodal_node p hp _ hx
  have ht : expPolar x ∈ (A.hol j).target := by rw [hF.target j]; trivial
  have hs : sphereNode.polar (A.hol j) x ∈ (A.hol j).source := sphereNode.polar_mem_source ht
  by_cases h : j' = j
  · subst h
    obtain ⟨-, hn0, -⟩ := A.isHol j'
    have hv : A.hol j' (sphereNode.polar (A.hol j') x) = expPolar x := by
      rw [NodalSurface.polar_eq, (A.hol j').right_inv ht]
    rw [← hj', hn0] at hv
    exact expPolar_ne_zero x hv.symm
  · exact hF.apart j j' h (hj' ▸ hs)

end SelfNode

/-! ## 3. Density on every level -/

section Dense

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The smooth forms are dense in the fibre at the self-node** (Memoir §1.2, p. 7, the fibre
is an sc-subspace of its block space): for every `J`, every constant map `u ≡ q` and every atlas
with the stereographic neck charts and `gwIsoKI_Far`.  On level `M`, a point `y` of the fibre is
`Φ_M y`, a limit of `Φ_M` of tuples of test functions, which are smooth points of the fibre. -/
theorem gwIsoFD_formsDense (J : AlmostComplexStructure E E) {q : E}
    {A : SectionAtlas (E := E) sphereNode (fun _ => q)} (hF : gwIsoKI_Far A) (hS : gwIso2_IsStd A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : FormsDense J A δ h0 hmono := by
  have hC := gwIsoKD_charts_of_std hF hS
  have hT : ChartsOnto sphereNode := S2_target
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hT
  refine (formsDense_iff A δ h0 hmono J).2 fun M y hy => ?_
  set ΦM := gwIsoFD_phiL hT hC F (J.J q) δ h0 hmono M
  have hyfix : ΦM y = y := (fibreBlocks A δ h0 hmono).toBase_injective M (by
    rw [gwIsoFD_toBase_phiL]
    exact gwIsoFD_phi_eq_self_fibre hT hC F J (gwIsoFD_polar_offNode hF) hy)
  have hsub : ΦM '' gwIsoFD_tests A δ h0 hmono M ⊆
      ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) M ∩
      (fibreBlocks A δ h0 hmono).smoothLvl M : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨φ, hφ, γ, hγ, rfl⟩ := gwIsoFD_eq_tuple δ h0 hmono hw
    refine ⟨?_, (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.2 fun k =>
      ⟨gwIsoFD_phiL hT hC F (J.J q) δ h0 hmono k (gwIsoFD_tuple δ h0 hmono k φ hφ γ hγ),
        ?_⟩⟩
    · change (fibreBlocks A δ h0 hmono).toBase M (ΦM (gwIsoFD_tuple δ h0 hmono M φ hφ γ hγ)) ∈
        fibreSpace J A δ h0 hmono
      rw [gwIsoFD_toBase_phiL, gwIsoFD_toBase_tuple]
      exact formsSub_le J A δ h0 hmono
        (gwIsoFD_phi_test_mem δ h0 hmono hT hC J F φ hφ γ hγ)
    · rw [gwIsoFD_toBase_phiL, gwIsoFD_toBase_phiL, gwIsoFD_toBase_tuple, gwIsoFD_toBase_tuple]
  rw [← hyfix]
  exact closure_mono hsub (image_closure_subset_closure_image ΦM.continuous
    ⟨y, gwIsoFD_dense_tests δ h0 hmono M y, rfl⟩)

end Dense

end GWMemoir
