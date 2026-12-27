import SFT.Building.IndexOrbitConst
import SFT.Building.IndexOrbitDeform

/-!
# The variations of the domain in the linearized operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.7.

The derivative of `½ (T(a,u) + J̃ ∘ T(a,u) ∘ j)` in the direction `A` of `j` is `½ J̃ ∘ T(a,u) ∘ A`, with `A ∈ Ω^{0,1}(TS)`.

* `varForm`: this form, projected to the `(0,1)`-forms; `varForm_of_hol`: for a holomorphic `(a, u)` it is `½ J̃ ∘ T(a,u) ∘ A`.
* **`varForm_mem`**: if `A` vanishes near the points with weights, this is a form of every level.
* `DomainVar W Z V`: a space `V` of such `A`, which vanish near `Z`, with `V ≅ H¹(S, j, Z)`.  `DomainVar.ofGood`: a good deformation of a stable surface gives one.
* **`DomainVar.index_fullOp`**: the operator `(v, c, h) ↦ D (h + X_c) + ½ J̃ ∘ T(a,u) ∘ A_v` has the index of `(c, h) ↦ D (h + X_c)` plus `dim V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) (a : X.S → ℝ) (u : X.S → Q)

/-! ## 1. The form of a variation of `j` -/

/-- The derivative of `(a, Φ ∘ u)`. -/
def tanA (Φ : Q → ι → ℝ) (a : X.S → ℝ) (u : X.S → Q) (y : X.S) : E2 →L[ℝ] ℝ × (ι → ℝ) := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (fun z => (a z, Φ (u z))) y

/-- `½ J̃ ∘ T(a,u) ∘ A`. -/
def varPre (A : X.S → E2 →L[ℝ] E2) (y : X.S) : E2 →L[ℝ] ℝ × (ι → ℝ) := (1 / 2 : ℝ) • (𝒜.aK (Φ (u y)) ∘L tanA Φ a u y ∘L A y)

/-- **The form of the variation `A` of `j`**: the `(0,1)`-part of `½ J̃ ∘ T(a,u) ∘ A`. -/
def varForm (A : X.S → E2 →L[ℝ] E2) (y : X.S) : E2 →L[ℝ] ℝ × (ι → ℝ) := (1 / 2 : ℝ) • (varPre 𝒜 a u A y + 𝒜.aK (Φ (u y)) ∘L varPre 𝒜 a u A y ∘L X.j.J y)

/-- **Along a holomorphic map** the form is `½ J̃ ∘ T(a,u) ∘ A`. -/
theorem varForm_of_hol {A : X.S → E2 →L[ℝ] E2} {y : X.S} (hA : ∀ v, A y (X.j.J y v) = -X.j.J y (A y v)) (hu : ∀ v, tanA Φ a u y (X.j.J y v) = 𝒜.aK (Φ (u y)) (tanA Φ a u y v)) :
    varForm 𝒜 a u A y = varPre 𝒜 a u A y := by
  have e : 𝒜.aK (Φ (u y)) ∘L varPre 𝒜 a u A y ∘L X.j.J y = varPre 𝒜 a u A y := ContinuousLinearMap.ext fun v => by
    change 𝒜.aK (Φ (u y)) ((1 / 2 : ℝ) • 𝒜.aK (Φ (u y)) (tanA Φ a u y (A y (X.j.J y v)))) = (1 / 2 : ℝ) • 𝒜.aK (Φ (u y)) (tanA Φ a u y (A y v))
    rw [hA, map_neg, hu, map_neg, map_smul, map_neg, 𝒜.aK_aK, neg_neg, 𝒜.aP_aK]
  rw [varForm, e, ← two_smul ℝ, smul_smul]; norm_num

lemma varForm_add (A A' : X.S → E2 →L[ℝ] E2) (y : X.S) : varForm 𝒜 a u (A + A') y = varForm 𝒜 a u A y + varForm 𝒜 a u A' y := ContinuousLinearMap.ext fun v => by
  simp only [varForm, varPre, Pi.add_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_add]; abel

lemma varForm_smul (r : ℝ) (A : X.S → E2 →L[ℝ] E2) (y : X.S) : varForm 𝒜 a u (r • A) y = r • varForm 𝒜 a u A y := ContinuousLinearMap.ext fun v => by
  simp only [varForm, varPre, Pi.smul_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_add, smul_comm r]

lemma varForm_zero {A : X.S → E2 →L[ℝ] E2} {y : X.S} (h : A y = 0) : varForm 𝒜 a u A y = 0 := ContinuousLinearMap.ext fun v => by
  simp only [varForm, varPre, h, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, _root_.zero_apply, map_zero, smul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
lemma smooth_readA₀ {Y : NodalSurface 0} (A : Omega01 Y.j) (y : Y.S) (c : ℂ) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => GWMemoir.General.dC (ctr y) z (A.val z (dCsymm (ctr y) z c))) z := by
  filter_upwards [eventually_mem_ctr y] with x₀ hx₀
  have h1 := contMDiffAt_dC (ctr_holChart y) hx₀
  have h2 := contMDiffAt_dCsymm (ctr_holChart y) hx₀
  have h3 := (h1.clm_comp ((smoothField_iff.1 A.smooth x₀).clm_comp h2)).clm_apply (contMDiffAt_const (c := c))
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x₀] with x hx
  have e : ∀ v, tangentCoordChange 𝓘(ℝ, E2) x₀ x x (tangentCoordChange 𝓘(ℝ, E2) x x₀ x v) = v := fun v => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)]
  simp only [ContinuousLinearMap.comp_apply, e]

/-- A field read in a holomorphic coordinate is smooth. -/
theorem smooth_readA (A : Omega01 X.j) (y : X.S) :
    ∃ φ, X.IsHolChart φ y ∧ ∀ c : ℂ, ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => X.dφ φ z (A.val z (X.vec φ z c))) z := by
  have : Nonempty X.S := ⟨y⟩
  exact ⟨ctr (X := X.conn) y, (ctr_hol (X := X.conn) y).isHolChart (mem_ctr (X := X.conn) y) (ctr_self (X := X.conn) y), fun c => smooth_readA₀ (Y := X.conn) A y c⟩

variable {a u} (h : W.IsSmoothCylMap J.Jtilde a u)
include h

include 𝒜 in
lemma smooth_mapA {y : X.S} (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun z => (a z, Φ (u z))) y :=
  (h.smooth y hy).1.prodMk_space ((𝒜.emb.contMDiff _).comp y (h.smooth y hy).2)

/-- **The form is of every level**, if `A` vanishes near the points with weights. -/
theorem varForm_mem {A : Omega01 X.j} (hA : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, A.val y = 0) (ℓ m : ℕ) : varForm 𝒜 a u A.val ∈ (mapBundle 𝒜 h).forms ℓ m := by
  refine EndSystem.EndBundle.mem_forms.2 ⟨⟨fun y _ v => ?_, fun y hy => varForm_zero 𝒜 a u (hA y hy).self_of_nhds⟩, fun x hx => ?_, fun y hy => ?_⟩
  · have hP : ∀ w, 𝒜.aP (Φ (u y)) (varPre 𝒜 a u A.val y w) = varPre 𝒜 a u A.val y w := fun w => by
      change 𝒜.aP _ ((1 / 2 : ℝ) • 𝒜.aK _ _) = (1 / 2 : ℝ) • 𝒜.aK _ _
      rw [map_smul, 𝒜.aP_aK]
    have hJ : X.j.J y (X.j.J y v) = -v := congrArg (fun T : E2 →L[ℝ] E2 => T v) (X.j.sq y)
    rw [mapBundle_K]
    change (1 / 2 : ℝ) • (varPre 𝒜 a u A.val y (X.j.J y v) + 𝒜.aK (Φ (u y)) (varPre 𝒜 a u A.val y (X.j.J y (X.j.J y v)))) =
      -𝒜.aK (Φ (u y)) ((1 / 2 : ℝ) • (varPre 𝒜 a u A.val y v + 𝒜.aK (Φ (u y)) (varPre 𝒜 a u A.val y (X.j.J y v))))
    rw [hJ, map_neg, map_neg, map_smul, map_add, 𝒜.aK_aK, hP, ← smul_neg]
    congr 1; abel
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    refine ⟨φ, hφ, ?_⟩
    have h0 : ∀ᶠ z in 𝓝 (0 : ℂ), A.val (φ.symm z) = 0 := by
      have h1 : Tendsto φ.symm (𝓝 0) (𝓝 x) := by
        have h2 := φ.continuousAt_symm (φ.map_source hφ.1)
        rw [ContinuousAt, φ.left_inv hφ.1, hφ.2.1] at h2
        exact h2
      exact h1.eventually (hA x hx)
    obtain ⟨s₁, hs₁⟩ := eventually_polar h0
    refine (EndSystem.p1WiEnd_zero (W.w_nonneg m x)).congr (s₁ := s₁) fun p hp => ?_
    exact (congrArg (fun T : E2 →L[ℝ] ℝ × (ι → ℝ) => T (X.ds φ (X.polar φ p))) (varForm_zero 𝒜 a u (y := X.polar φ p) (hs₁ p hp))).symm
  · obtain ⟨φ, hφ, h1⟩ := smooth_readA A y
    refine ⟨φ, hφ, hloc_of_contMDiff _ ?_⟩
    let v : X.S → ℝ × (ι → ℝ) := fun z => (a z, Φ (u z))
    have hs : ∀ᶠ z in 𝓝 y, z ∈ φ.source := φ.open_source.mem_nhds hφ.1
    have hn := EndSystem.eventually_notMem hy
    have hc : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun _ : X.S => (1 / 2 : ℝ)) z := fun z => contMDiffAt_const
    -- the derivative of the map in the coordinate
    have h2 : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℝ × (ι → ℝ)) ∞ (fun z => fderiv ℝ (fun w => v (φ.symm w)) (φ z)) z := by
      filter_upwards [hs, hn] with z a1 a2
      have b1 : ContDiffAt ℝ ∞ (fun w => v (φ.symm w)) (φ z) := by
        have c1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ v (φ.symm (φ z)) := by rw [φ.left_inv a1]; exact smooth_mapA 𝒜 h a2
        exact contMDiffAt_iff_contDiffAt.1 (c1.comp (φ z) (hφ.smooth_symm _ (φ.map_source a1)))
      exact ContMDiffAt.comp z (b1.fderiv_right (m := ∞) (by simp)).contMDiffAt (hφ.smooth z a1)
    have h3 : ∀ᶠ z in 𝓝 y, ∀ w, tanA Φ a u z w = fderiv ℝ (fun w => v (φ.symm w)) (φ z) (X.dφ φ z w) := by
      filter_upwards [hs, hn] with z a1 a2 w
      have b1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) v (φ.symm (φ z)) (tanA Φ a u z) := by
        rw [φ.left_inv a1]; exact ((smooth_mapA 𝒜 h a2).mdifferentiableAt (by simp)).hasMFDerivAt
      have b2 := (b1.comp (φ z) (hφ.hasMFDerivAt_symm a1)).mfderiv
      rw [mfderiv_eq_fderiv] at b2
      have b3 : fderiv ℝ (fun w => v (φ.symm w)) (φ z) (X.dφ φ z w) = tanA Φ a u z (X.vec φ z (X.dφ φ z w)) := congrArg (fun T : ℂ →L[ℝ] ℝ × (ι → ℝ) => T (X.dφ φ z w)) b2
      rw [b3, hφ.vec_dφ a1]
    have h4 : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) ∞ (fun z => 𝒜.aK (Φ (u z))) z := by
      filter_upwards [hn] with z a2 using ((mapBundle 𝒜 h).K_coeff).smooth z a2
    have h5 : ∀ c : ℂ, ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun z => varPre 𝒜 a u A.val z (X.vec φ z c)) z := fun c => by
      filter_upwards [h4, h2, h1 c, h3.eventually_nhds] with z a1 a2 a3 a4
      have b1 := (hc z).smul (a1.clm_apply (a2.clm_apply a3))
      refine b1.congr_of_eventuallyEq ?_
      filter_upwards [a4] with z' c1
      change (1 / 2 : ℝ) • 𝒜.aK _ (tanA Φ a u z' _) = _
      rw [c1]; rfl
    filter_upwards [h5 1, h5 Complex.I, h4, hs] with z a1 a2 a3 a4
    have b1 := (hc z).smul (a1.add (a3.clm_apply a2))
    refine b1.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds a4] with z' c1
    change (1 / 2 : ℝ) • (varPre 𝒜 a u A.val z' _ + 𝒜.aK _ (varPre 𝒜 a u A.val z' (X.j.J z' _))) = _
    rw [hφ.J_vec c1, mul_one]; rfl

omit h

/-! ## 2. The spaces of variations -/

/-- **A space `V` of variations of `(j, Z)`**: `V ≅ H¹(S, j, Z)`, given by variations `A_v` of `j` which vanish near `Z`. -/
structure DomainVar {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] (k : AlmostComplexStructure E2 M) (Z : Set M) (V : Type) [AddCommGroup V] [Module ℝ V] where
  A : V →ₗ[ℝ] Omega01 k
  off : ∀ v, ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, (A v).val y = 0
  bij : Bijective fun v => General.H1.mk k Z (A v)

namespace DomainVar

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {Z : Set M} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma val_smul (r : ℝ) (A : Omega01 k) : (r • A).val = r • A.val := funext fun x => ContinuousLinearMap.ext fun v => by
  have e : r • A = (r : ℂ) • A := RCLike.real_smul_eq_coe_smul (K := ℂ) r A
  rw [e, Omega01.smul_apply]
  simp

/-- The class of `A_v`. -/
def cls (𝒱 : DomainVar k Z V) : V ≃ₗ[ℝ] General.H1 k Z := LinearEquiv.ofBijective (((imDbar k Z).mkQ.restrictScalars ℝ) ∘ₗ 𝒱.A) 𝒱.bij

theorem finrank_eq (𝒱 : DomainVar k Z V) : finrank ℝ V = finrank ℝ (General.H1 k Z) := 𝒱.cls.finrank_eq

/-- **The variations of a good deformation** at the centre. -/
def ofGood {L : Type} {α : MarkedSurface L} (𝔡 : GoodDeformation α) : DomainVar (𝔡.j 0) α.Z 𝔡.E where
  A :=
    { toFun := fun δ => KSfield 𝔡.j (𝔡.smooth 0 𝔡.zero_mem) δ
      map_add' := fun δ δ' => Omega01.ext fun x w => by
        rw [Omega01.add_apply, KSfield_apply, KSfield_apply, KSfield_apply, map_add]; rfl
      map_smul' := fun r δ => by
        rw [RingHom.id_apply]
        refine Omega01.ext fun x w => ?_
        rw [val_smul, KSfield_apply, map_smul]; rfl }
  off v x hx := by
    obtain ⟨U, h1, h2, h3⟩ := 𝔡.constant
    filter_upwards [h1.mem_nhds (h2 hx)] with y hy
    change fderiv ℝ (fun v => (𝔡.j v).J y) 0 v = 0
    have e : (fun v => (𝔡.j v).J y) =ᶠ[𝓝 0] fun _ => α.X.j.J y := by
      filter_upwards [𝔡.isOpen_V.mem_nhds 𝔡.zero_mem] with v hv using h3 v hv y hy
    rw [e.fderiv_eq, fderiv_const_apply]; rfl
  bij := 𝔡.effective 0 𝔡.zero_mem

end DomainVar

/-- Every class of `H¹` has a representative which vanishes near `Z`. -/
lemma exists_rep_off {Y : NodalSurface 0} {Z : Set Y.S} (hZ : Z.Finite) (A : Omega01 Y.j) : ∃ B : Omega01 Y.j, General.H1.mk Y.j Z B = General.H1.mk Y.j Z A ∧ ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, B.val y = 0 := by
  have := hZ.to_subtype
  obtain ⟨W, hW, hWd⟩ := hZ.t2_separation
  choose φ hφ hm h0 ht hsub using fun z : Z => exists_centredDisc Y.j z.1 ((hW z.1).2.mem_nhds (hW z.1).1)
  obtain ⟨B, hB, hB0⟩ := exists_representative φ hφ ht h0 hm (fun z z' hzz' => (hWd z.2 z'.2 fun e => hzz' (Subtype.ext e)).mono (hsub z) (hsub z')) A
  refine ⟨B, hB, fun x hx => ?_⟩
  have h1 : (φ ⟨x, hx⟩).source ∩ φ ⟨x, hx⟩ ⁻¹' ball 0 (3 / 2) ∈ 𝓝 x := ((φ ⟨x, hx⟩).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hm ⟨x, hx⟩, by
    rw [mem_preimage, h0 ⟨x, hx⟩]; exact mem_ball_self (by norm_num)⟩
  filter_upwards [h1] with y hy
  exact hB0 ⟨x, hx⟩ y hy.1 (mem_ball_zero_iff.1 hy.2).le

/-- **They exist for every finite `Z`**, whether `(S, j, Z)` is stable or not. -/
theorem exists_domainVar [Nonempty X.S] {Z : Set X.S} (hZ : Z.Finite) : ∃ d : ℕ, Nonempty (DomainVar X.j Z (EuclideanSpace ℝ (Fin d))) := by
  let Ω : Submodule ℝ (Omega01 X.j) :=
    { carrier := {A | ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, A.val y = 0}
      zero_mem' := fun x _ => Eventually.of_forall fun y => rfl
      add_mem' := fun {A B} hA hB x hx => by
        filter_upwards [hA x hx, hB x hx] with y h1 h2
        rw [Omega01.val_add, h1, h2, add_zero]
      smul_mem' := fun c A hA x hx => by
        filter_upwards [hA x hx] with y h1
        rw [DomainVar.val_smul, Pi.smul_apply, h1, smul_zero] }
  let π : Ω →ₗ[ℝ] General.H1 X.j Z := ((imDbar X.j Z).mkQ.restrictScalars ℝ) ∘ₗ Ω.subtype
  have hπ : Surjective π := fun y => by
    obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨B, hB, hB0⟩ := exists_rep_off (Y := X.conn) hZ A
    exact ⟨⟨B, hB0⟩, hB⟩
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have f1 : FiniteDimensional ℝ (General.H1 X.j Z) := (finrank_H1_sub_holFields (X := X.conn) hZ).1
  let e : EuclideanSpace ℝ (Fin (finrank ℝ (General.H1 X.j Z))) ≃ₗ[ℝ] General.H1 X.j Z := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin])
  refine ⟨_, ⟨⟨Ω.subtype ∘ₗ s ∘ₗ e.toLinearMap, fun v x hx => (s (e v)).2 x hx, ?_⟩⟩⟩
  have h2 : (fun v => General.H1.mk X.j Z ((Ω.subtype ∘ₗ s ∘ₗ e.toLinearMap) v)) = e := funext fun v => LinearMap.congr_fun hs (e v)
  rw [h2]; exact e.bijective

/-! ## 3. The operator with the variations of the domain -/

section Op

variable (h : W.IsSmoothCylMap J.Jtilde a u) {C V : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Z₀ : Set X.S}

/-- **The linearized operator with the variations of the domain**, `(v, c, h) ↦ D (h + X_c) + ½ J̃ ∘ T(a,u) ∘ A_v`: it is sc-Fredholm, and its index is the index of `(c, h) ↦ D (h + X_c)` plus `dim V`. -/
theorem DomainVar.exists_fullOp (ho : HasOrbitEnds W J a u) (𝒱 : DomainVar X.j Z₀ V) (hZ : W.pts ⊆ Z₀) (Z : (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) C) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator ((ScBanach.const V).prod ((ScBanach.const C).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) ((mapBundle 𝒜 h).sp ℓ hℓ),
      (∀ m (v : V) (c : C) (x : (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) y, (mapBundle 𝒜 h).ev hℓ m y (T m (v, (c, x))) =
        (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z x + Z.X c z) y + varForm 𝒜 a u (𝒱.A v).val y) ∧
      IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (Z.crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) + finrank ℝ V := by
  let κ : X.S → V →ₗ[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ) := fun y =>
    { toFun := fun v => varForm 𝒜 a u (𝒱.A v).val y
      map_add' := fun v w => by rw [map_add]; exact varForm_add 𝒜 a u _ _ y
      map_smul' := fun r v => by rw [map_smul, DomainVar.val_smul]; exact varForm_smul 𝒜 a u r _ y }
  obtain ⟨K, hK⟩ := (mapBundle 𝒜 h).exists_opForm (E := ScBanach.const V) (hℓ := hℓ) (fun y => LinearMap.toContinuousLinearMap (κ y)) fun m v => by
    have h1 : (ScBanach.const V).toBase m v = v := ScBanach.const_toBase V m v
    rw [h1]; exact varForm_mem 𝒜 h (fun x hx => 𝒱.off v x (hZ hx)) ℓ m
  let S := Z.crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ
  let T : ScOperator ((ScBanach.const V).prod ((ScBanach.const C).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) ((mapBundle 𝒜 h).sp ℓ hℓ) :=
    (S.comp (ScBanach.prodSndOp _ _)).add (K.comp (ScBanach.prodFstOp _ _))
  have hT : ∀ m (v : V) x, T m (v, x) = S m x + K m v := fun m v x => rfl
  refine ⟨T, fun m v c x y => ?_, index_add_const (EndSystem.EndBundle.EndFields.isScFredholm_of_ends Z _ _ hℓ (isAsymptotic_mapBundle 𝒜 h ho)).1 K hT⟩
  rw [hT, map_add, hK, ScBanach.const_toBase, EndSystem.EndBundle.EndFields.crFull_ev]
  rfl

end Op

end SFT
