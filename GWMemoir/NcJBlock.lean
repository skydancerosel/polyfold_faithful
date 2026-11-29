import GWMemoir.NcJBase
import GWMemoir.NcSmoothPts

/-!
# The section of the class `NcJData` in the blocks, at the centre `u ≡ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
the sc-smoothness part, for the almost complex structure `J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹` of
`GWMemoir.NcJBase` on a finite-dimensional `E`.

With `C(t) = Γ(t)⁻¹`, `M₁(t) = C(t) - C(0)` and `M₂(t) = C(t) J_t - C(0) J₀`, the section is

  `f(η) = ½ (dη + J₀ dη j) + ½ (M₁(λ η) dη + M₂(λ η) dη j)`  (`F_eq`),

so on the blocks of level `n` it is `FL n v = D₀ v + ½ (M₁(T v) R v + M₂(T v) P R v)`, built from
the generic multiplication `ncBlock_mulFormL` of `GWMemoir.NonconstBlock` (which takes any smooth
`M : ℝ → End E` with `M 0 = 0` and any functional `λ`).  Every level map is `C^∞`
(`contDiff_FL`), so `f` is sc-smooth (`isScSmooth`).  Every smooth point of the section space
is the tuple of blocks of a smooth section (`smoothPts`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E)

/-! ## 1. The coefficients -/

/-- `M₁(t) = C(t) - C(0)`. -/
def M1 (t : ℝ) : E →L[ℝ] E := D.C t - D.C 0

/-- `M₂(t) = C(t) J_t - C(0) J₀`. -/
def M2 (t : ℝ) : E →L[ℝ] E := D.C t ∘L D.Jt t - D.C 0 ∘L D.Jt 0

lemma contDiff_M1 : ContDiff ℝ ∞ D.M1 := D.contDiff_C.sub contDiff_const

lemma contDiff_M2 : ContDiff ℝ ∞ D.M2 :=
  (D.contDiff_C.clm_comp D.contDiff_Jt).sub contDiff_const

lemma M1_zero : D.M1 0 = 0 := sub_self _

lemma M2_zero : D.M2 0 = 0 := sub_self _

/-- **The decomposition of the section** (`C(0) = 1`): `f(η) = ½ (dη + J₀ dη j) +
½ (M₁(λ η) dη + M₂(λ η) dη j)`. -/
theorem F_eq (η : Section E sphere3) :
    D.F η = projF D.J0 (dForm η) + (1 / 2 : ℝ) •
      ((fun y => (D.M1 (D.lam (η y))).comp (dForm η y)) +
        fun y => (D.M2 (D.lam (η y))).comp
          (twist (ContinuousLinearMap.id ℝ E) (dForm η) y)) := by
  funext y
  ext w : 1
  rw [F_apply]
  simp only [NodalSurface.dbar, tu_eq_dForm, projF, twist, M1, M2, C_zero, Jt_zero, acs_J,
    Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    sub_apply, ContinuousLinearMap.id_apply, map_add, map_smul, ContinuousLinearMap.id_comp]
  module

/-! ## 2. The section in the blocks -/

section Section

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `P = fOp` with `J₀ = 1`: on the representative of `ξ`, the representative of `ξ ∘ j`. -/
def twL (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  fOp δ h0 hmono (fun _ _ => idCC) (aPI A (ContinuousLinearMap.id ℝ E))
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) (srcP A) n

lemma toBase_twL (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (twL δ h0 hmono n w) =
      twL δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n w) :=
  toBase_fOp _ _ _ _ _ (isEmpty_neck_of_nodes_empty rfl A) n w

/-- **The section `f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` on the blocks of level `n`**:
`½ (R + P_{J₀} R) v + ½ (M₁(T v) R v + M₂(T v) P R v)`. -/
def FL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  linOpL sphere3_chartsOnto G δ h0 hmono n D.J0 v + (1 / 2 : ℝ) •
    (ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero D.lam n
        v (rOpL sphere3_chartsOnto G δ h0 hmono n v) +
      ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_M2 D.M2_zero D.lam n
        v (twL δ h0 hmono n (rOpL sphere3_chartsOnto G δ h0 hmono n v)))

lemma linOpL_zero (v : (blocks A δ h0 hmono) 0) :
    linOpL sphere3_chartsOnto G δ h0 hmono 0 D.J0 v =
      linOp sphere3_chartsOnto G δ h0 hmono D.J0 v :=
  toBase_linOpL sphere3_chartsOnto G δ h0 hmono (isEmpty_neck_of_nodes_empty rfl A) 0 _ v

lemma rOpL_zero (v : (blocks A δ h0 hmono) 0) :
    rOpL sphere3_chartsOnto G δ h0 hmono 0 v = rOp sphere3_chartsOnto G δ h0 hmono v :=
  toBase_rOpL sphere3_chartsOnto G δ h0 hmono (isEmpty_neck_of_nodes_empty rfl A) 0 v

/-- **`FL 0` is the block representative of `f`**. -/
theorem isFormRep_FL {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) : IsFormRep (D.F η) (D.FL G δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h1 := isFormRep_linOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr D.J0
  have hR := isFormRep_rOp rfl sphere3_chartsOnto (fun _ => rfl) G hc hr
  have hW := P_rep sphere3_chartsOnto (fun _ => rfl) hnn (ContinuousLinearMap.id ℝ E)
    (fun _ _ => contDiff_aP sphere3_chartsOnto _ _ _ _ _ _ _)
    (fun _ _ => tsupport_aP _ _ _ _ _ _ _) hR
  have hN1 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M1
    D.M1_zero D.lam hnn (fun _ => rfl) hr hR
  have hN2 := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M2
    D.M2_zero D.lam hnn (fun _ => rfl) hr hW
  have h := h1.add ((hN1.add hN2).smul (1 / 2 : ℝ))
  rw [← F_eq] at h
  unfold FL
  rw [linOpL_zero, rOpL_zero]
  exact h

/-- **`FL 0` maps the section space into the fibre**. -/
theorem FL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    D.FL G δ h0 hmono 0 v ∈ fibreSpace D.acs A δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  exact formsSub_le D.acs A δ h0 hmono
    ⟨D.F η, fun x _ => D.F_mem η x, D.isFormRep_FL G δ h0 hmono hc hr⟩

/-- **Level `n` agrees with level `0` along the inclusions.** -/
theorem toBase_FL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.FL G δ h0 hmono n v) =
      D.FL G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  simp only [FL, map_add, map_smul]
  rw [toBase_linOpL sphere3_chartsOnto G δ h0 hmono hnn, ← linOpL_zero,
    ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← rOpL_zero, toBase_twL,
    toBase_rOpL sphere3_chartsOnto G δ h0 hmono hnn, ← rOpL_zero]

/-- **Every level map is `C^∞`.** -/
theorem contDiff_FL (n : ℕ) : ContDiff ℝ ∞ (D.FL G δ h0 hmono n) := by
  have h1 := ncFull_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M1
    D.M1_zero D.lam n (rOpL sphere3_chartsOnto G δ h0 hmono n)
  have h2 := ncFull_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M2
    D.M2_zero D.lam n ((twL δ h0 hmono n).comp (rOpL sphere3_chartsOnto G δ h0 hmono n))
  exact (linOpL sphere3_chartsOnto G δ h0 hmono n D.J0).contDiff.add
    ((h1.add h2).const_smul (1 / 2 : ℝ))

/-! ## 3. The map on the sc-Banach spaces -/

/-- **The block representative of `f`** on level `0`. -/
def Fb (v : (secSc A δ h0 hmono) 0) : (fibSc D.acs A δ h0 hmono) 0 :=
  ⟨D.FL G δ h0 hmono 0 v.1, D.FL_mem G δ h0 hmono v.2⟩

/-- **`Fb` represents `f`**. -/
theorem Fb_rep {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) (v : (secSc A δ h0 hmono) 0)
    (hr : IsRep η v.1) : IsFormRep (D.F η) (D.Fb G δ h0 hmono v).1 :=
  D.isFormRep_FL G δ h0 hmono hc hr

lemma FL_mem_level (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    D.FL G δ h0 hmono n x.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace D.acs A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_FL]
  exact D.FL_mem G δ h0 hmono x.2

/-- `f` on level `n`. -/
def Fn (n : ℕ) (x : (secSc A δ h0 hmono) n) : (fibSc D.acs A δ h0 hmono) n :=
  ⟨D.FL G δ h0 hmono n x.1, D.FL_mem_level G δ h0 hmono n x⟩

lemma toBase_Fn (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    (fibSc D.acs A δ h0 hmono).toBase n (D.Fn G δ h0 hmono n x) =
      D.Fb G δ h0 hmono ((secSc A δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  refine ((fibreBlocks A δ h0 hmono).ofSubspaceScale_coe_toBase
    (isClosed_fibreSpace D.acs A δ h0 hmono) n _).trans ?_
  change (fibreBlocks A δ h0 hmono).toBase n (D.FL G δ h0 hmono n x.1) =
    D.FL G δ h0 hmono 0 ((secSc A δ h0 hmono).toBase n x).1
  rw [toBase_FL]
  congr 1
  exact ((blocks A δ h0 hmono).ofSubspaceScale_coe_toBase
    (isClosed_sectionSpace A δ h0 hmono) n x).symm

lemma levelMap_eq (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    levelMap (D.Fb G δ h0 hmono) n x = D.Fn G δ h0 hmono n x :=
  levelMap_eq_of_toBase_eq (D.toBase_Fn G δ h0 hmono n x)

theorem mapsTo_level (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    D.Fb G δ h0 hmono ((secSc A δ h0 hmono).toBase m x) ∈
      range ((fibSc D.acs A δ h0 hmono).toBase m) :=
  ⟨D.Fn G δ h0 hmono m x, D.toBase_Fn G δ h0 hmono m x⟩

/-- **The map between the levels of the sc-subspaces is `C^∞`.** -/
theorem contDiff_Fn (n : ℕ) : ContDiff ℝ ∞ (D.Fn G δ h0 hmono n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub
      (fibreSpace D.acs A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace D.acs A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace D.acs A δ h0 hmono) n).subtypeₗᵢ ?_
  exact (D.contDiff_FL G δ h0 hmono n).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **The section `f = Γ(η, 0)⁻¹ ∂̄_J(η)` is sc-smooth** (the sc-smoothness part of Memoir
Proposition 4.7, p. 102), by Proposition 1.2.4 of the book. -/
theorem isScSmooth : IsScSmooth univ (D.Fb G δ h0 hmono) := by
  refine IsScSmooth.of_contDiffOn_levels (relOpen_of_isOpen isOpen_univ).isScDomain
    (fun m x _ => D.mapsTo_level G δ h0 hmono m x) fun m => ?_
  rw [funext (D.levelMap_eq G δ h0 hmono m)]
  exact (D.contDiff_Fn G δ h0 hmono m).contDiffOn

/-- At the centre, `f(0) = 0`. -/
theorem Fb_zero : D.Fb G δ h0 hmono 0 = 0 := by
  have h := D.Fb_rep G δ h0 hmono (η := 0) isContSection_zero 0 isRep_zero
  rw [F_zero] at h
  exact Subtype.ext (h.unique isFormRep_zero)

end Section

end NcJData

/-! ## 4. Smooth points (independent of `J`) -/

section Pts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section E sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)

/-- The blocks of a smooth section, as a point of `H^{3,δ₀}_c(S², u*TQ)`. -/
abbrev ncJ_pt : (secSc A δ h0 hmono) 0 :=
  ⟨smoothBlocks A δ h0 hmono hη, smoothBlocks_mem A δ h0 hmono hη⟩

/-- The blocks of a smooth section on level `M`. -/
def ncJ_ptL (M : ℕ) : (secSc A δ h0 hmono) M :=
  ⟨smoothBlocksL A δ h0 hmono M hη, by
    rw [ScBanach.mem_levelSub]
    exact mem_of_eq_of_mem (toBase_smoothBlocksL A δ h0 hmono M hη)
      (smoothBlocks_mem A δ h0 hmono hη)⟩

lemma ncJ_toBase_ptL (M : ℕ) :
    (secSc A δ h0 hmono).toBase M (ncJ_ptL δ h0 hmono hη M) = ncJ_pt δ h0 hmono hη :=
  Subtype.ext ((secSc_coe_toBase A δ h0 hmono M _).trans (toBase_smoothBlocksL A δ h0 hmono M hη))

/-- **The blocks of a smooth section are a smooth point** of every level. -/
lemma ncJ_smoothLvl_ptL (M : ℕ) :
    ncJ_ptL δ h0 hmono hη M ∈ (secSc A δ h0 hmono).smoothLvl M :=
  (secSc A δ h0 hmono).mem_smoothLvl_iff.2 fun j =>
    ⟨ncJ_ptL δ h0 hmono hη j, by rw [ncJ_toBase_ptL, ncJ_toBase_ptL]⟩

lemma ncJ_isContSection {ξ : Section E sphere3} (hξ : Continuous ξ) :
    IsContSection (fun _ : sphere3.S => (0 : E)) ξ := fun x => by
  simp only [tangentCoordChange_self (mem_extChartAt_source (0 : E))]
  exact hξ.continuousAt

lemma ncJ_block_rep (x : (secSc A δ h0 hmono) 0) (hx : x ∈ (secSc A δ h0 hmono).smooth)
    (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ ContDiffOn ℝ ∞ φ openStrip ∧
      (H.val (x.1.1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := by
  refine ncSP_exists_smooth_rep (Neck.δ_nonneg δ h0 hmono) (x.1.1 ik) fun m => ?_
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hx m
  refine ⟨y.1.1 ik, ?_⟩
  have e : x.1 = (blocks A δ h0 hmono).toBase m y.1 := by
    rw [← hy]
    exact ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) m y
  rw [e, val_blocks_toBase]

variable (A) in
/-- **Every smooth point of `H^{3,δ₀}_c(S², u*TQ)` is the tuple of blocks of a smooth
section.** -/
def NcJSmoothPts : Prop :=
  ∀ x : (secSc A δ h0 hmono) 0, x ∈ (secSc A δ h0 hmono).smooth →
    ∃ (η : Section E sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η),
      x = ncJ_pt δ h0 hmono hη

/-- **Every smooth point is the tuple of blocks of a smooth section**, for any `E`. -/
theorem ncJ_smoothPts : NcJSmoothPts A δ h0 hmono := by
  intro x hx
  have hT := sphere3_chartsOnto
  have hu : ∀ y : sphere3.S, (fun _ : sphere3.S => (0 : E)) y = 0 := fun _ => rfl
  obtain ⟨ρ, hρ⟩ := exists_partition (rfl : sphere3.nodes = ∅) hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hc : ∀ i j, ContDiff ℝ ∞ (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) :=
    fun i j => contDiff_coefS hT (ρ j) _ _ _ _ (hρ' j)
  have hs : ∀ i j, tsupport (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆
      (D i j).K := fun i j => (hDK i j).symm ▸ tsupport_coefS_sub hT _ _ _ _ _
  have hnn := isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A
  have hS := sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono
  choose φ _ hφs hφae using ncJ_block_rep δ h0 hmono x hx
  have hsm := ncSP_contMDiff_secOf A (fun j => (ρ j).contMDiff) hρ' hφs
  refine ⟨secOf A (fun j => ρ j) φ, hsm, Subtype.ext ?_⟩
  have hx' : x.1 ∈ sectionsSub A δ h0 hmono := by rw [← hS]; exact x.2
  have hr := ncSP_isRep_secOp hT hu hDK hDψ hc hs hnn x.1 φ hφae
  rw [secOp_fix hT hu hρ' hDK hDψ hc hs hnn hx'] at hr
  exact ncFull_isRep_unique hnn hr (isRep_smoothBlocks A δ h0 hmono hsm)

end Pts

end GWMemoir
