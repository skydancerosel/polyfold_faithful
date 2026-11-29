import GWMemoir.NcJAtlas
import GWMemoir.NcGenMap

/-!
# The section of the class `NcJData` at a smooth centre `u`: block map and sc-smoothness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), Propositions 4.7 (p. 102), 4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`, `Q = E`,
`J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹`, `ex = +`, at a smooth centre `u : S² → E`.

## The section in the frame `Φ(λ u)`

With `a = λ(u(y))`, `t = λ(η(y))` and `w = u + η` (`Fu_eq`):
`f_u(η) = Φ(a) C(t) Φ(a)⁻¹ ∂̄_J(w)` and `∂̄_J(w) = Γ(λ w) f_0(w)`, `f_0 = NcJData.F` the section
at the constant centre.  So `g(η) := Φ(a)⁻¹ f_u(η) = C(t) Φ(a)⁻¹ Γ(λ w) f_0(w)` (`Fg`), a form
anti-linear for `J₀` (`Fg_mem`).  On the blocks, with `p_u` the blocks of `u`:

* `uW n v = F_n(v + p_u)` (the block map `FL` of `f_0`);
* `uW1 = W + (Γ − 1)(T(v + p_u)) W`, representing `∂̄_J(u + η)`;
* `uGL n v = C(T v) Φ⁻¹ W1`, representing `g(η)` (`isFormRep_uGL`);
* `uFL n v = Φ (uGL n v)`, representing `f_u(η)` (`isFormRep_uFL`).

## Main results

* **`uF`**: the block representative of `f_u`, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`
  (`fibScU`), and **`uF_rep`**: `IsFormRep (f_u(η)) (uF v)`;
* **`isScSmooth_uF`**: `f_u` is sc-smooth;
* **`prop_4_25_uF`**: Proposition 4.25 in memoir form (`A = 0`, `H` the section space);
* `prop_4_23_2_uF`: bullet (2) of Proposition 4.23.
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

/-! ## 2. The section in the frame, pointwise -/

section Pointwise

/-- `M_Γ(s) = Γ(s) − Γ(0)`. -/
def MG (s : ℝ) : E →L[ℝ] E := D.gam s - D.gam 0

lemma contDiff_MG : ContDiff ℝ ∞ D.MG := D.contDiff_gam.sub contDiff_const

lemma MG_zero : D.MG 0 = 0 := sub_self _

/-- **The section at `u` in the frame `Φ(λ u)`**: `g(η)(y) = C(t) Φ(a)⁻¹ ∂̄_J(u + η)(y)`,
`a = λ(u(y))`, `t = λ(η(y))`. -/
def Fg (u η : Section E sphere3) : Form E sphere3 :=
  fun y => D.C (D.lam (η y)) ∘L D.PhiInvv u y ∘L sphere3.dbar D.acs (u + η) y

/-- `g(η) = Φ(a)⁻¹ f_u(η)`. -/
theorem Fg_eq (u η : Section E sphere3) (y : sphere3.S) :
    D.Fg u η y = D.PhiInvv u y ∘L D.Fu u η y := by
  rw [Fu_eq]
  ext1 v
  simp only [Fg, PhiInvv, ContinuousLinearMap.comp_apply, PhiInv_Phi_apply]

/-- `f_u(η) = Φ(a) g(η)`. -/
theorem Phi_Fg (u η : Section E sphere3) (y : sphere3.S) :
    D.Phiv u y ∘L D.Fg u η y = D.Fu u η y := by
  rw [Fg_eq]
  ext1 v
  simp only [Phiv, PhiInvv, ContinuousLinearMap.comp_apply, Phi_PhiInv_apply]

/-- **`g(η)` is anti-linear for `(j, J₀)`**: it takes values in the fibre at `0`. -/
theorem Fg_mem (u η : Section E sphere3) (y : sphere3.S) :
    D.Fg u η y ∈ sphere3.antiLinearForms D.acs 0 y := by
  rw [Fg_eq]
  exact D.PhiInv_mem (u := u) (D.Fu_mem u η y)

end Pointwise

/-! ## 3. The block map -/

lemma ncJ_rep_congr {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} {δ : ℕ → ℝ}
    {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {ξ ξ' : Form E sphere3}
    {w : (fibreBlocks A δ h0 hmono) 0} (h : IsFormRep ξ w) (e : ξ = ξ') : IsFormRep ξ' w := e ▸ h

section Blocks

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- The blocks `p_u` of the centre, on level `n`. -/
abbrev Pu (n : ℕ) : (blocks A δ h0 hmono) n := (ncJ_ptL δ h0 hmono hus n).1

lemma toBase_Pu (n : ℕ) :
    (blocks A δ h0 hmono).toBase n (Pu δ h0 hmono hus n) = smoothBlocks A δ h0 hmono hus :=
  toBase_smoothBlocksL A δ h0 hmono n hus

lemma Pu_zero : Pu (A := A) δ h0 hmono hus 0 = smoothBlocks A δ h0 hmono hus :=
  toBase_Pu δ h0 hmono hus 0

/-- `f_0(u + η)` on the blocks of level `n`. -/
def uW (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  D.FL G δ h0 hmono n (v + Pu δ h0 hmono hus n)

/-- `∂̄_J(u + η) = Γ(a + t) f_0(u + η)` on the blocks of level `n`. -/
def uW1 (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  D.uW G δ h0 hmono hus n v + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono D.contDiff_MG
      D.MG_zero D.lam n (v + Pu δ h0 hmono hus n) (D.uW G δ h0 hmono hus n v)

/-- `Φ_a⁻¹ ∂̄_J(u + η)` on the blocks of level `n`. -/
def uW2 (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  D.mulPhiInv hus A δ h0 hmono n (D.uW1 G δ h0 hmono hus n v)

/-- **The section at `u` in the frame `Φ(λ u)` on the blocks of level `n`**:
`g(η) = Γ(t)⁻¹ Φ_a⁻¹ ∂̄_J(u + η)`. -/
def uGL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  D.uW2 G δ h0 hmono hus n v + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono
    D.contDiff_M1 D.M1_zero D.lam n v (D.uW2 G δ h0 hmono hus n v)

/-- **The section at `u` on the blocks of level `n`**: `f_u(η) = Φ_a g(η)`. -/
def uFL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  D.mulPhi hus A δ h0 hmono n (D.uGL G δ h0 hmono hus n v)

/-! ### Representatives -/

include hus in
lemma ncJ_isContSection_add {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) :
    IsContSection (fun _ : sphere3.S => (0 : E)) (η + u) := by
  refine hc.add fun y => ?_
  simp only [tangentCoordChange_self (mem_extChartAt_source (0 : E))]
  exact hus.continuous.continuousAt

variable {η : Section E sphere3} (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η)
  {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)

include hc hr in
lemma isFormRep_uW1 :
    IsFormRep (sphere3.dbar D.acs (u + η)) (D.uW1 G δ h0 hmono hus 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have hr' : IsRep (η + u) (v + Pu δ h0 hmono hus 0) := by
    rw [Pu_zero]; exact hr.add (isRep_smoothBlocks A δ h0 hmono hus)
  have hW := D.isFormRep_FL G δ h0 hmono (ncJ_isContSection_add hus hc) hr'
  have hM := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_MG D.MG_zero
      D.lam hnn (fun _ => rfl) hr' hW
  refine ncJ_rep_congr (hW.add hM) (funext fun y => ?_)
  rw [add_comm u η]
  ext1 e
  simp only [Pi.add_apply, add_apply, F_apply, ContinuousLinearMap.comp_apply, MG,
    sub_apply, gam_zero, ContinuousLinearMap.id_apply, map_add]
  rw [gam_C_apply]
  abel

include hc hr in
/-- **`uGL 0 v` represents `g(η) = Φ_a⁻¹ f_u(η)`.** -/
theorem isFormRep_uGL : IsFormRep (D.Fg u η) (D.uGL G δ h0 hmono hus 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_PhiInvv hus)
    (D.isFormRep_uW1 G δ h0 hmono hus hc hr)
  have hM := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono D.contDiff_M1 D.M1_zero
      D.lam hnn (fun _ => rfl) hr h2
  refine ncJ_rep_congr (h2.add hM) (funext fun y => ?_)
  ext1 e
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply, M1, sub_apply,
    C_zero, ContinuousLinearMap.id_apply, Fg]
  abel

include hc hr in
/-- **`uFL 0 v` represents `f_u(η)`.** -/
theorem isFormRep_uFL : IsFormRep (D.Fu u η) (D.uFL G δ h0 hmono hus 0 v) := by
  refine ncJ_rep_congr (ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_Phiv hus)
    (D.isFormRep_uGL G δ h0 hmono hus hc hr)) (funext fun y => ?_)
  exact D.Phi_Fg u η y

omit hc hr

/-! ### The fibre, the levels, continuity -/

lemma ncJ_rep_of_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ∃ η : Section E sphere3, IsContSection (fun _ : sphere3.S => (0 : E)) η ∧ IsRep η v := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨η, hc, hr⟩

/-- **`g` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre at `0`.** -/
theorem uGL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    D.uGL G δ h0 hmono hus 0 v ∈ fibreSpace D.acs A δ h0 hmono := by
  obtain ⟨η, hc, hr⟩ := ncJ_rep_of_mem δ h0 hmono hv
  exact formsSub_le D.acs A δ h0 hmono
    ⟨D.Fg u η, fun y _ => D.Fg_mem u η y, D.isFormRep_uGL G δ h0 hmono hus hc hr⟩

/-- **`f_u` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre at `u`.** -/
theorem uFL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    D.uFL G δ h0 hmono hus 0 v ∈ D.fibreSpaceU u A δ h0 hmono :=
  D.mulPhi_mem hus A δ h0 hmono (D.uGL_mem G δ h0 hmono hus hv)

lemma toBase_uW (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.uW G δ h0 hmono hus n v) =
      D.uW G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [uW, uW, D.toBase_FL, map_add, toBase_Pu, Pu_zero]

lemma toBase_uW1 (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.uW1 G δ h0 hmono hus n v) =
      D.uW1 G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  rw [uW1, uW1, map_add, D.toBase_uW, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    D.toBase_uW, map_add, toBase_Pu, Pu_zero]

lemma toBase_uW2 (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.uW2 G δ h0 hmono hus n v) =
      D.uW2 G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [uW2, uW2, ncGen_toBase_mulF, D.toBase_uW1]

/-- **Level `n` of `g` agrees with level `0` along the inclusions.** -/
theorem toBase_uGL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.uGL G δ h0 hmono hus n v) =
      D.uGL G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  rw [uGL, uGL, map_add, D.toBase_uW2, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    D.toBase_uW2]

/-- **Level `n` of `f_u` agrees with level `0` along the inclusions.** -/
theorem toBase_uFL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (D.uFL G δ h0 hmono hus n v) =
      D.uFL G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [uFL, uFL, ncGen_toBase_mulF, D.toBase_uGL]

lemma contDiff_uW (n : ℕ) : ContDiff ℝ ∞ (D.uW G δ h0 hmono hus n) :=
  (D.contDiff_FL G δ h0 hmono n).comp (contDiff_id.add contDiff_const)

lemma contDiff_uW1 (n : ℕ) : ContDiff ℝ ∞ (D.uW1 G δ h0 hmono hus n) :=
  (D.contDiff_uW G δ h0 hmono hus n).add (ncGen_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono
    D.contDiff_MG D.MG_zero D.lam n (contDiff_id.add contDiff_const)
    (D.contDiff_uW G δ h0 hmono hus n))

lemma contDiff_uW2 (n : ℕ) : ContDiff ℝ ∞ (D.uW2 G δ h0 hmono hus n) :=
  (D.mulPhiInv hus A δ h0 hmono n).contDiff.comp (D.contDiff_uW1 G δ h0 hmono hus n)

/-- **Every level map of `g` is `C^∞`.** -/
theorem contDiff_uGL (n : ℕ) : ContDiff ℝ ∞ (D.uGL G δ h0 hmono hus n) :=
  (D.contDiff_uW2 G δ h0 hmono hus n).add (ncGen_contDiff_mulForm sphere3_chartsOnto G δ h0
    hmono D.contDiff_M1 D.M1_zero D.lam n contDiff_id
    (D.contDiff_uW2 G δ h0 hmono hus n))

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_uFL (n : ℕ) : ContDiff ℝ ∞ (D.uFL G δ h0 hmono hus n) :=
  (D.mulPhi hus A δ h0 hmono n).contDiff.comp (D.contDiff_uGL G δ h0 hmono hus n)

end Blocks

/-! ## 4. The map on the sc-spaces -/

section Sc

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The block representative of `f_u`**, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`. -/
def uF (x : (secSc A δ h0 hmono) 0) : (D.fibScU hus A δ h0 hmono) 0 :=
  ⟨D.uFL G δ h0 hmono hus 0 x.1, D.uFL_mem G δ h0 hmono hus x.2⟩

/-- **`uF` represents `f_u`**: `IsFormRep (f_u(η)) (D.uF v)` whenever `v` represents a
continuous section `η`. -/
theorem uF_rep {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) (x : (secSc A δ h0 hmono) 0)
    (hr : IsRep η x.1) : IsFormRep (D.Fu u η) (D.uF G δ h0 hmono hus x).1 :=
  D.isFormRep_uFL G δ h0 hmono hus hc hr

/-- **`uF 0` represents `∂̄_J u`.** -/
theorem uF_zero_rep :
    IsFormRep (sphere3.dbar D.acs u) (D.uF G δ h0 hmono hus 0).1 := by
  have h := D.uF_rep G δ h0 hmono hus (η := 0) isContSection_zero 0 isRep_zero
  rwa [D.Fu_zero] at h

lemma uFL_mem_level (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    D.uFL G δ h0 hmono hus n x.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (D.fibreSpaceU u A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, D.toBase_uFL]
  exact D.uFL_mem G δ h0 hmono hus x.2

/-- `f_u` on level `n`. -/
def uFn (n : ℕ) (x : (secSc A δ h0 hmono) n) : (D.fibScU hus A δ h0 hmono) n :=
  ⟨D.uFL G δ h0 hmono hus n x.1, D.uFL_mem_level G δ h0 hmono hus n x⟩

lemma toBase_uFn (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    (D.fibScU hus A δ h0 hmono).toBase n (D.uFn G δ h0 hmono hus n x) =
      D.uF G δ h0 hmono hus ((secSc A δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [D.fibScU_coe_toBase]
  change (fibreBlocks A δ h0 hmono).toBase n (D.uFL G δ h0 hmono hus n x.1) =
    D.uFL G δ h0 hmono hus 0 ((secSc A δ h0 hmono).toBase n x).1
  rw [D.toBase_uFL, secSc_coe_toBase]

lemma levelMap_eq_uF (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    levelMap (D.uF G δ h0 hmono hus) n x = D.uFn G δ h0 hmono hus n x :=
  levelMap_eq_of_toBase_eq (D.toBase_uFn G δ h0 hmono hus n x)

/-- **`f_u` maps level `m` to level `m`**: sections of class `(3+m, δ_m)` to forms of class
`(2+m, δ_m)`. -/
theorem mapsTo_level_uF (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    D.uF G δ h0 hmono hus ((secSc A δ h0 hmono).toBase m x) ∈
      range ((D.fibScU hus A δ h0 hmono).toBase m) :=
  ⟨D.uFn G δ h0 hmono hus m x, D.toBase_uFn G δ h0 hmono hus m x⟩

theorem contDiff_uFn (n : ℕ) : ContDiff ℝ ∞ (D.uFn G δ h0 hmono hus n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub
      (D.fibreSpaceU u A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (D.isClosed_fibreSpaceU A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (D.fibreSpaceU u A δ h0 hmono) n).subtypeₗᵢ ?_
  exact (D.contDiff_uFL G δ h0 hmono hus n).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_levelMap_uF (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (D.uF G δ h0 hmono hus) m) := by
  rw [funext (D.levelMap_eq_uF G δ h0 hmono hus m)]
  exact D.contDiff_uFn G δ h0 hmono hus m

/-- **`f_u` is sc-smooth** at every smooth centre `u` (Proposition 1.2.4 of the book). -/
theorem isScSmooth_uF : IsScSmooth univ (D.uF G δ h0 hmono hus) :=
  ncMap_isScSmooth_of (D.mapsTo_level_uF G δ h0 hmono hus) (D.contDiff_levelMap_uF G δ h0 hmono hus)

/-- The level derivatives of `f_u` are the derivatives of its level maps. -/
theorem levelDeriv_eq_uF (m : ℕ) (x : (secSc A δ h0 hmono) (m + 1)) :
    levelDeriv (scDeriv univ (D.uF G δ h0 hmono hus)) m x =
      fderiv ℝ (levelMap (D.uF G δ h0 hmono hus) m) ((secSc A δ h0 hmono).incl m x) :=
  ncMap_levelDeriv_of (D.mapsTo_level_uF G δ h0 hmono hus)
    (D.contDiff_levelMap_uF G δ h0 hmono hus) m x

/-- **Memoir Proposition 4.25, p. 121, at an arbitrary smooth centre `u`** (`A = 0`, `H` the
section space). -/
theorem prop_4_25_uF : Prop_4_25 univ (D.uF G δ h0 hmono hus) ⊥ ⊤ := by
  have h := ncMap_prop_4_25_shift (secSc A δ h0 hmono).smooth.zero_mem
    (D.mapsTo_level_uF G δ h0 hmono hus) (D.contDiff_levelMap_uF G δ h0 hmono hus)
  have e : ncMap_shift (D.uF G δ h0 hmono hus) 0 = D.uF G δ h0 hmono hus :=
    funext fun x => by simp only [ncMap_shift, add_zero]
  rwa [e] at h

/-- Bullet (2) of Proposition 4.23 at the centre `u`: `η ↦ f_u(η)` is `C¹` on every level (indeed
`C^∞`). -/
theorem prop_4_23_2_uF : ∀ m : ℕ, ∃ r > 0, ∀ a : (secSc A δ h0 hmono) m,
    (secSc A δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((secSc A δ h0 hmono) 0)) →
    ‖(secSc A δ h0 hmono).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (secSc A δ h0 hmono).levelSub ⊤ m =>
      levelMap (D.uF G δ h0 hmono hus) m (a + η))
      {η | a + (η : (secSc A δ h0 hmono) m) ∈ (secSc A δ h0 hmono).lvlSet univ m} := by
  intro m
  refine ⟨1, one_pos, fun a _ _ => ?_⟩
  exact (((D.contDiff_levelMap_uF G δ h0 hmono hus m).comp (contDiff_const.add
    ((secSc A δ h0 hmono).levelSub ⊤ m).subtypeL.contDiff)).of_le (by simp)).contDiffOn

end Sc
