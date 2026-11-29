import GWMemoir.NcGenFibre
import GWMemoir.NcMapProps

/-!
# The section at an arbitrary smooth centre `u`: the block map and sc-smoothness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.28)
(p. 124), Propositions 4.7 (p. 102), 4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`,
`Q = ℝ⁴`, `J = jR4`, `ex = +`, at a smooth centre `u : S² → ℝ⁴` with no condition on `u₂`.

## The section in the frame `Φ_{u₂}`

With `a = u₂(y)`, `t = η₂(y)`, `w = u + η` (`ncMapF_general_eq`):

  `f_u(η) = Φ_a Γ(t)⁻¹ Φ_a⁻¹ ∂̄_J(w)`,  `∂̄_J(w) = Γ(a + t) f_0(w)`,

`f_0 = ncF` the section at the constant centre and `Γ(s) = Γ(·, 0)` at `s = w₂` (`ncGam`).  So
`g(η) := Φ_a⁻¹ f_u(η) = Γ(t)⁻¹ Φ_a⁻¹ Γ(a + t) f_0(u + η)` (`ncGen_g`), a form anti-linear for
`J(0)` (`ncGen_g_mem`).  On the blocks, with `p_u` the (smooth) blocks of `u`:

* `ncGen_W n v = F_n(v + p_u)` (the block map `ncBlock_FL` of `f_0`);
* `ncGen_W1 = W + (Γ − 1)(T(v + p_u)) W`, representing `∂̄_J(u + η)`;
* `ncGen_GL n v = Γ(T v)⁻¹ Φ⁻¹ W1`, representing `g(η)` (**`ncGen_isFormRep_GL`**);
* `ncGen_FL n v = Φ (ncGen_GL n v)`, representing `f_u(η)` (**`ncGen_isFormRep_FL`**).

All the multiplications are those of `GWMemoir.NonconstBlock` (`ncBlock_mulFormL`) and
`GWMemoir.NcGenFibre` (`ncGen_mulF`), so every level map is `C^∞`.

## Main results

* **`ncGen_F`**: the block representative of `f_u`, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at
  `u` (`ncGen_fibSc`), and **`ncGen_F_rep`**: `IsFormRep (f_u(η)) (ncGen_F v)` for every section
  `η` of class `(3, δ₀)` with blocks `v`.
* `ncGen_mapsTo_level`, **`ncGen_contDiff_levelMap`**: `f_u` maps level `m` to level `m`, and every
  level map is `C^∞`.
* **`ncGen_isScSmooth`**: `f_u` is sc-smooth.
* **`memoir_proposition_4_25_ncGen`**: Proposition 4.25 in memoir form (`A = 0`, `H` the section
  space).
* `ncGen_prop_4_23_2`: bullet (2) of Proposition 4.23.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `C^∞` of the multiplication with two `C^∞` arguments -/

section MulForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : ℝ → E →L[ℝ] E} (hM : ContDiff ℝ ∞ M) (hM0 : M 0 = 0) (lam : E →L[ℝ] ℝ)

/-- **`x ↦ M(T φ(x)) r(x)` is `C^∞`** for `C^∞` maps `φ`, `r` into the blocks of level `n`. -/
theorem ncGen_contDiff_mulForm {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ)
    {φ : Z → (blocks A δ h0 hmono) n} {r : Z → (fibreBlocks A δ h0 hmono) n}
    (hφ : ContDiff ℝ ∞ φ) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun z => ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n (φ z) (r z) := by
  have hc : ∀ i k k', ContDiff ℝ ∞ fun z : Z =>
      ncBlock_coefH hT G δ h0 hmono hM hM0 lam n (φ z) i k k' := fun i k k' =>
    ((SobAlg.CompC1.contDiff_compH (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_ncBlock_g hM k k') (ncBlock_g_zero hM0 k k')).comp
      (ncBlock_evalL hT G δ h0 hmono n lam i).contDiff).comp hφ
  have hb : ∀ o : Ix A, ContDiff ℝ ∞ fun z : Z =>
      ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n (φ z) o (r z) := by
    intro o
    have e : (fun z => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n (φ z) o (r z)) = fun z =>
        ∑ k', ncBlock_mulL δ h0 hmono n
          (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n (φ z) o.1 o.2.2 k')
          ((r z).1 (o.1, o.2.1, k')) := by
      funext z
      rw [ncBlock_mulBlock, _root_.sum_apply]
      rfl
    rw [e]
    refine ContDiff.sum fun k' _ => ?_
    let L : (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
      (ContinuousLinearMap.proj (o.1, o.2.1, k')).comp (ContinuousLinearMap.fst ℝ _ _)
    have hp : ContDiff ℝ ∞ fun z => (r z).1 (o.1, o.2.1, k') := L.contDiff.comp hr
    exact ((ncBlock_mulL δ h0 hmono n).contDiff.comp (hc o.1 o.2.2 k')).clm_apply hp
  have e : (fun z => ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n (φ z) (r z)) = fun z =>
      ((fun o : Ix A => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n (φ z) o (r z)),
        (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          Neck.scCylOff 2 δ h0 hmono) n)) := by
    funext z
    exact Prod.ext (funext fun o => rfl) rfl
  rw [e]
  exact (contDiff_pi.2 hb).prodMk contDiff_const

end MulForm

/-! ## 2. The section in the frame, pointwise -/

section Pointwise

/-- `M_Γ(s) = Γ(s) − Γ(0)`, `Γ(s) = Γ(w, 0)` at `s = w₂`. -/
def ncGen_MG (s : ℝ) : Euc4 →L[ℝ] Euc4 := ncGam s - ncGam 0

lemma ncGen_ncGam_zero : ncGam 0 = ContinuousLinearMap.id ℝ Euc4 := by
  ext v i
  simp [ncGam]

lemma contDiff_ncGen_MG : ContDiff ℝ ∞ ncGen_MG := contDiff_ncGam.sub contDiff_const

lemma ncGen_MG_zero : ncGen_MG 0 = 0 := sub_self _

/-- **The section at `u` in the frame `Φ_{u₂}`**: `g(η)(y) = Γ(η₂(y))⁻¹ Φ_a⁻¹ ∂̄_J(u + η)(y)`,
`a = u₂(y)`. -/
def ncGen_g (u η : Section Euc4 sphere3) : Form Euc4 sphere3 :=
  fun y => ncGinv (η y 2) ∘L ncMap_PhiInv (u y 2) ∘L sphere3.dbar jR4 (u + η) y

/-- `g(η) = Φ_a⁻¹ f_u(η)`. -/
theorem ncGen_g_eq (u η : Section Euc4 sphere3) (y : sphere3.S) :
    ncGen_g u η y = ncMap_PhiInv (u y 2) ∘L ncMapF u η y := by
  rw [ncMapF_general_eq]
  ext1 v
  simp only [ncGen_g, ContinuousLinearMap.comp_apply, ncMap_PhiInv_Phi_apply]

/-- `f_u(η) = Φ_a g(η)`. -/
theorem ncGen_Phi_g (u η : Section Euc4 sphere3) (y : sphere3.S) :
    ncMap_Phi (u y 2) ∘L ncGen_g u η y = ncMapF u η y := by
  rw [ncGen_g_eq]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, ncMap_Phi_PhiInv_apply]

/-- **`g(η)` is anti-linear for `(j, J(0))`**: it takes values in the fibre at `0`. -/
theorem ncGen_g_mem (u η : Section Euc4 sphere3) (y : sphere3.S) :
    ncGen_g u η y ∈ sphere3.antiLinearForms jR4 0 y := by
  rw [ncGen_g_eq]
  exact ncGen_PhiInv_mem (u := u) (ncMapF_mem_general u η y)

end Pointwise

/-! ## 3. The block map -/

lemma ncGen_rep_congr {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} {δ : ℕ → ℝ}
    {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {ξ ξ' : Form Euc4 sphere3}
    {w : (fibreBlocks A δ h0 hmono) 0} (h : IsFormRep ξ w) (e : ξ = ξ') : IsFormRep ξ' w := e ▸ h

section Blocks

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

/-- The blocks `p_u` of the centre, on level `n`. -/
abbrev ncGen_P (n : ℕ) : (blocks A δ h0 hmono) n := (ncFull_ptL δ h0 hmono hus n).1

lemma ncGen_toBase_P (n : ℕ) :
    (blocks A δ h0 hmono).toBase n (ncGen_P δ h0 hmono hus n) = smoothBlocks A δ h0 hmono hus :=
  toBase_smoothBlocksL A δ h0 hmono n hus

lemma ncGen_P_zero : ncGen_P (A := A) δ h0 hmono hus 0 = smoothBlocks A δ h0 hmono hus :=
  ncGen_toBase_P δ h0 hmono hus 0

/-- `f_0(u + η)` on the blocks of level `n`. -/
def ncGen_W (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ncBlock_FL G δ h0 hmono n (v + ncGen_P δ h0 hmono hus n)

/-- `∂̄_J(u + η) = Γ(a + t) f_0(u + η)` on the blocks of level `n`. -/
def ncGen_W1 (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ncGen_W G δ h0 hmono hus n v + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono contDiff_ncGen_MG
    ncGen_MG_zero (pr4 2) n (v + ncGen_P δ h0 hmono hus n) (ncGen_W G δ h0 hmono hus n v)

/-- `Φ_a⁻¹ ∂̄_J(u + η)` on the blocks of level `n`. -/
def ncGen_W2 (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulPhiInv hus A δ h0 hmono n (ncGen_W1 G δ h0 hmono hus n v)

/-- **The section at `u` in the frame `Φ_{u₂}` on the blocks of level `n`**:
`g(η) = Γ(t)⁻¹ Φ_a⁻¹ ∂̄_J(u + η)`. -/
def ncGen_GL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ncGen_W2 G δ h0 hmono hus n v + ncBlock_mulFormL sphere3_chartsOnto G δ h0 hmono
    contDiff_ncBlock_M1 ncBlock_M1_zero (pr4 2) n v (ncGen_W2 G δ h0 hmono hus n v)

/-- **The section at `u` on the blocks of level `n`**: `f_u(η) = Φ_a g(η)`. -/
def ncGen_FL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  ncGen_mulPhi hus A δ h0 hmono n (ncGen_GL G δ h0 hmono hus n v)

/-! ### Representatives -/

include hus in
lemma ncGen_isContSection_add {η : Section Euc4 sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : Euc4)) η) :
    IsContSection (fun _ : sphere3.S => (0 : Euc4)) (η + u) := by
  refine hc.add fun y => ?_
  simp only [tangentCoordChange_self (mem_extChartAt_source (0 : Euc4))]
  exact hus.continuous.continuousAt

variable {η : Section Euc4 sphere3} (hc : IsContSection (fun _ : sphere3.S => (0 : Euc4)) η)
  {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)

include hc hr in
lemma ncGen_isFormRep_W1 :
    IsFormRep (sphere3.dbar jR4 (u + η)) (ncGen_W1 G δ h0 hmono hus 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have hr' : IsRep (η + u) (v + ncGen_P δ h0 hmono hus 0) := by
    rw [ncGen_P_zero]; exact hr.add (isRep_smoothBlocks A δ h0 hmono hus)
  have hW := ncBlock_isFormRep G δ h0 hmono (ncGen_isContSection_add hus hc) hr'
  have hM := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncGen_MG
    ncGen_MG_zero (pr4 2) hnn (fun _ => rfl) hr' hW
  refine ncGen_rep_congr (hW.add hM) (funext fun y => ?_)
  rw [add_comm u η]
  ext1 e
  simp only [Pi.add_apply, add_apply, ncF_apply, ContinuousLinearMap.comp_apply, ncGen_MG,
    sub_apply, ncGen_ncGam_zero, ContinuousLinearMap.id_apply, PiLp.proj_apply]
  rw [ncMap_ncGam_ncGinv_apply]
  abel

include hc hr in
/-- **`ncGen_GL 0 v` represents `g(η) = Φ_a⁻¹ f_u(η)`.** -/
theorem ncGen_isFormRep_GL : IsFormRep (ncGen_g u η) (ncGen_GL G δ h0 hmono hus 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  have h2 := ncGen_isFormRep_mulF δ h0 hmono (ncGen_isSmoothMat_PhiInv hus)
    (ncGen_isFormRep_W1 G δ h0 hmono hus hc hr)
  have hM := ncBlock_isFormRep_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) hnn (fun _ => rfl) hr h2
  refine ncGen_rep_congr (h2.add hM) (funext fun y => ?_)
  ext1 e
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply, ncBlock_M1, sub_apply,
    ncGinv_zero, ContinuousLinearMap.id_apply, ncGen_g, ncGen_PhiInv]
  rw [show pr4 2 (η y) = η y 2 from rfl]
  abel

include hc hr in
/-- **`ncGen_FL 0 v` represents `f_u(η)`.** -/
theorem ncGen_isFormRep_FL : IsFormRep (ncMapF u η) (ncGen_FL G δ h0 hmono hus 0 v) := by
  refine ncGen_rep_congr (ncGen_isFormRep_mulF δ h0 hmono (ncGen_isSmoothMat_Phi hus)
    (ncGen_isFormRep_GL G δ h0 hmono hus hc hr)) (funext fun y => ?_)
  exact ncGen_Phi_g u η y

omit hc hr

/-! ### The fibre, the levels, continuity -/

lemma ncGen_rep_of_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ∃ η : Section Euc4 sphere3, IsContSection (fun _ : sphere3.S => (0 : Euc4)) η ∧ IsRep η v := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨η, hc, hr⟩

/-- **`g` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre at `0`.** -/
theorem ncGen_GL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncGen_GL G δ h0 hmono hus 0 v ∈ fibreSpace jR4 A δ h0 hmono := by
  obtain ⟨η, hc, hr⟩ := ncGen_rep_of_mem δ h0 hmono hv
  exact formsSub_le jR4 A δ h0 hmono
    ⟨ncGen_g u η, fun y _ => ncGen_g_mem u η y, ncGen_isFormRep_GL G δ h0 hmono hus hc hr⟩

/-- **`f_u` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre at `u`.** -/
theorem ncGen_FL_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncGen_FL G δ h0 hmono hus 0 v ∈ ncGen_fibreSpace u A δ h0 hmono :=
  ncGen_mulPhi_mem hus A δ h0 hmono (ncGen_GL_mem G δ h0 hmono hus hv)

lemma ncGen_toBase_W (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncGen_W G δ h0 hmono hus n v) =
      ncGen_W G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [ncGen_W, ncGen_W, ncBlock_toBase_FL, map_add, ncGen_toBase_P, ncGen_P_zero]

lemma ncGen_toBase_W1 (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncGen_W1 G δ h0 hmono hus n v) =
      ncGen_W1 G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  rw [ncGen_W1, ncGen_W1, map_add, ncGen_toBase_W, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    ncGen_toBase_W, map_add, ncGen_toBase_P, ncGen_P_zero]

lemma ncGen_toBase_W2 (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncGen_W2 G δ h0 hmono hus n v) =
      ncGen_W2 G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [ncGen_W2, ncGen_W2, ncGen_toBase_mulF, ncGen_toBase_W1]

/-- **Level `n` of `g` agrees with level `0` along the inclusions.** -/
theorem ncGen_toBase_GL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncGen_GL G δ h0 hmono hus n v) =
      ncGen_GL G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  rw [ncGen_GL, ncGen_GL, map_add, ncGen_toBase_W2, ncBlock_toBase_mulFormL _ _ _ _ _ _ _ _ hnn,
    ncGen_toBase_W2]

/-- **Level `n` of `f_u` agrees with level `0` along the inclusions.** -/
theorem ncGen_toBase_FL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ncGen_FL G δ h0 hmono hus n v) =
      ncGen_FL G δ h0 hmono hus 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [ncGen_FL, ncGen_FL, ncGen_toBase_mulF, ncGen_toBase_GL]

lemma ncGen_contDiff_W (n : ℕ) : ContDiff ℝ ∞ (ncGen_W G δ h0 hmono hus n) :=
  (ncFull_contDiff_FL G δ h0 hmono n).comp (contDiff_id.add contDiff_const)

lemma ncGen_contDiff_W1 (n : ℕ) : ContDiff ℝ ∞ (ncGen_W1 G δ h0 hmono hus n) :=
  (ncGen_contDiff_W G δ h0 hmono hus n).add (ncGen_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono
    contDiff_ncGen_MG ncGen_MG_zero (pr4 2) n (contDiff_id.add contDiff_const)
    (ncGen_contDiff_W G δ h0 hmono hus n))

lemma ncGen_contDiff_W2 (n : ℕ) : ContDiff ℝ ∞ (ncGen_W2 G δ h0 hmono hus n) :=
  (ncGen_mulPhiInv hus A δ h0 hmono n).contDiff.comp (ncGen_contDiff_W1 G δ h0 hmono hus n)

/-- **Every level map of `g` is `C^∞`.** -/
theorem ncGen_contDiff_GL (n : ℕ) : ContDiff ℝ ∞ (ncGen_GL G δ h0 hmono hus n) :=
  (ncGen_contDiff_W2 G δ h0 hmono hus n).add (ncGen_contDiff_mulForm sphere3_chartsOnto G δ h0
    hmono contDiff_ncBlock_M1 ncBlock_M1_zero (pr4 2) n contDiff_id
    (ncGen_contDiff_W2 G δ h0 hmono hus n))

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem ncGen_contDiff_FL (n : ℕ) : ContDiff ℝ ∞ (ncGen_FL G δ h0 hmono hus n) :=
  (ncGen_mulPhi hus A δ h0 hmono n).contDiff.comp (ncGen_contDiff_GL G δ h0 hmono hus n)

end Blocks

/-! ## 4. The map on the sc-spaces -/

section Sc

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

/-- **The block representative of `f_u`**, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`. -/
def ncGen_F (x : (secSc A δ h0 hmono) 0) : (ncGen_fibSc hus A δ h0 hmono) 0 :=
  ⟨ncGen_FL G δ h0 hmono hus 0 x.1, ncGen_FL_mem G δ h0 hmono hus x.2⟩

/-- **`ncGen_F` represents `f_u`**: `IsFormRep (f_u(η)) (ncGen_F v)` whenever `v` represents a
continuous section `η`. -/
theorem ncGen_F_rep {η : Section Euc4 sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : Euc4)) η) (x : (secSc A δ h0 hmono) 0)
    (hr : IsRep η x.1) : IsFormRep (ncMapF u η) (ncGen_F G δ h0 hmono hus x).1 :=
  ncGen_isFormRep_FL G δ h0 hmono hus hc hr

/-- **`ncGen_F 0` represents `∂̄_J u`.** -/
theorem ncGen_F_zero_rep :
    IsFormRep (sphere3.dbar jR4 u) (ncGen_F G δ h0 hmono hus 0).1 := by
  have h := ncGen_F_rep G δ h0 hmono hus (η := 0) isContSection_zero 0 isRep_zero
  rwa [ncMapF_zero] at h

lemma ncGen_FL_mem_level (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    ncGen_FL G δ h0 hmono hus n x.1 ∈
      (fibreBlocks A δ h0 hmono).levelSub (ncGen_fibreSpace u A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, ncGen_toBase_FL]
  exact ncGen_FL_mem G δ h0 hmono hus x.2

/-- `f_u` on level `n`. -/
def ncGen_Fn (n : ℕ) (x : (secSc A δ h0 hmono) n) : (ncGen_fibSc hus A δ h0 hmono) n :=
  ⟨ncGen_FL G δ h0 hmono hus n x.1, ncGen_FL_mem_level G δ h0 hmono hus n x⟩

lemma ncGen_toBase_Fn (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    (ncGen_fibSc hus A δ h0 hmono).toBase n (ncGen_Fn G δ h0 hmono hus n x) =
      ncGen_F G δ h0 hmono hus ((secSc A δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [ncGen_fibSc_coe_toBase]
  change (fibreBlocks A δ h0 hmono).toBase n (ncGen_FL G δ h0 hmono hus n x.1) =
    ncGen_FL G δ h0 hmono hus 0 ((secSc A δ h0 hmono).toBase n x).1
  rw [ncGen_toBase_FL, secSc_coe_toBase]

lemma ncGen_levelMap_eq (n : ℕ) (x : (secSc A δ h0 hmono) n) :
    levelMap (ncGen_F G δ h0 hmono hus) n x = ncGen_Fn G δ h0 hmono hus n x :=
  levelMap_eq_of_toBase_eq (ncGen_toBase_Fn G δ h0 hmono hus n x)

/-- **`f_u` maps level `m` to level `m`**: sections of class `(3+m, δ_m)` to forms of class
`(2+m, δ_m)`. -/
theorem ncGen_mapsTo_level (m : ℕ) (x : (secSc A δ h0 hmono) m) :
    ncGen_F G δ h0 hmono hus ((secSc A δ h0 hmono).toBase m x) ∈
      range ((ncGen_fibSc hus A δ h0 hmono).toBase m) :=
  ⟨ncGen_Fn G δ h0 hmono hus m x, ncGen_toBase_Fn G δ h0 hmono hus m x⟩

theorem ncGen_contDiff_Fn (n : ℕ) : ContDiff ℝ ∞ (ncGen_Fn G δ h0 hmono hus n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub
      (ncGen_fibreSpace u A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (ncGen_isClosed_fibreSpace A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (ncGen_fibreSpace u A δ h0 hmono) n).subtypeₗᵢ ?_
  exact (ncGen_contDiff_FL G δ h0 hmono hus n).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem ncGen_contDiff_levelMap (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (ncGen_F G δ h0 hmono hus) m) := by
  rw [funext (ncGen_levelMap_eq G δ h0 hmono hus m)]
  exact ncGen_contDiff_Fn G δ h0 hmono hus m

/-- **`f_u` is sc-smooth** at every smooth centre `u` (Proposition 1.2.4 of the book). -/
theorem ncGen_isScSmooth : IsScSmooth univ (ncGen_F G δ h0 hmono hus) :=
  ncMap_isScSmooth_of (ncGen_mapsTo_level G δ h0 hmono hus) (ncGen_contDiff_levelMap G δ h0 hmono hus)

/-- The level derivatives of `f_u` are the derivatives of its level maps. -/
theorem ncGen_levelDeriv_eq (m : ℕ) (x : (secSc A δ h0 hmono) (m + 1)) :
    levelDeriv (scDeriv univ (ncGen_F G δ h0 hmono hus)) m x =
      fderiv ℝ (levelMap (ncGen_F G δ h0 hmono hus) m) ((secSc A δ h0 hmono).incl m x) :=
  ncMap_levelDeriv_of (ncGen_mapsTo_level G δ h0 hmono hus)
    (ncGen_contDiff_levelMap G δ h0 hmono hus) m x

/-- **Memoir Proposition 4.25, p. 121, at an arbitrary smooth centre `u`** (`A = 0`, `H` the
section space). -/
theorem memoir_proposition_4_25_ncGen : Prop_4_25 univ (ncGen_F G δ h0 hmono hus) ⊥ ⊤ := by
  have h := ncMap_prop_4_25_shift (secSc A δ h0 hmono).smooth.zero_mem
    (ncGen_mapsTo_level G δ h0 hmono hus) (ncGen_contDiff_levelMap G δ h0 hmono hus)
  have e : ncMap_shift (ncGen_F G δ h0 hmono hus) 0 = ncGen_F G δ h0 hmono hus :=
    funext fun x => by simp only [ncMap_shift, add_zero]
  rwa [e] at h

/-- Bullet (2) of Proposition 4.23 at the centre `u`: `η ↦ f_u(η)` is `C¹` on every level (indeed
`C^∞`). -/
theorem ncGen_prop_4_23_2 : ∀ m : ℕ, ∃ r > 0, ∀ a : (secSc A δ h0 hmono) m,
    (secSc A δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((secSc A δ h0 hmono) 0)) →
    ‖(secSc A δ h0 hmono).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (secSc A δ h0 hmono).levelSub ⊤ m =>
      levelMap (ncGen_F G δ h0 hmono hus) m (a + η))
      {η | a + (η : (secSc A δ h0 hmono) m) ∈ (secSc A δ h0 hmono).lvlSet univ m} := by
  intro m
  refine ⟨1, one_pos, fun a _ _ => ?_⟩
  exact (((ncGen_contDiff_levelMap G δ h0 hmono hus m).comp (contDiff_const.add
    ((secSc A δ h0 hmono).levelSub ⊤ m).subtypeL.contDiff)).of_le (by simp)).contDiffOn

end Sc

end GWMemoir
