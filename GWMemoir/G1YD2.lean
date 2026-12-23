import GWMemoir.G1YD1
import GWMemoir.G1YA5
import GWMemoir.GwIsoLenRedStruct
import GWMemoir.NodeQBase

/-!
# The section spaces at the self-node divided by the constant lattice sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2–3.3, at the self-node of
`sphereNode`, for maps into `Q = E / Λ`.

* `g1yd_cst c ∈ H^{3,δ₀}_c`: the constant section `c`; `g1yd_eta_cst`, `g1yd_eta_add_cst`,
  `g1yd_u_add_cst` (`⊕_a (η + c) = ⊕_a η + c`), `g1yd_cst_mem_smooth`, `g1yd_cst_bound`.
* The constants lie in every fibre `K_a` (`g1yd_proj_cst`) and are fixed by the group `ℤ/2`
  (`g1yd_actG_cst`) and by the operators of `SL₂(ℤ)` on `K_{a_*}` (`g1yd_slOp_cst`).
* **`g1ydCst L`**: the group `{(0, λ) : λ ∈ Λ}` of translations of a set `O ⊆ ℂ ⊕ H^{3,δ₀}_c` which
  is preserved by adding constant sections, as a `G1ydLat`.
* The node chart: `G1ydNO = {(a, [v]) : |a| < a₁, v ∈ K_a}`, **`g1ydNPoly`**, `g1ydNP` the
  projection (a local sc-diffeomorphism), second countable, with the action of `ℤ/2`
  (`g1ydNAct`, `g1ydNAct_smooth`).
* The torus chart: `G1ydTO = {(τ, [w]) : Re τ > 0, w ∈ K_{a_*}}`, **`g1ydTPoly`**, `g1ydTP`, second
  countable, with the action of `SL₂(ℤ)` (`g1ydTAct`, `g1ydTAct_smooth`).
* `g1yd_trans_add`: the transition `(a, v) ↦ (τ(a), w(a, v))` commutes with the constants;
  **`g1yd_trans_exists`**: it descends to an sc-diffeomorphism between open sets of the node chart
  and of the torus chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The constant sections -/

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD

lemma g1yd_constBlocks_mem (c : E) :
    constBlocks A δ h0 hmono c ∈ sectionSpace A δ h0 hmono :=
  Submodule.le_topologicalClosure _ (constBlocks_mem A δ h0 hmono c)

/-- The point of `H^{3,δ₀}_c` of the constant section `c`. -/
def g1yd_cst0 (c : E) : SE 0 :=
  ⟨constBlocks A δ h0 hmono c, (ScBanach.mem_levelSub _).2 (g1yd_constBlocks_mem c)⟩

/-- `η_v = c` for the constant section. -/
lemma g1yd_eta_cst0 (c : E) : gwIsoU_eta hD (g1yd_cst0 hD c) = fun _ => c :=
  gwIsoU_eq_of_isRep (gwIsoU_eta_spec hD _).1
    ((nodeQ_isContSection_const (0 : E) _).2 continuous_const) (gwIsoU_eta_spec hD _).2.2
    (isRep_constBlocks A c)

/-- **The constant sections** `E → H^{3,δ₀}_c`. -/
def g1yd_cst : E →ₗ[ℝ] SE 0 where
  toFun := g1yd_cst0 hD
  map_add' c c' := gwIsoU_eta_inj hD (by
    rw [gwIsoIC_eta_add, g1yd_eta_cst0, g1yd_eta_cst0, g1yd_eta_cst0]; rfl)
  map_smul' t c := gwIsoU_eta_inj hD (by
    rw [RingHom.id_apply, gwIsoIC_eta_smul, g1yd_eta_cst0, g1yd_eta_cst0]; rfl)

/-- `η_v = c` for the constant section. -/
theorem g1yd_eta_cst (c : E) : gwIsoU_eta hD (g1yd_cst hD c) = fun _ => c := g1yd_eta_cst0 hD c

/-- `η_{v + c} = η_v + c`. -/
theorem g1yd_eta_add_cst (v : SE 0) (c : E) :
    gwIsoU_eta hD (v + g1yd_cst hD c) = fun y => gwIsoU_eta hD v y + c := by
  rw [gwIsoIC_eta_add, g1yd_eta_cst]
  rfl

/-- `⊕_a η_{v + c} = ⊕_a η_v + c`. -/
theorem g1yd_u_add_cst (β : ℝ → ℝ) (a : ℂ) (v : SE 0) (c : E) (y : gwIsoT_Sa a) :
    gwIsoG_u β a (gwIsoU_eta hD (v + g1yd_cst hD c)) y = gwIsoG_u β a (gwIsoU_eta hD v) y + c := by
  have e := congrFun ((congrArg (gwIsoG_u β a) (gwIsoIC_eta_add hD v (g1yd_cst hD c))).trans
    (gwIsoIC_u_add (gwIsoU_eta hD v) (gwIsoU_eta hD (g1yd_cst hD c)))) y
  refine e.trans (congrArg (gwIsoG_u β a (gwIsoU_eta hD v) y + ·) ?_)
  exact congrFun ((congrArg (gwIsoG_u β a) (g1yd_eta_cst hD c)).trans (gwIsoG_u_const β a c)) y

theorem g1yd_cst_injective : Injective (g1yd_cst hD) := fun c c' h => by
  have := congrArg (gwIsoU_eta hD) h
  rw [g1yd_eta_cst, g1yd_eta_cst] at this
  exact congrFun this (pt 0)

/-- `‖c‖ ≤ K ‖c‖_{H^{3,δ₀}_c}`. -/
theorem g1yd_cst_bound : ∃ K > 0, ∀ c : E, ‖c‖ ≤ K * ‖g1yd_cst hD c‖ := by
  let f := g1yd_cst hD
  let e := (LinearEquiv.ofInjective f (g1yd_cst_injective hD)).toContinuousLinearEquiv
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, by positivity, fun c => ?_⟩
  have h1 : c = e.symm (e c) := (e.symm_apply_apply c).symm
  have h2 : ‖e c‖ = ‖f c‖ := rfl
  calc ‖c‖ = ‖e.symm.toContinuousLinearMap (e c)‖ := by
        rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e c‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ‖f c‖ := by
        rw [h2]; gcongr; linarith

/-- The constant section on level `m`. -/
def g1yd_cstBlk (m : ℕ) (c : E) : (blocks A δ h0 hmono) m :=
  (fun ik => toH (3 + m) (Neck.δ_nonneg δ h0 hmono m) (isTest_bumpPer (crd ik.2 c)),
    fun jk => (crd jk.2 c, 0))

lemma g1yd_toBase_cstBlk (m : ℕ) (c : E) :
    (blocks A δ h0 hmono).toBase m (g1yd_cstBlk m c) = constBlocks A δ h0 hmono c := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    exact val_blocks_toBase m _ ik
  · rw [neck_blocks_toBase]
    exact Prod.ext rfl (map_zero _)

/-- **The constant sections are smooth points.** -/
theorem g1yd_cst_mem_smooth (c : E) : g1yd_cst hD c ∈ (SE).smooth :=
  (ScScale.mem_smooth_iff _).2 fun m =>
    gwIsoMixL_onLvl_of_blocks hD m (g1yd_cst hD c) (g1yd_cstBlk m c) (g1yd_toBase_cstBlk m c)

include hδ0 in
/-- **The constants lie in every fibre `K_a`**: `π_a c = c` for `|a| < a₁`. -/
theorem g1yd_proj_cst {a : ℂ} (ha : ‖a‖ < gwIsoKP_a1 A hF) (c : E) :
    gwIsoLS_proj S j hβ hF hD a (g1yd_cst hD c) = g1yd_cst hD c := by
  have h2 := gwIsoKP_a1_half hF ha
  have h3 : ‖gwIsoLen_rho a‖ < 1 / 2 := (gwIsoLen_norm_rho_le a).trans_lt h2
  suffices h : (a, g1yd_cst hD c) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core from h.2
  refine (gwIsoLS_core_iff S j hβ hF hD hδ0 a _).2 ⟨ha, (gwIsoLS_K_rho S j hβ h2 _).1 ?_⟩
  by_cases hr : gwIsoLen_rho a = 0
  · rw [hr]
    exact (gwIsoK_K_zero S j hβ _).2 (g1yd_constBlocks_mem c)
  · refine (gwIsoK_K_iff_anti S j hβ hr h3 _).2 ⟨g1yd_constBlocks_mem c, fun k =>
      gwIsoK_anti_of_const hβ _ _ _ ?_ ?_⟩
    · change gwIsoK_qP δ h0 hmono 0 0 = 0
      exact map_zero _
    · change gwIsoK_qN δ h0 hmono 0 (reflH 0 0 0) = 0
      rw [map_zero, map_zero]

/-- **The constants are fixed by `ℤ/2`.** -/
theorem g1yd_actG_cst (g : Multiplicative (ZMod 2)) (c : E) :
    gwIso_actG A S δ h0 hmono g 0 (g1yd_cst hD c) = g1yd_cst hD c :=
  gwIsoU_eta_inj hD (by rw [gwIsoU_eta_act S hD, g1yd_eta_cst]; rfl)

/-- The point `g v` of `H^{3,δ₀}_c`, `g ∈ ℤ/2`. -/
abbrev g1yd_act (g : Multiplicative (ZMod 2)) (v : SE 0) : SE 0 := gwIso_actG A S δ h0 hmono g 0 v

/-- `g (v + c) = g v + c` for `g ∈ ℤ/2`. -/
theorem g1yd_actG_add_cst (g : Multiplicative (ZMod 2)) (v : SE 0) (c : E) :
    g1yd_act S hD g (v + g1yd_cst hD c) = g1yd_act S hD g v + g1yd_cst hD c :=
  (map_add (gwIso_actG A S δ h0 hmono g 0) v (g1yd_cst hD c)).trans
    (congrArg (g1yd_act S hD g v + ·) (g1yd_actG_cst S hD g c))

/-- The constant `c` as a map on `S¹ × S¹`. -/
theorem g1yd_G_cst {a : ℂ} (ha0 : a ≠ 0) (hlt : ‖a‖ < 1 / 2) (c : E) :
    g1ya_G hD β ha0 hlt (g1yd_cst hD c) = fun _ => c := by
  funext t
  exact congrFun ((congrArg (gwIsoG_u β a) (g1yd_eta_cst hD c)).trans (gwIsoG_u_const β a c)) _

/-- `⊕_a η_{v + c} = ⊕_a η_v + c` on `S¹ × S¹`. -/
theorem g1yd_G_add_cst {a : ℂ} (ha0 : a ≠ 0) (hlt : ‖a‖ < 1 / 2) (v : SE 0) (c : E) (t : G1yaT) :
    g1ya_G hD β ha0 hlt (v + g1yd_cst hD c) t = g1ya_G hD β ha0 hlt v t + c :=
  (congrFun (map_add (g1ya_G hD β ha0 hlt) v (g1yd_cst hD c)) t).trans
    (congrArg (g1ya_G hD β ha0 hlt v t + ·) (congrFun (g1yd_G_cst hD ha0 hlt c) t))

section Op

variable {a a' : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)
  (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF)

/-- **The operators `(⊕_{a'})⁻¹ ∘ Φ* ∘ ⊕_a` fix the constants.** -/
theorem g1yd_op_cst {Φ : G1yaT → G1yaT} (hΦ : G1yaLoc Φ) (c : E) :
    g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ 0 (g1yd_cst hD c) = g1yd_cst hD c := by
  refine (g1ya_op_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ _ _).2
    ⟨g1yd_proj_cst S j hD hF hδ0 hβ ha1' c, ?_⟩
  rw [g1yd_G_cst, g1yd_G_cst]
  rfl

/-- **The constants are fixed by the operators of `SL₂(ℤ)`.** -/
theorem g1yd_slOp_cst (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (c : E) :
    g1ya_slOp S j hD hS hF hδ0 hβ ha0 ha1 M 0 (g1yd_cst hD c) = g1yd_cst hD c :=
  g1yd_op_cst S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 _ c

theorem g1yd_slOp_add_cst (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : SE 0) (c : E) :
    g1ya_slOp S j hD hS hF hδ0 hβ ha0 ha1 M 0 (v + g1yd_cst hD c) =
      g1ya_slOp S j hD hS hF hδ0 hβ ha0 ha1 M 0 v + g1yd_cst hD c :=
  (map_add (g1ya_slOp S j hD hS hF hδ0 hβ ha0 ha1 M 0) v (g1yd_cst hD c)).trans
    (congrArg (g1ya_slOp S j hD hS hF hδ0 hβ ha0 ha1 M 0 v + ·)
      (g1yd_slOp_cst S j hD hS hF hδ0 hβ ha0 ha1 M c))

end Op

end Const

/-! ## 2. The lattice of the constant sections in `ℂ ⊕ H^{3,δ₀}_c` -/

section Lat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : SectionsDense A δ h0 hmono)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- `λ ↦ (0, λ)`. -/
def g1yd_inr : E →+ ((ScBanach.const ℂ).prod SE) 0 :=
  (AddMonoidHom.inr ℂ (SE 0)).comp (g1yd_cst hD).toAddMonoidHom

lemma g1yd_inr_apply (c : E) : g1yd_inr hD c = ((0 : ℂ), g1yd_cst hD c) := rfl

variable {hD} in
/-- **The group `{(0, λ) : λ ∈ Λ}`** of translations of a set `O` of pairs `(p, v)` which is
preserved by adding constant sections to `v`. -/
def g1ydCst {O : Set (((ScBanach.const ℂ).prod SE) 0)}
    (hO : ∀ (p : ℂ) (v : SE 0) (c : E), (p, v) ∈ O → (p, v + g1yd_cst hD c) ∈ O) :
    G1ydLat ((ScBanach.const ℂ).prod SE) O where
  Γ := L.Λ.map (g1yd_inr hD)
  sep := by
    obtain ⟨K, hK, hb⟩ := g1yd_cst_bound hD
    refine ⟨K⁻¹, inv_pos.2 hK, ?_⟩
    rintro _ ⟨l, hl, rfl⟩ hne
    have hl0 : l ≠ 0 := fun h => hne (by rw [h]; exact map_zero _)
    have h1 := L.sep l hl hl0
    have h2 := hb l
    have h3 : ‖g1yd_cst hD l‖ ≤ ‖g1yd_inr hD l‖ := norm_snd_le ((0 : ℂ), g1yd_cst hD l)
    refine le_trans ?_ h3
    rw [inv_le_iff_one_le_mul₀ hK]
    linarith
  smooth := by
    rintro _ ⟨l, -, rfl⟩
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨w, hw⟩ := (ScScale.mem_smooth_iff _).1 (g1yd_cst_mem_smooth hD l) m
    refine ⟨((0 : ℂ), w), ?_⟩
    rw [ScBanach.prod_toBase]
    exact Prod.ext (map_zero _) hw
  add_mem := by
    rintro ⟨p, v⟩ hv _ ⟨l, -, rfl⟩
    have := hO p v l hv
    have e : ((p, v) : ((ScBanach.const ℂ).prod SE) 0) + g1yd_inr hD l = (p, v + g1yd_cst hD l) :=
      Prod.ext (add_zero _) rfl
    exact (congrArg (· ∈ O) e).mpr this

variable {L} in
/-- **`[(p, v)] = [(p', v')]` exactly when `p = p'` and `v' = v + λ`, `λ ∈ Λ`.** -/
theorem g1ydCst_eq_iff {O : Set (((ScBanach.const ℂ).prod SE) 0)}
    (hO : ∀ (p : ℂ) (v : SE 0) (c : E), (p, v) ∈ O → (p, v + g1yd_cst hD c) ∈ O)
    (x y : ULift.{1} O) : g1ydP (g1ydCst L hO) x = g1ydP (g1ydCst L hO) y ↔
      x.down.1.1 = y.down.1.1 ∧ ∃ l ∈ L.Λ, y.down.1.2 = x.down.1.2 + g1yd_cst hD l := by
  rw [g1ydP_eq_iff]
  constructor
  · rintro ⟨l, hl, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact ⟨(sub_eq_zero.1 h1.symm).symm, l, hl, (add_eq_of_eq_sub' h2).symm⟩
  · rintro ⟨h1, l, hl, h2⟩
    refine ⟨l, hl, Prod.ext ?_ ?_⟩
    · exact (sub_eq_zero.2 h1.symm).symm
    · exact (sub_eq_of_eq_add' h2).symm

/-- A translation by `Γ` is a translation by some `λ ∈ Λ` in the second factor. -/
theorem g1ydCst_exists {O : Set (((ScBanach.const ℂ).prod SE) 0)}
    (hO : ∀ (p : ℂ) (v : SE 0) (c : E), (p, v) ∈ O → (p, v + g1yd_cst hD c) ∈ O)
    (γ : (g1ydCst L hO).Γ) : ∃ l ∈ L.Λ, γ.1 = ((0 : ℂ), g1yd_cst hD l) := by
  obtain ⟨_, l, hl, rfl⟩ := γ
  exact ⟨l, hl, rfl⟩

end Lat

/-! ## 3. The node chart -/

section Node

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ

/-- The core is preserved by adding constants. -/
theorem g1yd_node_add (a : ℂ) (v : SE 0) (c : E) (h : (a, v) ∈ KK) :
    (a, v + g1yd_cst hD c) ∈ KK := by
  refine ⟨h.1, ?_⟩
  change gwIsoLS_proj S j hβ hF hD a (v + g1yd_cst hD c) = v + g1yd_cst hD c
  rw [map_add, g1yd_proj_cst S j hD hF hδ0 hβ h.1]
  exact congrArg (· + g1yd_cst hD c) h.2

/-- The constant sections with values in `Λ` acting on the core `{(a, v)}`. -/
def g1ydNLat : G1ydLat ((ScBanach.const ℂ).prod SE) KK := g1ydCst L (g1yd_node_add S j hD hF hδ0 hβ)

/-- **The points `(a, [v])` of the node chart**: `|a| < a₁`, `v ∈ K_a` modulo `Λ`. -/
abbrev G1ydNO : Type 1 := G1ydQ (g1ydNLat L S j hD hF hδ0 hβ)

/-- The projection `(a, v) ↦ (a, [v])`. -/
def g1ydNP : ON → G1ydNO L S j hD hF hδ0 hβ := g1ydP (g1ydNLat L S j hD hF hδ0 hβ)

/-- **The node chart as an M-polyfold.** -/
def g1ydNPoly : MPolyfold (G1ydNO L S j hD hF hδ0 hβ) :=
  g1ydPoly (g1ydNLat L S j hD hF hδ0 hβ) (gwIsoLS_isScRetract_core S j hβ hF hD hδ0)
    (gwIsoLF_o0 S j hD hF hδ0 hβ)

theorem g1ydNP_surjective : Surjective (g1ydNP L S j hD hF hδ0 hβ) := g1ydP_surjective _

/-- **`(a, v) ↦ (a, [v])` is a local sc-diffeomorphism.** -/
theorem g1ydNP_isLocalScDiffeo : (gwIsoLF_poly S j hD hF hδ0 hβ).IsLocalScDiffeo
    (g1ydNPoly L S j hD hF hδ0 hβ) (g1ydNP L S j hD hF hδ0 hβ) :=
  g1ydP_isLocalScDiffeo _ _ _

theorem g1ydNP_eq_iff (x y : ON) : g1ydNP L S j hD hF hδ0 hβ x = g1ydNP L S j hD hF hδ0 hβ y ↔
    x.down.1.1 = y.down.1.1 ∧ ∃ l ∈ L.Λ, y.down.1.2 = x.down.1.2 + g1yd_cst hD l :=
  g1ydCst_eq_iff hD (g1yd_node_add S j hD hF hδ0 hβ) x y

theorem g1ydN_secondCountable : SecondCountableTopology (G1ydNO L S j hD hF hδ0 hβ) :=
  g1yd_secondCountable _ (scSC_prod (scSC_const ℂ) (scSC_sectionSc hD) 0)

/-- The parameter `a` of a point `(a, [v])`. -/
def g1ydNa (z : G1ydNO L S j hD hF hδ0 hβ) : ℂ :=
  (g1ydNP_surjective L S j hD hF hδ0 hβ z).choose.down.1.1

theorem g1ydNa_mk (x : ON) : g1ydNa L S j hD hF hδ0 hβ (g1ydNP L S j hD hF hδ0 hβ x) = x.down.1.1 :=
  ((g1ydNP_eq_iff L S j hD hF hδ0 hβ _ _).1
    (g1ydNP_surjective L S j hD hF hδ0 hβ (g1ydNP L S j hD hF hδ0 hβ x)).choose_spec).1

theorem g1ydNa_continuous : Continuous (g1ydNa L S j hD hF hδ0 hβ) := by
  have hq : Topology.IsQuotientMap (g1ydNP L S j hD hF hδ0 hβ) :=
    (g1ydP_isOpenMap _).isQuotientMap (g1ydP_continuous _) (g1ydP_surjective _)
  refine hq.continuous_iff.2 ?_
  have e : g1ydNa L S j hD hF hδ0 hβ ∘ g1ydNP L S j hD hF hδ0 hβ = fun x : ON => x.down.1.1 :=
    funext (g1ydNa_mk L S j hD hF hδ0 hβ)
  rw [e]
  exact continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

/-- `ℤ/2` commutes with the constants on the node chart. -/
theorem g1ydN_act_add (g : GwIsoUG) (x : ON) (γ : (g1ydNLat L S j hD hF hδ0 hβ).Γ) :
    letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
    g • g1ydAdd (g1ydNLat L S j hD hF hδ0 hβ) x γ =
      g1ydAdd (g1ydNLat L S j hD hF hδ0 hβ) (g • x) γ := by
  obtain ⟨l, -, hγ⟩ := g1ydCst_exists L hD (g1yd_node_add S j hD hF hδ0 hβ) γ
  refine ULift.ext _ _ (Subtype.ext ?_)
  refine Prod.ext rfl ?_
  change g1yd_act S hD g.down (x.down.1.2 + γ.1.2) = g1yd_act S hD g.down x.down.1.2 + γ.1.2
  rw [show γ.1.2 = g1yd_cst hD l from congrArg Prod.snd hγ]
  exact g1yd_actG_add_cst S hD g.down x.down.1.2 l

theorem g1ydN_resp : letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
    G1ydResp (g1ydNLat L S j hD hF hδ0 hβ) GwIsoUG :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydResp_of_add (g1ydN_act_add L S j hD hF hδ0 hβ)

/-- **The action of `ℤ/2` on the node chart**: `g (a, [v]) = (a, [g v])`. -/
@[reducible] def g1ydNAct : MulAction GwIsoUG (G1ydNO L S j hD hF hδ0 hβ) :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydMulAction (g1ydN_resp L S j hD hF hδ0 hβ)

theorem g1ydNAct_mk (g : GwIsoUG) (x : ON) :
    letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
    letI := g1ydNAct L S j hD hF hδ0 hβ
    g • g1ydNP L S j hD hF hδ0 hβ x = g1ydNP L S j hD hF hδ0 hβ (g • x) :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydSmul_mk (g1ydN_resp L S j hD hF hδ0 hβ) g x

/-- **`ℤ/2` acts on the node chart by sc-smooth maps.** -/
theorem g1ydNAct_smooth (g : GwIsoUG) :
    letI := g1ydNAct L S j hD hF hδ0 hβ
    (g1ydNPoly L S j hD hF hδ0 hβ).IsScSmoothMap (g1ydNPoly L S j hD hF hδ0 hβ) fun z => g • z :=
  letI := gwIsoLF_mulAction S j hD hF hδ0 hβ
  g1ydMulAction_smooth _ _ (g1ydN_resp L S j hD hF hδ0 hβ) (gwIsoLF_smooth_smul S j hD hF hδ0 hβ) g

end Node

/-! ## 4. The torus chart -/

section Torus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ
local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KT" => ScSplicing.core (g1ya_torSplicing S j hD hF hδ0 hβ hc1)
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1

/-- The torus chart is preserved by adding constants. -/
theorem g1yd_tor_add (τ : ℂ) (w : SE 0) (e : E) (h : (τ, w) ∈ KT) :
    (τ, w + g1yd_cst hD e) ∈ KT := by
  obtain ⟨h1, h2⟩ := (g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 τ w).1 h
  refine (g1ya_tor_mem_iff S j hD hF hδ0 hβ hc1 _ _).2 ⟨h1, ?_⟩
  rw [map_add, g1yd_proj_cst S j hD hF hδ0 hβ hc1, h2]

/-- The constant sections with values in `Λ` acting on the torus chart `{(τ, w)}`. -/
def g1ydTLat : G1ydLat ((ScBanach.const ℂ).prod SE) KT :=
  g1ydCst L (g1yd_tor_add S j hD hF hδ0 hβ hc1)

/-- **The points `(τ, [w])` of the torus chart**: `Re τ > 0`, `w ∈ K_{a_*}` modulo `Λ`. -/
abbrev G1ydTO : Type 1 := G1ydQ (g1ydTLat L S j hD hF hδ0 hβ hc1)

/-- The projection `(τ, w) ↦ (τ, [w])`. -/
def g1ydTP : OT → G1ydTO L S j hD hF hδ0 hβ hc1 := g1ydP (g1ydTLat L S j hD hF hδ0 hβ hc1)

/-- **The torus chart `{Re τ > 0} × K_{a_*} / Λ` as an M-polyfold.** -/
def g1ydTPoly : MPolyfold (G1ydTO L S j hD hF hδ0 hβ hc1) :=
  g1ydPoly (g1ydTLat L S j hD hF hδ0 hβ hc1) (g1ya_tor_isScRetract S j hD hF hδ0 hβ hc1)
    (g1ya_tor_o0 S j hD hF hδ0 hβ hc1)

theorem g1ydTP_surjective : Surjective (g1ydTP L S j hD hF hδ0 hβ hc1) := g1ydP_surjective _

/-- **`(τ, w) ↦ (τ, [w])` is a local sc-diffeomorphism.** -/
theorem g1ydTP_isLocalScDiffeo : (g1ya_torPoly S j hD hF hδ0 hβ hc1).IsLocalScDiffeo
    (g1ydTPoly L S j hD hF hδ0 hβ hc1) (g1ydTP L S j hD hF hδ0 hβ hc1) :=
  g1ydP_isLocalScDiffeo _ _ _

theorem g1ydTP_eq_iff (x y : OT) :
    g1ydTP L S j hD hF hδ0 hβ hc1 x = g1ydTP L S j hD hF hδ0 hβ hc1 y ↔
      x.down.1.1 = y.down.1.1 ∧ ∃ l ∈ L.Λ, y.down.1.2 = x.down.1.2 + g1yd_cst hD l :=
  g1ydCst_eq_iff hD (g1yd_tor_add S j hD hF hδ0 hβ hc1) x y

theorem g1ydT_secondCountable : SecondCountableTopology (G1ydTO L S j hD hF hδ0 hβ hc1) :=
  g1yd_secondCountable _ (scSC_prod (scSC_const ℂ) (scSC_sectionSc hD) 0)

/-- `SL₂(ℤ)` commutes with the constants on the torus chart. -/
theorem g1ydT_act_add (M : SL2) (x : OT) (γ : (g1ydTLat L S j hD hF hδ0 hβ hc1).Γ) :
    letI := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
    M • g1ydAdd (g1ydTLat L S j hD hF hδ0 hβ hc1) x γ =
      g1ydAdd (g1ydTLat L S j hD hF hδ0 hβ hc1) (M • x) γ := by
  obtain ⟨l, -, hγ⟩ := g1ydCst_exists L hD (g1yd_tor_add S j hD hF hδ0 hβ hc1) γ
  have hγ1 : γ.1.1 = (0 : ℂ) := congrArg Prod.fst hγ
  have hγ2 : γ.1.2 = g1yd_cst hD l := congrArg Prod.snd hγ
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))
  · change g1ya_mob M ((x.down.1.1 : ℂ) + γ.1.1) = g1ya_mob M x.down.1.1 + γ.1.1
    rw [hγ1, add_zero, add_zero]
  · change g1ya_slOp S j hD hS hF hδ0 hβ hc0 hc1 M 0 (x.down.1.2 + γ.1.2) =
      g1ya_slOp S j hD hS hF hδ0 hβ hc0 hc1 M 0 x.down.1.2 + γ.1.2
    rw [hγ2]
    exact g1yd_slOp_add_cst S j hD hS hF hδ0 hβ hc0 hc1 M x.down.1.2 l

theorem g1ydT_resp : letI := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
    G1ydResp (g1ydTLat L S j hD hF hδ0 hβ hc1) SL2 :=
  letI := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
  g1ydResp_of_add (g1ydT_act_add L S j hD hS hF hδ0 hβ hc0 hc1)

/-- **The action of `SL₂(ℤ)` on the torus chart**: `M (τ, [w]) = (M · τ, [P_{M⁻¹} w])`. -/
@[reducible] def g1ydTAct : MulAction SL2 (G1ydTO L S j hD hF hδ0 hβ hc1) :=
  letI := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
  g1ydMulAction (g1ydT_resp L S j hD hS hF hδ0 hβ hc0 hc1)

theorem g1ydTAct_mk (M : SL2) (x : OT) :
    letI := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
    letI := g1ydTAct L S j hD hS hF hδ0 hβ hc0 hc1
    M • g1ydTP L S j hD hF hδ0 hβ hc1 x = g1ydTP L S j hD hF hδ0 hβ hc1 (M • x) :=
  letI := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
  g1ydSmul_mk (g1ydT_resp L S j hD hS hF hδ0 hβ hc0 hc1) M x

/-- **`SL₂(ℤ)` acts on the torus chart by sc-smooth maps.** -/
theorem g1ydTAct_smooth (M : SL2) :
    letI := g1ydTAct L S j hD hS hF hδ0 hβ hc0 hc1
    (g1ydTPoly L S j hD hF hδ0 hβ hc1).IsScSmoothMap (g1ydTPoly L S j hD hF hδ0 hβ hc1)
      fun z => M • z :=
  letI := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
  g1ydMulAction_smooth _ _ (g1ydT_resp L S j hD hS hF hδ0 hβ hc0 hc1)
    (g1ya_torAct_smooth S j hD hS hF hδ0 hβ hc0 hc1) M

end Torus

/-! ## 5. The transition from the node chart to the torus chart -/

section Trans

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ON" => gwIsoLF_O S j hD hF hδ0 hβ
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1

include hS hδ0 in
/-- `w_{a₀}(a, v + e) = w_{a₀}(a, v) + e` for constants `e`. -/
theorem g1yd_w_add_cst {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) (e : E) :
    gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v + g1yd_cst hD e) =
      gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v) + g1yd_cst hD e := by
  obtain ⟨h1, h2⟩ := (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW v _).1 rfl
  refine (gwIsoMix_rel_iff S j hD hS hF hδ0 hβ ha0 ha1 hW _ _).2 ⟨?_, fun x => ?_⟩
  · rw [map_add, h1, g1yd_proj_cst S j hD hF hδ0 hβ ha1]
  · exact (g1yd_u_add_cst hD β a₀ _ e _).trans
      ((congrArg (· + e) (h2 x)).trans (g1yd_u_add_cst hD β a v e x).symm)

/-- **The transition commutes with the constants**: `(a, v + e) ↦ (τ(a), w(a, v) + e)`. -/
theorem g1yd_trans_add {a : ℂ} (hW : a ∈ gwIsoPa_W a₀) (v : SE 0) (e : E) :
    g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 (a, v + g1yd_cst hD e) =
      ((g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 (a, v)).1,
        (g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 (a, v)).2 + g1yd_cst hD e) := by
  refine Prod.ext rfl ?_
  change g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id 0
      (gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v + g1yd_cst hD e)) =
    g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1 g1ya_loc_id 0
      (gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)) + g1yd_cst hD e
  rw [g1yd_w_add_cst S j hD hS hF hδ0 hβ ha0 ha1 hW, map_add,
    g1yd_op_cst S j hD hS hF hδ0 hβ ha0 ha1 hc0 hc1]

/-- The transition respects the classes modulo `Λ`, in both directions. -/
theorem g1yd_trans_resp (x y : ON) (hx : x ∈ g1ya_dom S j hD hF hδ0 hβ a₀)
    (hy : y ∈ g1ya_dom S j hD hF hδ0 hβ a₀) :
    g1ydNP L S j hD hF hδ0 hβ x = g1ydNP L S j hD hF hδ0 hβ y ↔
      g1ydTP L S j hD hF hδ0 hβ hc1 (g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 x) =
        g1ydTP L S j hD hF hδ0 hβ hc1 (g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 y) := by
  have key : ∀ x ∈ g1ya_dom S j hD hF hδ0 hβ a₀, ∀ y ∈ g1ya_dom S j hD hF hδ0 hβ a₀, ∀ l : E,
      (y.down.1 = (x.down.1.1, x.down.1.2 + g1yd_cst hD l) →
        g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 y.down.1 =
          ((g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 x.down.1).1,
            (g1ya_fwA S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 x.down.1).2 + g1yd_cst hD l)) :=
    fun x hx y _ l h => by
      rw [h]
      exact g1yd_trans_add S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hx x.down.1.2 l
  rw [g1ydNP_eq_iff, g1ydTP_eq_iff, g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hx,
    g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hy]
  constructor
  · rintro ⟨h1, l, hl, h2⟩
    have e := key x hx y hy l (Prod.ext h1.symm h2)
    exact ⟨(congrArg Prod.fst e).symm, l, hl, congrArg Prod.snd e⟩
  · rintro ⟨h1, l, hl, h2⟩
    let y' : ON := ULift.up ⟨(x.down.1.1, x.down.1.2 + g1yd_cst hD l),
      g1yd_node_add S j hD hF hδ0 hβ _ _ l x.down.2⟩
    have hy' : y' ∈ g1ya_dom S j hD hF hδ0 hβ a₀ := hx
    have e := key x hx y' hy' l rfl
    have e2 : y = y' := by
      refine (g1ya_trans_isScDiffeoOn S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1).injOn hy hy' ?_
      refine ULift.ext _ _ (Subtype.ext ?_)
      rw [g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hy,
        g1ya_T_down S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 hy', e]
      exact Prod.ext h1.symm h2
    rw [e2]
    exact ⟨rfl, l, hl, rfl⟩

/-- **The transition from the node chart to the torus chart modulo `Λ`** is an sc-diffeomorphism
from `{(a, [v]) : a ∈ W_{a₀}}` onto `{(τ, [w]) : τ - τ(a₀) ∈ Σ_{a₀}}`. -/
theorem g1yd_trans_exists :
    ∃ (F : G1ydNO L S j hD hF hδ0 hβ → G1ydTO L S j hD hF hδ0 hβ hc1)
      (G : G1ydTO L S j hD hF hδ0 hβ hc1 → G1ydNO L S j hD hF hδ0 hβ),
      (g1ydNPoly L S j hD hF hδ0 hβ).IsScDiffeoOn (g1ydTPoly L S j hD hF hδ0 hβ hc1) F G
        (g1ydNP L S j hD hF hδ0 hβ '' g1ya_dom S j hD hF hδ0 hβ a₀)
        (g1ydTP L S j hD hF hδ0 hβ hc1 '' g1ya_img S j hD hF hδ0 hβ hc1 a₀) ∧
      (∀ x ∈ g1ya_dom S j hD hF hδ0 hβ a₀, F (g1ydNP L S j hD hF hδ0 hβ x) =
        g1ydTP L S j hD hF hδ0 hβ hc1 (g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 x)) ∧
      ∀ y ∈ g1ya_img S j hD hF hδ0 hβ hc1 a₀, G (g1ydTP L S j hD hF hδ0 hβ hc1 y) =
        g1ydNP L S j hD hF hδ0 hβ (g1ya_B S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 y) := by
  have : Nonempty ON := ⟨ULift.up (gwIsoLF_o0 S j hD hF hδ0 hβ)⟩
  have : Nonempty OT := ⟨ULift.up (g1ya_tor_o0 S j hD hF hδ0 hβ hc1)⟩
  exact g1yd_descend_diffeo (g1ydNP_isLocalScDiffeo L S j hD hF hδ0 hβ)
    (g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1)
    (g1ya_trans_isScDiffeoOn S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1)
    fun x hx y hy => g1yd_trans_resp L S j hD hS hF hδ0 hβ hc0 hc1 ha0 ha1 x y hx hy

end Trans

end GWMemoir
