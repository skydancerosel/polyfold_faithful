import GWMemoir.GwIsoKInsMem

/-!
# The splicing projection on all of `H^{3,δ₀}_c` at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49, p. 50)
and §3.1 (the splicing core `K = {(a, η) | π_a(η) = η}` of p. 68 and the action of Definition
3.11), for the sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`) and `R(z) = 1/z`.

With the node pair `P_k = gwIsoK_pair S j` and the reinsertion `L_k = gwIsoKI_ins S j` (cut
`σ = gwIsoKI_sig`), as at two spheres (`saProj`):

  `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)`   (`gwIsoKP_proj`).

On an atlas with `gwIsoKI_Far`:

* `gwIsoKP_proj_mem`: `π_a` maps `H^{3,δ₀}_c` into itself (`gwIsoKI_ins_mem`);
* `gwIsoKP_anti_proj`: `⊖_a(P_k(π_a v)) = 0` for `0 < |a| < a₁` (`gwIsoKI_anti_ins`);
* **`gwIsoKP_proj_idem`**: `π_a ∘ π_a = π_a` for `|a| < a₁`, `π_0 = id`;
* **`gwIsoKP_K_iff`**, **`gwIsoKP_K_eq_image`**: for `|a| < a₁` the core `gwIsoK_K` of
  `GWMemoir.GwIsoKCore` over `a` is `{v ∈ H^{3,δ₀}_c | π_a v = v}`, the image of `H^{3,δ₀}_c`
  under `π_a`;
* **`gwIsoKP_T_proj`**: `π_a(T v) = T(π_a v)` on `H^{3,δ₀}_c`, `T` the action of `R`; with
  `gwIsoKP_actG_projS` for the action of `ℤ/2` on `H^{3,δ₀}_c` (`gwIso_actG`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff Phi glLength glTwist)

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hF : gwIsoKI_Far A)

local notation "LK" => gwIsoKI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hF) 0
local notation "PK" => gwIsoK_pair S j δ h0 hmono 0

variable (A) in
/-- `a₁ = min(½, 1/log(2σ + 6 + e + 1))`: for `0 < |a| < a₁`, `R/2 ≥ σ + 3`. -/
def gwIsoKP_a1 : ℝ := glSmall (2 * gwIsoKI_sig A hF + 6)

lemma gwIsoKP_a1_pos : 0 < gwIsoKP_a1 A hF := glSmall_pos _

lemma gwIsoKP_a1_half {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) : ‖a‖ < 1 / 2 :=
  lt_of_lt_of_le h (min_le_left _ _)

lemma gwIsoKP_a1_len {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < gwIsoKP_a1 A hF) :
    gwIsoKI_sig A hF + 3 ≤ glLength a / 2 := by
  have := lt_glLength ha h; linarith

/-- **The splicing projection at the self-node**: `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)`,
`π_a = spl249_proj a` on the node pairs (`π_a = id` unless `0 < |a| < 1/2`). -/
def gwIsoKP_proj (a : ℂ) : (blocks A δ h0 hmono) 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (LK k).comp
    ((Neck.spl249_proj δ h0 hmono hβ a - ContinuousLinearMap.id ℝ _).comp (PK k))

lemma gwIsoKP_proj_apply (a : ℂ) (v : (blocks A δ h0 hmono) 0) :
    gwIsoKP_proj S j hβ hF a v =
      v + ∑ k, LK k (Neck.spl249_proj δ h0 hmono hβ a (PK k v) - PK k v) := by
  simp only [gwIsoKP_proj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, sub_apply]

/-- **`π_a` maps `H^{3,δ₀}_c` into itself.** -/
theorem gwIsoKP_proj_mem (a : ℂ) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    gwIsoKP_proj S j hβ hF a v ∈ sectionSpace A δ h0 hmono := by
  rw [gwIsoKP_proj_apply]
  exact add_mem hv (Submodule.sum_mem _ fun k _ => gwIsoKI_ins_mem S j hF k _)

/-- `π_0 = id`. -/
theorem gwIsoKP_proj_zero (v : (blocks A δ h0 hmono) 0) : gwIsoKP_proj S j hβ hF 0 v = v := by
  rw [gwIsoKP_proj_apply]
  have hk : ∀ k, Neck.spl249_proj δ h0 hmono hβ 0 (PK k v) - PK k v = 0 := fun k => by
    simp [Neck.spl249_proj]
  simp only [hk, map_zero, Finset.sum_const_zero, add_zero]

/-- **The node pairs of `π_a v` have anti-gluing part `0`**, for `0 < |a| < a₁`. -/
theorem gwIsoKP_anti_proj {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < gwIsoKP_a1 A hF)
    (v : (blocks A δ h0 hmono) 0) (k' : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (Neck.two_le_glLength ha (gwIsoKP_a1_half hF h)) (glTwist a) 0
      (PK k' (gwIsoKP_proj S j hβ hF a v))).2 = 0 := by
  set T := (ContinuousLinearMap.snd ℝ _ _).comp
    (Phi δ h0 hmono hβ (Neck.two_le_glLength ha (gwIsoKP_a1_half hF h)) (glTwist a) 0) with hT
  have hPx : ∀ z, Neck.spl249_proj δ h0 hmono hβ a z = Neck.piLvl δ h0 hmono hβ
      (Neck.two_le_glLength ha (gwIsoKP_a1_half hF h)) (glTwist a) 0 z := fun z => by
    simp only [Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from
      ⟨ha, gwIsoKP_a1_half hF h⟩)]
  have hR : gwIsoKI_sig A hF + 3 ≤ glLength a / 2 := gwIsoKP_a1_len hF ha h
  have e2 : ∀ k, T (PK k' (LK k (Neck.spl249_proj δ h0 hmono hβ a (PK k v) - PK k v))) =
      if k = k' then T (Neck.spl249_proj δ h0 hmono hβ a (PK k v) - PK k v) else 0 := by
    intro k
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      exact gwIsoKI_anti_ins S j hβ _ _ (gwIsoKI_sig_nonneg hF) k hR _
    · rw [if_neg hk]
      exact gwIsoKI_anti_ins_other S j hβ _ _ (gwIsoKI_sig_nonneg hF) k (Ne.symm hk) _
  change T (PK k' (gwIsoKP_proj S j hβ hF a v)) = 0
  rw [gwIsoKP_proj_apply, map_add, map_add, map_sum, map_sum]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← map_add, add_sub_cancel, hPx]
  exact Neck.antiGlue_piLvl δ h0 hmono hβ _ _ 0 _

/-- **`π_a v = v` when the node pairs of `v` have anti-gluing part `0`.** -/
theorem gwIsoKP_proj_of_anti {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < 1 / 2)
    (v : (blocks A δ h0 hmono) 0)
    (hv : ∀ k, (Phi δ h0 hmono hβ (Neck.two_le_glLength ha h2) (glTwist a) 0 (PK k v)).2 = 0) :
    gwIsoKP_proj S j hβ hF a v = v := by
  rw [gwIsoKP_proj_apply]
  have hk : ∀ k, Neck.spl249_proj δ h0 hmono hβ a (PK k v) - PK k v = 0 := fun k => by
    rw [sub_eq_zero]
    simp only [Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from ⟨ha, h2⟩)]
    exact (Neck.piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2 (hv k)
  simp only [hk, map_zero, Finset.sum_const_zero, add_zero]

/-- **`π_a ∘ π_a = π_a`** for `|a| < a₁`. -/
theorem gwIsoKP_proj_idem {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) :
    (gwIsoKP_proj (δ := δ) (h0 := h0) (hmono := hmono) S j hβ hF a).comp
      (gwIsoKP_proj S j hβ hF a) = gwIsoKP_proj S j hβ hF a := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  by_cases ha : a = 0
  · subst ha; rw [gwIsoKP_proj_zero]
  · exact gwIsoKP_proj_of_anti S j hβ hF ha (gwIsoKP_a1_half hF h) _
      fun k => gwIsoKP_anti_proj S j hβ hF ha h v k

/-- `π_a v = v` exactly when the node pairs of `v` have anti-gluing part `0`, `0 < |a| < a₁`. -/
theorem gwIsoKP_proj_eq_self_iff {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < gwIsoKP_a1 A hF)
    (v : (blocks A δ h0 hmono) 0) :
    gwIsoKP_proj S j hβ hF a v = v ↔ ∀ k, (Phi δ h0 hmono hβ
      (Neck.two_le_glLength ha (gwIsoKP_a1_half hF h)) (glTwist a) 0 (PK k v)).2 = 0 := by
  constructor
  · intro hv k
    rw [← hv]
    exact gwIsoKP_anti_proj S j hβ hF ha h v k
  · exact gwIsoKP_proj_of_anti S j hβ hF ha (gwIsoKP_a1_half hF h) v

/-- **The splicing core at the self-node is where `π_a` is the identity**: for `|a| < a₁`,
`(a, v) ∈ K ↔ v ∈ H^{3,δ₀}_c ∧ π_a v = v`. -/
theorem gwIsoKP_K_iff {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) (v : (blocks A δ h0 hmono) 0) :
    (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ ↔
      v ∈ sectionSpace A δ h0 hmono ∧ gwIsoKP_proj S j hβ hF a v = v := by
  by_cases ha : a = 0
  · subst ha
    rw [gwIsoK_K_zero, gwIsoKP_proj_zero, and_iff_left rfl]
  rw [gwIsoK_K_iff_anti S j hβ ha (gwIsoKP_a1_half hF h),
    gwIsoKP_proj_eq_self_iff S j hβ hF ha h]

/-- **The core over `a` is the image of `H^{3,δ₀}_c` under `π_a`**, `|a| < a₁`. -/
theorem gwIsoKP_K_eq_image {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) :
    {v | (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ} =
      gwIsoKP_proj S j hβ hF a '' (sectionSpace A δ h0 hmono : Set _) := by
  ext v
  simp only [mem_ofPred_eq, gwIsoKP_K_iff S j hβ hF h, mem_image]
  constructor
  · rintro ⟨hv, he⟩; exact ⟨v, hv, he⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨gwIsoKP_proj_mem S j hβ hF a hw, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, gwIsoKP_proj_idem S j hβ hF h]

/-- **`π_a` commutes with the action of `R`** on `H^{3,δ₀}_c`, for every `a`. -/
theorem gwIsoKP_T_proj (a : ℂ) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    gwIsoKP_proj S j hβ hF a (gwIso_Tlvl A S δ h0 hmono 0 v) =
      gwIso_Tlvl A S δ h0 hmono 0 (gwIsoKP_proj S j hβ hF a v) := by
  rw [gwIsoKP_proj_apply, gwIsoKP_proj_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gwIsoKI_T_ins, map_sub, gwIsoK_pair_T S j hv k, Neck.spl249_proj_apply,
    Neck.spl249_proj_apply, gwIsoK_piSc_swap, map_sub (gwIsoK_swap δ h0 hmono 0), map_sub]

variable (δ h0 hmono) in
/-- `π_a` on `H^{3,δ₀}_c`. -/
def gwIsoKP_projS (a : ℂ) : sectionSpace A δ h0 hmono →L[ℝ] sectionSpace A δ h0 hmono :=
  ((gwIsoKP_proj S j hβ hF a).comp (sectionSpace A δ h0 hmono).subtypeL).codRestrict _
    fun v => gwIsoKP_proj_mem S j hβ hF a v.2

lemma gwIsoKP_projS_val (a : ℂ) (v : sectionSpace A δ h0 hmono) :
    (gwIsoKP_projS S j δ h0 hmono hβ hF a v : (blocks A δ h0 hmono) 0) =
      gwIsoKP_proj S j hβ hF a v := rfl

/-- **`π_a` is a projection of `H^{3,δ₀}_c`** for `|a| < a₁`. -/
theorem gwIsoKP_projS_idem {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) :
    (gwIsoKP_projS S j δ h0 hmono hβ hF a).comp (gwIsoKP_projS S j δ h0 hmono hβ hF a) =
      gwIsoKP_projS S j δ h0 hmono hβ hF a := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [ContinuousLinearMap.comp_apply, gwIsoKP_projS_val, gwIsoKP_projS_val,
    ← ContinuousLinearMap.comp_apply, gwIsoKP_proj_idem S j hβ hF h]

/-- **`π_a` commutes with the action of `ℤ/2 = Aut(u)` on `H^{3,δ₀}_c`** (`gwIso_actG`). -/
theorem gwIsoKP_actG_projS (g : Multiplicative (ZMod 2)) (a : ℂ)
    (x : (sectionScale A δ h0 hmono) 0) :
    gwIsoKP_proj S j hβ hF a (gwIso_actG A S δ h0 hmono g 0 x).1 =
      (gwIso_actG A S δ h0 hmono g 0
        ⟨gwIsoKP_proj S j hβ hF a x.1, (ScBanach.mem_levelSub _).2
          (gwIsoKP_proj_mem S j hβ hF a ((ScBanach.mem_levelSub _).1 x.2))⟩).1 := by
  have hx : x.1 ∈ sectionSpace A δ h0 hmono := (ScBanach.mem_levelSub _).1 x.2
  rcases gwIso_actG_cases A S δ h0 hmono g 0 with ⟨-, eg⟩ | ⟨-, eg⟩
  · rw [eg]; rfl
  · rw [eg]
    have e : ∀ y : (sectionScale A δ h0 hmono) 0,
        (gwIso_act A S δ h0 hmono 0 y).1 = gwIso_Tlvl A S δ h0 hmono 0 y.1 := fun y => by
      change gwIso_TSc A S δ h0 hmono 0 y.1 = _
      rw [gwIso_TSc_zero]
    have e2 := e ⟨gwIsoKP_proj S j hβ hF a x.1, (ScBanach.mem_levelSub _).2
      (gwIsoKP_proj_mem S j hβ hF a hx)⟩
    rw [e]
    exact (gwIsoKP_T_proj S j hβ hF a hx).trans e2.symm

end Proj

end GWMemoir
