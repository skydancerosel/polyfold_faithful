import GWMemoir.GwIsoQOutScReg
import GWMemoir.ScSmoothHatAllTerm

/-!
# The splicing at `a₀`, followed by the inverse of the splicing isomorphism, as sc-operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism `⊕_{a₀} : K_{a₀} → H³(S_{a₀})`, pp. 45–47), §3.1 (the scale `H^{3+m,δ_m}_c`,
p. 66) and Definition 1.1.4 of the book (sc-operators), for the factorization
`w(b, ·) = Out' ∘ Sh_{p(b)} ∘ In` of the transition at the self-node of `sphereNode`
(`GWMemoir.GwIsoQPreBound`, `GWMemoir.GwIsoQSc`).

Let `E'_m = H^{3+m,δ'_m}(ℝ × S¹)` (`Zs δ' h0' hmono' 3`, strictly increasing weights
`δ'_m ≥ 0`) and `SE = H^{3,δ₀}_c` with its levels (`sectionSc`).  Write `Out` for the splicing at
`a₀` of `GWMemoir.GwIsoQOut` at the weight `δ'_0`, and `INV = gwIsoMix_invCLM`, the bounded
operator `v ↦ (⊕_{a₀})⁻¹(⊕_{a₀} η_v)` of level `0`.

* `gwIsoQOS_isScOperator_of_lvl`: a bounded operator of level `0` which maps level `m` into level
  `m` for every `m` is an sc-operator (closed graph theorem on each level).
* **`gwIsoQOS_Out0_lvl`**, **`gwIsoQOS_OutSc`**: for every coordinate `k`, `x ↦ Out(x e_k)`
  maps `E'_m` into level `m` of `SE`: the representative of `x` is locally `H^{3+m}`
  (`GWMemoir.GwIsoQOutScReg`), so the splice of it is locally `H^{3+m}` and constant near
  `±e₂`, and its blocks lie in `H^{3+m,δ_m}`.  So it is an sc-operator `E' → SE`.
* **`gwIsoQOS_inv_lvl`**, **`gwIsoQOS_InvSc`**: `INV` maps level `m` into level `m`: for `v` on
  level `m`, `⊕_{a₀} η_v` is locally `H^{3+m}`, and `INV v` is in the core fibre with the same
  glued map (`gwIsoMixL_reg`).  So `INV` is an sc-operator `SE → SE`.
* **`gwIsoQOS_OutP`** `= INV ∘ Out_k`: the sc-operators `Out'_k : E' → SE`, in the form taken
  by `IsScFam.sandwich`; `gwIsoQOS_OutP_zero` (level `0`), `gwIsoQOS_OutP_sum`
  (`∑_k Out'_k h_k = INV(Out h)`), `gwIsoQOS_OutP_proj`, `gwIsoQOS_OutP_glued` (the values lie
  in the core fibre `K_{a₀}` and have the glued map of `Out`).
* `gwIsoQOS_inv_proj`, `gwIsoQOS_proj_inv`, **`gwIsoQOS_inv_eq_proj_iff`**: `INV ∘ π_{a₀} =
  π_{a₀}`, `π_{a₀} ∘ INV = INV`, and `INV v = π_{a₀} v` exactly when
  `⊕_{a₀} η_{π_{a₀} v} = ⊕_{a₀} η_v`.  `gwIsoQOS_inv_eq_proj_of_ins`: since
  `π_{a₀} v = v + ∑_k L_k(π(P_k v) - P_k v)`, this holds as soon as the glued maps of the
  reinsertions `L_k(π(P_k v) - P_k v)` vanish (`gwIsoQOS_ins_of_core`: so it does on `K_{a₀}`).
* `gwIsoQOS_witness`: all hypotheses are satisfiable.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Sc-operators from bounded operators of level `0` which keep the levels -/

section Gen

variable {X Y : ScBanach}

/-- **A bounded operator of level `0` which maps level `m` into level `m` for every `m` is an
sc-operator**: on each level the map is linear (the inclusions are injective) and has a closed
graph. -/
theorem gwIsoQOS_isScOperator_of_lvl (T₀ : X 0 →L[ℝ] Y 0)
    (h : ∀ m (x : X m), ∃ y : Y m, Y.toBase m y = T₀ (X.toBase m x)) : IsScOperator T₀ := by
  intro m
  choose f hf using h m
  let Lf : X m →ₗ[ℝ] Y m :=
    { toFun := f
      map_add' := fun x x' => Y.toBase_injective m (by
        rw [map_add, hf, hf, hf, map_add, map_add])
      map_smul' := fun c x => Y.toBase_injective m (by
        rw [map_smul, hf, hf, map_smul, map_smul, RingHom.id_apply]) }
  have hcl : IsClosed (Lf.graph : Set (X m × Y m)) := by
    have e : (Lf.graph : Set (X m × Y m)) =
        {p | T₀ (X.toBase m p.1) = Y.toBase m p.2} := by
      ext p
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
      constructor
      · intro hp
        change T₀ (X.toBase m p.1) = Y.toBase m p.2
        rw [hp]
        exact (hf p.1).symm
      · intro hp
        exact Y.toBase_injective m (hp.symm.trans (hf p.1).symm)
    rw [e]
    exact isClosed_eq (T₀.continuous.comp ((X.toBase m).continuous.comp continuous_fst))
      ((Y.toBase m).continuous.comp continuous_snd)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hcl, hf⟩

end Gen

/-! ## 2. The splicing at `a₀`, coordinatewise, keeps the levels -/

section Out

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)
  (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ZZ" => Zs δs h0' hmono' 3
local notation "nE" => Module.finrank ℝ E
local notation "hd'" => δ_nonneg δs h0' hmono' 0

/-- **The splicing at `a₀` of the coordinate `k`**, on level `0`: `x ↦ Out(x e_k)`, from
`H^{3,δ'_0}(ℝ × S¹)` to `H^{3,δ₀}_c`. -/
def gwIsoQOS_Out0 (k : Fin nE) : ZZ 0 →L[ℝ] SE 0 :=
  (gwIsoQ_Out hD hS hF hβ ha0 ha1 hd').comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin nE => H 3 hd') k)

lemma gwIsoQOS_Out0_apply (k : Fin nE) (x : ZZ 0) :
    gwIsoQOS_Out0 hD hS hF hβ ha0 ha1 δs h0' hmono' k x =
      gwIsoQ_Out hD hS hF hβ ha0 ha1 hd' (Pi.single k x) := rfl

/-- **`Out(x e_k)` lies on level `m` when `x` does**: the representative of `x ∈ H^{3+m,δ'_m}`
is locally `H^{3+m}`, so the splice is locally `H^{3+m}` on `S²` and constant near `±e₂`, and
its blocks lie in `H^{3+m,δ_m}`. -/
theorem gwIsoQOS_Out0_lvl (k : Fin nE) (m : ℕ) (x : ZZ m) :
    ∃ y : SE m, (sectionSc A δ h0 hmono hD).toBase m y =
      gwIsoQOS_Out0 hD hS hF hβ ha0 ha1 δs h0' hmono' k ((Zs δs h0' hmono' 3).toBase m x) := by
  set u : H 3 hd' := (Zs δs h0' hmono' 3).toBase m x with hu
  set h : Fin nE → H 3 hd' := Pi.single k u with hh
  have hval : (H.val x : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val u := by
    rw [hu, show H.val ((Zs δs h0' hmono' 3).toBase m x) = H.val x from
      val_toBaseOff 3 δs h0' hmono' m x]
  have hco : ∀ i : Fin nE, ∃ x' : H (3 + m) (δ_nonneg δs h0' hmono' m),
      (H.val x' : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (h i) := by
    intro i
    by_cases hi : i = k
    · subst hi
      exact ⟨x, by rw [hh, Pi.single_eq_same]; exact hval⟩
    · refine ⟨0, ?_⟩
      rw [hh, Pi.single_eq_of_ne hi]
      exact val_zero_ae.trans val_zero_ae.symm
  have hg : ∀ ζ, SobInvAt sobInv_Lℂ (3 + m) (gwIsoQ_rep h) ζ := gwIsoQOS_rep_sobInvAt_of h hco
  have hηk : ∀ y, SobInvHloc (3 + m) (gwIsoQ_Out_sec β a₀ h) y :=
    gwIsoQOS_spl_sobInvHloc hβ (gwIsoQ_Out_R0_nonneg hF ha0 ha1) hg (gwIsoQ_rep_per h)
  have h2 := gwIsoQ_Out_sec_nhds_pt2 hF hβ ha0 ha1 h
  have hn := gwIsoQ_Out_sec_nhds_neg hF hβ ha0 ha1 h
  have hr := gwIsoMixL_isRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) m hS hηk h2 hn
  have hr' : IsRep (A := A) (gwIsoQ_Out_sec β a₀ h)
      (gwIsoQ_Out hD hS hF hβ ha0 ha1 hd' h).1 := by
    have := (gwIsoU_eta_spec hD (gwIsoQ_Out hD hS hF hβ ha0 ha1 hd' h)).2.2
    rwa [gwIsoQ_Out_apply, gwIsoQ_OutVec_eta] at this
  exact gwIsoMixL_onLvl_of_blocks hD m _ _ (gwIso_isRep_unique hr hr')

/-- **The splicing at `a₀` of the coordinate `k` as an sc-operator**
`H^{3+m,δ'_m}(ℝ × S¹) → H^{3,δ₀}_c`. -/
def gwIsoQOS_OutSc (k : Fin nE) : ScOperator ZZ SE :=
  IsScOperator.toScOperator (gwIsoQOS_isScOperator_of_lvl _
    (gwIsoQOS_Out0_lvl hD hS hF hβ ha0 ha1 δs h0' hmono' k))

lemma gwIsoQOS_OutSc_zero (k : Fin nE) :
    gwIsoQOS_OutSc hD hS hF hβ ha0 ha1 δs h0' hmono' k 0 =
      gwIsoQOS_Out0 hD hS hF hβ ha0 ha1 δs h0' hmono' k :=
  IsScOperator.toScOperator_zero _

end Out

/-! ## 3. The inverse of the splicing isomorphism keeps the levels -/

section Inv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "INV" => gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1
local notation "PI" => gwIsoLS_proj S j hβ hF hD a₀

/-- The defining relation of `INV v`: it lies in the core fibre `K_{a₀}`, and its glued map is
that of `v`. -/
lemma gwIsoQOS_inv_spec (v : SE 0) :
    PI (INV v) = INV v ∧ ∀ y, gwIsoG_u β a₀ (gwIsoU_eta hD (INV v)) y =
      gwIsoG_u β a₀ (gwIsoU_eta hD v) y :=
  (gwIsoMix_invLin_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 v _).1 rfl

/-- **`INV v` lies on level `m` when `v` does**: `⊕_{a₀} η_v` is then locally `H^{3+m}` on the
torus, and `INV v` is the point of the core fibre with that glued map (`gwIsoMixL_reg`). -/
theorem gwIsoQOS_inv_lvl (m : ℕ) (v : SE m) :
    ∃ y : SE m, (sectionSc A δ h0 hmono hD).toBase m y =
      INV ((sectionSc A δ h0 hmono hD).toBase m v) := by
  set v0 := (sectionSc A δ h0 hmono hD).toBase m v
  have hrel := gwIsoQOS_inv_spec S j hD hS hF hδ0 hβ ha0 ha1 v0
  have hη := gwIsoMixL_eta_lvl hD hS (⟨v, rfl⟩ : gwIsoMixL_OnLvl hD m v0)
  refine gwIsoMixL_reg S j hD hS hF hδ0 hβ ha0 ha1 m _ hrel.1 fun x => ?_
  have e : (fun y : (gwIsoT_surf ha0 (ha)).S => gwIsoG_u β a₀ (gwIsoU_eta hD (INV v0)) y) =
      fun y => gwIsoG_u β a₀ (gwIsoU_eta hD v0) y := funext hrel.2
  rw [e]
  exact gwIsoMixL_glued ha0 (ha) hβ hη x

/-- **`INV = (⊕_{a₀})⁻¹ ∘ ⊕_{a₀}` as an sc-operator** `H^{3,δ₀}_c → H^{3,δ₀}_c`. -/
def gwIsoQOS_InvSc : ScOperator SE SE :=
  IsScOperator.toScOperator (gwIsoQOS_isScOperator_of_lvl _
    (gwIsoQOS_inv_lvl S j hD hS hF hδ0 hβ ha0 ha1))

lemma gwIsoQOS_InvSc_zero : gwIsoQOS_InvSc S j hD hS hF hδ0 hβ ha0 ha1 0 = INV :=
  IsScOperator.toScOperator_zero _

/-- `INV ∘ π_{a₀} = π_{a₀}` on level `0`. -/
theorem gwIsoQOS_inv_proj (v : SE 0) : INV (PI v) = PI v := by
  have hid := congrArg (fun T : SE 0 →L[ℝ] SE 0 => T v)
    (gwIsoLS_proj_idem S j hβ hF hD ha1)
  refine (gwIsoMix_invLin_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 (PI v) (PI v)).2
    ⟨hid, fun _ => rfl⟩

/-- `π_{a₀} ∘ INV = INV` on level `0`: the values of `INV` lie in the core fibre. -/
theorem gwIsoQOS_proj_inv (v : SE 0) : PI (INV v) = INV v :=
  (gwIsoQOS_inv_spec S j hD hS hF hδ0 hβ ha0 ha1 v).1

/-- **`INV v = π_{a₀} v` exactly when `⊕_{a₀} η_{π_{a₀} v} = ⊕_{a₀} η_v`.** -/
theorem gwIsoQOS_inv_eq_proj_iff (v : SE 0) :
    INV v = PI v ↔ ∀ y, gwIsoG_u β a₀ (gwIsoU_eta hD (PI v)) y =
      gwIsoG_u β a₀ (gwIsoU_eta hD v) y := by
  have hid := congrArg (fun T : SE 0 →L[ℝ] SE 0 => T v)
    (gwIsoLS_proj_idem S j hβ hF hD ha1)
  exact (gwIsoMix_invLin_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 v (PI v)).trans
    ⟨fun h => h.2, fun h => ⟨hid, h⟩⟩

/-- **`INV v = π_{a₀} v` reduced to the reinsertion**: `π_{a₀} v = v + ∑_k L_k(π(P_k v) - P_k v)`,
with `π` the projection of Theorem 2.49 at `ρ(a₀)` (length `φ(|a₀|) + 2`), onto `ker ⊖` along
`ker ⊕` on the node pairs.  If the glued maps `⊕_{a₀} η_{L_k(π(P_k v) - P_k v)}` vanish, then
`INV v = π_{a₀} v`. -/
theorem gwIsoQOS_inv_eq_proj_of_ins (v : SE 0)
    (hins : ∀ (k : Fin (Module.finrank ℝ E)) (x : (gwIsoT_surf ha0 (ha)).S),
      gwIsoG_u β a₀ (gwIsoU_eta hD (gwIsoKS_insOp S j hF hD k 0
        (Neck.spl249_proj δ h0 hmono hβ (gwIsoLen_rho a₀) (gwIsoKS_pairOp S j hD k 0 v) -
          gwIsoKS_pairOp S j hD k 0 v))) x = 0) :
    INV v = PI v := by
  refine (gwIsoQOS_inv_eq_proj_iff S j hD hS hF hδ0 hβ ha0 ha1 v).2 fun x => ?_
  set G := gwIsoMix_glueLin hD hS hF hβ ha0 ha1
  have hG : ∀ (w : SE 0) (x' : (gwIsoT_surf ha0 (ha)).S),
      (G w : (gwIsoT_surf ha0 (ha)).S → E) x' = gwIsoG_u β a₀ (gwIsoU_eta hD w) x' :=
    fun _ _ => rfl
  have e : PI v = v + ∑ k, gwIsoKS_insOp S j hF hD k 0
      (Neck.spl249_proj δ h0 hmono hβ (gwIsoLen_rho a₀) (gwIsoKS_pairOp S j hD k 0 v) -
        gwIsoKS_pairOp S j hD k 0 v) :=
    gwIsoKS_proj_apply S j hβ hF hD (gwIsoLen_rho a₀) v
  have h0s : (∑ k, (G (gwIsoKS_insOp S j hF hD k 0
      (Neck.spl249_proj δ h0 hmono hβ (gwIsoLen_rho a₀) (gwIsoKS_pairOp S j hD k 0 v) -
        gwIsoKS_pairOp S j hD k 0 v)) : (gwIsoT_surf ha0 (ha)).S → E)) = 0 :=
    Finset.sum_eq_zero fun k _ => funext fun x' => (hG _ x').trans (hins k x')
  have key : (G (PI v) : (gwIsoT_surf ha0 (ha)).S → E) = G v := by
    rw [e, map_add, map_sum, Submodule.coe_add, Submodule.coe_sum, h0s, add_zero]
  exact (hG (PI v) x).symm.trans ((congrFun key x).trans (hG v x))

include hδ0 in
/-- **The hypothesis of `gwIsoQOS_inv_eq_proj_of_ins` is satisfiable**: it holds at every `v`
of the core fibre `K_{a₀}`, whose node pairs `π` leaves unchanged. -/
theorem gwIsoQOS_ins_of_core (v : SE 0) (hv : PI v = v) (k : Fin (Module.finrank ℝ E))
    (x : (gwIsoT_surf ha0 (ha)).S) :
    gwIsoG_u β a₀ (gwIsoU_eta hD (gwIsoKS_insOp S j hF hD k 0
      (Neck.spl249_proj δ h0 hmono hβ (gwIsoLen_rho a₀) (gwIsoKS_pairOp S j hD k 0 v) -
        gwIsoKS_pairOp S j hD k 0 v))) x = 0 := by
  have hcore := (gwIsoIC_fib_core S j hD hF hδ0 hβ ha1 v).1 ((gwIsoIC_mem_fib S j hD hF hβ v).2 hv)
  have hK := ((gwIsoLS_core_iff S j hβ hF hD hδ0 a₀ v).1 hcore).2.2.2 k
  have hpk : Neck.spl249_proj δ h0 hmono hβ (gwIsoLen_rho a₀) (gwIsoKS_pairOp S j hD k 0 v) =
      gwIsoKS_pairOp S j hD k 0 v := by
    rw [Neck.spl249_proj_apply, gwIsoLS_piSc_rho δ h0 hmono hβ (gwIsoKP_a1_half hF ha1)]
    exact hK
  have hη0 : gwIsoU_eta hD (0 : SE 0) = 0 := by
    have := gwIsoIC_eta_smul hD 0 (0 : SE 0)
    rwa [zero_smul, zero_smul] at this
  have hu0 : gwIsoG_u β a₀ (0 : S2 → E) = 0 := by
    have := gwIsoIC_u_smul (β := β) (a := a₀) 0 (0 : S2 → E)
    rwa [zero_smul, zero_smul] at this
  rw [hpk, sub_self, map_zero, hη0]
  exact congrFun hu0 x

end Inv

/-! ## 4. `Out' = INV ∘ Out`, coordinatewise, as sc-operators -/

section OutP

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)
  (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ZZ" => Zs δs h0' hmono' 3
local notation "nE" => Module.finrank ℝ E
local notation "hd'" => δ_nonneg δs h0' hmono' 0
local notation "INV" => gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1
local notation "PI" => gwIsoLS_proj S j hβ hF hD a₀
local notation "OUT" => gwIsoQ_Out hD hS hF hβ ha0 ha1 hd'

/-- **`Out'_k = INV ∘ Out_k`**, the splicing at `a₀` of the coordinate `k` followed by
`(⊕_{a₀})⁻¹ ∘ ⊕_{a₀}`, as an sc-operator `H^{3+m,δ'_m}(ℝ × S¹) → H^{3,δ₀}_c`. -/
def gwIsoQOS_OutP (k : Fin nE) : ScOperator ZZ SE :=
  (gwIsoQOS_InvSc S j hD hS hF hδ0 hβ ha0 ha1).comp
    (gwIsoQOS_OutSc hD hS hF hβ ha0 ha1 δs h0' hmono' k)

/-- **Level `0` of `Out'_k`**: `x ↦ INV(Out(x e_k))`. -/
theorem gwIsoQOS_OutP_zero (k : Fin nE) (x : ZZ 0) :
    gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k 0 x = INV (OUT (Pi.single k x)) := by
  rw [gwIsoQOS_OutP, ScOperator.comp_apply, gwIsoQOS_InvSc_zero, gwIsoQOS_OutSc_zero]
  rfl

/-- **Level `m` of `Out'_k`**, read on level `0`. -/
theorem gwIsoQOS_OutP_toBase (k : Fin nE) (m : ℕ) (x : ZZ m) :
    (sectionSc A δ h0 hmono hD).toBase m
        (gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k m x) =
      INV (OUT (Pi.single k ((Zs δs h0' hmono' 3).toBase m x))) := by
  rw [ScOperator.toBase_comm, gwIsoQOS_OutP_zero]

/-- **The sum over the coordinates**: `∑_k Out'_k(h_k) = INV(Out h)` for a tuple `h`. -/
theorem gwIsoQOS_OutP_sum (h : Fin nE → H 3 hd') :
    ∑ k, gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k 0 (h k) = INV (OUT h) := by
  refine (Finset.sum_congr rfl fun k _ =>
    gwIsoQOS_OutP_zero S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k (h k)).trans ?_
  exact ContinuousLinearMap.sum_comp_single _ _ ((INV).comp (OUT)) h

/-- **The values of `Out'_k` lie in the core fibre `K_{a₀}`.** -/
theorem gwIsoQOS_OutP_proj (k : Fin nE) (x : ZZ 0) :
    PI (gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k 0 x) =
      gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k 0 x := by
  rw [gwIsoQOS_OutP_zero]
  exact gwIsoQOS_proj_inv S j hD hS hF hδ0 hβ ha0 ha1 _

/-- **The glued map of `Out'_k x` is that of `Out(x e_k)`.** -/
theorem gwIsoQOS_OutP_glued (k : Fin nE) (x : ZZ 0) (y : (gwIsoT_surf ha0
    (gwIsoKP_a1_half hF ha1)).S) :
    gwIsoG_u β a₀ (gwIsoU_eta hD
        (gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k 0 x)) y =
      gwIsoG_u β a₀ (gwIsoU_eta hD (OUT (Pi.single k x))) y := by
  rw [gwIsoQOS_OutP_zero]
  exact (gwIsoQOS_inv_spec S j hD hS hF hδ0 hβ ha0 ha1 _).2 y

end OutP

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the atlas, involution, neck, weights `nodeWeights`
(on both scales), cut-off `stdCutoff` and `a₀` of `gwIsoMix_witness`, the sc-operators
`Out'_k` exist and are `x ↦ INV(Out(x e_k))` on level `0`. -/
theorem gwIsoQOS_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      ∀ (k : Fin (Module.finrank ℝ E))
        (x : (Zs nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 3) 0),
        gwIsoQOS_OutP S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 ha1 nodeWeights
            nodeWeights_spec.1.le nodeWeights_spec.2.1 k 0 x =
          gwIsoMix_invCLM S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 ha1
            (gwIsoQ_Out hD hS hF isCutoff_stdCutoff ha0 ha1
              (δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0)
              (Pi.single k x)) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  exact ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, fun k x =>
    gwIsoQOS_OutP_zero S j hD hS hF nodeWeights_spec.1 isCutoff_stdCutoff ha0 ha1 nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 k x⟩

end Witness

end GWMemoir
