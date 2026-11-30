import GWMemoir.GwIsoKScIns

/-!
# The sc-smooth splicing at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2 (splicings, p. 31),
§2.4 (Theorem 2.49, p. 50) and §3.1 (the space `H^{3,δ₀}_c(S, u*TQ)` of p. 66, the splicing core
of p. 68, the action of Definition 3.11), for the sphere with one nodal pair `{e₂, -e₂}`
(`sphereNode`) and its automorphism `R(z) = 1/z`.

Given the density of the smooth sections (`SectionsDense`), `H^{3,δ₀}_c` is an sc-Banach space
`SE = sectionSc`.  On an atlas with `gwIsoKI_Far`, as at two spheres (`saSplicing`):

* `gwIsoKS_pairOp`, `gwIsoKS_insOp`: the node pair `P_k` and the reinsertion `L_k` as
  sc-operators `SE → E` and `E → SE` (`GWMemoir.GwIsoKScIns`);
* `gwIsoKS_proj a = id + ∑_k L_k (π_a - id) P_k` on `SE₀`; it is `gwIsoKP_proj` on the
  underlying tuples (`gwIsoKS_proj_val`), a projection for `|a| < a₁` (`gwIsoKS_proj_idem`);
* **`gwIsoKS_proj_isScSmooth`**: `(a, v) ↦ π_a v` is sc-smooth on `{|a| < a₁} ⊂ ℂ ⊕ SE`, for
  `δ₀ > 0` (`memoir_theorem_2_49_two` and the chain rule);
* **`gwIsoKS_splicing`**: the sc-smooth splicing `(π, SE, {|a| < a₁})`; its core is an sc-smooth
  retract, and its points over `a` are those of the core `gwIsoK_K` of `GWMemoir.GwIsoKCore`
  (`gwIsoKS_core_iff`);
* **`gwIsoKS_actG_proj`**, `gwIsoKS_core_actG`: `π_a` commutes with the action of
  `ℤ/2 = Aut(u)` on `SE₀` (`gwIso_actG`), so the action preserves the core;
* **`gwIsoKS_witness`**: for every `u` and `e ≠ 0` there is an atlas on which, for every weight
  sequence with `0 < δ₀ < 2π` and given `SectionsDense`, the splicing exists and its core
  contains, over every `|a| < a₁`, a vector `v ≠ 0` with `R v = -v ≠ v` together with `R v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

section Splice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hF : gwIsoKI_Far A) (hD : SectionsDense A δ h0 hmono)

local notation "SE" => sectionSc A δ h0 hmono hD

/-- **`P_k` at the self-node**: the node pair, coordinate `k`, as an sc-operator `SE → E`. -/
def gwIsoKS_pairOp (k : Fin (Module.finrank ℝ E)) : ScOperator SE (Neck.scPair δ h0 hmono) where
  lvl m := (gwIsoK_pair S j δ h0 hmono m k).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL
  incl_comm m x := gwIsoK_pair_incl S j k m x.1

/-- **`L_k` at the self-node**: the reinsertion, coordinate `k`, as an sc-operator `E → SE`. -/
def gwIsoKS_insOp (k : Fin (Module.finrank ℝ E)) : ScOperator (Neck.scPair δ h0 hmono) SE where
  lvl m := (gwIsoKI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hF) m k).codRestrict
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m)
      fun v => gwIsoKI_ins_mem_lvl S j k hF m v
  incl_comm m v := Subtype.ext (gwIsoKI_ins_incl S j (gwIsoKI_sig_nonneg hF) k m v)

local notation "LK" => gwIsoKS_insOp S j hF hD
local notation "PK" => gwIsoKS_pairOp S j hD

/-- **The splicing projection on `SE₀`**: `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)`. -/
def gwIsoKS_proj (a : ℂ) : SE 0 →L[ℝ] SE 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (LK k 0).comp
    ((Neck.spl249_proj δ h0 hmono hβ a - ContinuousLinearMap.id ℝ _).comp (PK k 0))

lemma gwIsoKS_proj_apply (a : ℂ) (v : SE 0) :
    gwIsoKS_proj S j hβ hF hD a v =
      v + ∑ k, LK k 0 (Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v) := by
  simp only [gwIsoKS_proj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, sub_apply]

/-- On the underlying tuples the projection is `gwIsoKP_proj`. -/
lemma gwIsoKS_proj_val (a : ℂ) (v : SE 0) :
    (gwIsoKS_proj S j hβ hF hD a v).1 = gwIsoKP_proj S j hβ hF a v.1 := by
  rw [gwIsoKS_proj_apply, gwIsoKP_proj_apply]
  let ι : SE 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL
  exact (map_add ι _ _).trans (congrArg (v.1 + ·) (map_sum ι _ _))

/-- `π_0 = id`. -/
theorem gwIsoKS_proj_zero (v : SE 0) : gwIsoKS_proj S j hβ hF hD 0 v = v :=
  Subtype.ext ((gwIsoKS_proj_val S j hβ hF hD 0 v).trans (gwIsoKP_proj_zero S j hβ hF v.1))

/-- **`π_a ∘ π_a = π_a`** on `SE₀` for `|a| < a₁`. -/
theorem gwIsoKS_proj_idem {a : ℂ} (h : ‖a‖ < gwIsoKP_a1 A hF) :
    (gwIsoKS_proj S j hβ hF hD a).comp (gwIsoKS_proj S j hβ hF hD a) =
      gwIsoKS_proj S j hβ hF hD a := by
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [ContinuousLinearMap.comp_apply, gwIsoKS_proj_val, gwIsoKS_proj_val,
    ← ContinuousLinearMap.comp_apply, gwIsoKP_proj_idem S j hβ hF h]

/-- The parameter disk `{|a| < a₁}`. -/
def gwIsoKS_ball : Set ((ScBanach.const ℂ) 0) := {a | ‖a‖ < gwIsoKP_a1 A hF}

lemma gwIsoKS_ball_relOpen : IsRelOpenInQuadrant (ScBanach.const ℂ) univ (gwIsoKS_ball hF) :=
  ⟨isPartialQuadrant_univ _, gwIsoKS_ball hF, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma gwIsoKS_ball_prod :
    (gwIsoKS_ball hF) ×ˢ (univ : Set (SE 0)) = linFamU SE (gwIsoKP_a1 A hF) := by
  ext p; simp [gwIsoKS_ball, linFamU]

/-- **`(a, v) ↦ π_a v` is sc-smooth** on `{|a| < a₁} ⊂ ℂ ⊕ H^{3,δ₀}_c` at the self-node: it is
`v + ∑_k L_k (π_a(P_k v) - P_k v)` with `P_k`, `L_k` sc-operators and `(a, x) ↦ π_a x`
sc-smooth on `B_{1/2} ⊕ E` (`memoir_theorem_2_49_two`). -/
theorem gwIsoKS_proj_isScSmooth (hδ0 : 0 < δ 0) :
    IsScSmooth (linFamU SE (gwIsoKP_a1 A hF)) fun p : (linFamDom SE) 0 =>
      gwIsoKS_proj S j hβ hF hD p.1 p.2 := by
  have hT := Neck.memoir_theorem_2_49_two δ h0 hmono hβ hδ0
  unfold Neck.MemoirTheorem249Two at hT
  have hU : IsScDomain (linFamDom SE) (linFamU SE (gwIsoKP_a1 A hF)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scPair δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (linFamU SE (gwIsoKP_a1 A hF)) fun p : (linFamDom SE) 0 =>
      LK k 0 (Neck.piSc δ h0 hmono hβ (p.1, PK k 0 p.2) - PK k 0 p.2) := fun k => by
    have hP : IsScSmooth (linFamU SE (gwIsoKP_a1 A hF)) fun p : (linFamDom SE) 0 =>
        PK k 0 p.2 :=
      ((PK k).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hfst : IsScSmooth (linFamU SE (gwIsoKP_a1 A hF)) fun p : (linFamDom SE) 0 => p.1 :=
      ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP) fun p hp => gwIsoKP_a1_half hF hp
    have hsub := hpi.sub hU hP
    exact ((LK k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU SE (gwIsoKP_a1 A hF)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k)).congr hU
    fun p _ => ?_
  rw [gwIsoKS_proj_apply]
  simp only [Neck.spl249_proj_apply]

/-- **The sc-smooth splicing at the self-node** (Theorem 2.49 on `H^{3,δ₀}_c`, Memoir p. 31):
`S = (π, H^{3,δ₀}_c, {|a| < a₁})`. -/
def gwIsoKS_splicing (hδ0 : 0 < δ 0) : ScSplicing (ScBanach.const ℂ) SE univ where
  V := gwIsoKS_ball hF
  proj := gwIsoKS_proj S j hβ hF hD
  relOpen := gwIsoKS_ball_relOpen hF
  idem a ha := gwIsoKS_proj_idem S j hβ hF hD ha
  isScSmooth := by
    rw [gwIsoKS_ball_prod]
    exact gwIsoKS_proj_isScSmooth S j hβ hF hD hδ0

/-- **The core of the splicing is the core `gwIsoK_K` of the self-node**, over `|a| < a₁`. -/
theorem gwIsoKS_core_iff (hδ0 : 0 < δ 0) (a : ℂ) (v : SE 0) :
    (a, v) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core ↔
      ‖a‖ < gwIsoKP_a1 A hF ∧ (a, v.1) ∈ gwIsoK_K S j δ h0 hmono hβ := by
  change (‖a‖ < gwIsoKP_a1 A hF ∧ gwIsoKS_proj S j hβ hF hD a v = v) ↔ _
  have hv : v.1 ∈ sectionSpace A δ h0 hmono := (ScBanach.mem_levelSub _).1 v.2
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h, (gwIsoKP_K_iff S j hβ hF h v.1).2 ⟨hv, ?_⟩⟩
    rw [← gwIsoKS_proj_val S j hβ hF hD, he]
  · rintro ⟨h, hK⟩
    refine ⟨h, Subtype.ext ?_⟩
    rw [gwIsoKS_proj_val]
    exact ((gwIsoKP_K_iff S j hβ hF h v.1).1 hK).2

/-- **The core of the splicing at the self-node is an sc-smooth retract** of `ℂ ⊕ H^{3,δ₀}_c`. -/
theorem gwIsoKS_isScRetract_core (hδ0 : 0 < δ 0) :
    IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ)
      (gwIsoKS_splicing S j hβ hF hD hδ0).core :=
  (gwIsoKS_splicing S j hβ hF hD hδ0).isScRetract_core

/-- **`π_a` commutes with the action of `ℤ/2 = Aut(u)`** on `SE₀` (`gwIso_actG`), every `a`. -/
theorem gwIsoKS_actG_proj (g : Multiplicative (ZMod 2)) (a : ℂ) (x : SE 0) :
    gwIsoKS_proj S j hβ hF hD a (gwIso_actG A S δ h0 hmono g 0 x) =
      gwIso_actG A S δ h0 hmono g 0 (gwIsoKS_proj S j hβ hF hD a x) := by
  have e : gwIsoKS_proj S j hβ hF hD a x =
      (⟨gwIsoKP_proj S j hβ hF a x.1, (ScBanach.mem_levelSub _).2 (gwIsoKP_proj_mem S j hβ hF a
        ((ScBanach.mem_levelSub _).1 x.2))⟩ : (sectionScale A δ h0 hmono) 0) :=
    Subtype.ext (gwIsoKS_proj_val S j hβ hF hD a x)
  refine Subtype.ext ((gwIsoKS_proj_val S j hβ hF hD a _).trans ?_)
  exact (gwIsoKP_actG_projS S j hβ hF g a x).trans
    (congrArg (fun y => (gwIso_actG A S δ h0 hmono g 0 y).1) e.symm)

/-- **The action of `ℤ/2` preserves the core of the splicing.** -/
theorem gwIsoKS_core_actG (hδ0 : 0 < δ 0) (g : Multiplicative (ZMod 2)) {a : ℂ} {x : SE 0}
    (hx : (a, x) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core) :
    (a, gwIso_actG A S δ h0 hmono g 0 x) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core := by
  obtain ⟨ha, he⟩ := hx
  refine ⟨ha, ?_⟩
  change gwIsoKS_proj S j hβ hF hD a (gwIso_actG A S δ h0 hmono g 0 x) =
    gwIso_actG A S δ h0 hmono g 0 x
  rw [gwIsoKS_actG_proj]
  exact congrArg _ he

end Splice

/-! ## Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness for the splicing at the self-node**: for every `u` and every `e ≠ 0` there are an
`R`-symmetric atlas with `gwIsoKI_Far` and a neck `j` such that, for every weight sequence with
`0 < δ₀ < 2π`, every cut-off and given the density of the smooth sections, the sc-smooth
splicing `gwIsoKS_splicing` has its core over every `|a| < a₁` containing a vector `v ≠ 0` with
`R v = -v ≠ v`, together with `R v`. -/
theorem gwIsoKS_witness (u : S2 → E) (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode u, ∃ S : gwIso_Sym A, ∃ j : Fin A.nn,
      ∃ hF : gwIsoKI_Far A,
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ0 : 0 < δ 0),
      δ 0 < 2 * Real.pi → ∀ {β : ℝ → ℝ} (hβ : IsCutoff β) (hD : SectionsDense A δ h0 hmono),
      ∃ v : (sectionSc A δ h0 hmono hD) 0, v ≠ 0 ∧
        gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v = -v ∧
        gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v ≠ v ∧
        ∀ a : ℂ, ‖a‖ < gwIsoKP_a1 A hF →
          (a, v) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core ∧
          (a, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v) ∈
            (gwIsoKS_splicing S j hβ hF hD hδ0).core := by
  obtain ⟨A, S, j, hF, hw⟩ := gwIsoKW_witness u e he
  refine ⟨A, S, j, hF, fun δ h0 hmono hδ0 hδ β hβ hD => ?_⟩
  obtain ⟨v, hv, hv0, hT, hTne, hP⟩ := hw δ h0 hmono hδ hβ
  let x : (sectionSc A δ h0 hmono hD) 0 := ⟨v, (ScBanach.mem_levelSub _).2 hv⟩
  have hg : ∀ y : (sectionSc A δ h0 hmono hD) 0,
      (gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 y).1 =
        gwIso_Tlvl A S δ h0 hmono 0 y.1 := fun y => by
    rcases gwIso_actG_cases A S δ h0 hmono (Multiplicative.ofAdd 1) 0 with ⟨h1, -⟩ | ⟨-, eg⟩
    · exact absurd h1 gwIso_one_ne_zero
    · rw [eg]
      change gwIso_TSc A S δ h0 hmono 0 y.1 = _
      rw [gwIso_TSc_zero]
  have hTx : gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 x = -x :=
    Subtype.ext ((hg x).trans hT)
  refine ⟨x, fun h => hv0 (congrArg Subtype.val h), hTx, fun h => hTne ?_, fun a ha => ⟨?_, ?_⟩⟩
  · rw [← hg x, h]
  · refine ⟨ha, Subtype.ext ?_⟩
    change (gwIsoKS_proj S j hβ hF hD a x).1 = v
    rw [gwIsoKS_proj_val]
    exact (hP a ha).1
  · refine ⟨ha, Subtype.ext ?_⟩
    change (gwIsoKS_proj S j hβ hF hD a _).1 = _
    rw [gwIsoKS_proj_val, hg]
    exact (hP a ha).2

end Witness

end GWMemoir
