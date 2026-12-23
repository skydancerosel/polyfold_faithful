import GWMemoir.G1YE5
import GWMemoir.GwIsoLenFaith

/-!
# Tangent-faithfulness of the torus charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Proposition
3.12, for the smooth tori with one marked point and maps into `Q = E / Λ`, `E ≠ 0`.

Let `A ∈ SL₂(ℤ)` fix the point `(τ, w)` of `{Re τ > 0} × K_c` and let `TA = id` on the tangent
space at it.  The second component of `A (τ, w)` is `w ∘ A⁻¹`, a linear map of `w` alone; so
`w ∘ A⁻¹ = w` for the vectors `(0, π_c w)`, which are tangent, for a dense set of `w`, and hence for
all of `K_c ≅ H³(S¹ × S¹, E)`.  For `E ≠ 0` this gives `A = 1`.

* `g1ye_Hk_smul`: trigonometric functions times a vector are in `H^k(S¹ × S¹, E)`;
  **`g1ye_sl_eq_id`**: if `f ∘ A = f` for all `f ∈ H³(S¹ × S¹, E)`, then `A = id`.
* **`g1ye_tor_tangent`**: the statement for `{Re τ > 0} × K_c`.
* `G1yeFam.unif_tf`: tangent-faithfulness passes to the points over a slice.
* **`g1ye_torUnif_isTangentFaithfulAt`**: the uniformizers over the slices are tangent-faithful at
  every smooth point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.MPolyfold

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Functions on `S¹ × S¹` separate the matrices -/

section Sep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function with smooth lift to `ℝ²`, times a vector, is of class `H^k`. -/
lemma g1ye_Hk_smul {h : G1yaT → ℝ} (hh : ContDiff ℝ ∞ fun p => h (g1ya_mk p)) (e : E) (k : ℕ) :
    (fun t => h t • e) ∈ g1ya_Hk E k := fun p =>
  (sobInvAt_const saGL e p).smul (h := fun q => h (g1ya_mk q))
    (Eventually.of_forall fun _ => hh.contDiffAt)

lemma g1ye_toCircle_contDiff : ContDiff ℝ ∞ fun x : ℝ =>
    ((AddCircle.toCircle (T := (1 : ℝ)) (x : UnitAddCircle) : Circle) : ℂ) := by
  have e : (fun x : ℝ => ((AddCircle.toCircle (T := (1 : ℝ)) (x : UnitAddCircle) : Circle) : ℂ)) =
      fun x : ℝ => Complex.exp (((2 * Real.pi / 1 * x : ℝ) : ℂ) * Complex.I) := by
    funext x
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  rw [e]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const)

variable [Nontrivial E]

/-- **If `f ∘ Φ = f` for all `f ∈ H^k(S¹ × S¹, E)`, `E ≠ 0`, then `Φ = id`.** -/
theorem g1ye_sl_eq_id {Φ : G1yaT → G1yaT} (k : ℕ) (h : ∀ f ∈ g1ya_Hk E k, f ∘ Φ = f)
    (t : G1yaT) : Φ t = t := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have key : ∀ q : G1yaT → UnitAddCircle, (∃ q' : ℝ × ℝ → ℝ, ContDiff ℝ ∞ q' ∧
      ∀ p, q (g1ya_mk p) = (q' p : UnitAddCircle)) → q (Φ t) = q t := by
    rintro q ⟨q', hq', hq⟩
    refine AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Circle.ext ?_)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        ((AddCircle.toCircle (T := (1 : ℝ)) (q (g1ya_mk p)) : Circle) : ℂ) := by
      have e : (fun p : ℝ × ℝ => ((AddCircle.toCircle (T := (1 : ℝ)) (q (g1ya_mk p)) : Circle) : ℂ))
          = (fun x : ℝ => ((AddCircle.toCircle (T := (1 : ℝ)) (x : UnitAddCircle) : Circle) : ℂ)) ∘
            q' := funext fun p => by rw [hq]; rfl
      rw [e]
      exact g1ye_toCircle_contDiff.comp hq'
    have h1 := congrFun (h _ (g1ye_Hk_smul (E := E)
      (h := fun s => ((AddCircle.toCircle (T := (1 : ℝ)) (q s) : Circle) : ℂ).re)
      (Complex.reCLM.contDiff.comp hs) e k)) t
    have h2 := congrFun (h _ (g1ye_Hk_smul (E := E)
      (h := fun s => ((AddCircle.toCircle (T := (1 : ℝ)) (q s) : Circle) : ℂ).im)
      (Complex.imCLM.contDiff.comp hs) e k)) t
    exact Complex.ext (smul_left_injective ℝ he h1) (smul_left_injective ℝ he h2)
  exact Prod.ext (key Prod.fst ⟨Prod.fst, contDiff_fst, fun _ => rfl⟩)
    (key Prod.snd ⟨Prod.snd, contDiff_snd, fun _ => rfl⟩)

/-- A matrix which fixes a shape and acts trivially on `S¹ × S¹` is `1`. -/
theorem g1ye_eq_one_of_sl {M : SL2} {τ : G1ybSh} (hM : M • τ = τ) (h : ∀ t, g1ya_sl M t = t) :
    M = 1 :=
  g1yb_iso_injective hM (one_smul SL2 τ) (NodalSurface.Iso.ext fun x =>
    (h x).trans (g1yb_sl_one x).symm)

end Sep

/-! ## 2. The torus chart before the quotient -/

section Tor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "GG" => g1ya_G hD β hc0 (gwIsoKP_a1_half hF hc1)
local notation "OT" => g1ya_torO S j hD hF hδ0 hβ hc1
local notation "TA" => g1ya_torAct S j hD hS hF hδ0 hβ hc0 hc1
local notation "LL" => g1ya_slOp S j hD hS hF hδ0 hβ hc0 hc1
local notation "PT" => g1ya_torPoly S j hD hF hδ0 hβ hc1
local notation "PE" => gwIsoU_poly hD
local notation "SO" => g1ye_shO S j hD hF hδ0 hβ hc1
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

/-- A linear map of the second component of `(τ, w)`, as a map into `SE`. -/
def g1ye_sndMap (B : ScOperator SE SE) (q : OT) : gwIsoU_O hD := ULift.up ⟨B 0 q.down.1.2, trivial⟩

theorem g1ye_sndMap_smooth (B : ScOperator SE SE) :
    (PT).IsScSmoothMap PE (g1ye_sndMap S j hD hF hδ0 hβ hc1 B) :=
  saC_isScSmoothOn_retract _ _ _ _ isOpen_univ (isScDomain_univ _)
    ((B.comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth (isScDomain_univ _))
    (fun _ _ => mem_univ _) fun _ _ => rfl

/-- **`TA = id` at a fixed point `(τ, w)` forces `A = 1`**, for `E ≠ 0`. -/
theorem g1ye_tor_tangent [Nontrivial E] (y : (PT).SmoothLevel) (M : SL2)
    (hM : TA M ((PT).smoothVal y) = (PT).smoothVal y)
    (hT : ∀ v ∈ (PT).tangentFiber ((PT).smoothIncl y 1),
      tangentMap (g1ya_torAct_smooth S j hD hS hF hδ0 hβ hc0 hc1 M) v = v) : M = 1 := by
  set SP := g1ya_torSplicing S j hD hF hδ0 hβ hc1
  let χ := saURetractChart (g1ya_tor_isScRetract S j hD hF hδ0 hβ hc1)
    (g1ya_tor_o0 S j hD hF hδ0 hβ hc1)
  have hχ : (PT).IsChart χ := (PT).isChart_of_mem (mem_singleton _)
  let φ := saURetractChart (isScRetract_univ SE) ⟨0, trivial⟩
  have hφ : (PE).IsChart φ := (PE).isChart_of_mem (mem_singleton _)
  let x₀ := (PT).levelVal 1 ((PT).smoothIncl y 1)
  have hx₀ : x₀ ∈ (PT).levelSet 1 := ((PT).smoothIncl y 1).2
  set X : ((ScBanach.const ℂ).prod SE) 1 := levelLift χ 1 x₀
  have hXb : ((ScBanach.const ℂ).prod SE).toBase 1 X = x₀.down.1 :=
    (PT).toBase_levelLift hχ (mem_univ _) hx₀
  have hXr : X ∈ ((ScBanach.const ℂ).prod SE).lvlSet SP.retraction.retract 1 := by
    rw [ScBanach.mem_lvlSet, SP.retraction_retract, hXb]
    exact x₀.down.2
  set a : ℂ := (((ScBanach.const ℂ).prod SE).toBase 1 X).1
  have hfix : ∀ w₁ : SE 1, LL M 0 (SP.proj a ((SE).toBase 1 w₁)) =
      SP.proj a ((SE).toBase 1 w₁) := by
    intro w₁
    set u : ((ScBanach.const ℂ).prod SE) 0 :=
      (((0 : (ScBanach.const ℂ) 0), SP.proj a ((SE).toBase 1 w₁)) : ((ScBanach.const ℂ).prod SE) 0)
    have hu : (X, u) ∈ retractTangent χ.model.E χ.model.C χ.model.O := by
      change ((X, u) : ((ScBanach.const ℂ).prod SE).tangent 0) ∈
        retractTangent ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ) SP.core
      rw [← SP.retraction_retract, retractTangent_eq, SP.retraction.mem_tangent_iff_mem_range hXr]
      exact ⟨_, gwIsoF_scDeriv_retr SP (SP.retraction.lvlSet_retract_subset 1 hXr) w₁⟩
    let α : (PT).TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ hu)
    have hα : α ∈ (PT).tangentFiber ((PT).smoothIncl y 1) := by
      refine MPolyfold.level_ext ?_
      change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
      exact (congrArg χ.symm ((PT).toBase_levelLift hχ (mem_univ _) hx₀)).trans
        (χ.symm_apply_apply (mem_univ _))
    have hαχ : α ∈ tangentChartSet χ := mem_univ _
    have hs1 := g1ye_sndMap_smooth S j hD hF hδ0 hβ hc1 (ScOperator.id SE)
    have hs2 := g1ye_sndMap_smooth S j hD hF hδ0 hβ hc1 (LL M)
    have hs3 := g1ya_torAct_smooth S j hD hS hF hδ0 hβ hc0 hc1 M
    have h1 := tangentChartMap_tangentMap_of_linear hs1 hχ hφ
      ((ScOperator.id SE).comp ((ScBanach.const ℂ).prodSndOp SE)) (fun _ _ => mem_univ _)
      (fun _ _ => rfl) hαχ
    have h2 := tangentChartMap_tangentMap_of_linear hs2 hχ hφ
      ((LL M).comp ((ScBanach.const ℂ).prodSndOp SE)) (fun _ _ => mem_univ _)
      (fun _ _ => rfl) hαχ
    have h3 : tangentMap hs2 α = tangentMap hs1 α :=
      (congrFun (tangentMap_comp hs1 hs3) α).trans (congrArg (MPolyfold.tangentMap hs1) (hT α hα))
    have e1 : (tangentChartMap hχ α).2 = u := congrArg Prod.snd (tangentChartMap_mk_ofVec hχ hu)
    have h4 := (congrArg Prod.snd h2).symm.trans ((congrArg (fun v => (tangentChartMap hφ v).2)
      h3).trans (congrArg Prod.snd h1))
    rw [e1] at h4
    exact h4
  have hd : Dense (Submodule.span ℝ (range ((SE).toBase 1)) : Set (SE 0)) :=
    Dense.mono Submodule.subset_span ((SE).denseRange_inclK 0 1)
  have hall : (LL M 0).comp (SP.proj a) = SP.proj a := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨w₁, rfl⟩
    exact hfix w₁
  have hsl : ∀ t, g1ya_sl M⁻¹ t = t := g1ye_sl_eq_id (E := E) 3 fun f hf => by
    obtain ⟨w, hw, rfl⟩ := g1ya_G_exists S j hD hS hF hδ0 hβ hc0 hc1 hf
    have h2 : LL M 0 w = w := (congrArg (LL M 0) hw.symm).trans
      ((congrArg (fun L : SE 0 →L[ℝ] SE 0 => L w) hall).trans hw)
    exact (g1ya_slOp_G S j hD hS hF hδ0 hβ hc0 hc1 M w).symm.trans (congrArg GG h2)
  have hτ : M • SO ((PT).smoothVal y) = SO ((PT).smoothVal y) :=
    G1ybSh.ext ((g1ye_mob_eq M _).symm.trans (congrArg (fun q : OT => q.down.1.1) hM))
  exact inv_eq_one.1 (g1ye_eq_one_of_sl (inv_smul_eq_iff.2 hτ.symm) hsl)

/-! ## 3. The quotient and the slices -/

/-- **Tangent-faithfulness of the action on `{(τ, [w])}`**, for the elements of finite order. -/
theorem g1ye_torFam_tangent [Nontrivial E] (y : (TF).P.SmoothLevel) (M : SL2)
    (hf : IsOfFinOrder M) (hM : M • (TF).P.smoothVal y = (TF).P.smoothVal y)
    (hT : ∀ v ∈ (TF).P.tangentFiber ((TF).P.smoothIncl y 1),
      tangentMap ((TF).smooth M) v = v) : M = 1 := by
  let := g1ya_torMulAction S j hD hS hF hδ0 hβ hc0 hc1
  obtain ⟨x, hxy⟩ := g1ydTP_surjective L S j hD hF hδ0 hβ hc1 ((TF).P.smoothVal y)
  have hx : x ∈ (PT).smoothSet := ((g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1).mem_smoothSet_iff
    x).1 (by rw [hxy]; exact y.2)
  let x' : (PT).SmoothLevel := ⟨x, hx⟩
  exact g1yd_tangent_transfer _ _ (g1ydT_act_add L S j hD hS hF hδ0 hβ hc0 hc1)
    (g1ya_torAct_smooth S j hD hS hF hδ0 hβ hc0 hc1) (TF).smooth
    ((PT).smoothIncl x' 1) ((TF).P.smoothIncl y 1) hxy
    (fun g hg hv => g1ye_tor_tangent S j hD hS hF hδ0 hβ hc0 hc1 x' g hg hv) M hf hM hT

end Tor

namespace G1yeFam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} (T : G1yeFam L)
variable {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) (d : ℝ)
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 d)}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {τ₀ : G1ybSh} {D : Set G1ybSh} (hD : G1ybIsSlice τ₀ D)
  (hOb : ∀ z, T.sh z ∈ D → T.Psi hsq hskew d z ∈ Ob) [Nonempty (T.OD D)]

/-- **Tangent-faithfulness passes to the points over a slice.** -/
theorem unif_tf (h : ∀ (y : T.P.SmoothLevel) (M : SL2), IsOfFinOrder M →
      M • T.P.smoothVal y = T.P.smoothVal y →
      (∀ v ∈ T.P.tangentFiber (T.P.smoothIncl y 1), tangentMap (T.smooth M) v = v) → M = 1)
    (y : (T.unif hsq hskew d hD hfin hOb).P.SmoothLevel) :
    IsTangentFaithfulAt (T.unif hsq hskew d hD hfin hOb) y := by
  intro g hg hT
  let U := T.unif hsq hskew d hD hfin hOb
  let g' : GD τ₀ := g
  have hDo := T.isOpen_OD hD
  let v : T.OD D := U.P.smoothVal y
  have hv : v.1 ∈ T.P.smoothSet :=
    (MPolyfold.mem_smoothSet_restrictOpen_iff hDo v).1 (U.P.smoothVal_mem y)
  let y' : T.P.SmoothLevel := ⟨v.1, hv⟩
  have hι := MPolyfold.isScSmoothMap_subtypeVal (P := T.P) hDo
  have := g1yb_finite_stab τ₀
  have hfo : IsOfFinOrder g'.down.1 :=
    (MulAction.stabilizer SL2 τ₀).subtype.isOfFinOrder (isOfFinOrder_of_finite g'.down)
  refine ULift.ext _ _ (Subtype.ext (h y' g'.down.1 hfo
    (congrArg (fun z : T.OD D => z.1) hg) fun w hw => ?_))
  have hwV : w ∈ T.P.tangentPreimage (T.OD D) := by
    change T.P.levelVal 1 (T.P.tangentProj w) ∈ T.OD D
    rw [show T.P.tangentProj w = T.P.smoothIncl y' 1 from hw]
    exact v.2
  rw [← MPolyfold.range_tangentMap_subtypeVal hDo] at hwV
  obtain ⟨α, rfl⟩ := hwV
  have hα : U.tangentSmul g α = α := by
    refine hT α (MPolyfold.level_ext (Subtype.ext ?_))
    have e := MPolyfold.levelVal_tangentProj_tangentMap_subtypeVal (P := T.P) hDo α
    rw [show T.P.tangentProj (MPolyfold.tangentMap hι α) = T.P.smoothIncl y' 1 from hw] at e
    exact e.symm
  have e1 := congrFun (MPolyfold.tangentMap_comp (T.smooth g'.down.1) hι) α
  have e2 := congrFun (MPolyfold.tangentMap_comp hι (U.smooth_smul g)) α
  change MPolyfold.tangentMap (T.smooth g'.down.1) (MPolyfold.tangentMap hι α) = _
  refine e1.symm.trans (e2.trans ?_)
  exact congrArg (MPolyfold.tangentMap hι) hα

end G1yeFam

section Unif

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)
  {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {τ₀ : G1ybSh} {D : Set G1ybSh} (hsl : G1ybIsSlice τ₀ D)

local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

/-- **The torus charts are tangent-faithful at every smooth point**, for `E ≠ 0`. -/
theorem g1ye_torUnif_isTangentFaithfulAt [Nontrivial E]
    (hOb : ∀ z, (TF).sh z ∈ D → (TF).Psi hsq hskew (δ 0) z ∈ Ob)
    (y : (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl hOb).P.SmoothLevel) :
    IsTangentFaithfulAt (g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin hsl hOb) y :=
  haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀, hsl.mem⟩
  (TF).unif_tf hsq hskew (δ 0) hfin hsl hOb
    (g1ye_torFam_tangent L S j hD hS hF hδ0 hβ hc0 hc1) y

end Unif

end GWMemoir
