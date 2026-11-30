import GWMemoir.GwIsoMixU
import GWMemoir.GwIsoQClosed

/-!
# The splicing estimate as a local factorization of preimages

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 45–47) and
Theorem 3.13 (pp. 69–70), for the mixed pair `(Ψ, Ψ') = (gwIsoLF_unif, gwIsoO_unif)` at the
self-node (`GWMemoir.GwIsoMixU`).

`GwIsoMixU_PreBound` asks, near every `a ∈ W`, for preimages `u` of `(b, v)` (that is,
`⊕_{a₀} η_u ∘ φ_b = ⊕_b η_v`) with `‖u‖ ≤ C ‖v‖`.  This file states the estimate in the form in
which it will be proved: near every `a ∈ W`, the preimages are given by a family `P_b` of bounded
operators which is locally uniformly bounded and strongly continuous at `a`
(`GwIsoQ_LocPre a`).  The family will be `P_b = Out ∘ Sh_b ∘ In` (`gwIsoQ_locPre_of_factor`),
with `In` and `Out` independent of `b` and `Sh_b` a family of the kind of Theorem 5.1
(`gwIsoQ_c51_loc`).

* `GwIsoQ_LocPre a`: such a family of preimage operators near `a`.
* **`gwIsoQ_preBound_of_loc`**, **`gwIsoQ_cont_of_loc`**: from `GwIsoQ_LocPre a` at every
  `a ∈ W`: the preimage bound `GwIsoMixU_PreBound`, and the continuity of `a ↦ w(a, v)` on `W` for
  **every** `v` (no density argument is needed).
* **`gwIsoQ_locPre_iff`**: `GwIsoQ_LocPre a` for every `a ∈ W` holds iff `w` is jointly
  continuous on `W × H^{3,δ₀}_c` (level `0`).
* **`gwIsoQ_locPre_of_factor`**: a factorization `Out ∘ Sh_b ∘ In` of preimages, with `Sh_b`
  locally uniformly bounded and strongly continuous at `a`, gives `GwIsoQ_LocPre a`.
* **`gwIsoQ_factor_partial`**: the bundle; `gwIsoQ_witness`: the data of `gwIsoMix_witness`
  satisfy every hypothesis.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

section W

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "WW" => gwIsoPa_W a₀
local notation "ww" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "INV" => gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1

/-! ## 1. Local families of preimage operators -/

/-- **A family of preimage operators near `a`**: bounded operators `P_b` of level `0`, with
`P_b v` a preimage for `(b, v)` for `b ∈ W` near `a`, `‖P_b‖` bounded for `b` near `a`, and
`b ↦ P_b v` continuous at `a` for every `v`. -/
def GwIsoQ_LocPre (a : ℂ) : Prop :=
  ∃ P : ℂ → SE 0 →L[ℝ] SE 0,
    (∀ᶠ b in 𝓝 a, ∀ (hb : b ∈ WW) (v : SE 0),
      gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hb v (P b v)) ∧
    GwIsoQ_Loc P a

/-- **The preimage bound from local families.** -/
theorem gwIsoQ_preBound_of_loc
    (h : ∀ a ∈ WW, GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a) :
    GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 := by
  intro a ha
  obtain ⟨P, hP, ⟨C, hC⟩, -⟩ := h a ha
  refine ⟨C, ?_⟩
  filter_upwards [hP, hC] with b hb hb' hbW v
  exact ⟨P b v, hb hbW v, ((P b).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))⟩

include hS hδ0 in
/-- **Continuity of `a ↦ w(a, v)` on `W`, for every `v`, from local families**: near `a`,
`w(b, v) = (⊕_{a₀})⁻¹ (⊕_{a₀} η_{P_b v})` (`gwIsoMixU_w_eq_inv`). -/
theorem gwIsoQ_cont_of_loc (h : ∀ a ∈ WW, GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a)
    (v : SE 0) : ContinuousOn (fun a => ww (a, v)) WW := by
  intro a ha
  obtain ⟨P, hP, -, hc⟩ := h a ha
  have h1 : ContinuousAt (fun b => INV (P b v)) a :=
    (ContinuousLinearMap.continuous INV).continuousAt.comp (hc v)
  have h2 : (fun b => ww (b, v)) =ᶠ[𝓝 a] fun b => INV (P b v) := by
    filter_upwards [hP, (gwIsoPa_isOpen_W a₀).mem_nhds ha] with b hb hbW
    exact gwIsoMixU_w_eq_inv S j hD hS hF hδ0 hβ ha0 ha1 hbW (hb hbW v)
  exact (h1.congr h2.symm).continuousWithinAt

include hS hδ0 in
/-- **Joint continuity of `w` on `W × H^{3,δ₀}_c` (level `0`) from local families.** -/
theorem gwIsoQ_continuousOn_of_loc (h : ∀ a ∈ WW, GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a) :
    ContinuousOn ww (WW ×ˢ univ) :=
  (gwIsoMixA_w_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1).2
    (gwIsoQ_cont_of_loc S j hD hS hF hδ0 hβ ha0 ha1 h)

include hS hδ0 in
/-- **The converse**: joint continuity of `w` gives local families, namely `P_b = w(b, ·)`. -/
theorem gwIsoQ_loc_of_continuousOn (h : ContinuousOn ww (WW ×ˢ univ)) :
    ∀ a ∈ WW, GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a := by
  classical
  intro a ha
  have hsep := (gwIsoMixA_w_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1).1 h
  obtain ⟨C, hC⟩ := ((gwIsoMixA_w_continuousOn_iff_dense S j hD hS hF hδ0 hβ ha0 ha1).1 h).1 a ha
  set P : ℂ → SE 0 →L[ℝ] SE 0 := fun b =>
    if hb : b ∈ WW then gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hb else 0
  have hPw : ∀ b (hb : b ∈ WW) v, P b v = ww (b, v) := fun b hb v => by
    simp only [P, dif_pos hb]
    exact gwIsoMix_wCLM_apply S j hD hS hF hδ0 hβ ha0 ha1 hb v
  have hWn := (gwIsoPa_isOpen_W a₀).mem_nhds ha
  refine ⟨P, Eventually.of_forall fun b hb v => ?_, ⟨⟨max C 0, ?_⟩, fun v => ?_⟩⟩
  · rw [hPw b hb v]
    exact gwIsoMixU_pre_w S j hD hS hF hδ0 hβ ha0 ha1 hb v
  · filter_upwards [hC, hWn] with b hb hbW
    refine (P b).opNorm_le_bound (le_max_right _ _) fun v => ?_
    rw [hPw b hbW v]
    exact (hb v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have h1 : ContinuousAt (fun b => ww (b, v)) a := (hsep v).continuousAt hWn
    refine h1.congr ?_
    filter_upwards [hWn] with b hb
    exact (hPw b hb v).symm

include hS hδ0 in
/-- **Local families of preimage operators exist near every point of `W` iff `w` is jointly
continuous on `W × H^{3,δ₀}_c` (level `0`).** -/
theorem gwIsoQ_locPre_iff :
    (∀ a ∈ WW, GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a) ↔ ContinuousOn ww (WW ×ˢ univ) :=
  ⟨gwIsoQ_continuousOn_of_loc S j hD hS hF hδ0 hβ ha0 ha1,
    gwIsoQ_loc_of_continuousOn S j hD hS hF hδ0 hβ ha0 ha1⟩

/-! ## 2. Factorization -/

/-- **Preimages factored through two bounded operators and a family**: if, for `b ∈ W` near
`a`, `Out (Sh_b (In v))` is a preimage for `(b, v)`, and `Sh` is locally uniformly bounded and
strongly continuous at `a`, then `GwIsoQ_LocPre a` holds. -/
theorem gwIsoQ_locPre_of_factor {Z₁ Z₂ : Type*} [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] {a : ℂ} (In : SE 0 →L[ℝ] Z₁)
    (Sh : ℂ → Z₁ →L[ℝ] Z₂) (Out : Z₂ →L[ℝ] SE 0) (hSh : GwIsoQ_Loc Sh a)
    (hpre : ∀ᶠ b in 𝓝 a, ∀ (hb : b ∈ WW) (v : SE 0),
      gwIsoMixU_Pre (β := β) hD hF ha0 ha1 hb v (Out (Sh b (In v)))) :
    GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a :=
  ⟨fun b => Out.comp ((Sh b).comp In), hpre, gwIsoQ_loc_comp hSh In Out⟩

include hS hδ0 in
/-- **The partial result**: local families of preimage operators near every point of `W`
(for instance factorizations `Out ∘ Sh_b ∘ In` as in `gwIsoQ_locPre_of_factor`) give the
preimage bound `GwIsoMixU_PreBound`, a continuous choice of preimages `GwIsoMixU_PreCont v` for
every `v`, and the joint continuity of `w` on `W × H^{3,δ₀}_c` (level `0`); and they are
equivalent to that joint continuity. -/
theorem gwIsoQ_factor_partial :
    ((∀ a ∈ WW, GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a) →
      GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 ∧
        (∀ v : SE 0, GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v) ∧
        ContinuousOn ww (WW ×ˢ univ)) ∧
    ((∀ a ∈ WW, GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a) ↔ ContinuousOn ww (WW ×ˢ univ)) := by
  refine ⟨fun h => ⟨gwIsoQ_preBound_of_loc hD hF ha0 ha1 h, fun v =>
    gwIsoMixU_pre_of_cont S j hD hS hF hδ0 hβ ha0 ha1
      (gwIsoQ_cont_of_loc S j hD hS hF hδ0 hβ ha0 ha1 h v),
    gwIsoQ_continuousOn_of_loc S j hD hS hF hδ0 hβ ha0 ha1 h⟩,
    gwIsoQ_locPre_iff S j hD hS hF hδ0 hβ ha0 ha1⟩

end W

/-! ## 3. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the atlas, involution, neck, weights `nodeWeights`,
cut-off `stdCutoff` and `a₀` of `gwIsoMix_witness`, the conclusions of `gwIsoQ_factor_partial`
hold, and `v = 0` has the constant family `P_b = 0` of preimage operators near every `a ∈ W`
restricted to `v = 0` (every `(b, 0)` has the preimage `0`). -/
theorem gwIsoQ_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (_hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      (∀ {b : ℂ} (hb : b ∈ gwIsoPa_W a₀),
        gwIsoMixU_Pre (β := stdCutoff) hD hF ha0 ha1 hb 0 0) ∧
      ((∀ a ∈ gwIsoPa_W a₀, GwIsoQ_LocPre (β := stdCutoff) hD hF ha0 ha1 a) ↔
        ContinuousOn (gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1)
          (gwIsoPa_W a₀ ×ˢ univ)) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  have hδ0 := nodeWeights_spec.1
  have hβ := isCutoff_stdCutoff
  refine ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, fun {b} hb x => ?_,
    gwIsoQ_locPre_iff S j hD hS hF hδ0 hβ ha0 ha1⟩
  have e1 := gwIsoMixU_pre_w S j hD hS hF hδ0 hβ ha0 ha1 hb 0 x
  have e0 : gwIsoPb_w S j hD hF hβ ha0 ha1 (b, 0) = 0 :=
    (gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hb).map_zero
  rw [e0] at e1
  exact e1

end Witness

end GWMemoir
