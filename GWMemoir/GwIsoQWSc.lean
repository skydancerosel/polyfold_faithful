import GWMemoir.GwIsoQPreBound
import GWMemoir.GwIsoQInSc
import GWMemoir.GwIsoQOutSc

/-!
# The transition at the self-node is sc-smooth in `(a, v)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 43–47),
§3.1 (p. 66), Appendix 5.1, Theorem 5.1 (p. 137) and Theorem 3.13 (pp. 69–70), for the mixed
pair `(Ψ, Ψ') = (gwIsoLF_unif, gwIsoO_unif)` at the self-node of `sphereNode`.

Let `E'_m = H^{3+m,δ'_m}(ℝ × S¹)` (`Zs δ' h0' hmono' 3`, any strictly increasing weights
`δ'_m ≥ 0`) and `SE = H^{3,δ₀}_c` with its levels.  The pieces are:
* `In_k = gwIsoQ_InSc`: the cut-off reading of the coordinate `k` in the logarithmic
  coordinate at the node, an sc-operator `SE → E'` (`GWMemoir.GwIsoQInSc`);
* `Sh_{p(b)} = gwIsoQ_ShSc`: the shear family, of the class of Theorem 5.1's proof in `b ∈ W`
  (`GWMemoir.GwIsoQSc`);
* `Out'_k = gwIsoQOS_OutP`: the splicing at `a₀` of the coordinate `k`, followed by
  `(⊕_{a₀})⁻¹ ∘ ⊕_{a₀}`, an sc-operator `E' → SE` (`GWMemoir.GwIsoQOutSc`).

The level `0` identities of `GWMemoir.GwIsoQPreBound` are restated here at the weight `δ'_0`
(the underlying lemmas are general in the weight), so that they meet level `0` of `In_k` and
`Out'_k`.

* `gwIsoQW_sumOp`, `gwIsoQW_isScFam_sum`: finite sums `∑_{k < N} T_k` of sc-operators, and the
  class `IsScFam n` is closed under them.
* `gwIsoQW_fam`, **`gwIsoQW_fam_isScFam`**: `b ↦ ∑_k Out'_k ∘ Sh_{p(b)} ∘ In_k` is in the class
  `IsScFam n` on `W` for every `n`.
* **`gwIsoQW_w_eq`**, **`gwIsoQW_w_lvl`**: for `b ∈ W` near `a ∈ W`, with the reading radius
  `R(a)/2 + 3`, `w(b, ·) = ∑_k Out'_k ∘ Sh_{p(b)} ∘ In_k` on level `0` and on every level `m`.
* **`gwIsoQW_w_scSmooth`**: `(b, v) ↦ w(b, v)` is sc-smooth on `W ⊕ H^{3,δ₀}_c`.
* **`gwIsoQW_tmap_scSmooth`**: the transition map `(b, v) ↦ (τ̃(b) - τ₀, w(b, v))` is sc-smooth
  on `W ⊕ H^{3,δ₀}_c`.
* **`gwIsoQW_w_lvl_continuousOn`**: on every level `m`, `b ↦ w(b, v)` is continuous on `W`.
* `gwIsoQW_witness`: all hypotheses are satisfiable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Finite sums of families -/

section Sum

variable {X Y : ScBanach}

/-- **The sum `∑_{k < N} T_k` of finitely many sc-operators.** -/
def gwIsoQW_sumOp : (N : ℕ) → (Fin N → ScOperator X Y) → ScOperator X Y
  | 0, _ => ScOperator.zeroOp X Y
  | N + 1, T => gwIsoQW_sumOp N (fun k => T k.castSucc) + T (Fin.last N)

/-- On every level the sum is the sum of the level maps. -/
lemma gwIsoQW_sumOp_apply : ∀ (N : ℕ) (T : Fin N → ScOperator X Y) (m : ℕ) (x : X m),
    gwIsoQW_sumOp N T m x = ∑ k, T k m x
  | 0, _, _, _ => rfl
  | N + 1, T, m, x => by
    rw [Fin.sum_univ_castSucc, ← gwIsoQW_sumOp_apply N (fun k => T k.castSucc) m x]
    rfl

/-- **Finite sums of families in the class `IsScFam n` are in the class.** -/
theorem gwIsoQW_isScFam_sum {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ)
    {B : Set W} : ∀ (N : ℕ) {T : Fin N → W → ScOperator X Y},
    (∀ k, IsScFam n W X Y B (T k)) → IsScFam n W X Y B (fun a => gwIsoQW_sumOp N fun k => T k a)
  | 0, _, _ => isScFam_const n B (ScOperator.zeroOp X Y)
  | N + 1, _, h => (gwIsoQW_isScFam_sum n N fun k => h k.castSucc).add (h (Fin.last N))

end Sum

/-! ## 2. The band identity at any weight -/

section Band

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "WW" => gwIsoPa_W a₀
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "nE" => Module.finrank ℝ E
local notation "Sb" => glLength a₀ / 2 + 4

include hβ hS in
/-- **The band identity at the weight `d`**: for `b ∈ W` near `a ∈ W` and every `v`, the
representative of `Sh_{p(b)} (In v)`, both at the weight `d ≥ 0`, is, on the band
`|Re ζ| ≤ R(a₀)/2 + 3`, the lift of `⊕_b η_v ∘ φ_b⁻¹`. -/
theorem gwIsoQW_rep_ShIn {a : ℂ} (haW : a ∈ WW) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ b in 𝓝 a, ∀ (hb : b ∈ WW) (v : SE 0) (ζ : ℂ), |ζ.re| ≤ glLength a₀ / 2 + 3 →
      gwIsoQ_rep (gwIsoQ_Sh (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 Sb β (gwIsoQ_rho Sb) 3 hd
        (Fin nE) (gwIsoQ_pb a₀ b) (gwIsoQ_In hD hS (glLength a / 2 + 3) hd v)) ζ =
        gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hb) hb.2.1
          (gwIsoU_eta hD v)) ζ := by
  filter_upwards [gwIsoQ_ShIn_rep hD hS hβ ha0 ha haW hd] with b hb hb' v ζ hζ
  obtain ⟨_, hbv⟩ := hb
  obtain ⟨F, hFc, hFp, hFae, hFb⟩ := hbv v
  have hU : ζ.re ∈ Ioo (-Sb) Sb := by
    rw [mem_Ioo, ← abs_lt]
    linarith
  rw [gwIsoQ_rep_eq_band _ isOpen_Ioo (fun k => (hFc k).continuousOn)
    (fun k s _ t => hFp k s t) (fun k => by rw [gwIsoQ_In_val_eq]; exact hFae k) hU]
  have hband : ∀ k, F k (ζ.re, ζ.im) = crd k (gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha
      (gwIsoPa_W_ne hb') hb'.2.1 (gwIsoU_eta hD v)) ζ) := fun k => by
    rw [hFb k (ζ.re, ζ.im) (by simp only; linarith)]
  simp only [hband]
  exact gwIsoQ_sum_crd _

end Band

/-! ## 3. The family `b ↦ ∑_k Out'_k ∘ Sh_{p(b)} ∘ In_k` -/

section Fam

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
local notation "WW" => gwIsoPa_W a₀
local notation "ww" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "INV" => gwIsoMix_invCLM S j hD hS hF hδ0 hβ ha0 ha1
local notation "Sb" => glLength a₀ / 2 + 4

/-- **The shear family on `E'_m = H^{3+m,δ'_m}(ℝ × S¹)` along the gluing parameters**, with
`L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`, saturation `R(a₀)/2 + 4` and cut-off `ρ_{R(a₀)/2+4}`. -/
abbrev gwIsoQW_Sh (β : ℝ → ℝ) (a₀ b : ℂ) : ScOperator ZZ ZZ :=
  gwIsoQ_ShSc δs h0' hmono' (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) β
    (gwIsoQ_rho (glLength a₀ / 2 + 4)) (gwIsoQ_pb a₀ b)

/-- The coordinate `k` of the family: `Out'_k ∘ Sh_{p(b)} ∘ In_k`, with reading radius `S₁`. -/
def gwIsoQW_term (S₁ : ℝ) (k : Fin nE) (b : ℂ) : ScOperator SE SE :=
  (gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k).comp
    ((gwIsoQW_Sh δs h0' hmono' β a₀ b).comp (gwIsoQ_InSc hD hS δs h0' hmono' S₁ k))

/-- **The family `b ↦ ∑_k Out'_k ∘ Sh_{p(b)} ∘ In_k`** of sc-operators of `H^{3,δ₀}_c`. -/
def gwIsoQW_fam (S₁ : ℝ) (b : ℂ) : ScOperator SE SE :=
  gwIsoQW_sumOp nE fun k => gwIsoQW_term S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' S₁ k b

/-- **The family is in the class `IsScFam n` on `W`**, for every `n` and every `S₁`. -/
theorem gwIsoQW_fam_isScFam (S₁ : ℝ) (n : ℕ) :
    IsScFam n ℂ SE SE WW (gwIsoQW_fam S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' S₁) :=
  gwIsoQW_isScFam_sum n nE fun k =>
    gwIsoQ_ShScIn_isScFam hD hS δs h0' hmono' _ _ (gwIsoQ_pb_self_pos ha0 ha) hβ.smooth
      (gwIsoQ_rho_contDiff _) (gwIsoQ_rho_hasCompactSupport _) a₀ S₁ k
      (gwIsoQOS_OutP S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' k) n

/-- **Level `0` of the family**: `INV (Out (Sh_{p(b)} (In v)))`, all at the weight `δ'_0`. -/
theorem gwIsoQW_fam_zero (S₁ : ℝ) (b : ℂ) (v : SE 0) :
    gwIsoQW_fam S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' S₁ b 0 v =
      INV (gwIsoQ_Out hD hS hF hβ ha0 ha1 hd'
        (gwIsoQ_Sh (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 Sb β (gwIsoQ_rho Sb) 3 hd' (Fin nE)
          (gwIsoQ_pb a₀ b) (gwIsoQ_In hD hS S₁ hd' v))) := by
  rw [gwIsoQW_fam, gwIsoQW_sumOp_apply,
    ← gwIsoQOS_OutP_sum S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gwIsoQW_term, ScOperator.comp_apply, ScOperator.comp_apply, gwIsoQ_InSc_zero]
  rfl

include hδ0 in
/-- **Step 4 on level `0`**: for `b ∈ W` near `a ∈ W`, with the reading radius `R(a)/2 + 3`,
`w(b, v) = ∑_k Out'_k (Sh_{p(b)} (In_k v))` for every `v`. -/
theorem gwIsoQW_w_eq {a : ℂ} (haW : a ∈ WW) :
    ∀ᶠ b in 𝓝 a, ∀ (_ : b ∈ WW) (v : SE 0),
      ww (b, v) = gwIsoQW_fam S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' (glLength a / 2 + 3)
        b 0 v := by
  filter_upwards [gwIsoQW_rep_ShIn hD hS hF hβ ha0 ha1 haW hd'] with b hb hbW v
  rw [gwIsoQW_fam_zero]
  exact gwIsoMixU_w_eq_inv S j hD hS hF hδ0 hβ ha0 ha1 hbW
    (gwIsoQ_Out_isPre hD hS hF hβ ha0 ha1 hbW v _ (hb hbW v))

include hδ0 in
/-- **Step 4 on every level**: for `b ∈ W` near `a ∈ W`, the operator `v ↦ w(b, v)` on level
`m` (`gwIsoMixL_wCLM`) is level `m` of `∑_k Out'_k ∘ Sh_{p(b)} ∘ In_k`. -/
theorem gwIsoQW_w_lvl {a : ℂ} (haW : a ∈ WW) :
    ∀ᶠ b in 𝓝 a, ∀ (hb : b ∈ WW) (m : ℕ) (v : SE m),
      gwIsoMixL_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hb m v =
        gwIsoQW_fam S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' (glLength a / 2 + 3) b m v := by
  filter_upwards [gwIsoQW_w_eq S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' haW] with b hb hbW m v
  apply (sectionSc A δ h0 hmono hD).toBase_injective m
  rw [gwIsoMixL_wCLM_toBase, ScOperator.toBase_comm, hb hbW]

include hS hδ0 δs h0' hmono' in
/-- **Step 5 for the scale `E'`**: `(b, v) ↦ w(b, v)` is sc-smooth on `W ⊕ H^{3,δ₀}_c`. -/
theorem gwIsoQW_w_scSmooth_of :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := SE) (famDom SE WW) ww := by
  have hU := isScDomain_famDom (X := SE) (gwIsoPa_isOpen_W a₀)
  refine IsScSmooth.of_locally hU fun p hp => ?_
  obtain ⟨t, ht, hto, hat⟩ := eventually_nhds_iff.1
    (gwIsoQW_w_eq S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' (a := p.1) hp)
  have hB : IsOpen (WW ∩ t) := (gwIsoPa_isOpen_W a₀).inter hto
  refine ⟨{q | q.1 ∈ t}, hto.preimage continuous_fst, hat, fun n => ?_⟩
  have e : famDom SE WW ∩ {q | q.1 ∈ t} = famDom SE (WW ∩ t) := rfl
  rw [e]
  have hfam : IsScFam n ℂ SE SE (WW ∩ t)
      (gwIsoQW_fam S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' (glLength p.1 / 2 + 3)) :=
    gwIsoQ_isScFam_comp_contDiffOn (φ := id)
      (gwIsoQW_fam_isScFam S j hD hS hF hδ0 hβ ha0 ha1 δs h0' hmono' _ n) hB contDiffOn_id
      fun _ hx => hx.1
  refine IsSck.congr (isScDomain_famDom hB) (fun q hq => ?_) (hfam.isSck hB)
  exact (ht q.1 hq.2 hq.1 q.2).symm

end Fam

/-! ## 4. Sc-smoothness of `w` and of the transition map -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "WW" => gwIsoPa_W a₀
local notation "ww" => gwIsoPb_w S j hD hF hβ ha0 ha1

include hS hδ0 in
/-- **`(b, v) ↦ w(b, v)` is sc-smooth on `W ⊕ H^{3,δ₀}_c`.** -/
theorem gwIsoQW_w_scSmooth :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := SE) (famDom SE WW) ww :=
  gwIsoQW_w_scSmooth_of S j hD hS hF hδ0 hβ ha0 ha1 δ h0 hmono

include hS hδ0 in
/-- **The transition map `(b, v) ↦ (τ̃(b) - τ₀, w(b, v))` from `Ψ` to `Ψ'` is sc-smooth on
`W ⊕ H^{3,δ₀}_c`.** -/
theorem gwIsoQW_tmap_scSmooth :
    IsScSmooth (E := (ScBanach.const ℂ).prod SE) (F := (ScBanach.const ℂ).prod SE)
      (famDom SE WW) (gwIsoPb_tmap S j hD hF hβ ha0 ha1) := by
  have hU := isScDomain_famDom (X := SE) (gwIsoPa_isOpen_W a₀)
  have h1 := (gwIsoPa_shape_isScSmooth a₀ SE).of_subset hU fun q hq => hq.1
  exact h1.scPair hU (gwIsoQW_w_scSmooth S j hD hS hF hδ0 hβ ha0 ha1)

include hS hδ0 in
/-- **On every level `m`, `b ↦ w(b, v)` is continuous on `W`**: for `v` on level `m` there is a
map `f : ℂ → SE_m`, continuous on `W`, with `f(b)` read on level `0` equal to `w(b, v)`. -/
theorem gwIsoQW_w_lvl_continuousOn (m : ℕ) (v : SE m) :
    ∃ f : ℂ → SE m, ContinuousOn f WW ∧ ∀ b ∈ WW,
      (sectionSc A δ h0 hmono hD).toBase m (f b) =
        ww (b, (sectionSc A δ h0 hmono hD).toBase m v) := by
  classical
  refine ⟨fun b => if hb : b ∈ WW then gwIsoMixL_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hb m v
    else 0, fun a ha => ?_, fun b hb => ?_⟩
  · have hev := gwIsoQW_w_lvl S j hD hS hF hδ0 hβ ha0 ha1 δ h0 hmono ha
    have hc : ContinuousOn (fun b => gwIsoQW_fam S j hD hS hF hδ0 hβ ha0 ha1 δ h0 hmono
        (glLength a / 2 + 3) b m v) WW := by
      have hfc : ContinuousOn (fun q : ℂ × SE m => gwIsoQW_fam S j hD hS hF hδ0 hβ ha0 ha1 δ h0
          hmono (glLength a / 2 + 3) q.1 m q.2) (WW ×ˢ univ) :=
        (gwIsoQW_fam_isScFam S j hD hS hF hδ0 hβ ha0 ha1 δ h0 hmono (glLength a / 2 + 3)
          0).famC m
      have hmap : ContinuousOn (fun b : ℂ => ((b, v) : ℂ × SE m)) WW :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hmt : MapsTo (fun b : ℂ => ((b, v) : ℂ × SE m)) WW (WW ×ˢ univ) :=
        fun b hb => ⟨hb, mem_univ _⟩
      have := hfc.comp hmap hmt
      exact this
    refine (hc a ha).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with b hb hbW
      simp only [dif_pos hbW]
      exact hb hbW m v
    · simp only [dif_pos ha]
      exact hev.self_of_nhds ha m v
  · simp only [dif_pos hb]
    exact gwIsoMixL_wCLM_toBase S j hD hS hF hδ0 hβ ha0 ha1 hb m v

end Smooth

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the data of `gwIsoMix_witness` and the cut-off
`stdCutoff`, `W` contains `a₀`, and `w` and the transition map are sc-smooth on
`W ⊕ H^{3,δ₀}_c`. -/
theorem gwIsoQW_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (_hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      a₀ ∈ gwIsoPa_W a₀ ∧
      IsScSmooth (E := (ScBanach.const ℂ).prod
          (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD))
        (F := sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)
        (famDom (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)
          (gwIsoPa_W a₀)) (gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1) ∧
      IsScSmooth (E := (ScBanach.const ℂ).prod
          (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD))
        (F := (ScBanach.const ℂ).prod
          (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD))
        (famDom (sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)
          (gwIsoPa_W a₀)) (gwIsoPb_tmap S j hD hF isCutoff_stdCutoff ha0 ha1) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  have hδ0 := nodeWeights_spec.1
  have hβ := isCutoff_stdCutoff
  exact ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1,
    gwIsoPa_mem_W ha0 (gwIsoKP_a1_half hF ha1),
    gwIsoQW_w_scSmooth S j hD hS hF hδ0 hβ ha0 ha1,
    gwIsoQW_tmap_scSmooth S j hD hS hF hδ0 hβ ha0 ha1⟩

end Witness

end GWMemoir
