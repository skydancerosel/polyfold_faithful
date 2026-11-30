import GWMemoir.GwIsoQFactor
import GWMemoir.GwIsoQOut
import GWMemoir.GwIsoQLiftAe
import GWMemoir.GwIsoPairPropMixed

/-!
# The splicing estimate at the self-node: assembly of the factorization `Out ∘ Sh_b ∘ In`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 43–47),
Appendix 5.1, Theorem 5.1 (p. 137), Theorem 3.13 (pp. 69–70) and Theorem 3.22, for the mixed
pair `(Ψ, Ψ') = (gwIsoLF_unif, gwIsoO_unif)` at the self-node of `sphereNode`.

Near every `a ∈ W`, the preimages of the glued maps factor as `Out (Sh_{p(b)} (In v))`:
* `In = gwIsoQ_In hD hS (R(a)/2 + 3)`, the cut-off reading in the logarithmic coordinate at the
  node (`GWMemoir.GwIsoQIn`);
* `Sh_{p(b)}`, the shear family with `L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`, saturation `R(a₀)/2 + 4` and
  cut-off `ρ_{R(a₀)/2+4}`, a sum of three families of Theorem 5.1 (`GWMemoir.GwIsoQShear`);
* `Out = gwIsoQ_Out`, the splicing at `a₀` (`GWMemoir.GwIsoQOut`).

The band identity (`gwIsoQ_rep_ShIn`) comes from `gwIsoQ_ShIn_rep` (`GWMemoir.GwIsoQLiftAe`)
and `gwIsoQ_rep_eq_band`, by the expansion of a vector in the basis `Module.finBasis ℝ E`.

* **`gwIsoQ_locPre`**: a locally uniformly bounded, strongly continuous family of preimage
  operators near every `a ∈ W`.
* **`gwIsoQ_preBound`**, **`gwIsoQ_preCont`** (for every `v`), **`gwIsoQ_w_continuousOn`**: the
  preimage bound, continuous preimages, and the joint continuity of `w` on
  `W × H^{3,δ₀}_c` (level `0`).
* **`gwIsoQ_tmap_continuousOn`**: the joint continuity of the transition map
  `(a, v) ↦ (τ̃(a) - τ₀, w(a, v))` on `W × H^{3,δ₀}_c`.
* **`gwIsoPr_MixedV1Inv_holds`**: the sequence condition for `(Ψ', Ψ)`; and Theorem 3.22 for
  `{Ψ, Ψ'}` and the polyfold structure from the reverse sequence condition alone.
* `gwIsoQ_preBound_witness`: all hypotheses are satisfiable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The basis expansion -/

section Basis

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `∑_k e_k*(x) e_k = x` for the basis `Module.finBasis ℝ E`. -/
lemma gwIsoQ_sum_crd (x : E) :
    ∑ k, crd k x • Module.finBasis ℝ E k = x := by
  simp only [crd, Module.Basis.coord_apply]
  exact (Module.finBasis ℝ E).sum_repr x

end Basis

/-! ## 2. Assembly -/

section Assembly

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "WW" => gwIsoPa_W a₀
local notation "ww" => gwIsoPb_w S j hD hF hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "nE" => Module.finrank ℝ E
local notation "h00" => le_refl (0 : ℝ)
local notation "Sb" => glLength a₀ / 2 + 4

/-- **The shear family along the gluing parameters**, at weight `0`, with `L₀ = R(a₀) + 2`,
`ϑ₀ = θ(a₀)`, saturation `R(a₀)/2 + 4` and cut-off `ρ_{R(a₀)/2+4}`. -/
abbrev gwIsoQ_ShB (β : ℝ → ℝ) (a₀ b : ℂ) :
    (Fin nE → H 3 h00) →L[ℝ] (Fin nE → H 3 h00) :=
  gwIsoQ_Sh (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) β
    (gwIsoQ_rho (glLength a₀ / 2 + 4)) 3 h00 (Fin nE) (gwIsoQ_pb a₀ b)

include hβ hF ha0 ha1 in
/-- **`b ↦ Sh_{p(b)}` is locally uniformly bounded and strongly continuous at every `a ∈ W`.** -/
theorem gwIsoQ_ShB_loc {a : ℂ} (haW : a ∈ WW) :
    GwIsoQ_Loc (fun b => gwIsoQ_ShB (E := E) β a₀ b) a :=
  gwIsoQ_Sh_b_loc _ _ 3 h00 (gwIsoQ_pb_self_pos ha0 ha) hβ.smooth (gwIsoQ_rho_contDiff _)
    (gwIsoQ_rho_hasCompactSupport _) (Fin nE) haW

include hβ hS in
/-- **The band identity**: for `b ∈ W` near `a ∈ W` and every `v`, the representative of
`Sh_{p(b)} (In v)` is, on the band `|Re ζ| ≤ R(a₀)/2 + 3`, the lift of `⊕_b η_v ∘ φ_b⁻¹`. -/
theorem gwIsoQ_rep_ShIn {a : ℂ} (haW : a ∈ WW) :
    ∀ᶠ b in 𝓝 a, ∀ (hb : b ∈ WW) (v : SE 0) (ζ : ℂ), |ζ.re| ≤ glLength a₀ / 2 + 3 →
      gwIsoQ_rep (gwIsoQ_ShB β a₀ b (gwIsoQ_In hD hS (glLength a / 2 + 3) h00 v)) ζ =
        gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hb) hb.2.1
          (gwIsoU_eta hD v)) ζ := by
  filter_upwards [gwIsoQ_ShIn_rep hD hS hβ ha0 ha haW h00] with b hb hb' v ζ hζ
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

include hS hβ in
/-- **The factorization of preimages near every `a ∈ W`**: the operators
`P_b = Out ∘ Sh_{p(b)} ∘ In` give preimages for `(b, v)` for `b ∈ W` near `a`, and form a
locally uniformly bounded, strongly continuous family at `a`. -/
theorem gwIsoQ_locPre {a : ℂ} (haW : a ∈ WW) :
    GwIsoQ_LocPre (β := β) hD hF ha0 ha1 a :=
  gwIsoQ_locPre_of_factor hD hF ha0 ha1 (gwIsoQ_In hD hS (glLength a / 2 + 3) h00)
    (fun b => gwIsoQ_ShB β a₀ b) (gwIsoQ_Out hD hS hF hβ ha0 ha1 h00)
    (gwIsoQ_ShB_loc hF hβ ha0 ha1 haW)
    ((gwIsoQ_rep_ShIn hD hS hF hβ ha0 ha1 haW).mono fun _ hb hbW v =>
      gwIsoQ_Out_isPre hD hS hF hβ ha0 ha1 hbW v _ (hb hbW v))

include S j hS hδ0 hβ in
/-- **The splicing estimate at the self-node** (`GwIsoMixU_PreBound`): near every `a ∈ W`,
every `(b, v)` has a preimage `u` with `‖u‖ ≤ C ‖v‖`. -/
theorem gwIsoQ_preBound : GwIsoMixU_PreBound (β := β) hD hF ha0 ha1 :=
  ((gwIsoQ_factor_partial S j hD hS hF hδ0 hβ ha0 ha1).1
    fun _ haW => gwIsoQ_locPre hD hS hF hβ ha0 ha1 haW).1

include S j hS hδ0 hβ in
/-- **Continuous preimages for every `v`** (`GwIsoMixU_PreCont v`). -/
theorem gwIsoQ_preCont (v : SE 0) : GwIsoMixU_PreCont (β := β) hD hF ha0 ha1 v :=
  ((gwIsoQ_factor_partial S j hD hS hF hδ0 hβ ha0 ha1).1
    fun _ haW => gwIsoQ_locPre hD hS hF hβ ha0 ha1 haW).2.1 v

include hS hδ0 in
/-- **The joint continuity of the transition component `w` on `W × H^{3,δ₀}_c`** (level `0`). -/
theorem gwIsoQ_w_continuousOn : ContinuousOn ww (WW ×ˢ univ) :=
  ((gwIsoQ_factor_partial S j hD hS hF hδ0 hβ ha0 ha1).1
    fun _ haW => gwIsoQ_locPre hD hS hF hβ ha0 ha1 haW).2.2

include hS hδ0 in
/-- **The joint continuity of the transition map** `(a, v) ↦ (τ̃(a) - τ₀, w(a, v))` from `Ψ`
to `Ψ'` on `W × H^{3,δ₀}_c` (level `0`). -/
theorem gwIsoQ_tmap_continuousOn :
    ContinuousOn (gwIsoPb_tmap S j hD hF hβ ha0 ha1) (WW ×ˢ univ) :=
  (gwIsoMixA_tmap_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1).2 fun _ =>
    gwIsoQ_cont_of_loc S j hD hS hF hδ0 hβ ha0 ha1
      (fun _ haW => gwIsoQ_locPre hD hS hF hβ ha0 ha1 haW) _

end Assembly

/-! ## 3. The sequence condition for `(Ψ', Ψ)` and Theorem 3.22 -/

section Proper

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "HB" => gwIsoPb_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **The sequence condition for `(Ψ', Ψ)`** on `M(Ψ, Ψ')` (`gwIsoPr_MixedV1Inv`). -/
theorem gwIsoPr_MixedV1Inv_holds :
    gwIsoPr_MixedV1Inv om S j hD hS hF hδ0 hδ hβ ha0 ha1 :=
  gwIsoPr_mixedV1Inv_of_continuousOn om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (gwIsoQ_w_continuousOn S j hD hS hF hδ0 hβ ha0 ha1)

/-- **Theorem 3.22 for `{Ψ, Ψ'}`, partial**, for every transition data, from the reverse
sequence condition alone (the continuity of `(a, w) ↦ v`). -/
theorem gwIsoPr_theorem_3_22_of_revSeq_partial
    (hrev : gwIsoPr_RevSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1) (T : (UP).TransitionData) :
    Theorem_3_22 (UP) T :=
  gwIsoPr_theorem_3_22_partial om S j hD hS hF hδ0 hδ hβ ha0 ha1 hrev
    (gwIsoQ_w_continuousOn S j hD hS hF hδ0 hβ ha0 ha1) T

/-- **The polyfold structure on the orbit space of `{Ψ, Ψ'}`, partial**, for `E ≠ 0` and every
transition data, from the reverse sequence condition alone. -/
theorem gwIsoPr_polyfold_of_revSeq_partial [Nontrivial E]
    (hrev : gwIsoPr_RevSeq om S j hD hS hF hδ0 hδ hβ ha0 ha1) (T : (UP).TransitionData) :
    ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
      (basicOf (UP) T).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (UP) T).toGCTOfMetrizable (HB)
        hm).toGroupoidStr.OrbitSpace) :=
  gwIsoPr_polyfold_partial om S j hD hS hF hδ0 hδ hβ ha0 ha1 hrev
    (gwIsoQ_w_continuousOn S j hD hS hF hδ0 hβ ha0 ha1) T

end Proper

/-! ## 4. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the data of `gwIsoMix_witness` and the cut-off
`stdCutoff`, the preimage bound, continuous preimages for every `v`, and the joint continuity
of `w` and of the transition map on `W × H^{3,δ₀}_c` hold, and `W` contains `a₀`. -/
theorem gwIsoQ_preBound_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (_hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      a₀ ∈ gwIsoPa_W a₀ ∧
      GwIsoMixU_PreBound (β := stdCutoff) hD hF ha0 ha1 ∧
      (∀ v, GwIsoMixU_PreCont (β := stdCutoff) hD hF ha0 ha1 v) ∧
      ContinuousOn (gwIsoPb_w S j hD hF isCutoff_stdCutoff ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ∧
      ContinuousOn (gwIsoPb_tmap S j hD hF isCutoff_stdCutoff ha0 ha1)
        (gwIsoPa_W a₀ ×ˢ univ) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  have hδ0 := nodeWeights_spec.1
  have hβ := isCutoff_stdCutoff
  exact ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1,
    gwIsoPa_mem_W ha0 (gwIsoKP_a1_half hF ha1),
    gwIsoQ_preBound S j hD hS hF hδ0 hβ ha0 ha1,
    gwIsoQ_preCont S j hD hS hF hδ0 hβ ha0 ha1,
    gwIsoQ_w_continuousOn S j hD hS hF hδ0 hβ ha0 ha1,
    gwIsoQ_tmap_continuousOn S j hD hS hF hδ0 hβ ha0 ha1⟩

/-- **The sequence condition for `(Ψ', Ψ)` is not vacuous**: for every `E ≠ 0`, symplectic
form and cut-off, there are data with all standing hypotheses for which `M(Ψ, Ψ')` is not
empty and `gwIsoPr_MixedV1Inv` holds. -/
theorem gwIsoPr_MixedV1Inv_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1)) ∧
      gwIsoPr_MixedV1Inv om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1 := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, hne, -⟩ := gwIsoPairProp_witness om hβ
  exact ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, hne,
    gwIsoPr_MixedV1Inv_holds om S j hD hS hF _ _ hβ ha0 ha1⟩

end Witness

end GWMemoir
