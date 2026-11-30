import GWMemoir.SaRotShift
import GWMemoir.SaDiskRot
import GWMemoir.SaSecLem317

/-!
# Lemma 3.17 for scaled and rotated disks at the node, on all of `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14 and 3.17
(pp. 69–74), at the constant map `u ≡ q` from two spheres joined at a node (`twoSpheres`), on the
sc-Banach space `H^{3,δ₀}_c(S, u*TQ)` of `GWMemoir.LevelsNodesFredholm`.

The disk structure `D'' = D.shrinkRot h θ_x θ_y` (`GWMemoir.SaDiskRot`) has the polar
coordinates `σ''_x(s, t) = σ_x(s + h, t + θ_x)`, `σ''_y(s', t') = σ_y(s' - h, t' + θ_y)`.  It
replaces the node pair `(c, r⁺, r⁻)` of a point `v` by
`saRt θ_x θ_y (saSh (c, r⁺, r⁻)) = (c, r⁺(· + h, · + θ_x), r⁻(· - h, · + θ_y))`, and `a` by
`a'' = κ(a) = e^{-2πiΔ} α_h(a)`, `Δ = θ_y - θ_x`, with `R(a'') = R(a) - 2h` and the twist moved by
`Δ` modulo `1`.  The core of `D''` over `a''` is `SaKSR a''`.

* **`memoir_lemma_3_17_node_shrinkRot_scFull`** (Lemma 3.17 for this transition, on all of
  `H^{3,δ₀}_c`): for `0 < |a| < ρ_h`,
  (1) `v ∈ SaK a ↔ v ∈ SaKSR a''`: the section itself is the solution `η' = η`;
  (2) the glued part of `η` over `a''` is that over `a` read through
      `[s'', t''] ↦ [s'' + h, t'' + θ_x]` (`glued'' = glued ∘ θ` on `Z_{a''}`);
  (3) uniqueness: a point `v'` in `SaKSR a''` with the same glued part over `a''` that agrees
      with `v` off the shrunken disks is `v`;
  (4) the transition `(a, v) ↦ (κ(a), v)` is sc-smooth on `B_{ρ_h} ⊕ H^{3,δ₀}_c`.
* `memoir_lemma_3_17_node_shrinkRot_scFull_zero` over `a = 0`;
  `memoir_lemma_3_17_node_shrinkRot_scFull_uncond`: the witness.

**Reading.**  As for the shrinking alone (`GWMemoir.SaSecLem317`), the anti-gluing is invariant
under the rotations once the twist is moved by `Δ` (`GWMemoir.Neck.saRt_phi_snd`), so `η`
itself satisfies the conditions on `η'`, and the transition is the change of parameter alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck Trans257

/-- `π` at two equal gluing lengths. -/
lemma sa_piLvl_congr_R {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}
    (hβ : IsCutoff β) {R R' : ℝ} (e : R = R') (hR : 2 ≤ R) (hR' : 2 ≤ R') (ϑ : ℝ) (m : ℕ)
    (x : (scPair δ h0 hmono) m) :
    piLvl δ h0 hmono hβ hR ϑ m x = piLvl δ h0 hmono hβ hR' ϑ m x := by
  subst e; rfl

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (δ h0 hmono)

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ)

variable (A) in
/-- **The splicing core of the scaled and rotated disks over `a''`**: `π_{a''}` is the identity
on every node pair `(c, r⁺(· + h, · + θ_x), r⁻(· - h, · + θ_y))`. -/
def SaKSR (a : ℂ) (v : (blocks A δ h0 hmono) 0) : Prop :=
  ∀ k, piSc δ h0 hmono hβ (a, saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0
    (saPair δ h0 hmono k v))) =
    saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v))

variable {δ h0 hmono}

/-! ## 1. Lemma 3.17 -/

section Main

variable (J : AlmostComplexStructure E Q) (hsm : NeckSmooth A) (G : GlueDataN A)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
variable {a : ℂ} (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ h)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "κ" => lemSR_κ h (θy - θx)

include hh ha0 hρ in
lemma saSR_mem : κ a ≠ 0 ∧ ‖κ a‖ < 1 / 2 :=
  ⟨lemSR_κ_ne hh ha0 hρ _, lemSR_norm_κ hh ha0 hρ _⟩

include hh ha0 hρ in
/-- The rotation step: `π_{κ(a)}` fixes `saRt y` exactly when `π_{α_h(a)}` fixes `y`. -/
lemma saSR_step (y : (scPair δ h0 hmono) 0) :
    piSc δ h0 hmono hβ (κ a, saRt δ h0 hmono 0 θx θy y) = saRt δ h0 hmono 0 θx θy y ↔
      piSc δ h0 hmono hβ (h257_α h a, y) = y := by
  have hm := saSR_mem hh θx θy ha0 hρ
  have hm' := sa_mem_α hh ha0 hρ
  rw [piSc_of_mem hβ hm, piSc_of_mem hβ hm',
    sa_piLvl_congr_R hβ (lemSR_len_eq hh ha0 hρ (θy - θx)) _ (two_le_glLength hm'.1 hm'.2)]
  obtain ⟨k, hk⟩ := lemSR_twist hh ha0 hρ (θy - θx)
  rw [← h257_twist_α (h257_ok_of_le hh hρ.le)] at hk
  exact piLvl_saRt_iff hβ (two_le_glLength hm'.1 hm'.2) ⟨k, hk⟩ y

include hh ha0 hρ in
/-- The core of the shrunken disks over `α_h(a)` is the core of `D''` over `κ(a)`. -/
lemma saSR_Sh_iff (v : (blocks A δ h0 hmono) 0) :
    SaKSh A δ h0 hmono hβ hh (h257_α h a) v ↔ SaKSR A δ h0 hmono hβ hh θx θy (κ a) v :=
  forall_congr' fun _ => (saSR_step hβ hh θx θy ha0 hρ _).symm

include hh ha0 hρ in
/-- **(1) The cores correspond**: `π_a` is the identity on the node pairs of `v` exactly
when `π_{κ(a)}` is the identity on the node pairs of `D''`. -/
theorem saSR_K_iff (v : (blocks A δ h0 hmono) 0) :
    SaK A δ h0 hmono hβ a v ↔ SaKSR A δ h0 hmono hβ hh θx θy (κ a) v :=
  (sa_K_iff hβ hh ha0 hρ v).trans (saSR_Sh_iff hβ hh θx θy ha0 hρ v)

include hh ha0 hρ in
/-- **(2) `glued'' = glued ∘ θ`**: the glued part over `κ(a)` of the node pair of `D''` is the
glued part over `a` read on `Z_{a''}` through `[s'', t''] ↦ [s'' + h, t'' + θ_x]`; the gluing
length of `κ(a)` is that of `α_h(a)` (`lemSR_len_eq`). -/
theorem saSR_glue_shift (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1 (sa_mem_α hh ha0 hρ).2)
        (glTwist (κ a)) 0
          (saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v)))).1 =
      saRtZ δ h0 hmono 0 _ θx (saShZ δ h0 hmono hh 0 (by rw [lem314_len hh ha0 hρ]; linarith)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sa_mem_a hh ha0 hρ).2) (glTwist a) 0
          (saPair δ h0 hmono k v)).1) := by
  obtain ⟨j, hj⟩ := lemSR_twist hh ha0 hρ (θy - θx)
  rw [← h257_twist_α (h257_ok_of_le hh hρ.le)] at hj
  rw [saRt_phi_fst hβ _ ⟨j, hj⟩, sa_glue_shift hβ hh ha0 hρ v k]

include hh ha0 hρ hG in
/-- **(3) Uniqueness**: a point `v'` of `H^{3,δ₀}_c` in the core of `D''` over `κ(a)`, with
the same glued part as `v`, and equal to `v` off the shrunken disks, is `v`. -/
theorem saSR_unique {v v' : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (hv' : v' ∈ sectionSpace A δ h0 hmono) (hK : SaK A δ h0 hmono hβ a v)
    (hK' : SaKSR A δ h0 hmono hβ hh θx θy (κ a) v')
    (hglue : ∀ k, (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1
        (sa_mem_α hh ha0 hρ).2) (glTwist (κ a)) 0
          (saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v')))).1 =
      (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1 (sa_mem_α hh ha0 hρ).2)
        (glTwist (κ a)) 0
          (saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v)))).1)
    (hdisc : v'.1 = v.1)
    (hcore : ∀ jk, Van (Iic h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      ((v'.2 jk).2 - (v.2 jk).2))) : v' = v := by
  have hm := saSR_mem hh θx θy ha0 hρ
  have hKv := (saSR_K_iff hβ hh θx θy ha0 hρ v).1 hK
  have hpair : ∀ k, saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v') =
      saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v) := fun k => by
    have h1 := hK' k
    have h2 := hKv k
    rw [piSc_of_mem hβ hm, sa_piLvl_congr_R hβ (lemSR_len_eq hh ha0 hρ (θy - θx)) _
      (two_le_glLength (sa_mem_α hh ha0 hρ).1 (sa_mem_α hh ha0 hρ).2)] at h1 h2
    exact saRt_injective θx θy (piLvl_eq_of_glue hβ _ _ h1 h2 (hglue k))
  have hK'' := (saSR_Sh_iff hβ hh θx θy ha0 hρ v').2 hK'
  exact sa_unique hβ hh hG ha0 hρ hv hv' hK hK'' (fun k => by rw [hpair k]) hdisc hcore

omit [FiniteDimensional ℝ E] in
/-- The transition map `(a, v) ↦ (κ(a), v)` on `ℂ ⊕ X`. -/
def saSRTr (X : ScBanach) (h Δ : ℝ) (p : ((ScBanach.const ℂ).prod X) 0) :
    ((ScBanach.const ℂ).prod X) 0 :=
  (lemSR_κ h Δ p.1, p.2)

include hh in
/-- **(4) The transition `(a, v) ↦ (κ(a), v)` is sc-smooth** on `B_{ρ_h} ⊕ H^{3,δ₀}_c`. -/
theorem saSR_isScSmooth_transition (Δ : ℝ) :
    IsScSmooth (famDom SE {a : ℂ | ‖a‖ < h257_ρ h}) (saSRTr SE h Δ) := by
  have hU := isScDomain_famDom (X := SE) (h257_isOpen_ball (h := h))
  have hB : IsScDomain (ScBanach.const ℂ) {a : ℂ | ‖a‖ < h257_ρ h} := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen (h257_isOpen_ball (h := h))
    rwa [univ_inter] at this
  have hg : IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const ℂ) {a : ℂ | ‖a‖ < h257_ρ h}
      (fun a : (ScBanach.const ℂ) 0 => (lemSR_κ h Δ a : (ScBanach.const ℂ) 0)) :=
    isScSmooth_of_contDiffOn_const_finiteDim hB (lemSR_contDiffOn_κ hh Δ)
  have h1 := IsScSmooth.comp (E := (ScBanach.const ℂ).prod SE) (F := ScBanach.const ℂ)
    (G := ScBanach.const ℂ) (U := famDom SE {a : ℂ | ‖a‖ < h257_ρ h})
    (V := {a : ℂ | ‖a‖ < h257_ρ h})
    (g := fun a : (ScBanach.const ℂ) 0 => (lemSR_κ h Δ a : (ScBanach.const ℂ) 0))
    (f := ScBanach.prodFstOp (ScBanach.const ℂ) SE 0) hU hB hg
      ((ScBanach.prodFstOp (ScBanach.const ℂ) SE).isScSmooth hU) fun q hq => hq
  exact IsScSmooth.scPair hU h1 ((ScBanach.prodSndOp (ScBanach.const ℂ) SE).isScSmooth hU)

include hβ hh ha0 hρ hG J hsm G hA hδ hδ0 in
/-- The statement of Lemma 3.17 for the scaled and rotated disks at the node on all of
`H^{3,δ₀}_c`: items (1)–(4) of `memoir_lemma_3_17_node_shrinkRot_scFull`. -/
def SaLem317SR : Prop :=
    (∀ v : (SE) 0, SaK A δ h0 hmono hβ a v.1 ↔ SaKSR A δ h0 hmono hβ hh θx θy (κ a) v.1) ∧
    (∀ (v : (SE) 0) k, (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1
        (sa_mem_α hh ha0 hρ).2) (glTwist (κ a)) 0
          (saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v.1)))).1 =
      saRtZ δ h0 hmono 0 _ θx (saShZ δ h0 hmono hh 0 (by rw [lem314_len hh ha0 hρ]; linarith)
        (Phi δ h0 hmono hβ (two_le_glLength ha0 (sa_mem_a hh ha0 hρ).2) (glTwist a) 0
          (saPair δ h0 hmono k v.1)).1)) ∧
    (∀ v v' : (SE) 0, SaK A δ h0 hmono hβ a v.1 →
      SaKSR A δ h0 hmono hβ hh θx θy (κ a) v'.1 →
      (∀ k, (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1
        (sa_mem_α hh ha0 hρ).2) (glTwist (κ a)) 0
          (saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v'.1)))).1 =
        (Phi δ h0 hmono hβ (two_le_glLength (sa_mem_α hh ha0 hρ).1 (sa_mem_α hh ha0 hρ).2)
          (glTwist (κ a)) 0
            (saRt δ h0 hmono 0 θx θy (saSh δ h0 hmono hh 0 (saPair δ h0 hmono k v.1)))).1) →
      v'.1.1 = v.1.1 →
      (∀ jk, Van (Iic h) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        ((v'.1.2 jk).2 - (v.1.2 jk).2))) → v' = v) ∧
    IsScSmooth (famDom SE {a : ℂ | ‖a‖ < h257_ρ h}) (saSRTr SE h (θy - θx))

include hh ha0 hρ hG in
/-- **Lemma 3.17 for the scaled and rotated disks at the node, on all of `H^{3,δ₀}_c`**
(Memoir Lemma 3.17, p. 74, for the transition of `memoir_lemma_3_14_node_shrinkRot`): for
`0 < |a| < ρ_h` and `a'' = κ(a) = e^{-2πi(θ_y - θ_x)} α_h(a)`, (1) a point `v` of
`H^{3,δ₀}_c` lies in the core over `a` exactly when it lies in the core of `D''` over `a''` (so
`η' = η` solves the transition); (2) its glued part over `a''` is its glued part over `a` read
through `[s'', t''] ↦ [s'' + h, t'' + θ_x]`; (3) it is the only point of `H^{3,δ₀}_c` in the
core over `a''` with this glued part that equals `v` off the shrunken disks; (4) the
transition `(a, v) ↦ (κ(a), v)` is sc-smooth on `B_{ρ_h} ⊕ H^{3,δ₀}_c`. -/
theorem memoir_lemma_3_17_node_shrinkRot_scFull :
    SaLem317SR (h0 := h0) (hmono := hmono) (hβ := hβ) (hh := hh) (θx := θx) (θy := θy) (J := J)
      (hsm := hsm) (G := G) (hA := hA) (hδ := hδ) (hδ0 := hδ0) (hG := hG) (ha0 := ha0)
      (hρ := hρ) :=
  ⟨fun v => saSR_K_iff hβ hh θx θy ha0 hρ v.1, fun v k => saSR_glue_shift hβ hh θx θy ha0 hρ v.1 k,
    fun v v' hK hK' hgl hd hc =>
      Subtype.ext (saSR_unique hβ hh θx θy hG ha0 hρ v.2 v'.2 hK hK' hgl hd hc),
    saSR_isScSmooth_transition (J := J) (hsm := hsm) (G := G) (hA := hA) (hδ := hδ)
      (hδ0 := hδ0) (hG := hG) (hh := hh) _⟩

end Main

/-- **Over `a = 0`**: `κ(0) = 0`, and both cores are everything (`π₀ = id`). -/
theorem memoir_lemma_3_17_node_shrinkRot_scFull_zero (v : (blocks A δ h0 hmono) 0) :
    lemSR_κ h (θy - θx) 0 = 0 ∧ SaK A δ h0 hmono hβ 0 v ∧
      SaKSR A δ h0 hmono hβ hh θx θy 0 v :=
  ⟨lemSR_κ_zero _, fun _ => piSc_zero δ h0 hmono hβ _, fun _ => piSc_zero δ h0 hmono hβ _⟩

end Atlas

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Witness for the hypotheses of Lemma 3.17 for the scaled and rotated disks**: for every
`J`, `q`, `h ≥ 0` and angles `θ_x, θ_y`, with the weights `δ_m = π - 1/(m+2)` and the standard
cut-off, there are an atlas with the standard neck charts and gluing data, and parameters
`0 < |a| < ρ_h`; for all such `a` the four items of the lemma hold. -/
theorem memoir_lemma_3_17_node_shrinkRot_scFull_uncond (J : AlmostComplexStructure E Q) (q : Q)
    {h : ℝ} (hh : 0 ≤ h) (θx θy : ℝ) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < h257_ρ h) ∧
      ∀ (a : ℂ) (ha0 : a ≠ 0) (hρ : ‖a‖ < h257_ρ h),
        SaLem317SR (δ := nodeWeights) (h0 := nodeWeights_spec.1.le)
          (hmono := nodeWeights_spec.2.1) (hβ := isCutoff_stdCutoff) (hh := hh) (θx := θx)
          (θy := θy) (J := J) (hsm := hsm) (G := G) (hA := hA) (hδ := nodeWeights_spec.2.2)
          (hδ0 := nodeWeights_spec.1) (hG := hG) (ha0 := ha0) (hρ := hρ) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  refine ⟨A, hsm, G, hA, hG, ?_, fun a ha0 hρ => ?_⟩
  · refine ⟨((h257_ρ h / 2 : ℝ) : ℂ), ?_, ?_⟩
    · exact_mod_cast (half_pos (h257_ρ_pos hh)).ne'
    · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos (h257_ρ_pos hh)).le]
      exact half_lt_self (h257_ρ_pos hh)
  · exact memoir_lemma_3_17_node_shrinkRot_scFull (hβ := isCutoff_stdCutoff) (hh := hh)
      (θx := θx) (θy := θy) (J := J) (hsm := hsm) (G := G) (hA := hA)
      (hδ := nodeWeights_spec.2.2) (hδ0 := nodeWeights_spec.1) (hG := hG) (ha0 := ha0)
      (hρ := hρ)

end Witness

end GWMemoir
