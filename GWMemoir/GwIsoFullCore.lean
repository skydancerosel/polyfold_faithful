import GWMemoir.GwIsoFullLen

/-!
# The splicing core at the length of the uniformizer, at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the splicing core
`K = {(a, η) | π_a(η) = η}` of p. 68, the action of Definition 3.11) and §2.4 (the anti-gluing of
pp. 46–47), at the nodal pair `{e₂, -e₂}` of `sphereNode`.

`GWMemoir.GwIsoFullLen` shows that the readings of `Ψ` are the atlas readings one unit deeper on
each side, and that this shift turns length `R` into length `R + 2` (`gwIsoL_readings`,
`gwIsoL_anti_shift`).  So the splicing core `gwIsoK_K`, the anti-gluing at length `R = φ(|a|)` in
the atlas, is in the readings of `Ψ` the anti-gluing at length `R - 2`; it is not the image of a
core at length `R + 2` under the shift.  What holds is the following.

* `gwIsoFC_piSc`, **`gwIsoFC_K`**: the splicing projection and the core at the length
  `L = φ(|a|) + 2` of `Ψ`, on the node pairs of the atlas (`π₀ = id`).
* `gwIsoFC_K_zero`, `gwIsoFC_K_iff_anti`: over `a = 0` the core is `H^{3,δ₀}_c`; over `a ≠ 0` it
  is `⊖_a(P_k v) = 0` at length `L`.
* **`gwIsoFC_K_T_iff`**, **`gwIsoFC_K_actG`**, `gwIsoFC_K_rev`: the core at length `L` is
  invariant under `ℤ/2`, and does not depend on which point of the nodal pair carries the
  positive coordinates.
* `gwIsoFC_antiC`: the anti-gluing on half-cylinder maps with a constant `c` in place of the
  average (`anti` is the case `c = av_a`, `gwIsoFC_anti_eq_antiC`), the form taken by the
  remainder part of `Φ_a` on `ℝ ⊕ H⁺ ⊕ H⁻`.  `gwIsoFC_antiC_shift`, `gwIsoFC_antiC_readings`:
  length `R` of `Ψ`'s readings is length `R + 2` of the atlas readings.
* `gwIsoFC_anti_iff_ae`: for `v` representing a matching section `η`, the remainder part of
  `⊖_a(P_k v)` at a length `R ≥ 4` vanishes exactly when `gwIsoFC_antiC` of the atlas readings of
  `η`, with `c = η(e₂)`, vanishes almost everywhere in the coordinate `k`.
* **`gwIsoFC_K_iff_readings`**: for `0 < |a| < 1/2`, `(a, v) ∈ gwIsoFC_K` exactly when, for every
  `k`, the circle-average part of `⊖_a(P_k v)` at length `L` vanishes and the anti-gluing of the
  readings `(gwIsoG_hp η, gwIsoG_hm η)` of `Ψ` at the length `R` of `Ψ` vanishes almost
  everywhere.  So `gwIsoFC_K` is `ker ⊖_a` for the `⊕_a` that defines `Ψ`.
* **`gwIsoFC_K0_iff_readings`**: the same reading of `gwIsoK_K`, with the length `R - 2` in the
  readings of `Ψ`.
* `gwIsoFC_witness`: an atlas with all hypotheses, `η = 0` and `v = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The core at length `L = φ(|a|) + 2` on the atlas node pairs -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma gwIsoFC_two_le {a : ℂ} (h : a ≠ 0 ∧ ‖a‖ < 1 / 2) : 2 ≤ glLength a + 2 := by
  linarith [two_le_glLength h.1 h.2]

variable (δ h0 hmono) in
/-- The splicing projection at the length of `Ψ`: `π_a` at length `φ(|a|) + 2` and twist `ϑ_a`
for `0 < |a| < 1/2`, and `π_a = id` otherwise. -/
def gwIsoFC_piSc (p : ℂ × (scPair δ h0 hmono) 0) : (scPair δ h0 hmono) 0 :=
  if h : p.1 ≠ 0 ∧ ‖p.1‖ < 1 / 2 then
    piLvl δ h0 hmono hβ (gwIsoFC_two_le h) (glTwist p.1) 0 p.2
  else p.2

variable (δ h0 hmono) in
/-- **The splicing core at the length `L = φ(|a|) + 2` of `Ψ`**, on the node pairs of the
atlas: `|a| < 1/2`, `v ∈ H^{3,δ₀}_c`, and `π_a` at length `L` is the identity on every node
pair of `v`. -/
def gwIsoFC_K : Set (ℂ × (blocks A δ h0 hmono) 0) :=
  {p | ‖p.1‖ < 1 / 2 ∧ p.2 ∈ sectionSpace A δ h0 hmono ∧
    ∀ k, gwIsoFC_piSc δ h0 hmono hβ (p.1, gwIsoK_pair S j δ h0 hmono 0 k p.2) =
      gwIsoK_pair S j δ h0 hmono 0 k p.2}

/-- Over `a = 0` the core is all of `H^{3,δ₀}_c`. -/
theorem gwIsoFC_K_zero (v : (blocks A δ h0 hmono) 0) :
    ((0 : ℂ), v) ∈ gwIsoFC_K S j δ h0 hmono hβ ↔ v ∈ sectionSpace A δ h0 hmono := by
  refine ⟨fun h => h.2.1, fun h => ⟨by norm_num, h, fun k => ?_⟩⟩
  simp [gwIsoFC_piSc]

/-- For `0 < |a| < 1/2` the points of the core are those with `⊖_a(P_k v) = 0` at length
`φ(|a|) + 2`. -/
theorem gwIsoFC_K_iff_anti {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < 1 / 2)
    (v : (blocks A δ h0 hmono) 0) :
    (a, v) ∈ gwIsoFC_K S j δ h0 hmono hβ ↔ v ∈ sectionSpace A δ h0 hmono ∧
      ∀ k, (Phi δ h0 hmono hβ (gwIsoFC_two_le ⟨ha, h2⟩) (glTwist a) 0
        (gwIsoK_pair S j δ h0 hmono 0 k v)).2 = 0 := by
  have e : ∀ x, gwIsoFC_piSc δ h0 hmono hβ (a, x) =
      piLvl δ h0 hmono hβ (gwIsoFC_two_le ⟨ha, h2⟩) (glTwist a) 0 x := fun x => by
    simp only [gwIsoFC_piSc, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from ⟨ha, h2⟩)]
  simp only [gwIsoFC_K, mem_ofPred_eq, e, piLvl_eq_self_iff, and_iff_right h2]

/-- The projection at length `L` commutes with the exchange of the half-cylinders. -/
theorem gwIsoFC_piSc_swap (a : ℂ) (x : (scPair δ h0 hmono) 0) :
    gwIsoFC_piSc δ h0 hmono hβ (a, gwIsoK_swap δ h0 hmono 0 x) =
      gwIsoK_swap δ h0 hmono 0 (gwIsoFC_piSc δ h0 hmono hβ (a, x)) := by
  by_cases ha : a ≠ 0 ∧ ‖a‖ < 1 / 2
  · simp only [gwIsoFC_piSc, dif_pos ha]
    exact gwIsoK_piLvl_swap hβ _ _ x
  · simp only [gwIsoFC_piSc, dif_neg ha]

theorem gwIsoFC_piSc_swap_iff (a : ℂ) (x : (scPair δ h0 hmono) 0) :
    gwIsoFC_piSc δ h0 hmono hβ (a, gwIsoK_swap δ h0 hmono 0 x) = gwIsoK_swap δ h0 hmono 0 x ↔
      gwIsoFC_piSc δ h0 hmono hβ (a, x) = x := by
  rw [gwIsoFC_piSc_swap]
  constructor
  · intro h
    have := congrArg (gwIsoK_swap δ h0 hmono 0) h
    rwa [gwIsoK_swap_swap, gwIsoK_swap_swap] at this
  · intro h; rw [h]

/-- **The core at length `L` is invariant under `R`.** -/
theorem gwIsoFC_K_T {a : ℂ} {v : (blocks A δ h0 hmono) 0}
    (h : (a, v) ∈ gwIsoFC_K S j δ h0 hmono hβ) :
    (a, gwIso_Tlvl A S δ h0 hmono 0 v) ∈ gwIsoFC_K S j δ h0 hmono hβ := by
  obtain ⟨ha, hv, hk⟩ := h
  refine ⟨ha, gwIso_T_mem_space hv, fun k => ?_⟩
  change gwIsoFC_piSc δ h0 hmono hβ
      (a, gwIsoK_pair S j δ h0 hmono 0 k (gwIso_Tlvl A S δ h0 hmono 0 v)) =
    gwIsoK_pair S j δ h0 hmono 0 k (gwIso_Tlvl A S δ h0 hmono 0 v)
  rw [gwIsoK_pair_T S j hv, gwIsoFC_piSc_swap_iff]
  exact hk k

theorem gwIsoFC_K_T_iff (a : ℂ) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    (a, gwIso_Tlvl A S δ h0 hmono 0 v) ∈ gwIsoFC_K S j δ h0 hmono hβ ↔
      (a, v) ∈ gwIsoFC_K S j δ h0 hmono hβ := by
  refine ⟨fun h => ?_, gwIsoFC_K_T S j hβ⟩
  have := gwIsoFC_K_T S j hβ h
  rwa [gwIso_T_T_space hv] at this

/-- The core at length `L` does not depend on which point of the nodal pair carries the
positive coordinates. -/
theorem gwIsoFC_K_rev : gwIsoFC_K S (S.πn j) δ h0 hmono hβ = gwIsoFC_K S j δ h0 hmono hβ := by
  ext ⟨a, v⟩
  refine ⟨fun ⟨ha, hv, hk⟩ => ⟨ha, hv, fun k => ?_⟩, fun ⟨ha, hv, hk⟩ => ⟨ha, hv, fun k => ?_⟩⟩
  · have := hk k
    change gwIsoFC_piSc δ h0 hmono hβ (a, gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v) =
      gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v at this
    rw [← gwIsoK_pair_T_eq, gwIsoK_pair_T S j hv, gwIsoFC_piSc_swap_iff] at this
    exact this
  · change gwIsoFC_piSc δ h0 hmono hβ (a, gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v) =
      gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v
    rw [← gwIsoK_pair_T_eq, gwIsoK_pair_T S j hv, gwIsoFC_piSc_swap_iff]
    exact hk k

/-- **Every element of `ℤ/2` maps the core at length `L` into itself**, acting through
`gwIso_actG` on `H^{3,δ₀}_c` and trivially on `a`. -/
theorem gwIsoFC_K_actG (g : Multiplicative (ZMod 2)) (a : ℂ)
    (x : (sectionScale A δ h0 hmono) 0) :
    (a, (gwIso_actG A S δ h0 hmono g 0 x).1) ∈ gwIsoFC_K S j δ h0 hmono hβ ↔
      (a, x.1) ∈ gwIsoFC_K S j δ h0 hmono hβ := by
  have hx : x.1 ∈ sectionSpace A δ h0 hmono := (ScBanach.mem_levelSub _).1 x.2
  rcases gwIso_actG_cases A S δ h0 hmono g 0 with ⟨-, eg⟩ | ⟨-, eg⟩
  · rw [eg]; rfl
  · rw [eg]
    have e : (gwIso_act A S δ h0 hmono 0 x).1 = gwIso_Tlvl A S δ h0 hmono 0 x.1 := by
      change gwIso_TSc A S δ h0 hmono 0 x.1 = _
      rw [gwIso_TSc_zero]
    rw [e]
    exact gwIsoFC_K_T_iff S j hβ a hx

end Core

/-! ## 2. The anti-gluing with a constant, and the shift -/

section AntiC

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The anti-gluing with a constant `c` in place of the average:
`-(1 - β_a)(h⁺(s, t) - c) + β_a (h⁻(s - R, t - ϑ) - c)` on `ℝ × S¹`. -/
def gwIsoFC_antiC (β : ℝ → ℝ) (R ϑ : ℝ) (c : V) (h : (HalfP → V) × (HalfN → V)) :
    ℝ × S1 → V := fun x =>
  -(1 - βa β R x.1) • (extP h.1 x - c) + βa β R x.1 • (extN h.2 (sh R ϑ x) - c)

/-- The anti-gluing `⊖_a` of §2.4 is the case `c = av_a`. -/
lemma gwIsoFC_anti_eq_antiC (β : ℝ → ℝ) (R ϑ : ℝ) (h : (HalfP → V) × (HalfN → V)) :
    anti β R ϑ h = gwIsoFC_antiC β R ϑ (av R h) h := rfl

/-- **The shift turns length `R` into length `R + 2`**, at `(s + 1, t)`, for `R ≥ 2`. -/
theorem gwIsoFC_antiC_shift {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR : 2 ≤ R) (ϑ : ℝ) (c : V)
    (h : (HalfP → V) × (HalfN → V)) (x : ℝ × S1) :
    gwIsoFC_antiC β R ϑ c (gwIsoL_shift h) x =
      gwIsoFC_antiC β (R + 2) ϑ c h (x.1 + 1, x.2) := by
  obtain ⟨s, t⟩ := x
  change -(1 - βa β R s) • (extP (gwIsoL_shift h).1 (s, t) - c) +
      βa β R s • (extN (gwIsoL_shift h).2 (s - R, t - (ϑ : S1)) - c) =
    -(1 - βa β (R + 2) (s + 1)) • (extP h.1 (s + 1, t) - c) +
      βa β (R + 2) (s + 1) • (extN h.2 (s + 1 - (R + 2), t - (ϑ : S1)) - c)
  rw [gwIsoL_βa]
  congr 1
  · rcases le_or_gt 0 s with hs | hs
    · rw [gwIsoL_extP_shift h hs]
    · rw [βa_one hβ (by linarith), sub_self, neg_zero, zero_smul, zero_smul]
  · rcases le_or_gt s R with hs | hs
    · rw [gwIsoL_extN_shift h (by linarith)]
      congr 4
      ring
    · rw [βa_zero hβ (by linarith), zero_smul, zero_smul]

/-- In the readings of `Ψ`, length `R` is length `R + 2` of the atlas readings. -/
theorem gwIsoFC_antiC_readings {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR : 2 ≤ R) (ϑ : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (η : S2 → E) (x : ℝ × S1) :
    gwIsoFC_antiC β R ϑ c (gwIsoG_hp η, gwIsoG_hm η) x =
      gwIsoFC_antiC β (R + 2) ϑ c (gwIsoL_hp η, gwIsoL_hm η) (x.1 + 1, x.2) := by
  rw [gwIsoL_readings]
  exact gwIsoFC_antiC_shift hβ hR ϑ c _ x

/-- A predicate on `ℝ × S¹` holds almost everywhere exactly when its translate by one unit of
depth does. -/
lemma gwIsoFC_ae_shift (P : ℝ × S1 → Prop) :
    (∀ᵐ x ∂cyl, P (x.1 + 1, (x.2 : S1))) ↔ ∀ᵐ x ∂cyl, P (x.1, (x.2 : S1)) := by
  constructor
  · intro h
    filter_upwards [(measurePreserving_shT 1 0).quasiMeasurePreserving.ae h] with x hx
    simpa only [Neck.shT, rot_coe, QuotientAddGroup.mk_zero, sub_zero, sub_add_cancel] using hx
  · intro h
    filter_upwards [(measurePreserving_shT (-1) 0).quasiMeasurePreserving.ae h] with x hx
    simpa only [Neck.shT, rot_coe, QuotientAddGroup.mk_zero, sub_zero, sub_neg_eq_add] using hx

end AntiC

/-! ## 3. The remainder part of `⊖_a` on representatives -/

section Bridge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) {j : Fin A.nn}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "st" => Real.smoothTransition
local notation "VL" => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)

include hβ in
/-- `gwIsoFC_antiC` of the atlas readings in a coordinate, in the strip coordinates, with the
cut-offs `st` of the neck representatives: for `R ≥ 4` they do not change it. -/
lemma gwIsoFC_crd_antiC {R : ℝ} (hR4 : 4 ≤ R) (ϑ : ℝ) (η : S2 → E)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    crd k (gwIsoFC_antiC β R ϑ (η (pt 2)) (gwIsoL_hp η, gwIsoL_hm η) (x.1, (x.2 : S1))) =
      (βa β R x.1 - 1) * (st x.1 *
        (crd k (η (nodeU_chart.symm (expPolar x))) - crd k (η (pt 2)))) +
      βa β R x.1 * (st (-(x.1 - R)) *
        (crd k (η (sig.symm (expPolar (-(x.1 - R), -(x.2 - ϑ))))) - crd k (η (pt 2)))) := by
  obtain ⟨s, t⟩ := x
  simp only [gwIsoFC_antiC, map_add, map_smul, map_sub, smul_eq_mul]
  congr 1
  · rcases le_or_gt s (R / 2 - 1) with hs | hs
    · rw [βa_one hβ hs]; ring
    · have hs1 : 0 ≤ s := by linarith
      rw [saU_st_one (by linarith), extP_of_nonneg _ hs1]
      have e : gwIsoL_hp η (⟨s, hs1⟩, (t : S1)) = η (nodeU_chart.symm (expPolar (s, t))) := by
        simp only [gwIsoL_hp, gwIsoL_ep_coe]
      rw [e]; ring
  · rcases le_or_gt (R / 2 + 1) s with hs | hs
    · rw [βa_zero hβ hs, zero_mul, zero_mul]
    · have hs1 : s - R ≤ 0 := by linarith
      rw [saU_st_one (by linarith)]
      change βa β R s * (crd k (extN (gwIsoL_hm η) (s - R, (t : S1) - (ϑ : S1))) -
        crd k (η (pt 2))) = _
      rw [extN_of_nonpos _ hs1]
      have e : gwIsoL_hm η (⟨s - R, hs1⟩, (t : S1) - (ϑ : S1)) =
          η (sig.symm (expPolar (-(s - R), -(t - ϑ)))) := by
        simp only [gwIsoL_hm]
        rw [← AddCircle.coe_sub, ← AddCircle.coe_neg, gwIsoL_ep_coe]
      rw [e]; ring

include hβ in
/-- **The remainder part of `⊖_a` on representatives**: for `v` representing a matching section
`η` and a length `R ≥ 4`, the remainder part of `⊖_a(P_k v)` vanishes exactly when
`gwIsoFC_antiC` of the atlas readings of `η`, with `c = η(e₂)`, vanishes almost everywhere in the
coordinate `k`. -/
theorem gwIsoFC_anti_iff_ae (hS : gwIso2_IsStd A) (hj : A.node j = pt 2) {R : ℝ} (hR2 : 2 ≤ R)
    (hR4 : 4 ≤ R) (ϑ : ℝ) {v : (blocks A δ h0 hmono) 0} {η : Section E sphereNode}
    (hm : IsMatchingSection sphereNode η) (hr : IsRep η v) (k : Fin (Module.finrank ℝ E)) :
    (Phi δ h0 hmono hβ hR2 ϑ 0 (gwIsoK_pair S j δ h0 hmono 0 k v)).2.2 = 0 ↔
      ∀ᵐ x ∂cyl, crd k (gwIsoFC_antiC β R ϑ (η (pt 2)) (gwIsoL_hp η, gwIsoL_hm η)
        (x.1, (x.2 : S1))) = 0 := by
  set c : ℝ := crd k (η (pt 2)) with hcdef
  set f : ℝ × ℝ → ℝ := fun x => crd k (η (nodeU_chart.symm (expPolar x))) with hf
  set g : ℝ × ℝ → ℝ := fun x => crd k (η (sig.symm (expPolar (-x.1, -x.2)))) with hg
  set uH : H (3 + 0) (δ_nonneg δ h0 hmono 0) := neckWL δ h0 hmono 0 (j, k) v with huH
  set wH : H (3 + 0) (δ_nonneg δ h0 hmono 0) :=
    reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v) with hwH
  have hs0 : A.s0 j = 0 := (hS j).2
  have hs0' : A.s0 (S.πn j) = 0 := (hS (S.πn j)).2
  have hnπ : A.node (S.πn j) = -pt 2 := by rw [S.node_π, hj, gwIso_R_pt2]
  have hae : (VL uH : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 * (f x - c) := by
    filter_upwards [(hr.2 j k).2] with x hx
    refine hx.trans ?_
    rw [neckRep_const]
    simp only [vPolar, hs0, add_zero, gwIsoF_polar_pt2 hS hj, hj, hf, hcdef]
  have hbe : (VL wH : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st (-x.1) * (g x - c) := by
    have h2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp (hr.2 (S.πn j) k).2
    filter_upwards [val_reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v), h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    refine e2.trans ?_
    rw [neckRep_const]
    obtain ⟨n, hn⟩ := rot_int x.2 0
    simp only [rfT, hn, vPolar, hs0', add_zero, hnπ, gwIsoF_match hm, zero_sub, hg, hcdef]
    rcases le_or_gt x.1 0 with hx | hx
    · rw [gwIsoF_polar_pi S hS hj (by simpa using hx)]
      congr 3
      rw [show -x.2 + n = -x.2 + ((n : ℤ) : ℝ) from rfl, expPolar_add_int]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  have hgper : ∀ s t (n : ℤ), g (s, t + n) = g (s, t) := by
    intro s t n
    have e : -(t + n) = -t + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [hg, e, expPolar_add_int]
  set F : ℝ × ℝ → ℝ := fun x => (βa β R x.1 - 1) * (st x.1 * (f x - c)) +
    βa β R x.1 * (st (-(x.1 - R)) * (g (x.1 - R, x.2 - ϑ) - c)) with hFdef
  have e2 : (Phi δ h0 hmono hβ hR2 ϑ 0 (gwIsoK_pair S j δ h0 hmono 0 k v)).2.2 =
      mulHL _ (m5 hβ R (3 + 0)) uH + mulHL _ (m1 hβ R (3 + 0)) (shH R ϑ wH) := rfl
  have hval : (VL (mulHL _ (m5 hβ R (3 + 0)) uH + mulHL _ (m1 hβ R (3 + 0)) (shH R ϑ wH)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] F := by
    have hbs := (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae_eq_comp hbe
    filter_upwards [val_mulHL_add (m5 hβ R (3 + 0)) (m1 hβ R (3 + 0)) uH (shH R ϑ wH), hae,
      val_shH R ϑ wH, hbs] with x x1 x2 x3 x4
    rw [x1, x2, x3]
    simp only [Function.comp_apply] at x4
    rw [x4]
    obtain ⟨n, hn⟩ := rot_int ϑ x.2
    simp only [Neck.shT, hn, hgper, hFdef]
  have hpt : ∀ x : ℝ × ℝ, F x = crd k (gwIsoFC_antiC β R ϑ (η (pt 2))
      (gwIsoL_hp η, gwIsoL_hm η) (x.1, (x.2 : S1))) := fun x =>
    (gwIsoFC_crd_antiC hβ hR4 ϑ η k x).symm
  rw [e2]
  constructor
  · intro h0'
    erw [h0', map_zero] at hval
    filter_upwards [hval, Lp.coeFn_zero ℝ 2 cyl] with x x1 x2
    rw [← hpt, ← x1, x2]
    rfl
  · intro h
    apply valCLM_injective (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0)
    erw [map_zero]
    refine Lp.ext (hval.trans ?_)
    filter_upwards [h, Lp.coeFn_zero ℝ 2 cyl] with x x1 x2
    rw [hpt, x1, x2]
    rfl

lemma gwIsoFC_snd_eq_zero {R : ℝ} (P : (scG δ h0 hmono R) 0) :
    P.2 = 0 ↔ P.2.1 = 0 ∧ P.2.2 = 0 :=
  ⟨fun h => ⟨by rw [h]; rfl, by rw [h]; rfl⟩, fun h => Prod.ext h.1 h.2⟩

include hβ in
/-- **The core at length `L = φ(|a|) + 2`, in the readings of `Ψ`.** For `0 < |a| < 1/2` and
`v` representing a matching section `η`, `(a, v)` lies in `gwIsoFC_K` exactly when, for every
coordinate `k`, the circle-average part of `⊖_a(P_k v)` at length `L` vanishes and the
anti-gluing of the readings `(gwIsoG_hp η, gwIsoG_hm η)` of `Ψ` at the length `R = φ(|a|)` of `Ψ`,
with `c = η(e₂)`, vanishes almost everywhere. -/
theorem gwIsoFC_K_iff_readings (hS : gwIso2_IsStd A) (hj : A.node j = pt 2) {a : ℂ}
    (ha0 : a ≠ 0) (ha2 : ‖a‖ < 1 / 2) {v : (blocks A δ h0 hmono) 0} {η : Section E sphereNode}
    (hm : IsMatchingSection sphereNode η) (hr : IsRep η v) :
    (a, v) ∈ gwIsoFC_K S j δ h0 hmono hβ ↔ v ∈ sectionSpace A δ h0 hmono ∧ ∀ k,
      (Phi δ h0 hmono hβ (gwIsoFC_two_le ⟨ha0, ha2⟩) (glTwist a) 0
        (gwIsoK_pair S j δ h0 hmono 0 k v)).2.1 = 0 ∧
      ∀ᵐ x ∂cyl, crd k (gwIsoFC_antiC β (glLength a) (glTwist a) (η (pt 2))
        (gwIsoG_hp η, gwIsoG_hm η) (x.1, (x.2 : S1))) = 0 := by
  have hR4 : 4 ≤ glLength a + 2 := by linarith [two_le_glLength ha0 ha2]
  rw [gwIsoFC_K_iff_anti S j hβ ha0 ha2]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rw [gwIsoFC_snd_eq_zero, gwIsoFC_anti_iff_ae S hβ hS hj _ hR4 _ hm hr k]
  refine and_congr_right fun _ => ?_
  refine (gwIsoFC_ae_shift (fun y => crd k (gwIsoFC_antiC β (glLength a + 2) (glTwist a)
    (η (pt 2)) (gwIsoL_hp η, gwIsoL_hm η) y) = 0)).symm.trans
    (eventually_congr (Eventually.of_forall fun x => ?_))
  have hre := gwIsoFC_antiC_readings hβ (two_le_glLength ha0 ha2) (glTwist a) (η (pt 2)) η
    (x.1, (x.2 : S1))
  exact iff_of_eq (congrArg (fun z => crd k z = 0) hre).symm

include hβ in
/-- **The core `gwIsoK_K`, in the readings of `Ψ`**: the same statement as
`gwIsoFC_K_iff_readings`, with the length `φ(|a|) - 2` in the readings of `Ψ`. -/
theorem gwIsoFC_K0_iff_readings (hS : gwIso2_IsStd A) (hj : A.node j = pt 2) {a : ℂ}
    (ha0 : a ≠ 0) (ha2 : ‖a‖ < 1 / 2) {v : (blocks A δ h0 hmono) 0} {η : Section E sphereNode}
    (hm : IsMatchingSection sphereNode η) (hr : IsRep η v) :
    (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ ↔ v ∈ sectionSpace A δ h0 hmono ∧ ∀ k,
      (Phi δ h0 hmono hβ (two_le_glLength ha0 ha2) (glTwist a) 0
        (gwIsoK_pair S j δ h0 hmono 0 k v)).2.1 = 0 ∧
      ∀ᵐ x ∂cyl, crd k (gwIsoFC_antiC β (glLength a - 2) (glTwist a) (η (pt 2))
        (gwIsoG_hp η, gwIsoG_hm η) (x.1, (x.2 : S1))) = 0 := by
  have hR4 : 4 < glLength a := four_lt_glLength ha0 ha2
  rw [gwIsoK_K_iff_anti S j hβ ha0 ha2]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rw [gwIsoFC_snd_eq_zero, gwIsoFC_anti_iff_ae S hβ hS hj _ hR4.le _ hm hr k]
  refine and_congr_right fun _ => ?_
  refine (gwIsoFC_ae_shift (fun y => crd k (gwIsoFC_antiC β (glLength a) (glTwist a)
    (η (pt 2)) (gwIsoL_hp η, gwIsoL_hm η) y) = 0)).symm.trans
    (eventually_congr (Eventually.of_forall fun x => ?_))
  have hre := gwIsoFC_antiC_readings hβ (show 2 ≤ glLength a - 2 by linarith) (glTwist a)
    (η (pt 2)) η (x.1, (x.2 : S1))
  rw [sub_add_cancel] at hre
  exact iff_of_eq (congrArg (fun z => crd k z = 0) hre).symm

end Bridge

/-! ## 4. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Witness**: an atlas with an `R`-symmetry and stereographic neck charts, a neck at `e₂`, and
the section `η = 0` with `v = 0`, satisfy the hypotheses of `gwIsoFC_K_iff_readings`. -/
theorem gwIsoFC_witness : ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
    (_ : gwIso_Sym A) (j : Fin A.nn), gwIso2_IsStd A ∧ A.node j = pt 2 ∧
      IsMatchingSection sphereNode (0 : Section E sphereNode) ∧
      IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (0 : Section E sphereNode) 0 := by
  obtain ⟨A, hn, ⟨S⟩, hS⟩ := gwIso2_exists_atlas (E := E) (fun _ => (0 : E))
  have j0 : Fin A.nn := ⟨0, by omega⟩
  have hm : IsMatchingSection sphereNode (0 : Section E sphereNode) := fun _ _ _ => rfl
  rcases gwIsoKI_node_cases j0 with h | h
  · exact ⟨A, S, j0, hS, h, hm, isRep_zero⟩
  · exact ⟨A, S, S.πn j0, hS, by rw [S.node_π, h, gwIso_R_neg_pt2], hm, isRep_zero⟩

end Witness

end GWMemoir
