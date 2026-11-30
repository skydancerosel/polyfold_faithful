import GWMemoir.GwIsoFullInj

/-!
# One neck length for the glued map and the anti-gluing at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing and
anti-gluing of pp. 45–47) and Definition 3.11 (p. 68), at the nodal pair `{e₂, -e₂}` of
`sphereNode`.

The atlas neck charts (`gwIso2_IsStd`, shift `s₀ = 0`) read a section `η` at depth `s` as
`h⁺(s, t) = η(χ⁻¹(e^{-2π(s + it)}))` at `e₂` and `h⁻(s', t') = η(σ⁻¹(e^{2π(s' + it')}))` at
`-e₂` (`gwIsoL_hp`, `gwIsoL_hm`; `gwIsoL_hp_polar`, `gwIsoL_hm_polar`).  The glued map
`Ψ(a, v) = ⊕_a η_v` of `GWMemoir.GwIsoGlueMap` reads `η` one unit deeper on each side
(`gwIsoG_hp`, `gwIsoG_hm`), since the core of `S_a` ends at `|χ| = e^{±2π}`.  The two
parametrizations differ by the shift `s ↦ s + 1`, `s' ↦ s' - 1` (`gwIsoL_readings`), and the
shift turns length `R` into length `R + 2`:

* `gwIsoL_shift`, `gwIsoL_incl`: the shift of a pair of half-cylinder maps, and the inclusion
  `Z_R → Z_{R+2}`, `[s, t] ↦ [s + 1, t]`.
* **`gwIsoL_glue_shift`**: `⊕` at length `R` of the shifted pair is `⊕` at length `R + 2` of the
  pair, on `[s + 1, t]`.
* `gwIsoL_av_shift`, **`gwIsoL_anti_shift`**: the same for the averages and the anti-gluing
  `⊖` on `C_a`, for `R ≥ 2`.
* **`gwIsoL_u_eq_glue`**: on the neck `Z_a`, `Ψ(a, v)` is the gluing at length `R + 2 = L` of
  the atlas readings of `η_v`, `R = φ(|a|)`.
* `gwIsoL_glue_end_P`, `gwIsoL_glue_end_N`: on the two end annuli `[0, R/2]`, `[R/2 + 2, R + 2]`
  of `Z_{R+2}`, the gluing at length `R + 2` is `η` itself, as `Ψ(a, v)` is on the core of `S_a`.
* **`gwIsoL_one_length`**: the bridge for later use.  In the atlas readings the glued map
  `Ψ(a, v)` and the anti-gluing of the same pair `(h⁺, h⁻)` of `Ψ` are taken at the one length
  `R + 2`.

So the splicing core built in the atlas at length `R` (`gwIsoKS_splicing`) is, in the readings
of `Ψ`, the anti-gluing at length `R - 2`; a core paired with `Ψ` in the sense of the memoir
(`ker ⊖_a` for the `⊕_a` of `Ψ`) is the anti-gluing at length `R + 2` in the atlas.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The shift of a pair of half-cylinder maps -/

section Shift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The shift by one unit of depth**: `h⁺(s, t) ↦ h⁺(s + 1, t)` and
`h⁻(s', t') ↦ h⁻(s' - 1, t')`. -/
def gwIsoL_shift (h : (HalfP → V) × (HalfN → V)) : (HalfP → V) × (HalfN → V) :=
  (fun z => h.1 (⟨z.1.1 + 1, by have := z.1.2; rw [mem_Ici] at this ⊢; linarith⟩, z.2),
   fun z => h.2 (⟨z.1.1 - 1, by have := z.1.2; rw [mem_Iic] at this ⊢; linarith⟩, z.2))

/-- The inclusion `Z_R → Z_{R+2}`, `[s, t] ↦ [s + 1, t]`. -/
def gwIsoL_incl {R : ℝ} (z : Zcyl R) : Zcyl (R + 2) :=
  (⟨z.1.1 + 1, by constructor <;> linarith [z.1.2.1, z.1.2.2]⟩, z.2)

lemma gwIsoL_incl_val {R : ℝ} (z : Zcyl R) : (gwIsoL_incl z).1.1 = z.1.1 + 1 := rfl

lemma gwIsoL_extP_shift (h : (HalfP → V) × (HalfN → V)) {s : ℝ} (hs : 0 ≤ s) (t : S1) :
    extP (gwIsoL_shift h).1 (s, t) = extP h.1 (s + 1, t) := by
  rw [extP_of_nonneg _ hs, extP_of_nonneg _ (by linarith)]
  rfl

lemma gwIsoL_extN_shift (h : (HalfP → V) × (HalfN → V)) {s : ℝ} (hs : s ≤ 0) (t : S1) :
    extN (gwIsoL_shift h).2 (s, t) = extN h.2 (s - 1, t) := by
  rw [extN_of_nonpos _ hs, extN_of_nonpos _ (by linarith)]
  rfl

lemma gwIsoL_βa (β : ℝ → ℝ) (R s : ℝ) : βa β (R + 2) (s + 1) = βa β R s := by
  simp only [βa]
  congr 1
  ring

/-- **Gluing**: `⊕` at length `R` of the shifted pair is `⊕` at length `R + 2` of the pair, at
`[s + 1, t]`. -/
theorem gwIsoL_glue_shift (β : ℝ → ℝ) {R : ℝ} (ϑ : ℝ) (h : (HalfP → V) × (HalfN → V))
    (z : Zcyl R) : glue β R ϑ (gwIsoL_shift h) z = glue β (R + 2) ϑ h (gwIsoL_incl z) := by
  obtain ⟨⟨s, hs0, hsR⟩, t⟩ := z
  change βa β R s • extP (gwIsoL_shift h).1 (s, t) +
      (1 - βa β R s) • extN (gwIsoL_shift h).2 (s - R, t - (ϑ : S1)) =
    βa β (R + 2) (s + 1) • extP h.1 (s + 1, t) +
      (1 - βa β (R + 2) (s + 1)) • extN h.2 (s + 1 - (R + 2), t - (ϑ : S1))
  rw [gwIsoL_βa, gwIsoL_extP_shift h hs0, gwIsoL_extN_shift h (by linarith)]
  congr 4
  ring

/-- The averages: `av_R` of the shifted pair is `av_{R+2}` of the pair. -/
lemma gwIsoL_av_shift (h : (HalfP → V) × (HalfN → V)) {R : ℝ} (hR : 0 ≤ R) :
    av R (gwIsoL_shift h) = av (R + 2) h := by
  have e1 : (fun t => extP (gwIsoL_shift h).1 (R / 2, t)) = fun t => extP h.1 ((R + 2) / 2, t) := by
    funext t
    rw [gwIsoL_extP_shift h (by linarith)]
    congr 2
    ring
  have e2 : (fun t => extN (gwIsoL_shift h).2 (-(R / 2), t)) =
      fun t => extN h.2 (-((R + 2) / 2), t) := by
    funext t
    rw [gwIsoL_extN_shift h (by linarith)]
    congr 2
    ring
  simp only [av, circ]
  rw [e1, e2]

/-- **Anti-gluing**: `⊖` at length `R` of the shifted pair is `⊖` at length `R + 2` of the pair,
at `(s + 1, t)`, on all of `C_a = ℝ × S¹`, for `R ≥ 2`. -/
theorem gwIsoL_anti_shift {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR : 2 ≤ R) (ϑ : ℝ)
    (h : (HalfP → V) × (HalfN → V)) (x : ℝ × S1) :
    anti β R ϑ (gwIsoL_shift h) x = anti β (R + 2) ϑ h (x.1 + 1, x.2) := by
  obtain ⟨s, t⟩ := x
  change -(1 - βa β R s) • (extP (gwIsoL_shift h).1 (s, t) - av R (gwIsoL_shift h)) +
      βa β R s • (extN (gwIsoL_shift h).2 (s - R, t - (ϑ : S1)) - av R (gwIsoL_shift h)) =
    -(1 - βa β (R + 2) (s + 1)) • (extP h.1 (s + 1, t) - av (R + 2) h) +
      βa β (R + 2) (s + 1) • (extN h.2 (s + 1 - (R + 2), t - (ϑ : S1)) - av (R + 2) h)
  rw [gwIsoL_βa, gwIsoL_av_shift h (by linarith)]
  congr 1
  · rcases le_or_gt 0 s with hs | hs
    · rw [gwIsoL_extP_shift h hs]
    · rw [βa_one hβ (by linarith), sub_self, neg_zero, zero_smul, zero_smul]
  · rcases le_or_gt s R with hs | hs
    · rw [gwIsoL_extN_shift h (by linarith)]
      congr 4
      ring
    · rw [βa_zero hβ (by linarith), zero_smul, zero_smul]

end Shift

/-! ## 2. The atlas readings and the readings of `Ψ` -/

section Readings

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `e^{-2π(s + it)}` on `ℝ × S¹`: the polar coordinates of the atlas neck charts. -/
def gwIsoL_ep (p : ℝ × S1) : ℂ := nodeU_ep (p.1 - 1, p.2)

lemma gwIsoL_ep_coe (s t : ℝ) : gwIsoL_ep (s, (t : S1)) = expPolar (s, t) := by
  simp only [gwIsoL_ep]
  rw [saU_ep, sub_add_cancel]

lemma gwIsoL_ep_add (p : ℝ × S1) : nodeU_ep p = gwIsoL_ep (p.1 + 1, p.2) := by
  simp only [gwIsoL_ep, add_sub_cancel_right]

/-- **The atlas reading at `e₂`**: `h⁺(s, t) = η(χ⁻¹(e^{-2π(s + it)}))`, `s ≥ 0`. -/
def gwIsoL_hp (η : S2 → E) : HalfP → E := fun z => η (nodeU_chart.symm (gwIsoL_ep (z.1.1, z.2)))

/-- **The atlas reading at `-e₂`**: `h⁻(s', t') = η(σ⁻¹(e^{2π(s' + it')}))`, `s' ≤ 0`. -/
def gwIsoL_hm (η : S2 → E) : HalfN → E := fun z => η (sig.symm (gwIsoL_ep (-z.1.1, -z.2)))

/-- **The readings of `Ψ` are the atlas readings one unit deeper on each side.** -/
theorem gwIsoL_readings (η : S2 → E) :
    (gwIsoG_hp η, gwIsoG_hm η) = gwIsoL_shift (gwIsoL_hp η, gwIsoL_hm η) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · simp only [gwIsoG_hp, gwIsoL_shift, gwIsoL_hp, gwIsoL_ep_add]
  · simp only [gwIsoG_hm, gwIsoL_shift, gwIsoL_hm, gwIsoL_ep]
    congr 4
    ring

/-- **`Ψ(a, v) = ⊕_a η` on the neck is the gluing at length `R + 2` of the atlas readings**,
`R = φ(|a|)`, at `[s + 1, t]`. -/
theorem gwIsoL_u_eq_glue (β : ℝ → ℝ) (a : ℂ) (η : S2 → E) (z : Zcyl (glLength a)) :
    gwIsoG_u β a η (Sum.inr z) =
      glue β (glLength a + 2) (glTwist a) (gwIsoL_hp η, gwIsoL_hm η) (gwIsoL_incl z) := by
  rw [← gwIsoL_glue_shift, ← gwIsoL_readings]
  rfl

/-- The anti-gluing of the pair of `Ψ` at length `R` is the anti-gluing of the atlas readings
at length `R + 2`. -/
theorem gwIsoL_anti_eq {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (η : S2 → E) (x : ℝ × S1) :
    anti β (glLength a) (glTwist a) (gwIsoG_hp η, gwIsoG_hm η) x =
      anti β (glLength a + 2) (glTwist a) (gwIsoL_hp η, gwIsoL_hm η) (x.1 + 1, x.2) := by
  rw [gwIsoL_readings]
  exact gwIsoL_anti_shift hβ (two_le_glLength ha0 ha) _ _ x

/-- On the end annulus `[0, R/2]` of `Z_{R+2}` the gluing at length `R + 2` of the atlas
readings is `η` at `χ⁻¹(e^{-2π(s + it)})`. -/
theorem gwIsoL_glue_end_P {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (ϑ : ℝ) (η : S2 → E)
    (z : Zcyl (R + 2)) (hz : z.1.1 ≤ R / 2) :
    glue β (R + 2) ϑ (gwIsoL_hp η, gwIsoL_hm η) z =
      η (nodeU_chart.symm (gwIsoL_ep (z.1.1, z.2))) := by
  obtain ⟨⟨s, hs0, hsR⟩, t⟩ := z
  change βa β (R + 2) s • extP (gwIsoL_hp η) (s, t) + (1 - βa β (R + 2) s) •
    extN (gwIsoL_hm η) (s - (R + 2), t - (ϑ : S1)) = _
  rw [βa_one hβ (by simp only at hz; linarith), sub_self, zero_smul, add_zero, one_smul,
    extP_of_nonneg _ hs0]
  rfl

/-- On the end annulus `[R/2 + 2, R + 2]` of `Z_{R+2}` the gluing at length `R + 2` of the atlas
readings is `η` at `σ⁻¹(e^{-2π(R + 2 - s + i(ϑ - t))})`. -/
theorem gwIsoL_glue_end_N {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (ϑ : ℝ) (η : S2 → E)
    (z : Zcyl (R + 2)) (hz : R / 2 + 2 ≤ z.1.1) :
    glue β (R + 2) ϑ (gwIsoL_hp η, gwIsoL_hm η) z =
      η (sig.symm (gwIsoL_ep (R + 2 - z.1.1, (ϑ : S1) - z.2))) := by
  obtain ⟨⟨s, hs0, hsR⟩, t⟩ := z
  change βa β (R + 2) s • extP (gwIsoL_hp η) (s, t) + (1 - βa β (R + 2) s) •
    extN (gwIsoL_hm η) (s - (R + 2), t - (ϑ : S1)) = _
  simp only at hz
  rw [βa_zero hβ (by linarith), sub_zero, zero_smul, zero_add, one_smul,
    extN_of_nonpos _ (by linarith)]
  simp only [gwIsoL_hm]
  congr 3
  exact Prod.ext (by simp only; ring) (by simp only; abel)

/-- **One length for `Ψ` and its anti-gluing** (the bridge for Theorem 3.13 at the self-node):
for `0 < |a| < 1/2`, `R = φ(|a|)`, `L = R + 2`, in the atlas readings `h^±` of `η`,

* `Ψ(a, v) = ⊕_a η` on the neck `Z_a` is `⊕` at length `L` of `(h⁺, h⁻)` at `[s + 1, t]`;
* the anti-gluing of the pair of `Ψ` is `⊖` at length `L` of `(h⁺, h⁻)` at `(s + 1, t)`;
* on the two end annuli of `Z_L` (the part of the core of `S_a` in the neck charts), `⊕` at
  length `L` is `η` itself. -/
theorem gwIsoL_one_length {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (η : S2 → E) :
    (∀ z : Zcyl (glLength a), gwIsoG_u β a η (Sum.inr z) =
      glue β (glLength a + 2) (glTwist a) (gwIsoL_hp η, gwIsoL_hm η) (gwIsoL_incl z)) ∧
    (∀ x : ℝ × S1, anti β (glLength a) (glTwist a) (gwIsoG_hp η, gwIsoG_hm η) x =
      anti β (glLength a + 2) (glTwist a) (gwIsoL_hp η, gwIsoL_hm η) (x.1 + 1, x.2)) ∧
    (∀ z : Zcyl (glLength a + 2), z.1.1 ≤ glLength a / 2 →
      glue β (glLength a + 2) (glTwist a) (gwIsoL_hp η, gwIsoL_hm η) z =
        η (nodeU_chart.symm (gwIsoL_ep (z.1.1, z.2)))) ∧
    (∀ z : Zcyl (glLength a + 2), glLength a / 2 + 2 ≤ z.1.1 →
      glue β (glLength a + 2) (glTwist a) (gwIsoL_hp η, gwIsoL_hm η) z =
        η (sig.symm (gwIsoL_ep (glLength a + 2 - z.1.1, (glTwist a : S1) - z.2)))) :=
  ⟨gwIsoL_u_eq_glue β a η, gwIsoL_anti_eq hβ ha0 ha η,
    fun z hz => gwIsoL_glue_end_P hβ _ η z hz, fun z hz => gwIsoL_glue_end_N hβ _ η z hz⟩

end Readings

/-! ## 3. The atlas readings are the polar readings of the neck charts -/

section Polar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

/-- `gwIsoL_hp` is the polar reading of the atlas neck chart at `e₂`. -/
lemma gwIsoL_hp_polar (hS : gwIso2_IsStd A) {j : Fin A.nn} (hj : A.node j = pt 2)
    (η : S2 → E) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    gwIsoL_hp η (⟨s, hs⟩, (t : S1)) = η (sphereNode.polar (A.hol j) (s, t)) := by
  rw [gwIsoF_polar_pt2 hS hj, ← gwIsoL_ep_coe]
  rfl

/-- `gwIsoL_hm` is the polar reading of the atlas neck chart at `-e₂`, at depth `-s'`. -/
lemma gwIsoL_hm_polar (S : gwIso_Sym A) (hS : gwIso2_IsStd A) {j : Fin A.nn}
    (hj : A.node j = pt 2) (η : S2 → E) {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    gwIsoL_hm η (⟨s, hs⟩, (t : S1)) = η (sphereNode.polar (A.hol (S.πn j)) (-s, -t)) := by
  rw [gwIsoF_polar_pi S hS hj (by simp only; linarith), ← gwIsoL_ep_coe]
  simp only [gwIsoL_hm, AddCircle.coe_neg]

end Polar

end GWMemoir
