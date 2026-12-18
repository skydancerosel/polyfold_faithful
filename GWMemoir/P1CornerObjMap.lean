import GWMemoir.P1CornerObj

/-!
# The object map of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70: the uniformizer `(a, η) ↦ (S_a, ⊕_a exp_u(η))`), for the corner charts of
`M̄₀,₃(ℙ¹, 1)` on the chain `chain3` at the centre `ntCentre3`, with the gluing parameters
`(a₁, a₂) ∈ ℂ × ℂ` (`GWMemoir.P1CornerCR`: `a₁` at the main–ghost node, `a₂` at the
ghost–ghost node).  The objects of the four types (`GWMemoir.P1CornerObj`) are assembled into
one map on the set `p1coO C r = {|a₁|, |a₂| < 1/2, ‖x‖ < r}` of `(ℂ × ℂ) ⊕ E_c`:

* `P1coRad C κ r`: `r > 0`, the sections `η_x`, `‖x‖ < r`, are admissible (`P1CornerAdm`) and
  `M_κ ∘ exp_{c.fold}(η_x)` is an object over `a = 0` (`NTOCReg`, `P1coArea00`);
  **`p1co_exists_rad`**: such an `r` exists for a chart with `C.L = p1NLoc`; `P1coRad.mono`;
* **`p1CObj hR hβ q`**: the object of the point `q = ((a₁, a₂), x)`: type `00` for
  `a₁ = a₂ = 0`, `01` for `a₁ = 0 ≠ a₂`, `10` for `a₁ ≠ 0 = a₂`, `11` for `a₁, a₂ ≠ 0`, a stable
  map of class `(3, δ₀)` with five marked points (`p1CObj_of_00`, `p1CObj_of_01`,
  `p1CObj_of_10`, `p1CObj_of_11`); its domain is `p1CDom00`, `p1CDom01 a₂`, `p1CDom10 a₁`,
  `p1CDom11 a₁ a₂` (`p1CObj_dom_00`, …);
* **`p1CObjF τ hR hβ q`**: the object with `σ₁, σ₂` forgotten (labels `p1cdLab τ`), a stable map
  with three marked points (`p1CObj_forget`); its domains are `chain3Dom τ`, `p1CDom01F`,
  `p1CDom10F`, `p1CDom11F`;
* **`p1CObj_centre`**: at the centre `q = 0` the object is `p1CCentre C κ = (chain3.X, M_κ ∘
  c.fold)`; `p1CObjF_centre`;
* **`p1co_witness`**: a chart with `C.L = p1NLoc`, `C.δ = nodeWeights`, and a radius for every
  `κ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The radius -/

/-- **A radius of the corner chart for `M_κ`**: `r > 0`, and for `‖x‖ < r` the section `η_x` is
admissible and `M_κ ∘ exp_{c.fold}(η_x)` is an object over `a = 0`. -/
structure P1coRad (C : NTChart chain3 ntCentre3) (κ : p1Conf3) (r : ℝ) : Prop where
  pos : 0 < r
  adm : ∀ x : (ntEuSc C) 0, ‖x‖ < r → P1CornerAdm C (ntocEta C x)
  obj : ∀ x : (ntEuSc C) 0, ‖x‖ < r →
    NTOCReg (T := chain3) (C.δ 0) (p1CMapE00 C κ x) ∧ P1coArea00 (p1CMapE00 C κ x)

lemma P1coRad.mono {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r r' : ℝ} (h : P1coRad C κ r)
    (hr' : 0 < r') (hle : r' ≤ r) : P1coRad C κ r' :=
  ⟨hr', fun x hx => h.adm x (hx.trans_le hle), fun x hx => h.obj x (hx.trans_le hle)⟩

/-- **Every Möbius map has a radius**, for a chart on the chain with `C.L = p1NLoc`. -/
theorem p1co_exists_rad (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) (κ : p1Conf3) :
    ∃ r, P1coRad C κ r := by
  obtain ⟨r₁, hr₁, h1⟩ := p1co_exists_adm C hL
  obtain ⟨r₂, hr₂, h2⟩ := p1co_exists_obj00 C κ
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => h1 x (hx.trans_le (min_le_left _ _)),
    fun x hx => h2 x (hx.trans_le (min_le_right _ _))⟩

/-! ## 2. The set of the chart -/

/-- **The set of the corner chart**: `|a₁|, |a₂| < 1/2` and `‖x‖ < r`. -/
def p1coO (C : NTChart chain3 ntCentre3) (r : ℝ) : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
  {q | ‖q.1.1‖ < 1 / 2 ∧ ‖q.1.2‖ < 1 / 2 ∧ ‖q.2‖ < r}

section O

variable {C : NTChart chain3 ntCentre3} {r : ℝ} (q : p1coO C r)

lemma p1co_half₁ : ‖q.1.1.1‖ < 1 / 2 := q.2.1

lemma p1co_half₂ : ‖q.1.1.2‖ < 1 / 2 := q.2.2.1

lemma p1co_lt : ‖q.1.2‖ < r := q.2.2.2

end O

/-- The centre `0` lies in the set of the chart. -/
lemma p1co_zero_mem (C : NTChart chain3 ntCentre3) {r : ℝ} (hr : 0 < r) :
    (0 : (parDom (ℂ × ℂ) (ntEuSc C)) 0) ∈ p1coO C r := by
  refine ⟨?_, ?_, ?_⟩
  · change ‖(0 : ℂ)‖ < 1 / 2; rw [norm_zero]; norm_num
  · change ‖(0 : ℂ)‖ < 1 / 2; rw [norm_zero]; norm_num
  · change ‖(0 : (ntEuSc C) 0)‖ < r; rw [norm_zero]; exact hr

/-- The centre of the set of the chart. -/
def p1coO0 {C : NTChart chain3 ntCentre3} {r : ℝ} (hr : 0 < r) : p1coO C r :=
  ⟨0, p1co_zero_mem C hr⟩

/-! ## 3. The object map -/

section Map

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C r)

open Classical in
/-- **The object of the point `q = ((a₁, a₂), x)` of the corner chart**: the stable map of
type `00`, `01`, `10` or `11` according to `a₁ = 0` or not and `a₂ = 0` or not, of class
`(3, δ₀)` with five marked points. -/
def p1CObj : StableMap omS2 5 3 (C.δ 0) :=
  if h₁ : q.1.1.1 = 0 then
    if h₂ : q.1.1.2 = 0 then
      p1CObj00 (C.δ 0) (p1CMapE00 C κ q.1.2) (hR.obj _ (p1co_lt q)).1 (hR.obj _ (p1co_lt q)).2
    else p1CObj01 (hR.adm _ (p1co_lt q)) hβ κ h₂ (p1co_half₂ q)
  else
    if h₂ : q.1.1.2 = 0 then p1CObj10 (hR.adm _ (p1co_lt q)) hβ κ h₁ (p1co_half₁ q)
    else p1CObj11 (hR.adm _ (p1co_lt q)) hβ κ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q)

/-- Over `a₁ = a₂ = 0` the object is of type `00`. -/
theorem p1CObj_of_00 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    p1CObj hR hβ q = p1CObj00 (C.δ 0) (p1CMapE00 C κ q.1.2) (hR.obj _ (p1co_lt q)).1
      (hR.obj _ (p1co_lt q)).2 := by
  rw [p1CObj, dif_pos h₁, dif_pos h₂]

/-- Over `a₁ = 0 ≠ a₂` the object is of type `01`. -/
theorem p1CObj_of_01 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) :
    p1CObj hR hβ q = p1CObj01 (hR.adm _ (p1co_lt q)) hβ κ h₂ (p1co_half₂ q) := by
  rw [p1CObj, dif_pos h₁, dif_neg h₂]

/-- Over `a₁ ≠ 0 = a₂` the object is of type `10`. -/
theorem p1CObj_of_10 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) :
    p1CObj hR hβ q = p1CObj10 (hR.adm _ (p1co_lt q)) hβ κ h₁ (p1co_half₁ q) := by
  rw [p1CObj, dif_neg h₁, dif_pos h₂]

/-- Over `a₁, a₂ ≠ 0` the object is of type `11`. -/
theorem p1CObj_of_11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    p1CObj hR hβ q =
      p1CObj11 (hR.adm _ (p1co_lt q)) hβ κ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) := by
  rw [p1CObj, dif_neg h₁, dif_neg h₂]

theorem p1CObj_dom_00 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    (p1CObj hR hβ q).dom = p1CDom00 := by
  rw [p1CObj_of_00 hR hβ q h₁ h₂]; rfl

theorem p1CObj_dom_01 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) :
    (p1CObj hR hβ q).dom = p1CDom01 q.1.1.2 h₂ (p1co_half₂ q) := by
  rw [p1CObj_of_01 hR hβ q h₁ h₂]; rfl

theorem p1CObj_dom_10 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) :
    (p1CObj hR hβ q).dom = p1CDom10 q.1.1.1 h₁ (p1co_half₁ q) := by
  rw [p1CObj_of_10 hR hβ q h₁ h₂]; rfl

theorem p1CObj_dom_11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    (p1CObj hR hβ q).dom =
      p1CDom11 q.1.1.1 q.1.1.2 h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) := by
  rw [p1CObj_of_11 hR hβ q h₁ h₂]; rfl

/-! ## 4. Forgetting `σ₁, σ₂` -/

variable (τ : Equiv.Perm (Fin 3))

/-- **The components unstable after forgetting `σ₁, σ₂` carry positive area**: for each type
only the sphere carrying the main component can become unstable, and its area is positive. -/
theorem p1CObj_forget :
    ∀ y, ((p1CObj hR hβ q).dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < (p1CObj hR hβ q).dom.area omS2 (p1CObj hR hβ q).u y := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_of_00 hR hβ q h₁ h₂]
      exact p1CObj00_forget τ _ _ _ _
    · rw [p1CObj_of_01 hR hβ q h₁ h₂]
      exact p1CObj01_forget _ hβ κ τ h₂ (p1co_half₂ q)
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObj_of_10 hR hβ q h₁ h₂]
      exact p1CObj10_forget _ hβ κ τ h₁ (p1co_half₁ q)
    · rw [p1CObj_of_11 hR hβ q h₁ h₂]
      exact p1CObj11_forget _ hβ κ τ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q)

/-- **The object with `σ₁, σ₂` forgotten**: a stable map of class `(3, δ₀)` with the three
marked points `z_i, z_j, z_k` labelled by `τ`, an object of `M̄₀,₃(ℙ¹)`. -/
def p1CObjF : StableMap omS2 3 3 (C.δ 0) :=
  (p1CObj hR hβ q).forgetMarked (p1cdLab τ) (p1CObj_forget hR hβ q τ)

lemma p1CObjF_u : (p1CObjF hR hβ q τ).u = (p1CObj hR hβ q).u := rfl

theorem p1CObjF_dom_00 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    (p1CObjF hR hβ q τ).dom = chain3Dom τ := by
  change (p1CObj hR hβ q).dom.forgetMarked (p1cdLab τ) = _
  rw [p1CObj_of_00 hR hβ q h₁ h₂]; rfl

theorem p1CObjF_dom_01 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) :
    (p1CObjF hR hβ q τ).dom = p1CDom01F τ q.1.1.2 h₂ (p1co_half₂ q) := by
  change (p1CObj hR hβ q).dom.forgetMarked (p1cdLab τ) = _
  rw [p1CObj_of_01 hR hβ q h₁ h₂]; rfl

theorem p1CObjF_dom_10 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) :
    (p1CObjF hR hβ q τ).dom = p1CDom10F τ q.1.1.1 h₁ (p1co_half₁ q) := by
  change (p1CObj hR hβ q).dom.forgetMarked (p1cdLab τ) = _
  rw [p1CObj_of_10 hR hβ q h₁ h₂]; rfl

theorem p1CObjF_dom_11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    (p1CObjF hR hβ q τ).dom =
      p1CDom11F τ q.1.1.1 q.1.1.2 h₁ (p1co_half₁ q) h₂ (p1co_half₂ q) := by
  change (p1CObj hR hβ q).dom.forgetMarked (p1cdLab τ) = _
  rw [p1CObj_of_11 hR hβ q h₁ h₂]; rfl

end Map

/-! ## 5. The centre -/

/-- **The centre map `M_κ ∘ c.fold` is an object over `a = 0`.** -/
theorem p1co_centre_reg (C : NTChart chain3 ntCentre3) (κ : p1Conf3) :
    NTOCReg (T := chain3) (C.δ 0) (fun x => p1Mob κ (ntCentre3.fold x)) ∧
      P1coArea00 (fun x => p1Mob κ (ntCentre3.fold x)) := by
  obtain ⟨r, hr, h⟩ := p1co_exists_obj00 C κ
  have h0 := h 0 (by rw [norm_zero]; exact hr)
  rwa [p1CMapE00_zero] at h0

/-- **The centre of the corner chart**: `(chain3.X, M_κ ∘ c.fold)` with five marked points. -/
def p1CCentre (C : NTChart chain3 ntCentre3) (κ : p1Conf3) : StableMap omS2 5 3 (C.δ 0) :=
  p1CObj00 (C.δ 0) (fun x => p1Mob κ (ntCentre3.fold x)) (p1co_centre_reg C κ).1
    (p1co_centre_reg C κ).2

/-- **The forgetful centre**: `(chain3Dom τ, M_κ ∘ c.fold)` with three marked points. -/
def p1CCentreF (τ : Equiv.Perm (Fin 3)) (C : NTChart chain3 ntCentre3) (κ : p1Conf3) :
    StableMap omS2 3 3 (C.δ 0) :=
  p1CObj00F τ (C.δ 0) (fun x => p1Mob κ (ntCentre3.fold x)) (p1co_centre_reg C κ).1
    (p1co_centre_reg C κ).2

lemma p1CCentreF_dom (τ : Equiv.Perm (Fin 3)) (C : NTChart chain3 ntCentre3) (κ : p1Conf3) :
    (p1CCentreF τ C κ).dom = chain3Dom τ := rfl

section Centre

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **At the centre `q = 0` the object is `p1CCentre`.** -/
theorem p1CObj_centre : p1CObj hR hβ (p1coO0 hR.pos) = p1CCentre C κ := by
  rw [p1CObj_of_00 hR hβ _ rfl rfl]
  exact p1CObj00_congr _ _ _ _ (p1CMapE00_zero C κ) _ _

/-- **At the centre `q = 0` the forgetful object is `p1CCentreF`.** -/
theorem p1CObjF_centre (τ : Equiv.Perm (Fin 3)) :
    p1CObjF hR hβ (p1coO0 hR.pos) τ = p1CCentreF τ C κ := by
  unfold p1CObjF p1CCentreF p1CObj00F
  congr 1
  exact p1CObj_centre hR hβ

end Centre

/-! ## 6. Witness -/

/-- **Witness**: a chart on the chain with the local addition `p1NLoc` and the weights
`nodeWeights`, with a radius `P1coRad` for every Möbius map `M_κ`; the object map `p1CObj` is
then defined on `p1coO C r`, with the standard cut-off. -/
theorem p1co_witness :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ∀ κ : p1Conf3, ∃ r, P1coRad C κ r := by
  obtain ⟨C, -, hL, -, hδ, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hL, hδ, p1co_exists_rad C hL⟩

end GWMemoir
