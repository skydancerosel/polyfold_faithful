import GWMemoir.P1NFamAdm

/-!
# The object map of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70: the uniformizer `(a, η) ↦ (S_a, ⊕_a exp_u(η))`), for Theorem 1.12 with genus `0`, three
marked points and `Q = ℙ¹ = S²`, at a centre `u_c = M_c ∘ u₀` of a stratum `D_{ij}` (a ghost
bubble with two marked points).  This file assembles the objects over `a = 0`
(`GWMemoir.P1NZeroObj`) and over `a ≠ 0` (`GWMemoir.P1NGluObj`) into one map on the set
`O = p1NO … r` of the chart, with the local addition `p1NLoc` and `ρ = 1`.

* `P1NFRad c r`: `r > 0`, `r` is a radius of the centre `c` for the objects over `a = 0`
  (`P1NZeroRad`), and the sections `η_x`, `‖x‖ < r`, are admissible (`P1NGluFam`);
  **`p1nf_exists_rad`**: such an `r` exists for every centre `c`, for an atlas whose necks start
  at `s₀ ≥ 1` and `0 < δ₀ < 2π`; `P1NFRad.mono`;
* **`p1nfObj s h x`**: the object of the point `x = (a, η) ∈ O` of the stratum `s`:
  `(p1NDom0 s, M_c ∘ exp_{u₀}(η))` for `a = 0` and
  `(S_a, M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)` for `a ≠ 0`, a stable map of class `(3, δ₀)` with three
  marked points (`p1nfObj_of_zero`, `p1nfObj_of_ne`);
* **`p1nfObj_centre`**: at the centre `(0, 0)` of `O` the object is `p1NCentre s c δ₀`;
* `p1nfEv s c x`: the triple of the values of `M_c ∘ exp_{u₀}(η)` at the three marked points of
  the nodal domain `p1NDom0 s`; **`p1nfObj_ev`**: it is the evaluation of the object of `x` at
  its marked points, for `a = 0` and for `a ≠ 0`; `p1nfEv_main`, `p1nfEv_ghost0`,
  `p1nfEv_ghost1`, `p1nfEv_centre`: its values;
* **`p1nf_exists_chart`**: an atlas with the standing hypotheses of the chart for which, with the
  weights `nodeWeights` and the density `p1n_dense`, every centre has a radius `P1NFRad`;
  `p1nfObjU`: the object map on the set `p1NOU … r` of that chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-! ## 1. The radius -/

/-- **A radius of the chart at the centre `c`**: `r > 0`, for `‖x‖ < r` the map
`M_c ∘ exp_{u₀}(η_x)` is an object over `a = 0` (`P1NZeroRad`), and the section `η_x` is
admissible for the objects over `a ≠ 0` (`P1NGluFam`); local addition `p1NLoc`, `ρ = 1`. -/
structure P1NFRad (c : p1Conf3) (r : ℝ) : Prop where
  pos : 0 < r
  zero : P1NZeroRad hA δ h0 hmono hD p1NLoc c r
  glu : P1NGluFam hA δ h0 hmono hD p1NLoc 1 (δ 0) r

variable {hA δ h0 hmono hD} in
lemma P1NFRad.mono {c : p1Conf3} {r r' : ℝ} (h : P1NFRad hA δ h0 hmono hD c r) (hr' : 0 < r')
    (hle : r' ≤ r) : P1NFRad hA δ h0 hmono hD c r' :=
  ⟨hr', P1NZeroRad.mono hA δ h0 hmono hD p1NLoc h.zero hle, fun x hx => h.glu x (hx.trans_le hle)⟩

/-- **Every centre has a radius**, for an atlas whose necks start at `s₀ ≥ 1` and
`0 < δ₀ < 2π`. -/
theorem p1nf_exists_rad (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (c : p1Conf3) : ∃ r, P1NFRad hA δ h0 hmono hD c r := by
  obtain ⟨r₁, hr₁, h1⟩ := p1nz_exists_rad hA δ h0 hmono hD p1NLoc c hδ0 hδ
  obtain ⟨r₂, hr₂, h2⟩ := p1nf_exists_fam hA δ h0 hmono hD hs0
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, P1NZeroRad.mono hA δ h0 hmono hD p1NLoc h1 (min_le_left _ _),
    fun x hx => h2 x (hx.trans_le (min_le_right _ _))⟩

/-- `2 e^{-2π} < 1`: the threshold of `p1ng_small_of` for `ρ = 1`. -/
lemma p1nf_small : 2 * Real.exp (-(2 * Real.pi)) < 1 := by
  have h1 : Real.exp (-(2 * Real.pi)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  linarith

/-! ## 2. The object map -/

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

variable {hA δ h0 hmono hD hG hσ hδ0 hβ}

open Classical in
/-- **The object of a point `x = (a, η)` of `O`**, of the stratum `s`, at the centre `c` with a
radius `r`: the stable map `(p1NDom0 s, M_c ∘ exp_{u₀}(η))` for `a = 0` and
`(S_a, M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)` for `a ≠ 0`, of class `(3, δ₀)` with three marked
points. -/
def p1nfObj (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : StableMap omS2 3 3 (δ 0) :=
  if ha0 : x.1.1 = 0 then p1NZeroObjO s h.zero le_rfl x.2
  else p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x.2 ha0
    (p1ng_small_of p1nf_small ha0
      (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)) s (δ 0)

section Obj

variable (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

/-- Over `a = 0` the object is `p1NZeroObjO`. -/
theorem p1nfObj_of_zero (ha0 : x.1.1 = 0) :
    p1nfObj s h x = p1NZeroObjO s h.zero le_rfl x.2 := dif_pos ha0

/-- Over `a ≠ 0` the object is `p1NGluObjEta`. -/
theorem p1nfObj_of_ne (ha0 : x.1.1 ≠ 0) :
    p1nfObj s h x = p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c h.glu x.2 ha0
      (p1ng_small_of p1nf_small ha0
        (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)) s (δ 0) :=
  dif_neg ha0

/-- The domain and the map of the object over `a = 0`. -/
theorem p1nfObj_zero_dom_u (ha0 : x.1.1 = 0) :
    (p1nfObj s h x).dom = p1NDom0 s ∧
      HEq (p1nfObj s h x).u (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)) := by
  rw [p1nfObj_of_zero s h x ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain and the map of the object over `a ≠ 0`. -/
theorem p1nfObj_ne_dom_u (ha0 : x.1.1 ≠ 0) :
    (p1nfObj s h x).dom = p1NDomSa s x.1.1 ha0
        (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1) ∧
      HEq (p1nfObj s h x).u (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) := by
  rw [p1nfObj_of_ne s h x ha0]
  exact ⟨rfl, HEq.rfl⟩

end Obj

/-! ## 3. The centre -/

/-- An object over `a = 0` whose map is the centre `u_c` is `p1NCentre`. -/
lemma p1nf_obj0_eq_centre (s : Fin 3) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi)
    {u : twoSpheres.S → S2} (hu : u = p1NCentreU c) (hr : P1NReg0 d u) (har : P1NArea0 u) :
    p1NObj0 s d u hr har = p1NCentre s c d hd := by
  subst hu
  rfl

/-- **The object at the centre `(0, 0)` of `O` is the centre of the stratum.** -/
theorem p1nfObj_centre (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
    (hd : δ 0 < 2 * Real.pi) :
    p1nfObj s h (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos) = p1NCentre s c (δ 0) hd := by
  rw [p1nfObj_of_zero s h _ rfl]
  exact p1nf_obj0_eq_centre s c hd (p1NMap0_eta p1NLoc hA δ h0 hmono hD c 0).2.2 _ _

/-! ## 4. The evaluation at the marked points -/

variable (hA δ h0 hmono hD) in
/-- **The evaluation of the chart**: the values of `M_c ∘ exp_{u₀}(η_x)` at the three marked
points of the nodal domain `p1NDom0 s`. -/
def p1nfEv (s : Fin 3) (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) : Fin 3 → S2 :=
  fun i => p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) ((p1NDom0 s).marked i)

lemma p1nfEv_main (s : Fin 3) (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1nfEv hA δ h0 hmono hD s c x (p1NMain s) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inl (pt 0)) :=
  congrArg (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x)) (p1NDom0_marked_main s)

lemma p1nfEv_ghost0 (s : Fin 3) (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1nfEv hA δ h0 hmono hD s c x (p1NGhost s 0) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inr (pt 0)) :=
  congrArg (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x)) (p1NDom0_marked_ghost0 s)

lemma p1nfEv_ghost1 (s : Fin 3) (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1nfEv hA δ h0 hmono hD s c x (p1NGhost s 1) =
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inr (pt 1)) :=
  congrArg (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x)) (p1NDom0_marked_ghost1 s)

/-- Every label is the label of the main sphere or one of the two labels of the ghost. -/
lemma p1nf_label_cases (s : Fin 3) (i : Fin 3) :
    i = p1NMain s ∨ i = p1NGhost s 0 ∨ i = p1NGhost s 1 := by
  fin_cases s <;> fin_cases i <;> simp [p1NMain, p1NGhost]

/-- **The evaluation at the centre**: `c₀` at the marked point of the main sphere and `c₂` at
the other two. -/
theorem p1nfEv_centre (s : Fin 3) (c : p1Conf3) (i : Fin 3) :
    p1nfEv hA δ h0 hmono hD s c 0 i = if i = p1NMain s then p1Pt c 0 else p1Pt c 2 := by
  have e : p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD 0) = p1NCentreU c :=
    (p1NMap0_eta p1NLoc hA δ h0 hmono hD c 0).2.2
  have hd : (0 : ℝ) < 2 * Real.pi := by positivity
  change p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD 0) ((p1NDom0 s).marked i) = _
  rw [e]
  exact p1NCentre_ev s c 0 hd i

/-- **The evaluation of the object of `x = (a, η)` at its three marked points** is
`p1nfEv s c η`: the values of `M_c ∘ exp_{u₀}(η)` at the marked points of the nodal domain, for
`a = 0` and for `a ≠ 0`. -/
theorem p1nfObj_ev (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (i : Fin 3) :
    (p1nfObj s h x).u ((p1nfObj s h x).dom.marked i) = p1nfEv hA δ h0 hmono hD s c x.1.2 i := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1nfObj_of_zero s h x ha0]
    rfl
  · rw [p1nfObj_of_ne s h x ha0]
    obtain ⟨m1, m2, m3⟩ := p1NGluObjEta_marked hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c
      h.glu x.2 ha0 (p1ng_small_of p1nf_small ha0
        (saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1)) s (δ 0)
    rcases p1nf_label_cases s i with rfl | rfl | rfl
    · exact m1
    · exact m2
    · exact m3

/-! ## 5. The chart without hypotheses on the density -/

section Uncond

variable {hδ : ∀ m, δ m < 2 * Real.pi}

/-- **The object map on the set `O = p1NOU … r`** of the chart, with the density `p1n_dense`. -/
abbrev p1nfObjU (s : Fin 3) {c : p1Conf3} {r : ℝ}
    (h : P1NFRad hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) c r)
    (x : p1NOU hA δ h0 hmono hG hδ hδ0 hσ hβ r) : StableMap omS2 3 3 (δ 0) :=
  p1nfObj s h x

variable (hA δ h0 hmono hG hδ hδ0) in
include hG hδ hδ0 in
/-- **Every centre has a radius**, with the density `p1n_dense`, for an atlas whose necks start
at `s₀ ≥ 1`. -/
theorem p1nf_exists_rad_uncond (hs0 : ∀ j, 1 ≤ A.s0 j) (c : p1Conf3) :
    ∃ r, P1NFRad hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) c r :=
  p1nf_exists_rad hA δ h0 hmono _ hs0 hδ0 (hδ 0) c

end Uncond

/-- **Witness**: an atlas of the constant map `e₂` with the standard neck charts starting at
`s₀ = 1`, gluing charts and the stabilization point in a disc, for which, with the weights
`nodeWeights` and the density `p1n_dense`, every centre `c` has a radius `r` of the chart:
the object map `p1nfObjU s h` is defined on `p1NOU … r`. -/
theorem p1nf_exists_chart :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      ∀ c : p1Conf3, ∃ r, P1NFRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) c r := by
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  exact ⟨A, hA, hG, hσ, h1, fun c => p1nf_exists_rad_uncond hA _ _ _ hG nodeWeights_spec.1
    nodeWeights_spec.2.2 (fun j => (h1 j).ge) c⟩

end GWMemoir
