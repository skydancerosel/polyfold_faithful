import GWMemoir.P1TripDom
import GWMemoir.P1NFamObj

/-!
# The objects of the charts at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4
(pp. 3–4), Definition 3.1 (stabilizations, p. 63) and §3.1 (Definition 3.9, p. 70: the uniformizer
`(a, η) ↦ (S_a, ⊕_a exp_u(η))`), for the charts of `M̄₀,₃(ℙ¹, 1)` at the stratum `D₁₂₃`.  The
surface, the centre `u_c = M_c ∘ u₀` and the glued maps are those of the ghost-bubble charts of
`GWMemoir.P1NFamObj`; only the marked points change: `p1TripMarked λ κ` (`GWMemoir.P1TripDom`)
in place of the marking of a stratum `D_{ij}`.  The regularity and the areas see only the
surface and the node (`GWMemoir.P1NMark`), so the objects are the ghost-bubble objects
re-marked.

## What is formalized

* `p1toObj0 h d u`: the stable map `(p1TripDom0 λ κ, u)` with five marked points, from
  `P1NReg0 d u` and `P1NArea0 u`; it is `p1NObj4` and `p1NObj0 s` re-marked
  (`p1toObj0_eq_setMarked`, `p1toObj0_eq_setMarked_s`).  `p1toObjSa h a d u`: the stable map
  `(p1TripDomSa a λ κ, u)` from `P1NRegSa`, `P1NAreaSa`; it is `p1NObjSa s` re-marked
  (`p1toObjSa_eq_setMarked`).
* **`p1TripObj h hR x`**: the object of a point `x = (a, η)` of the set `O = p1NO … r` of the
  ghost-bubble chart, for `κ ∈ Λ_λ`, with the radius `hR : P1NFRad c r` of that chart:
  `p1toObj0` at `M_c ∘ exp_{u₀}(η)` for `a = 0`, `p1toObjSa` at `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹`
  for `a ≠ 0`.  The radius does not depend on `(λ, κ)`.  `p1TripObj_of_zero_eq`,
  `p1TripObj_of_ne_eq`: the ghost-bubble objects `p1NZeroObjO`, `p1NGluObjEta` re-marked.
* `P1TripObjRad c r`: the radius `P1NFRad` and the area `0` on the ghost sphere for `‖η‖ < r`;
  **`p1to_exists_rad`**: such an `r` exists for every centre `c`.
* **`p1TripCentre λ κ h c d`**: the object `(p1TripDom0 λ κ, u_c)`; `p1TripObj_centre`: the object
  of `(0, 0)`; **`p1TripCentre_area_ghost`**: the area of `u_c` on the ghost sphere is `0`.
  `p1TripObj_area_ghost`: the area `0` on the ghost sphere over `a = 0`.
* **`p1TripObj_marked_one`**, **`p1TripObj_marked_zero`**: at every point of `O` the object
  takes the value `c₁` at `σ₂` and, when `η(inl e₀) = 0`, the value `c₀` at `σ₁` (over `a ≠ 0`
  the marked points `Ψ_a(σ₁) = e₀`, `Ψ_a(σ₂) = -e₂` lie off the neck).
* **`p1TripObjF h hR x`**: the object with `σ₁, σ₂` forgotten (`p1TripLab`), a stable map with
  three marked points of class `(3, δ₀)`; on `p1TripDom0F` the main sphere carries the nodal
  point only and is stable through its positive area, the ghost through `χ⁻¹(λ), -e₂, e₂`
  (`p1TripObj_forget_stable`); `p1TripCentreF`.
* Witnesses: `p1TripCentre_negOne`, `p1TripCentreF_negOne` (`λ = 1`, `κ = -1`), and
  `p1to_witness`: an atlas with a radius at every centre, the object of `(0, 0)` at `λ = 1`,
  `κ = -1` being `p1TripCentre_negOne c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l κ : ℂ}

/-! ## 1. The objects from the regularity and the area -/

/-- **The object `(p1TripDom0 λ κ, u)` over `a = 0`**, a stable map of class `(3, d)` with five
marked points. -/
def p1toObj0 (h : P1TripLam l κ) (d : ℝ) (u : twoSpheres.S → S2) (hr : P1NReg0 d u)
    (har : P1NArea0 u) : StableMap omS2 5 3 d :=
  p1NObjM d u (p1TripMarked l κ) (p1TripMarked_adm_lam h) hr har

section Zero

variable (h : P1TripLam l κ) (d : ℝ) (u : twoSpheres.S → S2) (hr : P1NReg0 d u)
  (har : P1NArea0 u)

lemma p1toObj0_dom : (p1toObj0 h d u hr har).dom = p1TripDom0 l κ h := rfl

@[simp] lemma p1toObj0_u : (p1toObj0 h d u hr har).u = u := rfl

/-- **The object is `p1NObj4` re-marked by `p1TripMarked λ κ`.** -/
theorem p1toObj0_eq_setMarked :
    p1toObj0 h d u hr har = (p1NObj4 d u hr har).setMarked (p1TripMarked l κ)
      (p1TripMarked_adm_lam h).inj (p1TripMarked_adm_lam h).not_nodal (fun x hx => by
        rcases x with y | y
        · exact har.main y
        · exact absurd hx ((p1TripMarked_adm_lam h).ghost y)) := rfl

/-- **The object is the object `p1NObj0 s` of the stratum `D_{ij}` re-marked.** -/
theorem p1toObj0_eq_setMarked_s (s : Fin 3) :
    p1toObj0 h d u hr har = (p1NObj0 s d u hr har).setMarked (p1TripMarked l κ)
      (p1TripMarked_adm_lam h).inj (p1TripMarked_adm_lam h).not_nodal (fun x hx => by
        rcases x with y | y
        · exact har.main y
        · exact absurd hx ((p1TripMarked_adm_lam h).ghost y)) := rfl

end Zero

/-- **The object `(p1TripDomSa a λ κ, u)` over `a ≠ 0`**, a stable map of class `(3, d)` with
five marked points. -/
def p1toObjSa (h : P1TripLam l κ) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ)
    (u : S2 → S2) (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u) :
    StableMap omS2 5 3 d :=
  p1NObjSaM ha0 ha d u (p1TripMarked l κ) (p1TripMarked_adm_lam h).inj (p1TripMarked_core h)
    (by norm_num) hr har

section Sa

variable (h : P1TripLam l κ) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (d : ℝ) (u : S2 → S2)
  (hr : P1NRegSa a ha0 ha u) (har : P1NAreaSa a ha0 ha u)

lemma p1toObjSa_dom : (p1toObjSa h ha0 ha d u hr har).dom = p1TripDomSa a l κ ha0 ha h := rfl

@[simp] lemma p1toObjSa_u : (p1toObjSa h ha0 ha d u hr har).u = u := rfl

/-- **The object is the object `p1NObjSa s` of the stratum `D_{ij}` re-marked** by
`Ψ_a ∘ p1TripMarked λ κ`. -/
theorem p1toObjSa_eq_setMarked (s : Fin 3) :
    p1toObjSa h ha0 ha d u hr har = (p1NObjSa s a ha0 ha d u hr har).setMarked
      (nodeSaMarkM a (p1TripMarked l κ) (p1TripMarked_core h))
      (nodeSaMarkM_injective ha0 ha (p1TripMarked_adm_lam h).inj)
      (fun _ _ hp => absurd hp (notMem_empty _))
      (fun x hx => absurd hx (p1nmSph_not_unstable _ _ (by norm_num) x)) := rfl

end Sa

/-! ## 2. The object map -/

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- The gluing parameter of a point of `O` has `|a| < 1/2`. -/
lemma p1to_half {r : ℝ} (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : ‖x.1.1‖ < 1 / 2 :=
  saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1

/-- The section part of a point of `O` has norm `< r`. -/
lemma p1to_lt {r : ℝ} (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : ‖x.1.2‖ < r :=
  ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).2.2

open Classical in
/-- **The object of a point `x = (a, η)` of `O` at `D₁₂₃`**, for `κ ∈ Λ_λ`, at the centre `c`
with the radius `r` of the ghost-bubble chart: `(p1TripDom0 λ κ, M_c ∘ exp_{u₀}(η))` for `a = 0`
and `(p1TripDomSa a λ κ, M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹)` for `a ≠ 0`, of class `(3, δ₀)` with
five marked points. -/
def p1TripObj (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : StableMap omS2 5 3 (δ 0) :=
  if ha0 : x.1.1 = 0 then
    p1toObj0 h (δ 0) (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2))
      (hR.zero x.1.2 (p1to_lt x)).1
      (hR.zero x.1.2 (p1to_lt x)).2
  else
    p1toObjSa h ha0 (p1to_half x) (δ 0)
      (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2))
      ((hR.glu x.1.2 (p1to_lt x)).regSa hβ
        p1NLoc_affine c ha0 (p1to_half x) (p1ng_small_of p1nf_small ha0 (p1to_half x)))
      ((hR.glu x.1.2 (p1to_lt x)).areaSa hβ
        p1NLoc_affine c ha0 (p1to_half x) (p1ng_small_of p1nf_small ha0 (p1to_half x)))

variable (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)
  (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

/-- Over `a = 0` the object is `p1toObj0` at `M_c ∘ exp_{u₀}(η)`. -/
theorem p1TripObj_of_zero (ha0 : x.1.1 = 0) :
    p1TripObj h hR x = p1toObj0 h (δ 0) (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2))
      (hR.zero x.1.2 (p1to_lt x)).1
      (hR.zero x.1.2 (p1to_lt x)).2 :=
  dif_pos ha0

/-- Over `a ≠ 0` the object is `p1toObjSa` at `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹`. -/
theorem p1TripObj_of_ne (ha0 : x.1.1 ≠ 0) :
    p1TripObj h hR x =
      p1toObjSa h ha0 (p1to_half x) (δ 0)
        (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2))
        ((hR.glu x.1.2 (p1to_lt x)).regSa hβ
          p1NLoc_affine c ha0 (p1to_half x) (p1ng_small_of p1nf_small ha0 (p1to_half x)))
        ((hR.glu x.1.2 (p1to_lt x)).areaSa hβ
          p1NLoc_affine c ha0 (p1to_half x) (p1ng_small_of p1nf_small ha0 (p1to_half x))) :=
  dif_neg ha0

/-- **Over `a = 0` the object is the ghost-bubble object `p1NZeroObjO s` re-marked.** -/
theorem p1TripObj_of_zero_eq (s : Fin 3) (ha0 : x.1.1 = 0) :
    p1TripObj h hR x = (p1NZeroObjO s hR.zero le_rfl x.2).setMarked (p1TripMarked l κ)
      (p1TripMarked_adm_lam h).inj (p1TripMarked_adm_lam h).not_nodal (fun y hy => by
        rcases y with y | y
        · exact (hR.zero x.1.2
            (p1to_lt x)).2.main y
        · exact absurd hy ((p1TripMarked_adm_lam h).ghost y)) := by
  rw [p1TripObj_of_zero h hR x ha0]
  rfl

/-- **Over `a ≠ 0` the object is the ghost-bubble object `p1NGluObjEta … s` re-marked** by
`Ψ_a ∘ p1TripMarked λ κ`. -/
theorem p1TripObj_of_ne_eq (s : Fin 3) (ha0 : x.1.1 ≠ 0) :
    p1TripObj h hR x = (p1NGluObjEta hA δ h0 hmono hD hG hσ hδ0 hβ p1NLoc_affine c hR.glu x.2
      ha0 (p1ng_small_of p1nf_small ha0
        (p1to_half x)) s (δ 0)).setMarked
      (nodeSaMarkM x.1.1 (p1TripMarked l κ) (p1TripMarked_core h))
      (nodeSaMarkM_injective ha0
        (p1to_half x)
        (p1TripMarked_adm_lam h).inj)
      (fun _ _ hp => absurd hp (notMem_empty _))
      (fun y hy => absurd hy (p1nmSph_not_unstable _ _ (by norm_num) y)) := by
  rw [p1TripObj_of_ne h hR x ha0]
  rfl

/-- The domain and the map over `a = 0`. -/
theorem p1TripObj_zero_dom_u (ha0 : x.1.1 = 0) :
    (p1TripObj h hR x).dom = p1TripDom0 l κ h ∧
      HEq (p1TripObj h hR x).u (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)) := by
  rw [p1TripObj_of_zero h hR x ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain and the map over `a ≠ 0`. -/
theorem p1TripObj_ne_dom_u (ha0 : x.1.1 ≠ 0) :
    (p1TripObj h hR x).dom = p1TripDomSa x.1.1 l κ ha0
        (p1to_half x) h ∧
      HEq (p1TripObj h hR x).u (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) := by
  rw [p1TripObj_of_ne h hR x ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- **The map of the object is the map of the ghost-bubble object** of every stratum `s`. -/
theorem p1TripObj_u_heq (s : Fin 3) : HEq (p1TripObj h hR x).u (p1nfObj s hR x).u := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1TripObj_of_zero h hR x ha0, p1nfObj_of_zero s hR x ha0]
    exact HEq.rfl
  · rw [p1TripObj_of_ne h hR x ha0, p1nfObj_of_ne s hR x ha0]
    exact HEq.rfl

end Obj

/-! ## 3. The radius -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **A radius of the charts at `D₁₂₃` at the centre `c`**: the radius `P1NFRad` of the
ghost-bubble chart, and for `‖η‖ < r` the area of `M_c ∘ exp_{u₀}(η)` on the ghost sphere is `0`.
It does not depend on `(λ, κ)`. -/
structure P1TripObjRad (c : p1Conf3) (r : ℝ) : Prop where
  rad : P1NFRad hA δ h0 hmono hD c r
  ghost : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∀ y : S2,
    twoSpheres.area omS2 (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x)) (Sum.inr y) = 0

variable {hA δ h0 hmono hD} in
lemma P1TripObjRad.pos {c : p1Conf3} {r : ℝ} (h : P1TripObjRad hA δ h0 hmono hD c r) : 0 < r :=
  h.rad.pos

variable {hA δ h0 hmono hD} in
lemma P1TripObjRad.mono {c : p1Conf3} {r r' : ℝ} (h : P1TripObjRad hA δ h0 hmono hD c r)
    (hr' : 0 < r') (hle : r' ≤ r) : P1TripObjRad hA δ h0 hmono hD c r' :=
  ⟨h.rad.mono hr' hle, fun x hx => h.ghost x (hx.trans_le hle)⟩

/-- **Every centre has a radius**, for an atlas whose necks start at `s₀ ≥ 1` and
`0 < δ₀ < 2π`; one radius serves every `(λ, κ)`. -/
theorem p1to_exists_rad (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (c : p1Conf3) : ∃ r, P1TripObjRad hA δ h0 hmono hD c r := by
  obtain ⟨r₁, h1⟩ := p1nf_exists_rad hA δ h0 hmono hD hs0 hδ0 hδ c
  obtain ⟨r₂, hr₂, h2⟩ := p1nz_exists_area0_sec hA δ h0 hmono p1NLoc c hδ0 hδ
  refine ⟨min r₁ r₂, h1.mono (lt_min h1.pos hr₂) (min_le_left _ _), fun x hx y => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact (h2 _ x.1 hc hrep (hx.trans_le (min_le_right _ _))).2 y

end Rad

/-! ## 4. The centre -/

variable (l κ) in
/-- **The centre at `D₁₂₃`**: the object `(p1TripDom0 λ κ, u_c)`, `d < 2π`. -/
def p1TripCentre (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    StableMap omS2 5 3 d :=
  p1toObj0 h d (p1NCentreU c) (p1NReg0_centre c hd) (p1NArea0_centre c)

lemma p1TripCentre_dom (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    (p1TripCentre l κ h c hd).dom = p1TripDom0 l κ h := rfl

@[simp] lemma p1TripCentre_u (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    (p1TripCentre l κ h c hd).u = p1NCentreU c := rfl

/-- At `λ = 1` the centre is the five-point object of `p1nmFive (χ⁻¹ κ)`. -/
theorem p1TripCentre_one (h : P1TripLam 1 κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi)
    (hz : P1NMarkAdm (p1nmFive (nodeU_chart.symm κ))) :
    p1TripCentre 1 κ h c hd =
      p1NObjM d (p1NCentreU c) (p1nmFive (nodeU_chart.symm κ)) hz (p1NReg0_centre c hd)
        (p1NArea0_centre c) := by
  unfold p1TripCentre p1toObj0
  have e := p1TripMarked_one κ
  revert hz
  rw [← e]
  intro hz
  rfl

/-- An object over `a = 0` whose map is the centre `u_c` is the centre. -/
lemma p1to_obj0_eq_centre (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi)
    {u : twoSpheres.S → S2} (hu : u = p1NCentreU c) (hr : P1NReg0 d u) (har : P1NArea0 u) :
    p1toObj0 h d u hr har = p1TripCentre l κ h c hd := by
  subst hu
  rfl

/-- **The object of the centre `(0, 0)` of `O` is the centre at `D₁₂₃`.** -/
theorem p1TripObj_centre {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {hA : IsStdNeck A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {hD : P1NDense hA δ h0 hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0}
    {β : ℝ → ℝ} {hβ : IsCutoff β} (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c r) (hd : δ 0 < 2 * Real.pi) :
    p1TripObj (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) h hR
        (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos) = p1TripCentre l κ h c hd := by
  rw [p1TripObj_of_zero h hR _ rfl]
  exact p1to_obj0_eq_centre h c hd (p1NMap0_eta p1NLoc hA δ h0 hmono hD c 0).2.2 _ _

/-- **The area of the centre on the ghost sphere is `0`.** -/
theorem p1TripCentre_area_ghost (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ}
    (hd : d < 2 * Real.pi) (y : S2) :
    (p1TripCentre l κ h c hd).dom.area omS2 (p1TripCentre l κ h c hd).u (Sum.inr y) = 0 := by
  obtain ⟨A, hA, -, -, -, -, -⟩ := p1n_exists_atlas
  obtain ⟨hw0, hwm, hw⟩ := nodeWeights_spec
  obtain ⟨r, hr, h1⟩ := p1nz_exists_area0_sec hA nodeWeights hw0.le hwm p1NLoc c hw0 (hw 0)
  have e := (h1 0 0 (isContSection_zero (X := twoSpheres) (u := p1NFold)) isRep_zero
    (by rw [norm_zero]; exact hr)).2 y
  rw [p1NMap0_zero] at e
  exact e

/-- **The object of `x` has area `0` on the ghost sphere** over `a = 0`, for the radius
`P1TripObjRad`. -/
theorem p1TripObj_area_ghost {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {hA : IsStdNeck A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {hD : P1NDense hA δ h0 hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0}
    {β : ℝ → ℝ} {hβ : IsCutoff β} (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1TripObjRad hA δ h0 hmono hD c r) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (ha0 : x.1.1 = 0) (y : S2) :
    twoSpheres.area omS2 (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)) (Sum.inr y) = 0 ∧
      (p1TripObj h hR.rad x).dom = p1TripDom0 l κ h :=
  ⟨hR.ghost x.1.2 (p1to_lt x) y,
    (p1TripObj_zero_dom_u h hR.rad x ha0).1⟩

/-! ## 5. The values at the stabilization points -/

section Sigma

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- Over `a = 0`, at `σ₂ = inl e₁`: `M_c(exp_{u₀}(η)(inl e₁)) = c₁`. -/
theorem p1TripObj0_sigma_one (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (p1TripMarked l κ 1) = p1Pt c 1 :=
  (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x).1

/-- Over `a = 0`, at `σ₁ = inl e₀`: `M_c(exp_{u₀}(η)(inl e₀)) = c₀` when `η(inl e₀) = 0`. -/
theorem p1TripObj0_sigma_zero (c : p1Conf3) {η : Section E2 twoSpheres}
    (hη : η (Sum.inl (pt 0)) = 0) : p1NMap0 p1NLoc c η (p1TripMarked l κ 0) = p1Pt c 0 := by
  change p1NMap0 p1NLoc c η (Sum.inl (pt 0)) = _
  rw [p1NMap0_of_zero p1NLoc c hη, p1Mob_eval]

/-- Over `a ≠ 0`, at the marked point `Ψ_a(σ₁) = e₀`: `c₀` when `η(inl e₀) = 0`. -/
theorem p1TripObjSa_sigma_zero (h : P1TripLam l κ) (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {η : Section E2 twoSpheres}
    (hη : η (Sum.inl (pt 0)) = 0) :
    p1NMapSa p1NLoc c β a η ((p1TripDomSa a l κ ha0 ha h).marked 0) = p1Pt c 0 := by
  rw [p1TripDomSa_marked_zero ha0 ha h, p1NMapSa_main hβ c ha0 ha η]
  exact p1TripObj0_sigma_zero (l := l) (κ := κ) c hη

/-- Over `a ≠ 0`, at the marked point `Ψ_a(σ₂) = -e₂`: `M_c(exp_{u₀}(η)(inl e₁))`. -/
theorem p1to_mapSa_neg_pt2 (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (η : Section E2 twoSpheres) :
    p1NMapSa p1NLoc c β a η (-pt 2) = p1NMap0 p1NLoc c η (Sum.inl (pt 1)) := by
  have h1 : nodeSa_mob (nodeSa_c a) (pt 1) = -pt 2 := nodeSa_Psi_marked ha0 ha 1
  change p1Mob c (p1NGl β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) (-pt 2))) = _
  rw [p1ng_mobInv_eq ha0 ha h1, p1NGl_of_far hβ a _ (Or.inr ?_)]
  · rfl
  rw [p1ng_norm_phi (pt_ne_neg 1), nodeU_chart_pt1, Complex.norm_I, mul_one]
  have hR := Neck.two_le_glLength ha0 ha
  have h : Real.exp (-Real.pi * glLength a) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])).trans_eq Real.exp_zero
  linarith

variable {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)
  (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

/-- **The object at `σ₂`**: the value `c₁`, for every point `x` of `O`. -/
theorem p1TripObj_marked_one :
    (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked 1) = p1Pt c 1 := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1TripObj_of_zero h hR x ha0]
    exact p1TripObj0_sigma_one (l := l) (κ := κ) c x.1.2
  · rw [p1TripObj_of_ne h hR x ha0]
    change p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)
      ((p1TripDomSa x.1.1 l κ ha0 (p1to_half x) h).marked 1) = _
    rw [p1TripDomSa_marked_one ha0 (p1to_half x) h, p1to_mapSa_neg_pt2 c hβ ha0 (p1to_half x)]
    exact (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x.1.2).1

/-- **The object at `σ₁`**: the value `c₀`, for every point `x = (a, η)` of `O` with
`η(inl e₀) = 0`. -/
theorem p1TripObj_marked_zero (hη : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0) :
    (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked 0) = p1Pt c 0 := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1TripObj_of_zero h hR x ha0]
    exact p1TripObj0_sigma_zero (l := l) (κ := κ) c hη
  · rw [p1TripObj_of_ne h hR x ha0]
    exact p1TripObjSa_sigma_zero h c hβ ha0 (p1to_half x) hη

end Sigma

/-! ## 6. Forgetting the stabilization points -/

/-- **The ghost sphere of the forgetful nodal domain is stable**: it carries `χ⁻¹(λ)`, `-e₂`
and the nodal point `e₂`. -/
theorem p1to_dom0F_ghost (h : P1TripLam l κ) (y : S2) :
    ¬ (p1TripDom0F l κ h).IsUnstableComponent (Sum.inr y) := by
  have hl := p1tco_lam_ne_zero h
  exact twoSpheres.setMarked_not_unstable_of_three (p1TripMarked l κ ∘ p1TripLab)
    ((p1TripMarked_adm_lam h).inj.comp p1TripLab.injective)
    (fun i => (p1TripMarked_adm_lam h).not_nodal (p1TripLab i)) (Sum.inr y)
    (Sum.inr (nodeU_chart.symm l)) (Sum.inr (-pt 2)) (Sum.inr (pt 2))
    (fun e => p1td_chi_symm_ne_neg l (Sum.inr_injective e))
    (fun e => p1td_chi_symm_ne_pt2 hl (Sum.inr_injective e))
    (fun e => p1nm_neg_pt2_ne 2 (Sum.inr_injective e))
    ⟨Or.inl ⟨0, rfl⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inl ⟨1, rfl⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩, inr_mem_connectedComponent y _⟩

/-- The forgetful glued domain is stable: a sphere with three marked points. -/
theorem p1to_domSaF_stable (h : P1TripLam l κ) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (y : S2) : ¬ (p1TripDomSaF a l κ ha0 ha h).IsUnstableComponent y :=
  p1nmSph_not_unstable (nodeSaMarkM a (p1TripMarked l κ) (p1TripMarked_core h) ∘ p1TripLab)
    ((nodeSaMarkM_injective ha0 ha (p1TripMarked_adm_lam h).inj).comp p1TripLab.injective)
    le_rfl y

section Forget

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)
  (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

/-- **The components unstable after forgetting `σ₁, σ₂` carry positive area**: over `a = 0`
only the main sphere is unstable, and its area is positive; over `a ≠ 0` no component is
unstable. -/
theorem p1TripObj_forget_stable :
    ∀ y, ((p1TripObj h hR x).dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < (p1TripObj h hR x).dom.area omS2 (p1TripObj h hR x).u y := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1TripObj_of_zero h hR x ha0]
    rintro (y | y) hy
    · exact (hR.zero x.1.2 (p1to_lt x)).2.main y
    · exact absurd hy (p1to_dom0F_ghost h y)
  · rw [p1TripObj_of_ne h hR x ha0]
    intro y hy
    exact absurd hy (p1to_domSaF_stable h ha0 (p1to_half x) y)

/-- **The object with the stabilization points forgotten**: a stable map of class `(3, δ₀)`
with the three marked points `χ⁻¹(λ), -e₂, χ⁻¹(λκ)` (read through `Ψ_a` for `a ≠ 0`), an
object of `M̄₀,₃(ℙ¹)`. -/
def p1TripObjF : StableMap omS2 3 3 (δ 0) :=
  (p1TripObj h hR x).forgetMarked p1TripLab (p1TripObj_forget_stable h hR x)

lemma p1TripObjF_u : (p1TripObjF h hR x).u = (p1TripObj h hR x).u := rfl

/-- The domain over `a = 0` is `p1TripDom0F`. -/
theorem p1TripObjF_dom_zero (ha0 : x.1.1 = 0) : (p1TripObjF h hR x).dom = p1TripDom0F l κ h := by
  change (p1TripObj h hR x).dom.forgetMarked p1TripLab = _
  rw [p1TripObj_of_zero h hR x ha0]
  rfl

/-- The domain over `a ≠ 0` is `p1TripDomSaF`. -/
theorem p1TripObjF_dom_ne (ha0 : x.1.1 ≠ 0) :
    (p1TripObjF h hR x).dom = p1TripDomSaF x.1.1 l κ ha0
      (p1to_half x) h := by
  change (p1TripObj h hR x).dom.forgetMarked p1TripLab = _
  rw [p1TripObj_of_ne h hR x ha0]
  rfl

include hR in
/-- **The main sphere of the forgetful object over `a = 0` carries the nodal point only, and
positive area.** -/
theorem p1TripObjF_main (y : S2) :
    (p1TripDom0F l κ h).special ∩ connectedComponent (Sum.inl y : S22) =
        {(Sum.inl (pt 2) : S22)} ∧
      0 < twoSpheres.area omS2 (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2)) (Sum.inl y) :=
  ⟨p1TripDom0F_special_inl h y,
    (hR.zero x.1.2 (p1to_lt x)).2.main y⟩

end Forget

/-- **The forgetful centre**: `(p1TripDom0F λ κ, u_c)`, a stable map with three marked points
whose main sphere is stable through its positive area. -/
def p1TripCentreF (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    StableMap omS2 3 3 d :=
  (p1TripCentre l κ h c hd).forgetMarked p1TripLab fun y hy => by
    rcases y with y | y
    · exact p1NCentre_area_pos c y
    · exact absurd hy (p1to_dom0F_ghost h y)

lemma p1TripCentreF_dom (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    (p1TripCentreF h c hd).dom = p1TripDom0F l κ h := rfl

/-! ## 7. Witnesses -/

/-- The centre at `λ = 1`, `κ = -1`. -/
def p1TripCentre_negOne (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) : StableMap omS2 5 3 d :=
  p1TripCentre 1 (-1) p1tco_lam_one_neg_one c hd

/-- The forgetful centre at `λ = 1`, `κ = -1`, an object of `M̄₀,₃(ℙ¹)`. -/
def p1TripCentreF_negOne (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) : StableMap omS2 3 3 d :=
  p1TripCentreF p1tco_lam_one_neg_one c hd

/-- **Witness**: for an atlas of `twoSpheres` with the standard neck charts starting at
`s₀ = 1`, the weights `nodeWeights` and the density `p1n_dense`, every centre has a radius
`P1TripObjRad`, and the object at `λ = 1`, `κ = -1` of the centre `(0, 0)` of `O` is
`p1TripCentre_negOne c`. -/
theorem p1to_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hσ : P1NSigDisc A),
      ∀ (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ r,
        ∃ hR : P1TripObjRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) c r,
        p1TripObj (hG := hG) (hσ := hσ) (hδ0 := nodeWeights_spec.1) (hβ := hβ)
            p1tco_lam_one_neg_one hR.rad
            (p1NO0 hA _ _ _ _ hG hσ nodeWeights_spec.1 hβ hR.pos) =
          p1TripCentre_negOne c (nodeWeights_spec.2.2 0) := by
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  refine ⟨A, hA, hG, hσ, fun c β hβ => ?_⟩
  obtain ⟨r, hR⟩ := p1to_exists_rad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) (fun j => (h1 j).ge)
    nodeWeights_spec.1 (nodeWeights_spec.2.2 0) c
  exact ⟨r, hR, p1TripObj_centre p1tco_lam_one_neg_one hR.rad _⟩

end GWMemoir
