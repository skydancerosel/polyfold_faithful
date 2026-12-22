import GWMemoir.P1TCa1
import GWMemoir.P1MXa6

/-!
# The neck part of a transition with a general Möbius map of the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17, for the transitions between a chart at `D₁₂₃` and a corner chart.

The statements of `GWMemoir.P1TTa3` and `GWMemoir.P1MXa5` for the neck data `p1tc1Hyp`: over
`a′ = 0` the ghost map `C` keeps the node `e₂` and is given on the neck by the ghost-side neck map
`N₋` read through `z ↦ −z`, that is by the main-side neck map of the exchanged coefficients.

## Main results

* `p1tc1_cg_eq`, `p1tc1_dom_neck`, `p1tc1_dom_neck_Y`: the two domain maps on the neck;
* `p1tc1_comp_zero_Y`: composition with `N₋` over `a′ = 0`;
* `p1tc1_zero_vals_X`, **`p1tc1_zero_vals_Y`**: the solution of the equations over `a′ = 0`;
* **`p1tc1_pre_zero`**: the relations over `a′ = 0`;
* **`p1tc1_pre_rel`**: the relation of the glued maps for `a, a′ ≠ 0`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The neck maps over `a′ = 0` -/

section Strip

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- The ghost-side domain map is the main-side one of the exchanged coefficients. -/
lemma p1tc1_cg_eq (k1 k2 dm : ℂ × W → ℂ) :
    p1ttCg k1 k2 dm = p1ttCf k2 k1 (fun q => -dm q) := by
  funext κ
  simp only [p1ttCg, p1ttCf]
  congr 2
  ring

/-- **Over `a′ = 0` the ghost map keeps the node.** -/
lemma p1tc1_cg_zero_pt2 {k1 k2 dm : ℂ × W → ℂ} {κ : ℂ × W} (ha : κ.1 = 0) {y : S2}
    (hy : p1Mob (p1ttCg k1 k2 dm κ) y = pt 2) : y = pt 2 := by
  rw [p1tc1_cg_eq] at hy
  exact p1tt_cf_zero_pt2 ha hy

/-- The shifted neck map moves the half cylinder `s > 0` to the right. -/
lemma p1tc1_re_zero (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {y : ℝ × ℝ} (hy : 0 < y.1) :
    y.1 ≤ (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 := by
  obtain ⟨b', k1', k2', dp', dm', H', -, e, -⟩ := H.conv hp
  rw [← e]
  exact p1ng1_re_zero H' hp ha hy

/-- **Composition with the shifted neck map over `a′ = 0`**, on `s > 0`. -/
theorem p1tc1_comp_zero (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {U Ψ : ℝ × ℝ → ℝ} (hU : U =ᵐ[cyl] Ψ) :
    ∀ᵐ x ∂cyl, 0 < x.1 →
      U (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) =
        Ψ (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) := by
  obtain ⟨b', k1', k2', dp', dm', H', -, e, -⟩ := H.conv hp
  rw [← e]
  exact p1ng1_comp_zero H' hp ha hU

/-- **The ghost-side neck map in cylinder coordinates**, through the exchanged main side. -/
lemma p1tc1_cylMap_Nm_re {p : ℂ × W} (y : ℝ × ℝ) :
    ∃ m : ℤ, (tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) y).1 =
        -(p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (-y.1, -y.2)).1 ∧
      (tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) y).2 =
        -(p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (-y.1, -y.2)).2 + m := by
  have e : p1ncLfNm k1 k2 dm p ((y.1 : ℂ) + y.2 * Complex.I - h) =
      -p1ncLfNp k2 k1 (fun q => -dm q) p (((-y.1 : ℝ) : ℂ) + ((-y.2 : ℝ) : ℂ) * Complex.I + h) := by
    simp only [p1ncLfNm]
    congr 2
    push_cast; ring
  obtain ⟨m, hm⟩ := rot_int 0 (p1ncLfNm k1 k2 dm p ((y.1 : ℂ) + y.2 * Complex.I - h)).im
  refine ⟨m, ?_, ?_⟩
  · change (p1ncLfNm k1 k2 dm p ((y.1 : ℂ) + y.2 * Complex.I - h)).re = _
    rw [e]; rfl
  · change rot 0 _ = _
    rw [hm, sub_zero, e]; rfl

lemma p1tc1_Np_add_int (k1 k2 dp : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) (k : ℤ) :
    p1ncLfNp k1 k2 dp p (w + k * Complex.I) = p1ncLfNp k1 k2 dp p w + k * Complex.I := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show w + ((n + 1 : ℤ) : ℂ) * Complex.I = (w + (n : ℤ) * Complex.I) + Complex.I by
      push_cast; ring, p1nc_lf_Np_per, ih]
    push_cast; ring
  | pred n ih =>
    rw [show w + ((-n - 1 : ℤ) : ℂ) * Complex.I = (w + (-n : ℤ) * Complex.I) - Complex.I by
      push_cast; ring, p1nc_lf_Np_sub_I, ih]
    push_cast; ring

/-- The same through the reflection of the cylinder. -/
lemma p1tc1_cylMap_Nm {p : ℂ × W} (y : ℝ × ℝ) :
    tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) y =
      rfT 0 0 (tr257_cylMap (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (rfT 0 0 y)) := by
  obtain ⟨m, hm⟩ := rot_int y.2 0
  have e : p1ncLfNm k1 k2 dm p ((y.1 : ℂ) + y.2 * Complex.I - h) =
      -(p1ncLfNp k2 k1 (fun q => -dm q) p (((0 - y.1 : ℝ) : ℂ) + ((rot y.2 0 : ℝ) : ℂ) * Complex.I
        + h) - m * Complex.I) := by
    rw [hm, show ((0 - y.1 : ℝ) : ℂ) + ((0 - y.2 + m : ℝ) : ℂ) * Complex.I + h =
      -((y.1 : ℂ) + y.2 * Complex.I - h) + m * Complex.I by push_cast; ring, p1tc1_Np_add_int]
    simp only [p1ncLfNm]
    ring
  refine Prod.ext ?_ ?_
  · change (p1ncLfNm k1 k2 dm p ((y.1 : ℂ) + y.2 * Complex.I - h)).re = 0 - (_ : ℂ).re
    rw [e]
    simp [rfT]
  · change rot 0 (p1ncLfNm k1 k2 dm p ((y.1 : ℂ) + y.2 * Complex.I - h)).im = rot (rot 0 _) 0
    rw [e]
    set w := p1ncLfNp k2 k1 (fun q => -dm q) p (((0 - y.1 : ℝ) : ℂ) +
      ((rot y.2 0 : ℝ) : ℂ) * Complex.I + h) with hw
    have h1 : (-(w - m * Complex.I)).im = -w.im + m := by simp; ring
    have h2 : rot (rot 0 w.im) 0 = rot 0 (-(w - m * Complex.I)).im := by
      obtain ⟨k, hk⟩ := rot_int 0 w.im
      have hmem : ∀ j : ℤ, ((j : ℝ) : UnitAddCircle) = 0 := fun j => by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨j, by simp⟩
      simp only [rot]
      congr 2
      change ((0 : ℝ) : UnitAddCircle) - ((rot 0 w.im : ℝ) : UnitAddCircle) = _
      rw [h1, hk]
      simp only [AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_neg, AddCircle.coe_zero, hmem]
      abel
    exact h2.symm

/-- **Composition with the shifted ghost-side neck map over `a′ = 0`**, on `s < 0`. -/
theorem p1tc1_comp_zero_Y (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {U Ψ : ℝ × ℝ → ℝ} (hU : U =ᵐ[cyl] Ψ) :
    ∀ᵐ x ∂cyl, x.1 < 0 →
      U (tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) x) =
        Ψ (tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) x) := by
  have hq := (measurePreserving_rfT 0 0).quasiMeasurePreserving
  have h1 := p1tc1_comp_zero H.symm hp ha (U := U ∘ rfT 0 0) (Ψ := Ψ ∘ rfT 0 0) (hq.ae_eq_comp hU)
  filter_upwards [hq.ae h1] with x hx hx0
  rw [p1tc1_cylMap_Nm]
  exact hx (by change 0 < 0 - x.1; linarith)

/-- The parameters of the domain satisfy `1 − κ₁κ₂c(a′) ≠ 0`. -/
lemma p1tc1_mem_La (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W} (hp : p ∈ tr257_dom ε V) :
    p ∈ p1ttLa k1 k2 := by
  by_cases ha : p.1 = 0
  · exact p1ttLa_zero ha
  obtain ⟨b', k1', k2', dp', dm', H', -, -, e2, -, e4⟩ := H.conv hp
  have hlen := p1tt_len_gt H.h_pos.le ha (hp.1.le.trans H.ε_le)
  have hh := H.h_pos
  have := p1nc_lf_det_ne H' hp (z := ((h + 1 : ℝ) : ℂ))
    ⟨by rw [Complex.ofReal_re]; linarith, Or.inr (by rw [Complex.ofReal_re]; linarith)⟩
  rw [(e4 ha).1, e2] at this
  exact this

/-- **The domain map of the main sphere is the inverse neck map on the neck**: for `p` in the
domain and `0 < s` (`s < R(α_h(a′))` if `a′ ≠ 0`), `D_p(y(s + h, t)) = y(N₊(p, s + it + h))`. -/
theorem p1tc1_dom_neck (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {s : ℝ} (hs : 0 < s)
    (hsR : p.1 = 0 ∨ s < glLength (h257_α h p.1)) (t : ℝ) :
    p1Mob (p1ttCf k1 k2 dp p) (p1ng1Pt (s + h) t) =
      p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2 := by
  set w : ℂ := (s : ℂ) + t * Complex.I + h with hw
  have eL : p1ng1Pt (s + h) t = nodeU_chart.symm (p1ncLfEp w) := by
    rw [p1ng1Pt, p1nez_ep_eq]
    congr 2
    rw [hw]; push_cast; ring
  have eR : p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
      (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2 =
        nodeU_chart.symm (p1ncLfEp (p1ncLfNp k1 k2 dp p w)) := by
    rw [p1ng1Pt, p1nez_ep_eq]
    congr 2
    exact Complex.re_add_im _
  rw [eL, eR]
  obtain ⟨b', k1', k2', dp', dm', H', -, -, e2, -, e4⟩ := H.conv hp
  have hst : w ∈ h257_stripP h p.1 := by
    by_cases ha : p.1 = 0
    · exact p1ng1_strip_zero (x := (s, t)) ha hs
    · exact p1ney_mem_strip (x := (s, t)) H' hp ha ⟨hs, hsR.resolve_left ha⟩
  obtain ⟨s2, s1⟩ := p1nc_lf_Np_small H' hp hst
  rw [e2] at s2
  have s1' : ‖k1 p * p1ncLfXv p.1 w‖ ≤ 1 / 8 := by
    by_cases ha : p.1 = 0
    · rw [ha, p1nc_lf_Xv_zero, mul_zero, norm_zero]; norm_num
    · rwa [(e4 ha).1] at s1
  exact p1tt_cf_Np (p1tc1_mem_La H hp) (by linarith) (by linarith)

/-- **The domain map of the ghost sphere on the neck over `a′ = 0`.** -/
theorem p1tc1_dom_neck_Y (H : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    p1Mob (p1ttCg k1 k2 dm p) (p1ng1Pt (s + h) t) =
      p1ng1Pt (p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (s, t)).2 := by
  rw [p1tc1_cg_eq]
  exact p1tc1_dom_neck H.symm hp hs (Or.inl ha) t

end Strip

/-! ## 2. The solution over `a′ = 0` -/

section Vals

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {L : LocalAddition E2 S2} {d : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable (Hy : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W} (hp : p ∈ tr257_dom ε V)
  (ha : p.1 = 0) {η : Section E2 twoSpheres} {x : (blocks A δ h0 hmono) 0}
  (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x)
  (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1) (hL : P1NAffine L 1)
  {ζ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d η ζ) (hm : IsMatchingSection twoSpheres η)
  (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
  {S : ℝ} (hS1 : 1 ≤ S) (b₀ : (p1ndtD2 δ h0 hmono) 0)
  (hB : ∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
    p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
  (k : Fin 2) {ηo : (scPair δ h0 hmono) 0}
  (hS : tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
    (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h))
    (tr257_cylMap fun z => p1ncLfNm k1 k2 dm p (z - h))
    (p1nexQk δ h0 hmono k 0
      (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x + b₀))) ηo)

include Hy hp ha hS in
/-- The equations over `a′ = 0`, with the sidewise target change written out. -/
lemma p1tc1_zero_eqs {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    (∀ᵐ y ∂cyl, 0 < y.1 → ηo.1 + (vl u) y = p1nexG Ge (fun j =>
      p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j)
          (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) y)) k) ∧
    ∀ᵐ y ∂cyl, y.1 < 0 → ηo.1 + (vl v) y = p1nexG Ge (fun j =>
      p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtVv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j)
          (tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) y)) k := by
  have hp' : p = (0, p.2) := Prod.ext ha rfl
  have hb0 : b p = 0 := by rw [hp']; exact Hy.b_zero _ hp.2
  have hα : h257_α h p.1 = 0 := by rw [ha, h257_α_zero]
  set ξ := p1nexNB δ h0 hmono 0 x + b₀ with hξ
  rw [hα, hb0, p1ndt_Xi_zero, p1nex_Qk_eq] at hS
  have hC : p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k =
      p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k := by
    have := congrFun (p1ndt_Xi_Cv hG hβ δ h0 hmono hW 0 ξ) k
    rwa [p1ndt_Xi_zero] at this
  unfold tr257_Solves at hS
  rw [dif_pos rfl] at hS
  obtain ⟨e1, e2⟩ := hS _ u _ v rfl hu rfl hv
  constructor
  · filter_upwards [e1, p1tc1_comp_zero Hy hp ha (p1ndt_val_SU hG δ h0 hmono ξ k)] with y f1 f2 hy
    refine (f1 hy).trans ?_
    change p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k + _ = _
    rw [hC]
    refine (congrArg (fun r => p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k + r) (f2 hy)).trans ?_
    exact add_sub_cancel _ _
  · filter_upwards [e2, p1tc1_comp_zero_Y Hy hp ha (p1ndt_val_SV hG δ h0 hmono ξ k)]
      with y f1 f2 hy
    refine (f1 hy).trans ?_
    change p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k + _ = _
    rw [hC]
    refine (congrArg (fun r => p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k + r) (f2 hy)).trans ?_
    exact add_sub_cancel _ _

include Hy hp ha hr hs0X hL hN hζ hO hS1 hB hS in
/-- **The main side of the solution over `a′ = 0`** is the reading of `g ∘ exp(η) ∘ D`. -/
theorem p1tc1_zero_vals_X
    (hOX : ∀ s, S ≤ s → ∀ t, φp (p1NPre L η (Sum.inl (p1ng1Pt s t))) ∈ O) {D : S2 → S2}
    (hDN : ∀ s, 1 ≤ s → ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    ∀ᵐ y ∂cyl, S ≤ y.1 → ηo.1 + (vl u) y =
      crd (p1nexCast k) (φp (g (p1NPre L η (Sum.inl (D (p1ng1Pt (y.1 + h) y.2)))))) := by
  obtain ⟨e1, -⟩ := p1tc1_zero_eqs hG hβ δ h0 hmono hW Hy hp ha b₀ k hS hu hv
  have hc := fun j => p1tc1_comp_zero Hy hp ha
    (U := fun y => p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
      H.val (p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j) y)
    (p1ng1_sides δ h0 hmono hA hr b₀ hB j).1
  filter_upwards [e1, ae_all_iff.2 hc] with y f1 f2 hy
  have hy0 : 0 < y.1 := by linarith
  set F : ℂ → ℂ := fun z => p1ncLfNp k1 k2 dp p (z + h) with hF
  have hreS : S ≤ (p1neyRe F y).1 := hy.trans (p1tc1_re_zero Hy hp ha hy0)
  have hre : 1 ≤ (p1neyRe F y).1 := hS1.trans hreS
  obtain ⟨r1, r2, r3⟩ := p1ng1_read_X hA hs0X hL hN hζ hre (p1neyRe F y).2
  rw [f1 hy0, hDN y.1 (hS1.trans hy) y.2]
  refine p1ng1_Gm_at hO r1 (hOX _ hreS _) (fun j => ?_) k
  refine (f2 j hy0).trans ?_
  rw [← r3 (p1nexCast j), p1ney_cylMap_eq]
  have hper := p1nez_bar_per (g := fun y => neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η +
        neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η y +
          Real.smoothTransition y.1 * p1nf2Bg (p1nexCast j) y) (fun s t => by
      have e1 := neckRep_add_one (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η s t
      have e2 : p1nf2Bg (p1nexCast j) (s, t + 1) = p1nf2Bg (p1nexCast j) (s, t) := by
        simp only [p1nf2Bg, expPolar_add_one]
      simp only [e1, e2]) (p1neyRe F) y
  refine hper.trans ?_
  simp only [Real.smoothTransition.one_of_one_le hre, one_mul]

include Hy hp ha hr hs0Y hL hN hm hζ hO hS1 hB hS in
/-- **The ghost side of the solution over `a′ = 0`** is the reading of `g ∘ exp(η) ∘ C`, `C` the
ghost map, given on the neck by the ghost-side neck map read through `z ↦ −z`. -/
theorem p1tc1_zero_vals_Y
    (hOY : ∀ s, S ≤ s → ∀ t, φp (p1NPre L η (Sum.inr (p1ng1Pt s t))) ∈ O)
    {C : S2 → S2} (hCN : ∀ s, 1 ≤ s → ∀ t, C (p1ng1Pt (s + h) t) =
      p1ng1Pt (p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (s, t)).2)
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    ∀ᵐ y ∂cyl, y.1 ≤ -S → ηo.1 + (vl v) y =
      crd (p1nexCast k) (φp (g (p1NPre L η (Sum.inr (C (p1ng1Pt (h - y.1) (-y.2))))))) := by
  obtain ⟨-, e1⟩ := p1tc1_zero_eqs hG hβ δ h0 hmono hW Hy hp ha b₀ k hS hu hv
  have hc := fun j => p1tc1_comp_zero_Y Hy hp ha (p1ng1_sides δ h0 hmono hA hr b₀ hB j).2
  filter_upwards [e1, ae_all_iff.2 hc] with y f1 f2 hy
  have hy0 : y.1 < 0 := by linarith
  set F : ℂ → ℂ := fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h) with hF
  set z := tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) y with hz
  obtain ⟨m, hz1, hz2⟩ := p1tc1_cylMap_Nm_re (k1 := k1) (k2 := k2) (dm := dm) (p := p) (h := h) y
  rw [← hz] at hz1 hz2
  have hs1 : S ≤ -z.1 := by
    rw [hz1, neg_neg]
    exact (by linarith : S ≤ -y.1).trans
      (p1tc1_re_zero Hy.symm hp ha (y := (-y.1, -y.2)) (by simp only; linarith))
  obtain ⟨r1, r2, r3⟩ := p1ng1_read_Y hA hs0Y hL hN hζ (s := -z.1) (hS1.trans hs1) (-z.2)
  have hpt : C (p1ng1Pt (h - y.1) (-y.2)) = p1ng1Pt (-z.1) (-z.2) := by
    rw [show h - y.1 = -y.1 + h by ring, hCN _ (by linarith) _, hz1, hz2, neg_neg, p1ng1Pt,
      p1ng1Pt, ← hF, neg_add, neg_neg, show -(m : ℝ) = ((-m : ℤ) : ℝ) by push_cast; ring,
      expPolar_add_int]
  rw [f1 hy0, hpt]
  refine p1ng1_Gm_at hO r1 (hOY _ hs1 _) (fun j => ?_) k
  refine (f2 j hy0).trans ?_
  rw [← r3 (p1nexCast j), p1nez_const_Y hA hm]

end Vals

/-! ## 3. The relations -/

section Zero

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono)
variable {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {d : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The local relation over `a′ = 0`** for general neck coefficients, with a ghost map `C` that is
the ghost-side neck map on the neck. -/
theorem p1tc1_pre_zero (Hy : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hs0X' : B.s0 (glNodeX B) = 1) (hs0Y' : B.s0 (glNodeY B) = 1)
    {b₀ : (p1ndtD2 δ h0 hmono) 0}
    (hBg : ∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (hb₀ : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b₀).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b₀).2.2 = 0 ∧ ∃ wb : H (3 + 0) (hdm 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b₀).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {T : (p1NEuSc hB δ h0 hmono hDB) 0}
    {n : Fin p1mcN → (scPair δ h0 hmono) 0}
    (hS : ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h))
      (tr257_cylMap fun z => p1ncLfNm k1 k2 dm p (z - h))
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x.1 + b₀))) (n (p1nexCast k)))
    (hgc : Continuous g) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source) {S σ : ℝ} (hS1 : 1 ≤ S)
    (hOX : ∀ s, S ≤ s → ∀ t,
      φp (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (p1ng1Pt s t))) ∈ O)
    (hOY : ∀ s, S ≤ s → ∀ t,
      φp (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (p1ng1Pt s t))) ∈ O)
    (hσs : saSig hGC ≤ σ) (hσh : h + S ≤ σ)
    {ζ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (p1NEta hA δ h0 hmono hD x) ζ)
    (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4) {D C : S2 → S2} (hDc : Continuous D) (hCc : Continuous C)
    (hCN : ∀ s, 1 ≤ s → ∀ t, C (p1ng1Pt (s + h) t) =
      p1ng1Pt (p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (s, t)).2)
    (hDN : ∀ s, 1 ≤ s → ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    (hT : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (D (p1ng1Pt s t)))))
    (hTg : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (C (p1ng1Pt s t))))) :
    (∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') →
      p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs Hy.h_pos.le
        (p1ng1Bg δ h0 hmono b₀) T n) y = p1NEta hB δ h0 hmono hDB T y) ∧
    (∀ s, σ < s → ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC
        hσD hσs Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n)) (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (D (p1ng1Pt s t))))) ∧
    ∀ s, σ < s → ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC
        hσD hσs Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n)) (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (C (p1ng1Pt s t)))) := by
  have hh := Hy.h_pos
  have hσh' : h + 1 ≤ σ := by linarith
  have hL := p1NLoc_affine
  have hbig := Hy.big
  have hM := Hy.M_nonneg
  have hxs := p1NEta_spec hA δ h0 hmono hD x
  set ηx := p1NEta hA δ h0 hmono hD x with hηx
  set ηT := p1NEta hB δ h0 hmono hDB T with hηT
  set xp := p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs hh.le (p1ng1Bg δ h0 hmono b₀) T n with hxp
  have hxsp := p1NEta_spec hB δ h0 hmono hDB xp
  set ηp := p1NEta hB δ h0 hmono hDB xp with hηp
  have hu : ∀ k, ∃ u : H (3 + 0) (hdm 0), qP δ h0 hmono 0 u = (n k).2.1 := fun k =>
    Submodule.mkQ_surjective _ _
  have hv : ∀ k, ∃ v : H (3 + 0) (hdm 0), qN δ h0 hmono 0 v = (n k).2.2 := fun k =>
    Submodule.mkQ_surjective _ _
  choose u hu using hu
  choose v hv using hv
  have hwb : ∀ k : Fin p1mcN, ∃ wb : H (3 + 0) (hdm 0),
      qP δ h0 hmono 0 wb = (p1ng1Bg δ h0 hmono b₀ k).2.1 ∧
        ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg k y := fun k => by
    obtain ⟨-, -, wb, e1, e2⟩ := hb₀ (p1nexCast.symm k)
    refine ⟨wb, e1, ?_⟩
    simpa only [Equiv.apply_symm_apply] using e2
  choose wb hwb1 hwb2 using hwb
  have hb1 : ∀ k, (p1ng1Bg δ h0 hmono b₀ k).1 = 0 := fun k => (hb₀ (p1nexCast.symm k)).1
  have hb2 : ∀ k, (p1ng1Bg δ h0 hmono b₀ k).2.2 = 0 := fun k => (hb₀ (p1nexCast.symm k)).2.1
  -- the values of the solution
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  have hqr := (measurePreserving_rfT h 0).quasiMeasurePreserving
  have hvX : ∀ k : Fin 2, ∀ᵐ y ∂cyl, σ < y.1 →
      (n (p1nexCast k)).1 + (vl (u (p1nexCast k))) (y.1 - h, y.2) =
        crd (p1nexCast k) (φp (g (p1NPre p1NLoc ηx (Sum.inl (D (p1ng1Pt y.1 y.2)))))) := fun k => by
    have e3 := p1tc1_zero_vals_X hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0X hL hN hζ hO hS1 b₀
      hBg k (hS k) hOX hDN (hu _) (hv _)
    filter_upwards [hq.ae e3, ae_snd_mem] with y f2 f4 hy
    have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by simp only [Neck.shT, rot_of_mem f4]
    rw [hsh] at f2
    have f2' := f2 (by simp only; linarith)
    simp only [sub_add_cancel] at f2'
    exact f2'
  have hvY : ∀ k : Fin 2, ∀ᵐ y ∂cyl, σ < y.1 →
      (n (p1nexCast k)).1 + (vl (v (p1nexCast k))) (rfT h 0 y) =
        crd (p1nexCast k) (φp (g (p1NPre p1NLoc ηx (Sum.inr (C (p1ng1Pt y.1 y.2)))))) := fun k => by
    have e3 := p1tc1_zero_vals_Y hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0Y hL hN hxs.2.1 hζ
      hO hS1 b₀ hBg k (hS k) hOY hCN (hu _) (hv _)
    filter_upwards [hqr.ae e3] with y f2 hy
    have hr1 : (rfT h 0 y).1 = h - y.1 := rfl
    have f2' := f2 (by rw [hr1]; linarith)
    obtain ⟨m, hm⟩ := rot_int y.2 0
    have hr2 : -(rfT h 0 y).2 = y.2 + (-m : ℤ) := by
      change -(rot y.2 0) = _
      rw [hm]; push_cast; ring
    have hpt : p1ng1Pt (h - (rfT h 0 y).1) (-(rfT h 0 y).2) = p1ng1Pt y.1 y.2 := by
      rw [hr1, hr2, p1ng1Pt, p1ng1Pt, expPolar_add_int, sub_sub_cancel]
    rwa [hpt] at f2'
  -- the readings of a section on the necks of the atlas `B`
  have hrdX : ∀ (η : Section E2 twoSpheres) (k : Fin p1mcN) {s : ℝ}, 1 ≤ s → ∀ t,
      neckConst (p1NAtlas B hB) (glNodeX B) k η + neckRep (p1NAtlas B hB) (glNodeX B) k η (s, t) +
        p1nf2Bg k (s, t) = crd k (φp (p1NPre p1NLoc η (Sum.inl (p1ng1Pt s t)))) :=
    fun η k s hs t => by
      rw [p1ng1_loc_inl η hs t, map_add, p1nez_rep_X hB hs0X' η k hs t]
      change _ + (crd k (tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt s t) (pt 2 : S2) (p1ng1Pt s t)
        (η (Sum.inl (p1ng1Pt s t)))) - _) + crd k (φp (p1ng1Pt s t)) = _
      ring
  have hrdY : ∀ (η : Section E2 twoSpheres) (k : Fin p1mcN) {s : ℝ}, 1 ≤ s → ∀ t,
      neckConst (p1NAtlas B hB) (glNodeY B) k η + neckRep (p1NAtlas B hB) (glNodeY B) k η (s, t) =
        crd k (φp (p1NPre p1NLoc η (Sum.inr (p1ng1Pt s t)))) := fun η k s hs t => by
      rw [p1ng1_loc_inr η, p1nez_rep_Y hB hs0Y' η k hs t]
      exact add_sub_cancel _ _
  have hpl : ∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') → ηp y = ηT y := fun hg' _ hy => by
    refine p1ng1_pre_low hB hDB hGC hσD hs0X' hs0Y' hσs hh.le hσh' T hu hv hb1 hwb1 hb2
      (fun k => ?_) (fun k => ?_) hg' hy
    · obtain ⟨j, rfl⟩ := p1nexCast.surjective k
      filter_upwards [hvX j, hwb2 (p1nexCast j)] with y f1 f2 hy
      have hy1 : 1 ≤ y.1 := by linarith [hy.1]
      rw [f1 hy.1, f2 (by linarith [hy.1]), ← hT y.1 hy y.2]
      exact (hrdX ηT _ hy1 y.2).symm
    · obtain ⟨j, rfl⟩ := p1nexCast.surjective k
      filter_upwards [hvY j] with y f1 hy
      have hy1 : 1 ≤ y.1 := by linarith [hy.1]
      rw [f1 hy.1, ← hTg y.1 hy y.2]
      exact (hrdY ηT _ hy1 y.2).symm
  have hlow : ∀ s, s < σ + 1 → ∀ t, p1nsHt (p1ng1Pt s t) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
    fun s hs t => (p1ng1_ht_pt_lt _ _).2 hs
  have hcp := p1ng1_continuous_pre hxsp.1
  have hcx := p1ng1_continuous_pre hxs.1
  have hsrcL : ∀ (η : Section E2 twoSpheres) {s : ℝ}, 1 ≤ s → ∀ t,
      p1NPre p1NLoc η (Sum.inl (p1ng1Pt s t)) ∈ (φp).source := fun η s hs t => by
    have hy := p1ng1_pt_ne s t
    have hx := p1ng_mem_source hy
    have h1 : ‖φp (p1ng1Pt s t)‖ < 1 := by linarith [p1ng1_norm_phi_pt hs t]
    change p1NLoc.ex ⟨p1ng1Pt s t, η (Sum.inl (p1ng1Pt s t))⟩ ∈ _
    rw [p1NLoc_chart hx (p1lCen_of_chart_lt hx h1)]
    exact (φp).map_target (by rw [S2_target]; exact mem_univ _)
  -- the points `D(y(s, t))`
  have hDs : ∀ s, σ < s → ∀ t, ∃ s' t', S ≤ s' ∧ D (p1ng1Pt s t) = p1ng1Pt s' t' := fun s hs t => by
    refine ⟨_, (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s - h, t)).2,
      (by linarith : S ≤ s - h).trans
      (p1tc1_re_zero Hy hp ha (y := (s - h, t)) (by simp only; linarith)), ?_⟩
    have := hDN (s - h) (by linarith) t
    rwa [sub_add_cancel] at this
  have hCs : ∀ s, σ < s → ∀ t, ∃ s' t', S ≤ s' ∧ C (p1ng1Pt s t) = p1ng1Pt s' t' := fun s hs t => by
    refine ⟨_, (p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h)) (s - h, t)).2,
      (by linarith : S ≤ s - h).trans
      (p1tc1_re_zero Hy.symm hp ha (y := (s - h, t)) (by simp only; linarith)), ?_⟩
    have := hCN (s - h) (by linarith) t
    rwa [sub_add_cancel] at this
  have key1 : ∀ s, σ + 1 < s → ∀ t, p1NPre p1NLoc ηp (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc ηx (Sum.inl (D (p1ng1Pt s t)))) := fun s hs t => by
    refine p1mx_ae_ext (b := σ + 1) (f := fun y => p1NPre p1NLoc ηp (Sum.inl y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inl (D y)))) (hcp.comp continuous_inl)
      (hgc.comp (hcx.comp (continuous_inl.comp hDc)))
      (fun s hs t => hsrcL ηp (by linarith) t) (fun s hs t => ?_) (fun k => ?_) hs t
    · obtain ⟨s', t', h1, h2⟩ := hDs s (by linarith) t
      have := hOs _ (hOX s' h1 t')
      rw [(φp).left_inv (hsrcL ηx (hS1.trans h1) t')] at this
      rwa [h2]
    · obtain ⟨e1, e2, -⟩ := p1ng1_pre_neck hB hDB hGC hσD hσs hh.le hσh' T (n := n)
        (p1nexCast k) (hu _) (hv _) (hb1 _) (hwb1 _) (hb2 _) (hwb2 _)
      filter_upwards [hvX k, hq.ae e2, ae_snd_mem] with y f1 f2 f4 hy
      have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by simp only [Neck.shT, rot_of_mem f4]
      rw [hsh] at f2
      have f2' := f2 (by simp only; linarith)
      simp only [sub_add_cancel] at f2'
      rw [← f1 (by linarith), f2', ← e1, ← add_assoc]
      exact (hrdX ηp _ (by linarith) y.2).symm
  have key2 : ∀ s, σ + 1 < s → ∀ t, p1NPre p1NLoc ηp (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc ηx (Sum.inr (C (p1ng1Pt s t)))) := fun s hs t => by
    refine p1mx_ae_ext (b := σ + 1) (f := fun y => p1NPre p1NLoc ηp (Sum.inr y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inr (C y)))) (hcp.comp continuous_inr)
      (hgc.comp (hcx.comp (continuous_inr.comp hCc)))
      (fun s hs t => p1ng1_inr_source ηp _) (fun s hs t => ?_) (fun k => ?_) hs t
    · obtain ⟨s', t', h1, h2⟩ := hCs s (by linarith) t
      have := hOs _ (hOY s' h1 t')
      rwa [(φp).left_inv (p1ng1_inr_source ηx _), ← h2] at this
    · obtain ⟨e1, -, e2⟩ := p1ng1_pre_neck hB hDB hGC hσD hσs hh.le hσh' T (n := n)
        (p1nexCast k) (hu _) (hv _) (hb1 _) (hwb1 _) (hb2 _) (hwb2 _)
      filter_upwards [hvY k, hqr.ae e2, ae_snd_mem] with y f1 f2 f4 hy
      have hr1 : (rfT h 0 y).1 = h - y.1 := rfl
      have f2' := f2 (by rw [hr1]; linarith)
      obtain ⟨m, hm⟩ := rot_int y.2 0
      have hr2 : -(rfT h 0 y).2 = y.2 + (-m : ℤ) := by
        change -(rot y.2 0) = _
        rw [hm]; push_cast; ring
      have hper : neckRep (p1NAtlas B hB) (glNodeY B) (p1nexCast k) ηp
          (h - (rfT h 0 y).1, -(rfT h 0 y).2) =
          neckRep (p1NAtlas B hB) (glNodeY B) (p1nexCast k) ηp (y.1, y.2) := by
        have hpp : p1ng1Pt (h - (rfT h 0 y).1) (-(rfT h 0 y).2) = p1ng1Pt y.1 y.2 := by
          rw [hr1, hr2, p1ng1Pt, p1ng1Pt, expPolar_add_int, sub_sub_cancel]
        have a1 := hrdY ηp (p1nexCast k) (s := h - (rfT h 0 y).1) (by rw [hr1]; linarith)
          (-(rfT h 0 y).2)
        rw [hpp, ← hrdY ηp (p1nexCast k) (by linarith : 1 ≤ y.1) y.2] at a1
        exact add_left_cancel a1
      have hcst : neckConst (p1NAtlas B hB) (glNodeY B) (p1nexCast k) ηp = (n (p1nexCast k)).1 :=
        (p1nez_const_Y hB hxsp.2.1 (p1nexCast k)).trans e1
      rw [← f1 (by linarith), f2']
      refine (hrdY ηp _ (by linarith) y.2).symm.trans ?_
      rw [hcst]
      exact congrArg (_ + ·) hper.symm
  refine ⟨hpl, fun s hs t => ?_, fun s hs t => ?_⟩
  · have hb1' : ∀ s ∈ Ioo σ (σ + 1), p1NPre p1NLoc ηp (Sum.inl (p1ng1Pt s t)) =
        g (p1NPre p1NLoc ηx (Sum.inl (D (p1ng1Pt s t)))) := fun s hs => by
      rw [← hT s hs t]
      exact congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inl (p1ng1Pt s t)), v⟩)
        (hpl (hlow s hs.2 t) (Or.inl rfl))
    have hcl := p1ng1_closed_pt (f := fun y => p1NPre p1NLoc ηp (Sum.inl y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inl (D y)))) (hcp.comp continuous_inl)
      (hgc.comp (hcx.comp (continuous_inl.comp hDc))) t
    rcases lt_trichotomy s (σ + 1) with h3 | h3 | h3
    · exact hb1' s ⟨hs, h3⟩
    · have hsub := hcl.closure_subset_iff.2 hb1'
      rw [closure_Ioo (by linarith : σ ≠ σ + 1)] at hsub
      exact hsub ⟨hs.le, h3.le⟩
    · exact key1 s h3 t
  · have hb1' : ∀ s ∈ Ioo σ (σ + 1), p1NPre p1NLoc ηp (Sum.inr (p1ng1Pt s t)) =
        g (p1NPre p1NLoc ηx (Sum.inr (C (p1ng1Pt s t)))) := fun s hs => by
      rw [← hTg s hs t]
      exact congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inr (p1ng1Pt s t)), v⟩)
        (hpl (hlow s hs.2 t) (Or.inr rfl))
    have hcl := p1ng1_closed_pt (f := fun y => p1NPre p1NLoc ηp (Sum.inr y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inr (C y)))) (hcp.comp continuous_inr)
      (hgc.comp (hcx.comp (continuous_inr.comp hCc))) t
    rcases lt_trichotomy s (σ + 1) with h3 | h3 | h3
    · exact hb1' s ⟨hs, h3⟩
    · have hsub := hcl.closure_subset_iff.2 hb1'
      rw [closure_Ioo (by linarith : σ ≠ σ + 1)] at hsub
      exact hsub ⟨hs.le, h3.le⟩
    · exact key2 s h3 t

end Zero

section Rel

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono)
variable {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The local relation of the glued maps**, `a, a′ ≠ 0`, for general neck coefficients. -/
theorem p1tc1_pre_rel (Hy : p1tc1Hyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (ha2 : ‖p.1‖ < 1 / 2)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hs0X' : B.s0 (glNodeX B) = 1) (hs0Y' : B.s0 (glNodeY B) = 1)
    (hgc : Continuous g) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    {b₀ : (p1ndtD2 δ h0 hmono) 0}
    (hBg : ∀ (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (hb₀ : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b₀).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b₀).2.2 = 0 ∧ ∃ wb : H (3 + 0) (hdm 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b₀).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {T : (p1NEuSc hB δ h0 hmono hDB) 0}
    {n : Fin p1mcN → (scPair δ h0 hmono) 0} {fm : ℝ × ℝ → ℝ × ℝ}
    (hS : ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x.1 + b₀))) (n (p1nexCast k)))
    {S σ : ℝ} (hS1 : 1 ≤ S) (hσs : saSig hGC ≤ σ) (hσh : h + S ≤ σ)
    {ζ ζ' : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (p1NEta hA δ h0 hmono hD x) ζ)
    (hOn : ∀ s, S ≤ s → s ≤ glLength (b p) - S → ∀ t,
      φp (p1NGl β (b p) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) (p1ng1Pt s t)) ∈ O)
    (hN' : P1NGluNeck 1 d' (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs
      Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n)) ζ')
    {D C : S2 → S2} (hDc : Continuous D)
    (hDN : ∀ s ∈ Ioo 0 (glLength (h257_α h p.1)), ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    (hDC : ∀ z, D (p1ng1Inv (nodeSa_c p.1) z) = p1ng1Inv (nodeSa_c (b p)) (C z))
    {b₂ : ℝ} (hb₂ : b₂ + 1 ≤ glLength (b p) / 2) (hσR : σ + 1 + 1 ≤ glLength p.1 / 2)
    (h1 : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (D (p1ng1Pt s t)) < p1nsHt (p1ng1Pt b₂ 0))
    (h2 : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (C (p1ng1Pt s t)) < p1nsHt (p1ng1Pt b₂ 0))
    (hT : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (D (p1ng1Pt s t)))))
    (hTg : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (C (p1ng1Pt s t)))))
    (hGl : Continuous (p1NGl β (b p) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)))) :
    (∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') →
      p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs Hy.h_pos.le
        (p1ng1Bg δ h0 hmono b₀) T n) y = p1NEta hB δ h0 hmono hDB T y) ∧
    ∀ s ∈ Ioo σ (glLength p.1 - σ), ∀ t,
      p1NGl β p.1 (p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs
        Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n))) (p1ng1Pt s t) =
      g (p1NGl β (b p) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) (D (p1ng1Pt s t))) := by
  obtain ⟨b', k1', k2', dp', dm', H', e0, eN, -⟩ := Hy.conv hp
  rw [← eN] at hS hDN
  rw [← e0] at hS hOn hDC hb₂ hGl ⊢
  exact p1mx_pre_rel hG hβ hW hA hD hB hDB hGC hσD H' hp ha ha2 hs0X hs0Y hs0X' hs0Y' hgc hO hOs
    hBg hb₀ hS hS1 hσs hσh hN hOn hN' hDc hDN hDC hb₂ hσR h1 h2 hT hTg hGl

end Rel

end GWMemoir
