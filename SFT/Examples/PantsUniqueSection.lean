import SFT.Examples.PantsUniqueHol
import SFT.Examples.MappingTorusOrbits

/-!
# Lifts of holomorphic spheres with three ends

For holomorphic spheres in `ℝ × Q_A` with negative ends of period `1` at `0, 1` and a positive end of period `2` at `∞`, as in Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1.

Lifts of the map to `ℝ³` over the three star-shaped sets `ℂ ∖ ((-∞, 0] ∪ [1, ∞))`, `ℂ ∖ [0, ∞)`, `ℂ ∖ (-∞, 1]` which agree on the upper half plane differ on the lower half plane by elements `g₀`, `g₁` of the group. The ends at `0, 1` give the fixed lines of `g₀`, `g₁`, and the end at `∞` that of `g₀ g₁⁻¹`.

* `PantsMap.Lifts`, **`PantsMap.exists_lifts`**: these lifts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Pants hiding dt pt
open MappingTorus E3 QuotientMfd

local notation "pt" => Pants.pt

/-! ## 1. Sets in the plane -/

/-- `ℂ ∖ [0, ∞)`. -/
def cutR : Set ℂ := {z | z.im ≠ 0 ∨ z.re < 0}
/-- `ℂ ∖ (-∞, 1]`. -/
def cutL : Set ℂ := {z | z.im ≠ 0 ∨ 1 < z.re}
/-- The upper and the lower half plane. -/
def upH : Set ℂ := {z | 0 < z.im}
def loH : Set ℂ := {z | z.im < 0}

theorem star_lt {b c : ℝ} (h : c < b) : StarConvex ℝ (c : ℂ) {z : ℂ | z.im ≠ 0 ∨ z.re < b} := by
  intro z hz s r hs hr hsr
  simp only [mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hz ⊢
  have hb : s * b + r * b = b := by rw [← add_mul, hsr, one_mul]
  rcases hr.eq_or_lt with rfl | hr
  · right; have : s = 1 := by linarith
    subst this; linarith
  rcases hz with hz | hz
  · left; simpa using ⟨hr.ne', hz⟩
  · right; nlinarith [mul_pos hr (sub_pos.2 hz), mul_nonneg hs (sub_pos.2 h).le]

theorem star_gt {b c : ℝ} (h : b < c) : StarConvex ℝ (c : ℂ) {z : ℂ | z.im ≠ 0 ∨ b < z.re} := by
  intro z hz s r hs hr hsr
  simp only [mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hz ⊢
  have hb : s * b + r * b = b := by rw [← add_mul, hsr, one_mul]
  rcases hr.eq_or_lt with rfl | hr
  · right; have : s = 1 := by linarith
    subst this; linarith
  rcases hz with hz | hz
  · left; simpa using ⟨hr.ne', hz⟩
  · right; nlinarith [mul_pos hr (sub_pos.2 hz), mul_nonneg hs (sub_pos.2 h).le]

theorem slit_eq : slit = {z : ℂ | z.im ≠ 0 ∨ 0 < z.re} ∩ {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := by
  ext z; rw [mem_slit]; simp only [mem_inter_iff, mem_ofPred_eq]; tauto

theorem star_slit {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : StarConvex ℝ (c : ℂ) slit := by rw [slit_eq]; exact (star_gt h0).inter (star_lt h1)
theorem star_cutR {c : ℝ} (h : c < 0) : StarConvex ℝ (c : ℂ) cutR := star_lt h
theorem star_cutL {c : ℝ} (h : 1 < c) : StarConvex ℝ (c : ℂ) cutL := star_gt h

theorem isOpen_cutR : IsOpen cutR := (isOpen_ne_fun Complex.continuous_im continuous_const).union (isOpen_lt Complex.continuous_re continuous_const)
theorem isOpen_cutL : IsOpen cutL := (isOpen_ne_fun Complex.continuous_im continuous_const).union (isOpen_lt continuous_const Complex.continuous_re)

/-- A star-shaped set in a ball around a point of the axis is connected. -/
theorem preconn_ball {S : Set ℂ} {c : ℝ} (hS : StarConvex ℝ (c : ℂ) S) (hc : (c : ℂ) ∈ S) {p : ℂ} {r : ℝ} (h : (c : ℂ) ∈ ball p r) : IsPreconnected (S ∩ ball p r) :=
  have h' : (c : ℂ) ∈ S ∩ ball p r := And.intro hc h
  ((hS.inter ((convex_ball p r).starConvex h)).isPathConnected h').isConnected.isPreconnected

theorem preconn_half (s : ℝ) : IsPreconnected {z : ℂ | 0 < s * z.im} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hx hy ⊢
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab; subst hab; simpa using hy
  · nlinarith [mul_pos ha hx, mul_nonneg hb hy.le]

theorem preconn_upH : IsPreconnected upH := by have := preconn_half 1; simpa [upH] using this
theorem preconn_loH : IsPreconnected loH := by have := preconn_half (-1); simpa [loH] using this

/-- The slit plane near `∞`. -/
theorem preconn_far (R : ℝ) (hR : 0 < R) : IsPreconnected {z : ℂ | z ∈ Complex.slitPlane ∧ R < ‖z‖} := by
  have h1 : {z : ℂ | z ∈ Complex.slitPlane ∧ R < ‖z‖} = (fun p : ℝ × ℝ => Complex.exp (p.1 + p.2 * Complex.I)) '' (Ioi (Real.log R) ×ˢ Ioo (-Real.pi) Real.pi) := by
    ext z
    constructor
    · rintro ⟨h2, h3⟩
      have h4 := Complex.slitPlane_ne_zero h2
      exact ⟨(Real.log ‖z‖, Complex.arg z), ⟨Real.log_lt_log hR h3, Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 h2).1⟩, EigenBasis.PantsMap.exp_arg h4⟩
    · rintro ⟨⟨s, θ⟩, ⟨h2, h3⟩, rfl⟩
      have h4 : Complex.arg (Complex.exp (s + θ * Complex.I)) = θ := by
        rw [← Complex.log_im, Complex.log_exp (by simpa using h3.1) (by simpa using h3.2.le)]; simp
      refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨by rw [h4]; exact h3.2.ne, Complex.exp_ne_zero _⟩, ?_⟩
      rw [Complex.norm_exp]
      simpa using (Real.log_lt_iff_lt_exp hR).1 h2
  rw [h1]
  exact ((convex_Ioi _).prod (convex_Ioo _ _)).isPreconnected.image _ (by fun_prop)

theorem up_pos {z : ℂ} (h : 0 < z.im) : up z = 1 := if_pos (Or.inl h)
theorem up_neg {z : ℂ} (h : z.im < 0) : up z = 0 := if_neg (by rintro (h1 | h1); exacts [h1.not_gt h, h.ne h1.1])
theorem up_left {z : ℂ} (h : z.im = 0) (h' : z.re < 1 / 2) : up z = 1 := if_pos (Or.inr ⟨h, h'⟩)
theorem up_right {z : ℂ} (h : z.im = 0) (h' : 1 / 2 ≤ z.re) : up z = 0 := if_neg (by rintro (h1 | h1); exacts [h1.ne' h, h1.2.not_ge h'])

variable {A : SL(2, ℤ)}

namespace EigenBasis

variable (e : EigenBasis A)

/-! ## 2. Fixed lines -/

theorem nearP_inj {V V' : E3} (h : t V = 0) (h' : t V' = 0) {r r' p q : ℝ} (hh : e.nearP V r p q = e.nearP V' r' p q) : V = V' := by
  have h1 : r = r' := by rw [← e.t_nearP h r p q, hh, e.t_nearP h']
  subst h1
  refine e.ext_tUS (h.trans h'.symm) ?_ ?_
  · have := congrArg e.U hh; rw [U_nearP, U_nearP] at this; exact add_right_cancel this
  · have := congrArg e.S hh; rw [S_nearP, S_nearP] at this; exact add_right_cancel this

theorem t_smul (g : DeckGroup A) (x : E3) : t (g • x) = t x + g.k := rfl

theorem U_smul {g : DeckGroup A} (V x : E3) : e.U (g • x) = Real.exp (e.μ * g.k) * (e.U x - e.U V) + e.U (mv g V) := by
  have h1 : g • x = mapL (A ^ g.k) (x - V) + (mv g V + (g.k : ℝ) • dt) := by rw [← smul_eq_mv, DeckGroup.smul_def, DeckGroup.smul_def, map_sub]; abel
  rw [h1, map_add, e.U_map, map_add, map_smul, e.U_bas, map_sub, mul_comm e.μ]; simp

theorem S_smul {g : DeckGroup A} (V x : E3) : e.S (g • x) = Real.exp (-e.μ * g.k) * (e.S x - e.S V) + e.S (mv g V) := by
  have h1 : g • x = mapL (A ^ g.k) (x - V) + (mv g V + (g.k : ℝ) • dt) := by rw [← smul_eq_mv, DeckGroup.smul_def, DeckGroup.smul_def, map_sub]; abel
  rw [h1, map_add, e.S_map, map_add, map_smul, e.S_bas, map_sub, neg_mul, mul_comm e.μ]; simp

/-- A point is near the line over `V` if its image under `g` is near the image of the line. -/
theorem nearP_of_smul {g : DeckGroup A} {V x : E3} {p q : ℝ} (h : g • x = e.nearP (mv g V) (t (g • x)) p q) : x = e.nearP V (t x) p q := by
  rw [t_smul, ← smul_nearP] at h
  exact smul_left_cancel g h

namespace PantsMap

open EigenBasis.PantsLift (aM aM_pt)

variable {e} {P₀ P₁ P₂ : PeriodicOrbit E3 (MappingTorus A)} {δ₀ δ₁ δ₂ : ℝ} {a : dom.S → ℝ} {u : dom.S → MappingTorus A} (h : e.PantsMap P₀ P₁ P₂ δ₀ δ₁ δ₂ a u)

/-- `u` is near the closed line over `V` on the punctured disk of radius `r` in the coordinate at the puncture `x`, with the coordinates `f(u), g(u)`. -/
structure Near (e : EigenBasis A) (u : dom.S → MappingTorus A) (x : dom.S) (δ : ℝ) (V : E3) (f g : MappingTorus A → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  cf : Continuous f
  cg : Continuous g
  tV : t V = 0
  ef : P1WiEnd 3 δ fun p => f (u (dom.polar (chP x) p))
  eg : P1WiEnd 3 δ fun p => g (u (dom.polar (chP x) p))
  near : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → ∃ ρ : ℝ, u ((chP x).symm w) = proj (DeckGroup A) (e.nearP V ρ (f (u ((chP x).symm w))) (g (u ((chP x).symm w))))

theorem exists_near {x : dom.S} {P : PeriodicOrbit E3 (MappingTorus A)} {δ ε : ℝ} (hP : IsReebOrbit (mappingTorusSH A) P) (hx : ∃ c, ∃ γ ∈ P.reps, dom.EndRep 3 δ ε P a u (chP x) c γ) {V : E3} (hV : t V = 0) (hpt : ∃ γ ∈ P.reps, ∃ c, γ.1 c = proj (DeckGroup A) V) :
    ∃ f g r, Near e u x δ V f g r := by
  obtain ⟨c, γ, h1, h2⟩ := hx
  obtain ⟨f, g, f1, g1, f2, g2, s, hs⟩ := e.end_coord le_rfl hP h1 h2 hV hpt
  refine ⟨f, g, Real.exp (-2 * Real.pi * s), Real.exp_pos _, f1.continuous, g1.continuous, hV, f2, g2, fun w hw hr => ?_⟩
  have h3 := hs (-Real.log ‖w‖ / (2 * Real.pi), -Complex.arg w / (2 * Real.pi)) (by
    rw [le_div_iff₀ (by positivity)]
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).2 hr
    linarith)
  rw [NodedSurface.polar, exists_expPolar hw] at h3
  exact h3

theorem Near.lift {x : dom.S} {δ : ℝ} {V : E3} {f g : MappingTorus A → ℝ} {r : ℝ} (hn : Near e u x δ V f g r) {S : Set ℂ} (hS : IsPreconnected S) (hne : S.Nonempty) {F : ℂ → E3} (hF : ContinuousOn F S) (hu : ∀ z ∈ S, proj (DeckGroup A) (F z) = u (pt z))
    (hm : ∀ z ∈ S, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < r ∧ (chP x).symm w = pt z) : ∃ d : DeckGroup A, ∀ z ∈ S, F z = e.nearP (mv d V) (t (F z)) (f (u (pt z))) (g (u (pt z))) :=
  e.lift_eq_nearP hS hne hF hu hn.cf hn.cg hn.tV fun z hz => by
    obtain ⟨w, h1, h2, h3⟩ := hm z hz
    rw [← h3]; exact hn.near w h1 h2

theorem symm_zero (z : ℂ) : (chP (pt 0)).symm z = pt z := by rw [chP, if_neg (pt_ne_inft 0), Zc_pt, Zs_symm, add_zero]
theorem symm_one (z : ℂ) : (chP (pt 1)).symm (z - 1) = pt z := by rw [chP, if_neg (pt_ne_inft 1), Zc_pt, Zs_symm, sub_add_cancel]
theorem symm_inft {z : ℂ} (hz : z ≠ 0) : (chP inft).symm z⁻¹ = pt z := by rw [chP, if_pos rfl, pt_inv (inv_ne_zero hz), inv_inv]

/-! ## 3. The lifts -/

/-- **A lift over the slit plane**, with the values from above on `(-∞, 0)` and from below on `(1, ∞)`: near `0` it is near the line over `0`, near `1` near the line over `v`, and near `∞` near the line over `W₊` from above and `W₋` from below. Over `Re z < 0` and `Re z > 1` it is, up to the elements `g₀, g₁` below the axis, a continuous lift. -/
structure Lifts (e : EigenBasis A) (u : dom.S → MappingTorus A) (θ : ℝ) (v Wp Wm : E3) (f₀ q₀ f₁ q₁ f₂ q₂ : MappingTorus A → ℝ) (R : ℝ) (F F₂ F₃ : ℂ → E3) (g₀ g₁ : DeckGroup A) : Prop where
  proj_eq : ∀ z, z ≠ 0 → z ≠ 1 → proj (DeckGroup A) (F z) = u (pt z)
  t_eq : ∀ z, z ≠ 0 → z ≠ 1 → t (F z) = tD z + θ
  cont : ContinuousOn F slit
  cont₂ : ContinuousOn F₂ cutR
  cont₃ : ContinuousOn F₃ cutL
  eq₂ : ∀ z ∈ cutR, F₂ z = if up z = 1 then F z else g₀ • F z
  eq₃ : ∀ z ∈ cutL, F₃ z = if up z = 1 then F z else g₁ • F z
  k₀ : g₀.k = 1
  k₁ : g₁.k = -1
  fix₀ : mv g₀ 0 = 0
  fix₁ : mv g₁ v = v
  Rpos : 0 < R
  near₀ : ∀ z, z ≠ 0 → ‖z‖ < R → F z = e.nearP 0 (t (F z)) (f₀ (u (pt z))) (q₀ (u (pt z)))
  near₁ : ∀ z, z ≠ 1 → ‖z - 1‖ < R → F z = e.nearP v (t (F z)) (f₁ (u (pt z))) (q₁ (u (pt z)))
  near₂ : ∀ z, R⁻¹ < ‖z‖ → F z = e.nearP (if up z = 1 then Wp else Wm) (t (F z)) (f₂ (u (pt z))) (q₂ (u (pt z)))
  tWp : t Wp = 0
  tWm : t Wm = 0
  mv₀ : mv g₀ Wm = Wp
  mv₁ : mv g₁ Wm = Wp

theorem ne_of_im {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 ∧ z ≠ 1 := ⟨fun h1 => h (by rw [h1]; rfl), fun h1 => h (by rw [h1]; rfl)⟩
theorem ne_of_slit {z : ℂ} (h : z ∈ slit) : z ≠ 0 ∧ z ≠ 1 := by
  rcases mem_slit.1 h with h | h
  · exact ne_of_im h
  · exact ⟨fun h1 => by rw [h1] at h; simp at h, fun h1 => by rw [h1] at h; simp at h⟩
theorem ne_of_cutR {z : ℂ} (h : z ∈ cutR) : z ≠ 0 ∧ z ≠ 1 := by
  rcases h with h | h
  · exact ne_of_im h
  · exact ⟨fun h1 => by rw [h1] at h; simp at h, fun h1 => by rw [h1] at h; simp at h; linarith⟩
theorem ne_of_cutL {z : ℂ} (h : z ∈ cutL) : z ≠ 0 ∧ z ≠ 1 := by
  rcases h with h | h
  · exact ne_of_im h
  · exact ⟨fun h1 => by rw [h1] at h; simp at h; linarith, fun h1 => by rw [h1] at h; simp at h⟩

include h in
/-- `t` of a lift over a connected set is a branch plus a constant. -/
theorem t_const {S : Set ℂ} (hS : IsPreconnected S) (h01 : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 1) {F : ℂ → E3} (hF : ContinuousOn F S) (hu : ∀ z ∈ S, proj (DeckGroup A) (F z) = u (pt z)) {τ : ℂ → ℝ} (hτ : ContinuousOn τ S) (hA : ∀ z ∈ S, IsArg τ z) {z z' : ℂ} (hz : z ∈ S) (hz' : z' ∈ S) :
    t (F z) - τ z = t (F z') - τ z' := by
  obtain ⟨c, θ, -, h2⟩ := h.exists_shift
  refine eq_of_countable (f := fun z => t (F z) - τ z) hS (((coordL 1 none).continuous.comp_continuousOn hF).sub hτ) (countable_range fun k : ℤ => θ + (k : ℝ)) (fun z hz => ?_) hz hz'
  obtain ⟨k, hk⟩ := h2 τ z (h01 z hz).1 (h01 z hz).2 (hA z hz) _ (hu z hz)
  exact ⟨k, by rw [hk]; ring⟩

include h in
set_option maxHeartbeats 1000000 in
/-- **The lifts exist.** -/
theorem exists_lifts (hP₀ : IsReebOrbit (mappingTorusSH A) P₀) (hP₁ : IsReebOrbit (mappingTorusSH A) P₁) (hP₂ : IsReebOrbit (mappingTorusSH A) P₂) (m₀ : ∃ γ ∈ P₀.reps, ∃ c, γ.1 c = proj (DeckGroup A) 0)
    {v₁ : E3} (hv₁ : t v₁ = 0) (m₁ : ∃ γ ∈ P₁.reps, ∃ c, γ.1 c = proj (DeckGroup A) v₁) :
    ∃ (θ : ℝ) (d : DeckGroup A) (V₂ Wp Wm : E3) (f₀ q₀ f₁ q₁ f₂ q₂ : MappingTorus A → ℝ) (R r₀ r₁ r₂ : ℝ) (F F₂ F₃ : ℂ → E3) (g₀ g₁ : DeckGroup A), Near e u (pt 0) δ₀ 0 f₀ q₀ r₀ ∧ Near e u (pt 1) δ₁ v₁ f₁ q₁ r₁ ∧ Near e u inft δ₂ V₂ f₂ q₂ r₂ ∧
      Lifts e u θ (mv d v₁) Wp Wm f₀ q₀ f₁ q₁ f₂ q₂ R F F₂ F₃ g₀ g₁ := by
  classical
  obtain ⟨N, -, -, x₂, y₂, -, m₂⟩ := MappingTorus.exists_isFix hP₂
  obtain ⟨γ₂, hγ₂⟩ := P₂.reps_nonempty
  obtain ⟨f₀, q₀, r₀, n₀⟩ := exists_near (e := e) hP₀ h.end₀ (V := 0) (show t (0 : E3) = 0 from map_zero (coordL 1 none)) m₀
  obtain ⟨f₁, q₁, r₁, n₁⟩ := exists_near (e := e) hP₁ h.end₁ hv₁ m₁
  obtain ⟨f₂, q₂, r₂, n₂⟩ := exists_near (e := e) hP₂ h.end₂ (V := E3.mk 0 x₂ y₂) rfl ⟨γ₂, hγ₂, m₂ γ₂ hγ₂⟩
  have t0' : t (0 : E3) = 0 := n₀.tV
  have hu : ∀ {S : Set ℂ}, (∀ z ∈ S, z ≠ 0 ∧ z ≠ 1) → ContinuousOn (fun z => u (pt z)) S := fun hS z hz => (h.contMDiffAt_u (hS z hz).1 (hS z hz).2).continuousAt.continuousWithinAt
  obtain ⟨R, R0, R1, R2, R3, R4⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ r₀ ∧ R ≤ r₁ ∧ R ≤ r₂ := ⟨min (min (1 / 2) r₀) (min r₁ r₂), lt_min (lt_min (by norm_num) n₀.pos) (lt_min n₁.pos n₂.pos),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hRi : (2 : ℝ) ≤ R⁻¹ := by rw [le_inv_comm₀ (by norm_num) R0]; linarith
  -- small sets
  have hI : ∀ s : ℝ, ((s : ℂ) * Complex.I).im = s ∧ ((s : ℂ) * Complex.I).re = 0 ∧ ‖(s : ℂ) * Complex.I‖ = |s| := fun s => ⟨by simp, by simp, by simp⟩
  have U1 : upH ⊆ slit ∧ upH ⊆ cutR ∧ upH ⊆ cutL := ⟨fun z hz => mem_slit.2 (Or.inl (ne_of_gt hz)), fun z hz => Or.inl (ne_of_gt hz), fun z hz => Or.inl (ne_of_gt hz)⟩
  have L1 : loH ⊆ slit ∧ loH ⊆ cutR ∧ loH ⊆ cutL := ⟨fun z hz => mem_slit.2 (Or.inl (ne_of_lt hz)), fun z hz => Or.inl (ne_of_lt hz), fun z hz => Or.inl (ne_of_lt hz)⟩
  have hb0 : ∀ z ∈ ball (0 : ℂ) R, z ≠ 0 → ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < r₀ ∧ (chP (pt 0)).symm w = pt z := fun z hz h0 => ⟨z, h0, (mem_ball_zero_iff.1 hz).trans_le R2, symm_zero z⟩
  have hb1 : ∀ z ∈ ball (1 : ℂ) R, z ≠ 1 → ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < r₁ ∧ (chP (pt 1)).symm w = pt z := fun z hz h0 => ⟨z - 1, sub_ne_zero.2 h0, (mem_ball_iff_norm.1 hz).trans_le R3, symm_one z⟩
  have hb2 : ∀ z : ℂ, R⁻¹ < ‖z‖ → ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < r₂ ∧ (chP inft).symm w = pt z := fun z hz => by
    have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact ⟨z⁻¹, inv_ne_zero h0, by rw [norm_inv]; exact (inv_lt_of_inv_lt₀ R0 hz).trans_le R4, symm_inft h0⟩
  -- the lift over the slit plane
  have hIs : Complex.I ∈ slit := U1.1 (by simp [upH])
  obtain ⟨x₀, hx₀⟩ := surjective_proj (Γ := DeckGroup A) (u (pt Complex.I))
  obtain ⟨F', a1, -, a3⟩ := MappingTorus.exists_lift_star isOpen_slit (star_slit (c := 1 / 2) (by norm_num) (by norm_num)) (hu fun z hz => ne_of_slit hz) hIs hx₀
  have c0 : ((R / 2 : ℝ) : ℂ) ∈ slit ∧ ((R / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := ⟨mem_slit.2 (Or.inr ⟨by simp; linarith, by simp; linarith⟩), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith⟩
  have c1 : ((1 - R / 2 : ℝ) : ℂ) ∈ slit ∧ ((1 - R / 2 : ℝ) : ℂ) ∈ ball (1 : ℂ) R := ⟨mem_slit.2 (Or.inr ⟨by simp; linarith, by simp; linarith⟩), by
    rw [mem_ball_iff_norm, show ((1 - R / 2 : ℝ) : ℂ) - 1 = ((-(R / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]; linarith⟩
  have p0 := preconn_ball (star_slit (c := R / 2) (by linarith) (by linarith)) c0.1 c0.2
  have p1 := preconn_ball (star_slit (c := 1 - R / 2) (by linarith) (by linarith)) c1.1 c1.2
  obtain ⟨d₀, b1⟩ := n₀.lift p0 ⟨_, c0⟩ (a1.mono inter_subset_left) (fun z hz => a3 z hz.1) fun z hz => hb0 z hz.2 (ne_of_slit hz.1).1
  let F₁ : ℂ → E3 := fun z => d₀⁻¹ • F' z
  have F1c : ContinuousOn F₁ slit := (continuous_const_smul d₀⁻¹).comp_continuousOn a1
  have F1p : ∀ z ∈ slit, proj (DeckGroup A) (F₁ z) = u (pt z) := fun z hz => (proj_smul _ _).trans (a3 z hz)
  have F10 : ∀ z ∈ slit ∩ ball 0 R, F₁ z = e.nearP 0 (t (F₁ z)) (f₀ (u (pt z))) (q₀ (u (pt z))) := fun z hz => by
    refine e.nearP_of_smul (g := d₀) ?_
    rw [smul_inv_smul]; exact b1 z hz
  obtain ⟨d, F11⟩ := n₁.lift p1 ⟨_, c1⟩ (F1c.mono inter_subset_left) (fun z hz => F1p z hz.1) fun z hz => hb1 z hz.2 (ne_of_slit hz.1).2
  -- the other lifts
  obtain ⟨F₂, F2c, F2I, F2p⟩ := MappingTorus.exists_lift_star isOpen_cutR (star_cutR (c := -1) (by norm_num)) (hu fun z hz => ne_of_cutR hz) (U1.2.1 (by simp [upH]) : Complex.I ∈ cutR) (F1p _ hIs)
  obtain ⟨F₃, F3c, F3I, F3p⟩ := MappingTorus.exists_lift_star isOpen_cutL (star_cutL (c := 2) (by norm_num)) (hu fun z hz => ne_of_cutL hz) (U1.2.2 (by simp [upH]) : Complex.I ∈ cutL) (F1p _ hIs)
  have E2 : ∀ z ∈ upH, F₂ z = F₁ z := (isCoveringMap_proj (A := A)).eqOn_of_comp_eqOn preconn_upH (F2c.mono U1.2.1) (F1c.mono U1.1) (fun z hz => (F2p z (U1.2.1 hz)).trans (F1p z (U1.1 hz)).symm) (show Complex.I ∈ upH by simp [upH]) F2I
  have E3u : ∀ z ∈ upH, F₃ z = F₁ z := (isCoveringMap_proj (A := A)).eqOn_of_comp_eqOn preconn_upH (F3c.mono U1.2.2) (F1c.mono U1.1) (fun z hz => (F3p z (U1.2.2 hz)).trans (F1p z (U1.1 hz)).symm) (show Complex.I ∈ upH by simp [upH]) F3I
  obtain ⟨g₀, G0⟩ := MappingTorus.exists_deck preconn_loH ⟨-Complex.I, by simp [loH]⟩ (F2c.mono L1.2.1) (F1c.mono L1.1) fun z hz => (F2p z (L1.2.1 hz)).trans (F1p z (L1.1 hz)).symm
  obtain ⟨g₁, G1⟩ := MappingTorus.exists_deck preconn_loH ⟨-Complex.I, by simp [loH]⟩ (F3c.mono L1.2.2) (F1c.mono L1.1) fun z hz => (F3p z (L1.2.2 hz)).trans (F1p z (L1.1 hz)).symm
  -- the function `t`
  have T1 : ∀ z ∈ slit, t (F₁ z) = tD z + (t (F₁ Complex.I) - tD Complex.I) := fun z hz => by
    have := h.t_const isPreconnected_slit (fun z hz => ne_of_slit hz) F1c F1p (τ := tD) (fun z hz => (isBranch_tD hz).1.continuousAt.continuousWithinAt) (fun z hz => isArg_tD (ne_of_slit hz).1 (ne_of_slit hz).2) hz hIs
    linarith
  set θ : ℝ := t (F₁ Complex.I) - tD Complex.I with hθ
  have T2 : ∀ z : ℂ, z.re < 0 → t (F₂ z) = t0 z + θ := fun z hz => by
    have hq : (-1 + Complex.I : ℂ).re < 0 ∧ 0 < (-1 + Complex.I : ℂ).im := by simp
    have h1 := h.t_const (S := {z : ℂ | z.re < 0}) (convex_halfSpace_re_lt 0).isPreconnected (fun z hz => ne_of_cutR (Or.inr hz)) (F2c.mono fun z hz => Or.inr hz) (fun z hz => F2p z (Or.inr hz)) (τ := t0) (fun z hz => (isBranch_t0 hz).1.continuousAt.continuousWithinAt)
      (fun z hz => isArg_t0 (ne_of_cutR (Or.inr hz)).2 hz) hz hq.1
    rw [E2 _ hq.2, T1 _ (U1.1 hq.2), tD_eq_t0 hq.1, up_pos hq.2] at h1
    linarith
  have T3 : ∀ z : ℂ, 1 < z.re → t (F₃ z) = t1 z + θ := fun z hz => by
    have hq : 1 < (2 + Complex.I : ℂ).re ∧ 0 < (2 + Complex.I : ℂ).im := by simp
    have h1 := h.t_const (S := {z : ℂ | 1 < z.re}) (convex_halfSpace_re_gt 1).isPreconnected (fun z hz => ne_of_cutL (Or.inr hz)) (F3c.mono fun z hz => Or.inr hz) (fun z hz => F3p z (Or.inr hz)) (τ := t1) (fun z hz => (isBranch_t1 hz).1.continuousAt.continuousWithinAt)
      (fun z hz => isArg_t1 hz) hz hq.1
    rw [E3u _ hq.2, T1 _ (U1.1 hq.2), tD_eq_t1 hq.1, up_pos hq.2] at h1
    linarith
  have k0 : g₀.k = 1 := by
    have hq : (-1 - Complex.I : ℂ).re < 0 ∧ (-1 - Complex.I : ℂ).im < 0 := by simp
    have h1 := T2 _ hq.1
    rw [G0 _ hq.2, t_smul, T1 _ (L1.1 hq.2), tD_eq_t0 hq.1, up_neg hq.2] at h1
    have : (g₀.k : ℝ) = 1 := by linarith
    exact_mod_cast this
  have k1 : g₁.k = -1 := by
    have hq : 1 < (2 - Complex.I : ℂ).re ∧ (2 - Complex.I : ℂ).im < 0 := by simp
    have h1 := T3 _ hq.1
    rw [G1 _ hq.2, t_smul, T1 _ (L1.1 hq.2), tD_eq_t1 hq.1, up_neg hq.2] at h1
    have : (g₁.k : ℝ) = -1 := by linarith
    exact_mod_cast this
  -- the fixed lines
  have ip : ∀ s : ℝ, 0 < s → (s : ℂ) * Complex.I ∈ upH ∧ ((-s : ℝ) : ℂ) * Complex.I ∈ loH := fun s hs => ⟨by change 0 < ((s : ℂ) * Complex.I).im; rw [(hI s).1]; exact hs, by change (((-s : ℝ) : ℂ) * Complex.I).im < 0; rw [(hI (-s)).1]; linarith⟩
  have in0 : ∀ s : ℝ, |s| < R → (s : ℂ) * Complex.I ∈ ball (0 : ℂ) R := fun s hs => by rw [mem_ball_zero_iff, (hI s).2.2]; exact hs
  have hRa : |R / 2| < R ∧ |-(R / 2)| < R := by rw [abs_neg, abs_of_pos (by linarith)]; constructor <;> linarith
  have smul_near : ∀ {g : DeckGroup A} {V x : E3} {p q : ℝ}, x = e.nearP V (t x) p q → g • x = e.nearP (mv g V) (t (g • x)) p q := fun {g V x p q} hx => by
    rw [t_smul, ← smul_nearP, ← hx]
  have c0' : ((-(R / 2) : ℝ) : ℂ) ∈ cutR ∧ ((-(R / 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) R := ⟨Or.inr (by simp; linarith), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hRa.2⟩
  obtain ⟨d₂, F20⟩ := n₀.lift (preconn_ball (star_cutR (c := -(R / 2)) (by linarith)) c0'.1 c0'.2) ⟨_, c0'⟩ (F2c.mono inter_subset_left) (fun z hz => F2p z hz.1) fun z hz => hb0 z hz.2 (ne_of_cutR hz.1).1
  have h20 : mv d₂ 0 = 0 := by
    have hz := (ip (R / 2) (by linarith)).1
    have h1 := F20 _ ⟨U1.2.1 hz, in0 _ hRa.1⟩
    rw [E2 _ hz] at h1
    exact e.nearP_inj (t_mv t0') t0' (h1.symm.trans (F10 _ ⟨U1.1 hz, in0 _ hRa.1⟩))
  rw [h20] at F20
  have fix0 : mv g₀ 0 = 0 := by
    have hz := (ip (R / 2) (by linarith)).2
    have h1 := F20 _ ⟨L1.2.1 hz, in0 _ hRa.2⟩
    rw [G0 _ hz] at h1
    exact e.nearP_inj (t_mv t0') t0' ((smul_near (F10 _ ⟨L1.1 hz, in0 _ hRa.2⟩)).symm.trans h1)
  have c1' : ((1 + R / 2 : ℝ) : ℂ) ∈ cutL ∧ ((1 + R / 2 : ℝ) : ℂ) ∈ ball (1 : ℂ) R := ⟨Or.inr (by simp; linarith), by
    rw [mem_ball_iff_norm, show ((1 + R / 2 : ℝ) : ℂ) - 1 = ((R / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]; exact hRa.1⟩
  obtain ⟨d₃, F31⟩ := n₁.lift (preconn_ball (star_cutL (c := 1 + R / 2) (by linarith)) c1'.1 c1'.2) ⟨_, c1'⟩ (F3c.mono inter_subset_left) (fun z hz => F3p z hz.1) fun z hz => hb1 z hz.2 (ne_of_cutL hz.1).2
  have in1 : ∀ s : ℝ, |s| < R → 1 + (s : ℂ) * Complex.I ∈ ball (1 : ℂ) R := fun s hs => by rw [mem_ball_iff_norm, add_sub_cancel_left, (hI s).2.2]; exact hs
  have ip1 : ∀ s : ℝ, 0 < s → 1 + (s : ℂ) * Complex.I ∈ upH ∧ 1 + ((-s : ℝ) : ℂ) * Complex.I ∈ loH := fun s hs => ⟨by change 0 < (1 + (s : ℂ) * Complex.I).im; rw [Complex.add_im, (hI s).1]; simpa using hs, by change (1 + ((-s : ℝ) : ℂ) * Complex.I).im < 0; rw [Complex.add_im, (hI (-s)).1]; simpa using hs⟩
  have h31 : mv d₃ v₁ = mv d v₁ := by
    have hz := (ip1 (R / 2) (by linarith)).1
    have h1 := F31 _ ⟨U1.2.2 hz, in1 _ hRa.1⟩
    rw [E3u _ hz] at h1
    exact e.nearP_inj (t_mv hv₁) (t_mv hv₁) (h1.symm.trans (F11 _ ⟨U1.1 hz, in1 _ hRa.1⟩))
  rw [h31] at F31
  have fix1 : mv g₁ (mv d v₁) = mv d v₁ := by
    have hz := (ip1 (R / 2) (by linarith)).2
    have h1 := F31 _ ⟨L1.2.2 hz, in1 _ hRa.2⟩
    rw [G1 _ hz] at h1
    exact e.nearP_inj (t_mv (t_mv hv₁)) (t_mv hv₁) ((smul_near (F11 _ ⟨L1.1 hz, in1 _ hRa.2⟩)).symm.trans h1)
  -- near infinity
  have hfL : ∀ z : ℂ, z ∈ Complex.slitPlane ∧ R⁻¹ < ‖z‖ → z ∈ cutL := fun z hz => by
    by_cases hi : z.im = 0
    · have h1 : 0 < z.re := (Complex.mem_slitPlane_iff.1 hz.1).resolve_right (by simpa using hi)
      have h2 : ‖z‖ = z.re := by rw [show z = (z.re : ℂ) from Complex.ext rfl hi, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_pos h1]
      exact Or.inr (by linarith [hz.2])
    · exact Or.inl hi
  have hfR : ∀ z : ℂ, -z ∈ Complex.slitPlane → z ∈ cutR := fun z hz => by
    rcases Complex.mem_slitPlane_iff.1 hz with h1 | h1
    · exact Or.inr (by simpa using h1)
    · exact Or.inl (by simpa using h1)
  have pcL := preconn_far R⁻¹ (by linarith)
  have pcR : IsPreconnected {z : ℂ | -z ∈ Complex.slitPlane ∧ R⁻¹ < ‖z‖} := by
    have h1 := pcL.image (fun z : ℂ => -z) (by fun_prop)
    refine (congrArg IsPreconnected (Set.ext fun z => ?_)).mp h1
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz => ⟨-z, by simpa using hz, neg_neg z⟩⟩
  have hR1 : 0 < R⁻¹ + 1 := by linarith
  have ifar : ∀ s : ℝ, |s| = R⁻¹ + 1 → ((s : ℂ) * Complex.I ∈ Complex.slitPlane ∧ R⁻¹ < ‖(s : ℂ) * Complex.I‖) ∧ -((s : ℂ) * Complex.I) ∈ Complex.slitPlane ∧ R⁻¹ < ‖(s : ℂ) * Complex.I‖ := fun s hs => by
    have h0 : s ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs; linarith
    rw [(hI s).2.2, hs]
    refine ⟨⟨Complex.mem_slitPlane_iff.2 (Or.inr (by rw [(hI s).1]; exact h0)), by linarith⟩, Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.neg_im, (hI s).1]; exact neg_ne_zero.2 h0)), by linarith⟩
  obtain ⟨d₄, F2i⟩ := n₂.lift pcR ⟨_, (ifar (R⁻¹ + 1) (abs_of_pos hR1)).2⟩ (F2c.mono fun z hz => hfR z hz.1) (fun z hz => F2p z (hfR z hz.1)) fun z hz => hb2 z hz.2
  obtain ⟨d₅, F3i⟩ := n₂.lift pcL ⟨_, (ifar (R⁻¹ + 1) (abs_of_pos hR1)).1⟩ (F3c.mono fun z hz => hfL z hz) (fun z hz => F3p z (hfL z hz)) fun z hz => hb2 z hz.2
  have h45 : mv d₅ (E3.mk 0 x₂ y₂) = mv d₄ (E3.mk 0 x₂ y₂) := by
    have hz := (ip (R⁻¹ + 1) hR1).1
    have h1 := F3i _ (ifar (R⁻¹ + 1) (abs_of_pos hR1)).1
    have h2 := F2i _ (ifar (R⁻¹ + 1) (abs_of_pos hR1)).2
    rw [E3u _ hz] at h1
    rw [E2 _ hz] at h2
    exact e.nearP_inj (t_mv n₂.tV) (t_mv n₂.tV) (h1.symm.trans h2)
  rw [h45] at F3i
  set Wp : E3 := mv d₄ (E3.mk 0 x₂ y₂) with hWp
  have tWp : t Wp = 0 := t_mv n₂.tV
  have mm : ∀ (g : DeckGroup A) (V : E3), mv g (mv g⁻¹ V) = V := fun g V => by
    have h1 : g • (mv g⁻¹ V) = V - ((g⁻¹).k : ℝ) • dt := by rw [mv, sub_eq_add_neg, ← neg_smul, smul_add_dt, smul_inv_smul, neg_smul, ← sub_eq_add_neg]
    have h2 : (g⁻¹).k = -g.k := rfl
    rw [mv, h1, h2]; push_cast; rw [neg_smul]; abel
  have FL2 : ∀ z ∈ loH, R⁻¹ < ‖z‖ → F₁ z = e.nearP (mv g₀⁻¹ Wp) (t (F₁ z)) (f₂ (u (pt z))) (q₂ (u (pt z))) := fun z hz hr => by
    refine e.nearP_of_smul (g := g₀) ?_
    rw [mm, ← G0 z hz]
    exact F2i z ⟨Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.neg_im]; exact neg_ne_zero.2 (ne_of_lt hz))), hr⟩
  have FL3 : ∀ z ∈ loH, R⁻¹ < ‖z‖ → F₁ z = e.nearP (mv g₁⁻¹ Wp) (t (F₁ z)) (f₂ (u (pt z))) (q₂ (u (pt z))) := fun z hz hr => by
    refine e.nearP_of_smul (g := g₁) ?_
    rw [mm, ← G1 z hz]
    exact F3i z ⟨Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_lt hz)), hr⟩
  have hWm : mv g₁⁻¹ Wp = mv g₀⁻¹ Wp := by
    have hz := (ip (R⁻¹ + 1) hR1).2
    have hr := (ifar (-(R⁻¹ + 1)) (by rw [abs_neg, abs_of_pos hR1])).1.2
    exact e.nearP_inj (t_mv tWp) (t_mv tWp) ((FL3 _ hz hr).symm.trans (FL2 _ hz hr))
  -- the function with values on the cuts
  let F : ℂ → E3 := fun z => if z ∈ slit then F₁ z else if z.re < 0 then F₂ z else g₁⁻¹ • F₃ z
  have Fs : ∀ z ∈ slit, F z = F₁ z := fun z hz => if_pos hz
  have FR : ∀ z : ℂ, z.im = 0 → z.re < 0 → F z = F₂ z := fun z hi hr => by
    have : z ∉ slit := fun hz => by rcases mem_slit.1 hz with h1 | h1; exacts [h1 hi, h1.1.not_gt hr]
    simp only [F, if_neg this, if_pos hr]
  have FL : ∀ z : ℂ, z.im = 0 → 1 < z.re → F z = g₁⁻¹ • F₃ z := fun z hi hr => by
    have : z ∉ slit := fun hz => by rcases mem_slit.1 hz with h1 | h1; exacts [h1 hi, h1.2.not_gt hr]
    simp only [F, if_neg this, if_neg (show ¬ z.re < 0 by linarith)]
  have cases3 : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ∈ slit ∨ (z.im = 0 ∧ z.re < 0) ∨ (z.im = 0 ∧ 1 < z.re) := fun z h0 h1 => by
    by_cases hi : z.im = 0
    · rcases lt_trichotomy z.re 0 with h2 | h2 | h2
      · exact Or.inr (Or.inl ⟨hi, h2⟩)
      · exact absurd (Complex.ext h2 hi) h0
      · rcases lt_trichotomy z.re 1 with h3 | h3 | h3
        · exact Or.inl (mem_slit.2 (Or.inr ⟨h2, h3⟩))
        · exact absurd (Complex.ext h3 hi) h1
        · exact Or.inr (Or.inr ⟨hi, h3⟩)
    · exact Or.inl (mem_slit.2 (Or.inl hi))
  have Q2 : ∀ z ∈ cutR, F₂ z = if up z = 1 then F z else g₀ • F z := fun z hz => by
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · rw [up_neg hi, if_neg (by norm_num), Fs z (L1.1 hi), G0 z hi]
    · have hr : z.re < 0 := hz.resolve_left fun h => h hi
      rw [up_left hi (by linarith), if_pos rfl, FR z hi hr]
    · rw [up_pos hi, if_pos rfl, Fs z (U1.1 hi), E2 z hi]
  have Q3 : ∀ z ∈ cutL, F₃ z = if up z = 1 then F z else g₁ • F z := fun z hz => by
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · rw [up_neg hi, if_neg (by norm_num), Fs z (L1.1 hi), G1 z hi]
    · have hr : 1 < z.re := hz.resolve_left fun h => h hi
      rw [up_right hi (by linarith), if_neg (by norm_num), FL z hi hr, smul_inv_smul]
    · rw [up_pos hi, if_pos rfl, Fs z (U1.1 hi), E3u z hi]
  refine ⟨θ, d, E3.mk 0 x₂ y₂, Wp, mv g₀⁻¹ Wp, f₀, q₀, f₁, q₁, f₂, q₂, R, r₀, r₁, r₂, F, F₂, F₃, g₀, g₁, n₀, n₁, n₂, ?_⟩
  refine ⟨fun z h0 h1 => ?_, fun z h0 h1 => ?_, F1c.congr Fs, F2c, F3c, Q2, Q3, k0, k1, fix0, fix1, R0, fun z h0 hr => ?_, fun z h0 hr => ?_, fun z hr => ?_, tWp, t_mv tWp, mm g₀ Wp, by rw [← hWm]; exact mm g₁ Wp⟩
  · rcases cases3 z h0 h1 with hz | ⟨hi, hr⟩ | ⟨hi, hr⟩
    · rw [Fs z hz, F1p z hz]
    · rw [FR z hi hr, F2p z (Or.inr hr)]
    · rw [FL z hi hr, proj_smul, F3p z (Or.inr hr)]
  · rcases cases3 z h0 h1 with hz | ⟨hi, hr⟩ | ⟨hi, hr⟩
    · rw [Fs z hz, T1 z hz]
    · rw [FR z hi hr, T2 z hr, tD_eq_t0 hr, up_left hi (by linarith)]; ring
    · have h2 : ((g₁⁻¹).k : ℝ) = 1 := by change ((-g₁.k : ℤ) : ℝ) = 1; rw [k1]; norm_num
      rw [FL z hi hr, t_smul, h2, T3 z hr, tD_eq_t1 hr, up_right hi (by linarith)]; ring
  · have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (by linarith)
    have h1 : z ≠ 1 := fun h1 => by rw [h1] at hre; simp at hre
    rcases cases3 z h0 h1 with hz | ⟨hi, hr'⟩ | ⟨hi, hr'⟩
    · rw [Fs z hz]; exact F10 z ⟨hz, mem_ball_zero_iff.2 hr⟩
    · rw [FR z hi hr']; exact F20 z ⟨Or.inr hr', mem_ball_zero_iff.2 hr⟩
    · linarith [(abs_lt.1 hre).2]
  · have hre : |z.re - 1| < 1 := by
      have := Complex.abs_re_le_norm (z - 1)
      rw [Complex.sub_re, Complex.one_re] at this; linarith
    have h1 : z ≠ 0 := fun h1 => by rw [h1] at hre; simp at hre
    rcases cases3 z h1 h0 with hz | ⟨hi, hr'⟩ | ⟨hi, hr'⟩
    · rw [Fs z hz]; exact F11 z ⟨hz, mem_ball_iff_norm.2 hr⟩
    · linarith [(abs_lt.1 hre).1]
    · refine e.nearP_of_smul (g := g₁) ?_
      rw [FL z hi hr', smul_inv_smul, fix1]
      exact F31 z ⟨Or.inr hr', mem_ball_iff_norm.2 hr⟩
  · have hz1 : 1 < ‖z‖ := by linarith
    have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h1 : z ≠ 1 := fun h1 => by rw [h1, norm_one] at hz1; exact lt_irrefl _ hz1
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · rw [up_neg hi, if_neg (by norm_num), Fs z (L1.1 hi)]; exact FL2 z hi hr
    · rcases cases3 z h0 h1 with hz | ⟨-, hr'⟩ | ⟨-, hr'⟩
      · exfalso
        have h2 := (mem_slit.1 hz).resolve_left fun h => h hi
        rw [show z = (z.re : ℂ) from Complex.ext rfl hi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2.1] at hz1
        linarith [h2.2]
      · rw [up_left hi (by linarith), if_pos rfl, FR z hi hr']
        exact F2i z ⟨Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hr')), hr⟩
      · rw [up_right hi (by linarith), if_neg (by norm_num), ← hWm]
        refine e.nearP_of_smul (g := g₁) ?_
        rw [mm, FL z hi hr', smul_inv_smul]
        exact F3i z ⟨Complex.mem_slitPlane_iff.2 (Or.inl (by linarith)), hr⟩
    · rw [up_pos hi, if_pos rfl, Fs z (U1.1 hi), ← E2 z hi]
      exact F2i z ⟨Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.neg_im]; exact neg_ne_zero.2 (ne_of_gt hi))), hr⟩

end PantsMap

end EigenBasis

end SFT
