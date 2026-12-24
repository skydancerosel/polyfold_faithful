import GWMemoir.General.DomainFamilyLiftMap
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The isomorphism of glued surfaces from a map of the noded surface and functions in the necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

Let `ψ : S → S` be a homeomorphism which is holomorphic outside of small discs at the nodal points, and `g_x`
functions which are holomorphic in the necks, equal to `ψ` near the boundary of the discs, with
`g_x(w) g_y(w') = c'` for `w w' = c`.  Then `ψ` and the `g_x` define an isomorphism of the glued surfaces
`S_c → S_{c'}`.

## Main results

* `NeckGluing`: the conditions, all of them inequalities or equations which hold for small parameters.
* `NeckGluing.glueMap`: the lifted map `Φ`.
* `NeckGluing.isLiftMap`, **`NeckGluing.exists_iso`**: it defines an isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m}

/-- The points `w` of the neck at `x` which are used: `|w| ≤ 4 R` and `|c_x| / r < |w|` if `c_x ≠ 0`. -/
def NeckAdm (c : PlumbingPar X) (R r : ℝ) (x : nodalPts X) (w : ℂ) : Prop :=
  ‖w‖ ≤ 4 * R ∧ (c.at' x ≠ 0 → ‖c.at' x‖ / r < ‖w‖)

/-- **The conditions** on `ψ` and on the functions `g_x` in the necks. -/
structure NeckGluing (𝒟 𝒟₁ : SmallDiskStructure X) (k k' : AlmostComplexStructure E2 X.S)
    (c c' : PlumbingPar X) (ψ : X.S → X.S) (g : nodalPts X → ℂ → ℂ) (R r κ ρ : ℝ) : Prop where
  R_pos : 0 < R
  R_lt : 4 * R < 1
  r_pos : 0 < r
  r_lt : r < R
  κ_pos : 0 < κ
  ρ_pos : 0 < ρ
  agrees : 𝒟.AgreesOn k
  agrees' : 𝒟₁.AgreesOn k'
  homeo : IsHomeomorph ψ
  hol_off : ∀ p, (∀ x, p ∉ 𝒟.cdisk x (3 * R)) → ∃ T : E2 →L[ℝ] E2,
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ p T ∧ Injective T ∧ ∀ v, T (k.J p v) = k'.J (ψ p) (T v)
  maps : ∀ x w, ‖w‖ ≤ 4 * R → ψ (𝒟.pt x w) ∈ 𝒟₁.disk x 1
  g_eq : ∀ x w, 3 * R < ‖w‖ → ‖w‖ ≤ 4 * R → 𝒟₁.pt x (g x w) = ψ (𝒟.pt x w)
  g_hol : ∀ x w, ‖w‖ < 4 * R → NeckAdm c R r x w → DifferentiableAt ℂ (g x) w
  g_lt : ∀ x w, NeckAdm c R r x w → ‖g x w‖ < 1
  g_low : ∀ x w w', NeckAdm c R r x w → NeckAdm c R r x w' → κ * ‖w - w'‖ ≤ ‖g x w - g x w'‖
  g_bd : ∀ x w, NeckAdm c R r x w → κ * ‖w‖ ≤ ‖g x w‖
  g_zero : ∀ x, c.at' x = 0 → g x 0 = 0
  g_mul : ∀ x w w', c.at' x ≠ 0 → w * w' = c.at' x → ‖w‖ < r → ‖w'‖ < r →
    g x w * g (partner x) w' = c'.at' x
  zero_iff : ∀ x, c'.at' x = 0 ↔ c.at' x = 0
  off : ∀ x p, p ∉ 𝒟.disk x (4 * R) → ψ p ∉ 𝒟₁.cdisk x ρ
  sep : ∀ x w q, ‖w‖ ≤ 3 * R → NeckAdm c R r x w → q ∉ 𝒟.disk x (4 * R) → 𝒟₁.pt x (g x w) ≠ ψ q
  marked : ∀ i, ψ (X.marked i) = X.marked i
  small₁ : ∀ x, c.at' x ≠ 0 → √‖c.at' x‖ < r
  small₂ : ∀ x, c.at' x ≠ 0 → ‖c'.at' x‖ ≤ κ * (‖c.at' x‖ / r)
  small₃ : ∀ x, c.at' x ≠ 0 → ‖c'.at' x‖ < ρ * (κ * √‖c.at' x‖)
  small₄ : ∀ x, c.at' x ≠ 0 → ‖c'.at' x‖ < κ * r * (κ * √‖c.at' x‖)
  small₅ : ∀ x, ‖c'.at' x‖ < ρ ∧ ‖c'.at' x‖ < ρ * ρ

namespace NeckGluing

variable {𝒟 𝒟₁ : SmallDiskStructure X} {k k' : AlmostComplexStructure E2 X.S} {c c' : PlumbingPar X}
  {ψ : X.S → X.S} {g : nodalPts X → ℂ → ℂ} {R r κ ρ : ℝ}

variable (𝒟 𝒟₁ ψ g R) in
open Classical in
/-- **The lifted map**: `g_x` in the disc at `x`, and `ψ` elsewhere. -/
def glueMap (p : X.S) : X.S :=
  if h : ∃ x, p ∈ 𝒟.cdisk x (4 * R) then 𝒟₁.pt h.choose (g h.choose (𝒟.chart h.choose p)) else ψ p

variable (h : NeckGluing 𝒟 𝒟₁ k k' c c' ψ g R r κ ρ)
include h

lemma glueMap_disk {x : nodalPts X} {p : X.S} (hp : p ∈ 𝒟.cdisk x (4 * R)) :
    glueMap 𝒟 𝒟₁ ψ g R p = 𝒟₁.pt x (g x (𝒟.chart x p)) := by
  have hx : ∃ x, p ∈ 𝒟.cdisk x (4 * R) := ⟨x, hp⟩
  have e : hx.choose = x :=
    eq_of_mem (cdisk_mono h.R_lt.le hx.choose_spec) (cdisk_mono h.R_lt.le hp)
  rw [glueMap, dif_pos hx, e]

lemma glueMap_off {p : X.S} (hp : ∀ x, p ∉ 𝒟.cdisk x (3 * R)) : glueMap 𝒟 𝒟₁ ψ g R p = ψ p := by
  by_cases hx : ∃ x, p ∈ 𝒟.cdisk x (4 * R)
  · obtain ⟨x, hx⟩ := hx
    rw [h.glueMap_disk hx, h.g_eq x _ (not_le.1 fun h1 => hp x ⟨hx.1, h1⟩) hx.2, pt_chart hx.1]
  · rw [glueMap, dif_neg hx]

omit h in
variable (𝒟 c r) in
/-- The lifts on which the map is defined. -/
def lifts : Set X.S := {p | ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.cdisk x (‖c.at' x‖ / r)}

omit h in
variable (𝒟 c) in
/-- The lifts in the larger half of the necks. -/
def goodLifts : Set X.S := {p | ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x √‖c.at' x‖}

lemma r_lt_one : r < 1 := by linarith [h.r_lt, h.R_lt, h.R_pos]

lemma norm_lt_div {x : nodalPts X} (h0 : c.at' x ≠ 0) : ‖c.at' x‖ < ‖c.at' x‖ / r :=
  lt_div_self (norm_pos_iff.2 h0) h.r_pos h.r_lt_one
where
  lt_div_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) : a < a / b := by
    rw [lt_div_iff₀ hb]; nlinarith

lemma div_lt_sqrt {x : nodalPts X} (h0 : c.at' x ≠ 0) : ‖c.at' x‖ / r < √‖c.at' x‖ := by
  have h1 := norm_pos_iff.2 h0
  have h2 := Real.sqrt_pos.2 h1
  have h3 := h.small₁ x h0
  rw [div_lt_iff₀ h.r_pos]
  nlinarith [Real.mul_self_sqrt h1.le]

lemma div_lt {x : nodalPts X} (h0 : c.at' x ≠ 0) : ‖c.at' x‖ / r < r :=
  (h.div_lt_sqrt h0).trans (h.small₁ x h0)

lemma adm {x : nodalPts X} {p : X.S} (hp : p ∈ 𝒟.cdisk x (4 * R)) (hA : p ∈ lifts 𝒟 c r) :
    NeckAdm c R r x (𝒟.chart x p) := ⟨hp.2, fun h0 => not_le.1 fun h1 => hA x h0 ⟨hp.1, h1⟩⟩

lemma isOpen_lifts : IsOpen (lifts 𝒟 c r) := by
  have : lifts 𝒟 c r = ⋂ x, {p | c.at' x ≠ 0 → p ∉ 𝒟.cdisk x (‖c.at' x‖ / r)} := by ext p; simp [lifts]
  rw [this]
  refine isOpen_iInter_of_finite fun x => ?_
  by_cases h0 : c.at' x = 0
  · simp [h0]
  · simp only [ne_eq, h0, not_false_eq_true, forall_const]
    exact (isClosed_cdisk x ((h.div_lt h0).trans h.r_lt_one).le).isOpen_compl

lemma lifts_sub : lifts 𝒟 c r ⊆ 𝒟.dom c := fun _ hp x h0 hx =>
  hp x h0 (cdisk_mono (h.norm_lt_div h0).le hx)

lemma goodLifts_sub : goodLifts 𝒟 c ⊆ lifts 𝒟 c r := fun _ hp x h0 hx =>
  hp x h0 (cdisk_subset_disk (h.div_lt_sqrt h0) hx)

lemma exists_goodLift {p : X.S} (hp : p ∈ 𝒟.dom c) : ∃ q ∈ goodLifts 𝒟 c, 𝒟.proj c q = 𝒟.proj c p := by
  by_cases hG : p ∈ goodLifts 𝒟 c
  · exact ⟨p, hG, rfl⟩
  simp only [goodLifts, mem_ofPred_eq, not_forall, not_not] at hG
  obtain ⟨x, h0, hx⟩ := hG
  have hsq : ∀ y, c.at' y ≠ 0 → √‖c.at' y‖ ≤ 1 := fun y hy => ((h.small₁ y hy).trans h.r_lt_one).le
  have hx1 : p ∈ 𝒟.disk x 1 := disk_mono (hsq x h0) hx
  have hr := relAt_trans h0 hx1 ((mem_dom_iff (disk_subset_cdisk x 1 hx1)).1 hp h0)
  refine ⟨_, fun y hy0 hy => ?_, hr.proj_eq.symm⟩
  obtain rfl : partner x = y := eq_of_mem (disk_subset_cdisk _ _ hr.2.2.1)
    (disk_subset_cdisk _ _ (disk_mono (hsq y hy0) hy))
  have h1 := hx.2
  have h2 := hy.2
  rw [c.at_partner] at h2
  have h3 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) (𝒟.trans c x p)‖ = ‖c.at' x‖ := by
    rw [← norm_mul, hr.2.2.2]
  have h4 := Real.mul_self_sqrt (norm_nonneg (c.at' x))
  have h5 := norm_pos_iff.2 hr.chart_ne_zero
  have h6 := norm_pos_iff.2 hr.symm.chart_ne_zero
  nlinarith

/-! ## 2. The images -/

lemma glueMap_mem_disk {x : nodalPts X} {p : X.S} (hp : p ∈ 𝒟.cdisk x (4 * R)) (hA : p ∈ lifts 𝒟 c r) :
    glueMap 𝒟 𝒟₁ ψ g R p ∈ 𝒟₁.disk x 1 ∧ 𝒟₁.chart x (glueMap 𝒟 𝒟₁ ψ g R p) = g x (𝒟.chart x p) := by
  have h1 := h.g_lt x _ (h.adm hp hA)
  rw [h.glueMap_disk hp]
  exact ⟨pt_mem_disk h1.le h1, chart_pt h1.le⟩

/-- A lift outside of the disc at `x` is mapped outside of a disc at `x`. -/
lemma glueMap_not_mem {x : nodalPts X} {p : X.S} (hp : p ∉ 𝒟.cdisk x (4 * R)) (hA : p ∈ lifts 𝒟 c r)
    (hx : glueMap 𝒟 𝒟₁ ψ g R p ∈ 𝒟₁.disk x 1) : ρ < ‖𝒟₁.chart x (glueMap 𝒟 𝒟₁ ψ g R p)‖ := by
  by_cases hy : ∃ y, p ∈ 𝒟.cdisk y (4 * R)
  · obtain ⟨y, hy⟩ := hy
    have h1 := (h.glueMap_mem_disk hy hA).1
    obtain rfl := eq_of_mem (disk_subset_cdisk _ _ h1) (disk_subset_cdisk _ _ hx)
    exact absurd hy hp
  · rw [glueMap, dif_neg hy] at hx ⊢
    exact not_le.1 fun h1 => h.off x p (fun h2 => hp (disk_subset_cdisk _ _ h2)) ⟨hx.1, h1⟩

lemma glueMap_dom {p : X.S} (hA : p ∈ lifts 𝒟 c r) : glueMap 𝒟 𝒟₁ ψ g R p ∈ 𝒟₁.dom c' := by
  intro x h0 hx
  have h0' : c.at' x ≠ 0 := fun h1 => h0 ((h.zero_iff x).2 h1)
  have hx1 := cdisk_subset_disk (c'.norm_lt x) hx
  by_cases hp : p ∈ 𝒟.cdisk x (4 * R)
  · obtain ⟨-, h1⟩ := h.glueMap_mem_disk hp hA
    have h2 := hx.2
    rw [h1] at h2
    have h3 := h.adm hp hA
    have h4 := h.g_bd x _ h3
    have h5 := h.small₂ x h0'
    have h6 := mul_lt_mul_of_pos_left (h3.2 h0') h.κ_pos
    linarith
  · linarith [h.glueMap_not_mem hp hA hx1, hx.2, (h.small₅ x).1]

/-- **The lifted map respects the identifications.** -/
lemma glueMap_rel {x : nodalPts X} {p q : X.S} (hp : p ∈ lifts 𝒟 c r) (hq : q ∈ lifts 𝒟 c r)
    (hpq : 𝒟.RelAt c x p q) :
    𝒟₁.RelAt c' x (glueMap 𝒟 𝒟₁ ψ g R p) (glueMap 𝒟 𝒟₁ ψ g R q) := by
  have h0 := hpq.1
  have h0' : c.at' (partner x) ≠ 0 := by rwa [c.at_partner]
  have a1 : ‖c.at' x‖ / r < ‖𝒟.chart x p‖ := not_le.1 fun h1 => hp x h0 ⟨hpq.2.1.1, h1⟩
  have a2 : ‖c.at' x‖ / r < ‖𝒟.chart (partner x) q‖ := not_le.1 fun h1 =>
    hq (partner x) h0' ⟨hpq.2.2.1.1, by rwa [c.at_partner]⟩
  have h1 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) q‖ = ‖c.at' x‖ := by rw [← norm_mul, hpq.2.2.2]
  have hcp := norm_pos_iff.2 h0
  have b1 := norm_pos_iff.2 hpq.chart_ne_zero
  have b2 := norm_pos_iff.2 hpq.symm.chart_ne_zero
  rw [div_lt_iff₀ h.r_pos, ← h1] at a1 a2
  have c1 : ‖𝒟.chart (partner x) q‖ < r := by nlinarith
  have c2 : ‖𝒟.chart x p‖ < r := by nlinarith
  have hR := h.r_lt
  have hR0 := h.R_pos
  obtain ⟨d1, d2⟩ := h.glueMap_mem_disk (x := x) ⟨hpq.2.1.1, by linarith⟩ hp
  obtain ⟨d3, d4⟩ := h.glueMap_mem_disk (x := partner x) ⟨hpq.2.2.1.1, by linarith⟩ hq
  refine ⟨fun h2 => h0 ((h.zero_iff x).1 h2), d1, d3, ?_⟩
  rw [d2, d4]
  exact h.g_mul x _ _ h0 hpq.2.2.2 c2 c1

lemma sep' {x : nodalPts X} {p q : X.S} (hA : p ∈ lifts 𝒟 c r) (hB : q ∈ lifts 𝒟 c r)
    (hx : p ∈ 𝒟.cdisk x (4 * R)) (hq : q ∉ 𝒟.cdisk x (4 * R)) :
    glueMap 𝒟 𝒟₁ ψ g R p ≠ glueMap 𝒟 𝒟₁ ψ g R q := by
  intro he
  by_cases hy : ∃ y, q ∈ 𝒟.cdisk y (4 * R)
  · obtain ⟨y, hy⟩ := hy
    have h1 := (h.glueMap_mem_disk hx hA).1
    rw [he] at h1
    obtain rfl := eq_of_mem (disk_subset_cdisk _ _ h1) (disk_subset_cdisk _ _ (h.glueMap_mem_disk hy hB).1)
    exact hq hy
  · have e2 : glueMap 𝒟 𝒟₁ ψ g R q = ψ q := by rw [glueMap, dif_neg hy]
    by_cases h3 : ‖𝒟.chart x p‖ ≤ 3 * R
    · rw [h.glueMap_disk hx, e2] at he
      exact h.sep x _ q h3 (h.adm hx hA) (fun h2 => hq (disk_subset_cdisk _ _ h2)) he
    · rw [h.glueMap_disk hx, e2, h.g_eq x _ (not_le.1 h3) hx.2, pt_chart hx.1] at he
      exact hq (h.homeo.injective he ▸ hx)

/-- **The lifted map is injective.** -/
lemma glueMap_injOn : InjOn (glueMap 𝒟 𝒟₁ ψ g R) (lifts 𝒟 c r) := by
  intro p hp q hq he
  by_cases hx : ∃ x, p ∈ 𝒟.cdisk x (4 * R)
  · obtain ⟨x, hx⟩ := hx
    by_cases hy : q ∈ 𝒟.cdisk x (4 * R)
    · have h1 := (h.glueMap_mem_disk hx hp).2
      rw [he, (h.glueMap_mem_disk hy hq).2] at h1
      have h2 := h.g_low x _ _ (h.adm hx hp) (h.adm hy hq)
      rw [h1, sub_self, norm_zero] at h2
      have h3 : ‖𝒟.chart x p - 𝒟.chart x q‖ = 0 := by
        have := norm_nonneg (𝒟.chart x p - 𝒟.chart x q)
        nlinarith [h.κ_pos]
      exact chart_injOn x hx.1 hy.1 (sub_eq_zero.1 (norm_eq_zero.1 h3))
    · exact absurd he (h.sep' hp hq hx hy)
  · by_cases hy : ∃ y, q ∈ 𝒟.cdisk y (4 * R)
    · obtain ⟨y, hy⟩ := hy
      exact absurd he.symm (h.sep' hq hp hy fun h1 => hx ⟨y, h1⟩)
    · rw [glueMap, dif_neg hx, glueMap, dif_neg hy] at he
      exact h.homeo.injective he

/-- **Points with identified images are identified.** -/
lemma rel_of_glueMap {x : nodalPts X} {p q : X.S} (hp : p ∈ goodLifts 𝒟 c) (hq : q ∈ goodLifts 𝒟 c)
    (hpq : 𝒟₁.RelAt c' x (glueMap 𝒟 𝒟₁ ψ g R p) (glueMap 𝒟 𝒟₁ ψ g R q)) : 𝒟.RelAt c x p q := by
  -- one of the two points lies in its disc
  have key : ∀ {x : nodalPts X} {p q : X.S}, p ∈ goodLifts 𝒟 c → q ∈ goodLifts 𝒟 c →
      𝒟₁.RelAt c' x (glueMap 𝒟 𝒟₁ ψ g R p) (glueMap 𝒟 𝒟₁ ψ g R q) → p ∈ 𝒟.cdisk x (4 * R) := by
    intro x p q hp hq hpq
    by_contra hx
    have h0 : c.at' x ≠ 0 := fun h1 => hpq.1 ((h.zero_iff x).2 h1)
    have h0' : c.at' (partner x) ≠ 0 := by rwa [c.at_partner]
    have a1 := h.glueMap_not_mem hx (h.goodLifts_sub hp) hpq.2.1
    have a2 : ‖𝒟₁.chart x (glueMap 𝒟 𝒟₁ ψ g R p)‖ * ‖𝒟₁.chart (partner x) (glueMap 𝒟 𝒟₁ ψ g R q)‖ =
        ‖c'.at' x‖ := by rw [← norm_mul, hpq.2.2.2]
    have hρ := h.ρ_pos
    by_cases hy : q ∈ 𝒟.cdisk (partner x) (4 * R)
    · have a3 := (h.glueMap_mem_disk hy (h.goodLifts_sub hq)).2
      have a4 := h.g_bd _ _ (h.adm hy (h.goodLifts_sub hq))
      have a5 : √‖c.at' x‖ ≤ ‖𝒟.chart (partner x) q‖ := not_lt.1 fun h1 =>
        hq (partner x) h0' ⟨hy.1, by rwa [c.at_partner]⟩
      have a6 := h.small₃ x h0
      rw [a3] at a2
      have a7 := mul_le_mul_of_nonneg_left a5 h.κ_pos.le
      have a8 := (norm_nonneg (c'.at' x))
      nlinarith [norm_nonneg (g (partner x) (𝒟.chart (partner x) q))]
    · have a3 := h.glueMap_not_mem hy (h.goodLifts_sub hq) hpq.2.2.1
      nlinarith [(h.small₅ x).2]
  have hx := key hp hq hpq
  have hy := key hq hp hpq.symm
  have h0 : c.at' x ≠ 0 := fun h1 => hpq.1 ((h.zero_iff x).2 h1)
  have h0' : c.at' (partner x) ≠ 0 := by rwa [c.at_partner]
  have hpA := h.goodLifts_sub hp
  have hqA := h.goodLifts_sub hq
  have hrR := h.r_lt
  have hR0 := h.R_pos
  have e := hpq.2.2.2
  rw [(h.glueMap_mem_disk hx hpA).2, (h.glueMap_mem_disk hy hqA).2] at e
  have a1 := h.g_bd _ _ (h.adm hx hpA)
  have a2 := h.g_bd _ _ (h.adm hy hqA)
  have a3 : √‖c.at' x‖ ≤ ‖𝒟.chart (partner x) q‖ := not_lt.1 fun h1 =>
    hq (partner x) h0' ⟨hy.1, by rwa [c.at_partner]⟩
  have hsq := Real.sqrt_pos.2 (norm_pos_iff.2 h0)
  have a4 : ‖g x (𝒟.chart x p)‖ * ‖g (partner x) (𝒟.chart (partner x) q)‖ = ‖c'.at' x‖ := by
    rw [← norm_mul, e]
  -- the point `p` lies in the thin part of the neck
  have a5 : ‖𝒟.chart x p‖ < r := by
    by_contra h1
    have h2 := h.small₄ x h0
    have h3 : κ * r ≤ ‖g x (𝒟.chart x p)‖ := (mul_le_mul_of_nonneg_left (not_lt.1 h1) h.κ_pos.le).trans a1
    have h4 : κ * √‖c.at' x‖ ≤ ‖g (partner x) (𝒟.chart (partner x) q)‖ :=
      (mul_le_mul_of_nonneg_left a3 h.κ_pos.le).trans a2
    have h5 := mul_le_mul h3 h4 (by have := h.κ_pos; positivity) (norm_nonneg _)
    linarith
  have hpd : p ∈ 𝒟.disk x 1 := ⟨hx.1, a5.trans h.r_lt_one⟩
  have hlt : ‖c.at' x‖ < ‖𝒟.chart x p‖ := (h.norm_lt_div h0).trans ((h.adm hx hpA).2 h0)
  have hr := relAt_trans h0 hpd hlt
  set q' := 𝒟.trans c x p with hq'
  have hpx := norm_pos_iff.2 hr.chart_ne_zero
  have b1 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) q'‖ = ‖c.at' x‖ := by rw [← norm_mul, hr.2.2.2]
  have a6 : √‖c.at' x‖ ≤ ‖𝒟.chart x p‖ := not_lt.1 fun h1 => hp x h0 ⟨hx.1, h1⟩
  have b2 : ‖𝒟.chart (partner x) q'‖ < r := by
    refine lt_of_le_of_lt ?_ (h.small₁ x h0)
    have h4 := Real.mul_self_sqrt (norm_nonneg (c.at' x))
    by_contra h5
    nlinarith
  have b3 : ‖c.at' x‖ / r < ‖𝒟.chart (partner x) q'‖ := by
    rw [div_lt_iff₀ h.r_pos, ← b1, mul_comm]
    exact mul_lt_mul_of_pos_left a5 (norm_pos_iff.2 hr.symm.chart_ne_zero)
  have b4 : NeckAdm c R r (partner x) (𝒟.chart (partner x) q') :=
    ⟨by linarith, fun _ => by rwa [c.at_partner]⟩
  have b5 := h.g_mul x _ _ h0 hr.2.2.2 a5 b2
  have b6 : g x (𝒟.chart x p) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by have := h.κ_pos; positivity) a1)
  have b7 : g (partner x) (𝒟.chart (partner x) q') = g (partner x) (𝒟.chart (partner x) q) :=
    mul_left_cancel₀ b6 (b5.trans e.symm)
  have b8 := h.g_low _ _ _ b4 (h.adm hy hqA)
  rw [b7, sub_self, norm_zero] at b8
  have b9 : ‖𝒟.chart (partner x) q' - 𝒟.chart (partner x) q‖ = 0 := by
    have := norm_nonneg (𝒟.chart (partner x) q' - 𝒟.chart (partner x) q)
    nlinarith [h.κ_pos]
  have b10 : q' = q := chart_injOn _ hr.2.2.1.1 hy.1 (sub_eq_zero.1 (norm_eq_zero.1 b9))
  rw [← b10]; exact hr

/-! ## 3. The map is holomorphic and open -/

lemma isOpen_disk4 (x : nodalPts X) : IsOpen (𝒟.disk x (4 * R)) := isOpen_disk x _

/-- A lift lies in an open disc, or outside of the smaller closed discs. -/
lemma cases (p : X.S) : (∃ x, p ∈ 𝒟.disk x (4 * R)) ∨ ∀ x, p ∉ 𝒟.cdisk x (3 * R) := by
  by_cases h1 : ∃ x, p ∈ 𝒟.cdisk x (3 * R)
  · obtain ⟨x, hx⟩ := h1
    exact Or.inl ⟨x, cdisk_subset_disk (by linarith [h.R_pos]) hx⟩
  · exact Or.inr (not_exists.1 h1)

lemma eventually_off {p : X.S} (hp : ∀ x, p ∉ 𝒟.cdisk x (3 * R)) :
    ∀ᶠ q in 𝓝 p, ∀ x, q ∉ 𝒟.cdisk x (3 * R) :=
  eventually_all.2 fun x => (isClosed_cdisk x (by linarith [h.R_lt, h.R_pos])).isOpen_compl.mem_nhds (hp x)

lemma hasDerivAt_g {x : nodalPts X} {w : ℂ} (hw : ‖w‖ < 4 * R) (ha : NeckAdm c R r x w) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt (g x) a w := by
  refine ⟨deriv (g x) w, fun h0 => ?_, (h.g_hol x w hw ha).hasDerivAt⟩
  have h1 := (h.g_hol x w hw ha).hasDerivAt
  rw [h0] at h1
  have h2 := (hasDerivAt_iff_isLittleO.1 h1).def (half_pos h.κ_pos)
  have h3 : ∀ᶠ w' in 𝓝 w, NeckAdm c R r x w' := by
    have a1 : ∀ᶠ w' in 𝓝 w, ‖w'‖ < 4 * R := continuous_norm.continuousAt.eventually (gt_mem_nhds hw)
    by_cases h0 : c.at' x = 0
    · filter_upwards [a1] with w' b1 using ⟨b1.le, fun h => absurd h0 h⟩
    · filter_upwards [a1, continuous_norm.continuousAt.eventually (lt_mem_nhds (ha.2 h0))] with w' b1 b2
        using ⟨b1.le, fun _ => b2⟩
  have h4 : ∀ᶠ w' in 𝓝[≠] w, False := by
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with w' b1 b2 b3
    have b4 := h.g_low x _ _ b2 ha
    rw [smul_zero, sub_zero] at b1
    have b5 : 0 < ‖w' - w‖ := norm_pos_iff.2 (sub_ne_zero.2 b3)
    nlinarith [h.κ_pos]
  exact h4.exists.elim fun _ h => h

/-- **The lifted map is holomorphic.** -/
theorem glueMap_hol {p : X.S} (hA : p ∈ lifts 𝒟 c r) : ∃ T : E2 →L[ℝ] E2,
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (glueMap 𝒟 𝒟₁ ψ g R) p T ∧ Injective T ∧
      ∀ v, T (k.J p v) = k'.J (glueMap 𝒟 𝒟₁ ψ g R p) (T v) := by
  rcases h.cases p with ⟨x, hx⟩ | hp
  · have hx' := disk_subset_cdisk _ _ hx
    obtain ⟨hy, hyc⟩ := h.glueMap_mem_disk hx' hA
    obtain ⟨a, ha0, ha⟩ := h.hasDerivAt_g hx.2 (h.adm hx' hA)
    have h1g := h.g_lt x _ (h.adm hx' hA)
    have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.chart x) p (X.areaMD (𝒟.chart x) p) :=
      ((𝒟.hol x).mdiff hx.1).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g x) (𝒟.chart x p)
        ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) :=
      (ha.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (𝒟₁.pt x) (g x (𝒟.chart x p)) (𝒟₁.dpt x (g x (𝒟.chart x p))) :=
      ((contMDiffAt_pt h1g.le).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := HasMFDerivAt.comp p (g := 𝒟₁.pt x) h3 (HasMFDerivAt.comp p (g := g x) h2 h1)
    refine ⟨(𝒟₁.dpt x (g x (𝒟.chart x p))).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).comp (X.areaMD (𝒟.chart x) p)),
      h4.congr_of_eventuallyEq ?_, ?_, fun v => ?_⟩
    · filter_upwards [(h.isOpen_disk4 x).mem_nhds hx] with q hq
      exact h.glueMap_disk (disk_subset_cdisk _ _ hq)
    · intro v w hvw
      have e1 : ∀ v, ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) v = v * a := fun v => rfl
      have e2 := congrArg (X.areaMD (𝒟₁.chart x) (𝒟₁.pt x (g x (𝒟.chart x p)))) hvw
      change X.areaMD _ _ (𝒟₁.dpt x _ _) = X.areaMD _ _ (𝒟₁.dpt x _ _) at e2
      rw [areaMD_dpt h1g.le, areaMD_dpt h1g.le] at e2
      exact areaMD_injective (𝒟.hol x) hx.1 (mul_right_cancel₀ ha0 e2)
    · rw [h.agrees x p (cdisk_mono h.R_lt.le hx'), h.agrees' x _ (disk_subset_cdisk _ _ hy)]
      rw [h.glueMap_disk hx']
      change 𝒟₁.dpt x _ (X.areaMD (𝒟.chart x) p (X.j.J p v) * a) =
        X.j.J _ (𝒟₁.dpt x _ (X.areaMD (𝒟.chart x) p v * a))
      rw [(𝒟.hol x).holo p hx.1, ← pt_holo h1g.le, mul_assoc]
  · obtain ⟨T, h1, h2, h3⟩ := h.hol_off p hp
    refine ⟨T, h1.congr_of_eventuallyEq ((h.eventually_off hp).mono fun q hq => h.glueMap_off hq), h2, ?_⟩
    rw [h.glueMap_off hp]; exact h3

/-- **The lifted map is open.** -/
lemma glueMap_nhds {p : X.S} (hA : p ∈ lifts 𝒟 c r) :
    𝓝 (glueMap 𝒟 𝒟₁ ψ g R p) ≤ Filter.map (glueMap 𝒟 𝒟₁ ψ g R) (𝓝 p) := by
  rcases h.cases p with ⟨x, hx⟩ | hp
  · have hx' := disk_subset_cdisk _ _ hx
    have hadm := h.adm hx' hA
    obtain ⟨a, ha0, ha⟩ := h.hasDerivAt_g hx.2 hadm
    have h1g := h.g_lt x _ hadm
    set w := 𝒟.chart x p with hw
    have han : AnalyticAt ℂ (g x) w := by
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      have a1 : ∀ᶠ w' in 𝓝 w, ‖w'‖ < 4 * R := continuous_norm.continuousAt.eventually (gt_mem_nhds hx.2)
      by_cases h0 : c.at' x = 0
      · filter_upwards [a1] with w' b1 using h.g_hol x w' b1 ⟨b1.le, fun h => absurd h0 h⟩
      · filter_upwards [a1, continuous_norm.continuousAt.eventually (lt_mem_nhds (hadm.2 h0))] with w' b1 b2
          using h.g_hol x w' b1 ⟨b1.le, fun _ => b2⟩
    have h2 : 𝓝 (g x w) ≤ Filter.map (g x) (𝓝 w) := by
      refine han.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ha0 ?_
      exact ha.unique ((hasDerivAt_const w (g x w)).congr_of_eventuallyEq hc)
    have h3 : Filter.map (𝒟.chart x) (𝓝 p) = 𝓝 w := (𝒟.chart x).map_nhds_eq hx.1
    have h4 : Filter.map (𝒟₁.pt x) (𝓝 (g x w)) = 𝓝 (𝒟₁.pt x (g x w)) :=
      (𝒟₁.chart x).symm.map_nhds_eq (𝒟₁.target x (mem_closedBall_zero_iff.2 h1g.le))
    have h5 : glueMap 𝒟 𝒟₁ ψ g R =ᶠ[𝓝 p] fun q => 𝒟₁.pt x (g x (𝒟.chart x q)) := by
      filter_upwards [(h.isOpen_disk4 x).mem_nhds hx] with q hq
      exact h.glueMap_disk (disk_subset_cdisk _ _ hq)
    rw [h.glueMap_disk hx', ← h4, Filter.map_congr h5]
    have h6 : Filter.map (fun q => 𝒟₁.pt x (g x (𝒟.chart x q))) (𝓝 p) =
        Filter.map (𝒟₁.pt x) (Filter.map (g x) (𝓝 w)) := by rw [← h3, Filter.map_map, Filter.map_map]; rfl
    rw [h6]
    exact Filter.map_mono h2
  · rw [h.glueMap_off hp, Filter.map_congr ((h.eventually_off hp).mono fun q hq => h.glueMap_off hq)]
    exact h.homeo.isOpenMap.nhds_le p

/-! ## 4. The map is onto -/

lemma mem_lifts_of_off {p : X.S} (hp : ∀ x, p ∉ 𝒟.cdisk x (3 * R)) : p ∈ lifts 𝒟 c r := fun x h0 hx =>
  hp x (cdisk_mono (by linarith [h.div_lt h0, h.r_lt, h.R_pos]) hx)

lemma glueMap_surj (ζ : 𝒟₁.Glued c') : ∃ p ∈ lifts 𝒟 c r, 𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R p) = ζ := by
  have hR0 := h.R_pos
  have hR1 := h.R_lt
  set I : Set (𝒟₁.Glued c') := {ζ | ∃ p ∈ lifts 𝒟 c r, 𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R p) = ζ} with hI
  have hIo : IsOpen I := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 : 𝓝 (𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R p)) ≤
        Filter.map (fun q => 𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R q)) (𝓝 p) := by
      rw [← GluingRel.map_nhds_proj (G := 𝒟₁.plumb c') (h.glueMap_dom hp)]
      refine (Filter.map_mono (h.glueMap_nhds hp)).trans (le_of_eq ?_)
      rw [Filter.map_map]; rfl
    refine h1 ?_
    rw [Filter.mem_map]
    filter_upwards [h.isOpen_lifts.mem_nhds hp] with q hq using ⟨q, hq, rfl⟩
  have hIc : IsClosed I := by
    have h1 : I = (fun q => 𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R q)) '' goodLifts 𝒟 c := by
      ext ζ
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q, hq, hqp⟩ := h.exists_goodLift (h.lifts_sub hp)
        refine ⟨q, hq, ?_⟩
        rcases (proj_eq_iff (h.lifts_sub (h.goodLifts_sub hq)) (h.lifts_sub hp)).1 hqp with rfl | ⟨x, hx⟩
        · rfl
        · exact (h.glueMap_rel (h.goodLifts_sub hq) hp hx).proj_eq
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, h.goodLifts_sub hp, rfl⟩
    rw [h1]
    have hK : IsClosed (goodLifts 𝒟 c) := by
      have : goodLifts 𝒟 c = ⋂ x, {p | c.at' x ≠ 0 → p ∉ 𝒟.disk x √‖c.at' x‖} := by ext p; simp [goodLifts]
      rw [this]
      refine isClosed_iInter fun x => ?_
      by_cases h : c.at' x = 0
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, forall_const]
        exact (isOpen_disk x _).isClosed_compl
    refine (hK.isCompact.image_of_continuousOn fun p hp => ContinuousAt.continuousWithinAt ?_).isClosed
    obtain ⟨T, hT, -⟩ := h.glueMap_hol (h.goodLifts_sub hp)
    exact ContinuousAt.comp (g := 𝒟₁.proj c')
      (GluingRel.continuousAt_proj (G := 𝒟₁.plumb c') (h.glueMap_dom (h.goodLifts_sub hp))) hT.continuousAt
  obtain ⟨q, hq, rfl⟩ := GluingRel.exists_rep (G := 𝒟₁.plumb c') ζ
  obtain ⟨p, rfl⟩ := h.homeo.surjective q
  by_cases hp : ∀ x, p ∉ 𝒟.cdisk x (3 * R)
  · exact ⟨p, h.mem_lifts_of_off hp, by rw [h.glueMap_off hp]⟩
  simp only [not_forall, not_not] at hp
  obtain ⟨x, hx⟩ := hp
  -- the point lies in the disc at `x`
  have hin : ψ p ∈ 𝒟₁.disk x 1 := by
    have h1 := h.maps x (𝒟.chart x p) (hx.2.trans (by linarith))
    rwa [pt_chart hx.1] at h1
  have hpre : IsPreconnected (𝒟₁.dom c' ∩ 𝒟₁.disk x 1) := by
    by_cases h0 : c'.at' x = 0
    · have h1 : 𝒟₁.dom c' ∩ 𝒟₁.disk x 1 = 𝒟₁.pt x '' ball 0 1 := by
        ext q
        constructor
        · rintro ⟨-, h2⟩; exact ⟨𝒟₁.chart x q, mem_ball_zero_iff.2 h2.2, pt_chart h2.1⟩
        · rintro ⟨z, hz, rfl⟩
          have hz' := mem_ball_zero_iff.1 hz
          have h3 := pt_mem_disk (𝒟 := 𝒟₁) (x := x) hz'.le hz'
          exact ⟨(mem_dom_iff (disk_subset_cdisk x 1 h3)).2 fun h4 => absurd h0 h4, h3⟩
      rw [h1]
      exact isPreconnected_image_pt (convex_ball _ _).isPreconnected ball_subset_closedBall
    · exact isPreconnected_dom_inter h0
  have hpre' : IsPreconnected (𝒟₁.proj c' '' (𝒟₁.dom c' ∩ 𝒟₁.disk x 1)) := hpre.image _
    ((GluingRel.continuousOn_proj (G := 𝒟₁.plumb c')).mono inter_subset_left)
  -- a point near the boundary of the disc
  have hw : ‖((4 * R : ℝ) : ℂ)‖ = 4 * R := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  set p' := 𝒟.pt x ((4 * R : ℝ) : ℂ) with hp'
  have hp'd : p' ∈ 𝒟.cdisk x (4 * R) := pt_mem_cdisk (by rw [hw]; exact hR1.le) hw.le
  have hp'o : ∀ y, p' ∉ 𝒟.cdisk y (3 * R) := fun y hy => by
    obtain rfl := eq_of_mem (cdisk_mono hR1.le hp'd) (cdisk_mono (by linarith) hy)
    have := hy.2
    rw [hp', chart_pt (by rw [hw]; exact hR1.le), hw] at this
    linarith
  have hp'l := h.mem_lifts_of_off hp'o
  have h2 : 𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R p') ∈ 𝒟₁.proj c' '' (𝒟₁.dom c' ∩ 𝒟₁.disk x 1) :=
    ⟨_, ⟨h.glueMap_dom hp'l, (h.glueMap_mem_disk hp'd hp'l).1⟩, rfl⟩
  exact hpre'.subset_isClopen ⟨hIc, hIo⟩ ⟨_, h2, p', hp'l, rfl⟩ ⟨_, ⟨hq, hin⟩, rfl⟩

/-- **The lifted map defines a map of the glued surfaces.** -/
theorem isLiftMap : IsLiftMap 𝒟 𝒟₁ c c' (lifts 𝒟 c r) (goodLifts 𝒟 c) (glueMap 𝒟 𝒟₁ ψ g R) where
  isOpen := h.isOpen_lifts
  sub := h.lifts_sub
  good_sub := h.goodLifts_sub
  cover _ hp := h.exists_goodLift hp
  maps _ hp := h.glueMap_dom hp
  rel p hp q hq he := by
    rcases (proj_eq_iff (h.lifts_sub hp) (h.lifts_sub hq)).1 he with rfl | ⟨x, hx⟩
    · rfl
    · exact (h.glueMap_rel hp hq hx).proj_eq
  inj p hp q hq he := by
    have hpA := h.goodLifts_sub hp
    have hqA := h.goodLifts_sub hq
    rcases (proj_eq_iff (h.glueMap_dom hpA) (h.glueMap_dom hqA)).1 he with h1 | ⟨x, hx⟩
    · rw [h.glueMap_injOn hpA hqA h1]
    · exact (h.rel_of_glueMap hp hq hx).proj_eq
  surj := h.glueMap_surj

lemma glueMap_marked (i : Fin m) : X.marked i ∈ lifts 𝒟 c r ∧ glueMap 𝒟 𝒟₁ ψ g R (X.marked i) = X.marked i := by
  have h1 : ∀ x, X.marked i ∉ 𝒟.cdisk x (3 * R) := fun x hx =>
    marked_not_mem x i (cdisk_mono (by linarith [h.R_lt, h.R_pos]) hx)
  exact ⟨h.mem_lifts_of_off h1, by rw [h.glueMap_off h1, h.marked]⟩

lemma glueMap_nodal {x : nodalPts X} (h0 : c.at' x = 0) :
    x.1 ∈ lifts 𝒟 c r ∧ glueMap 𝒟 𝒟₁ ψ g R x.1 = x.1 := by
  constructor
  · intro y hy hx
    obtain rfl := eq_of_nodal_mem (cdisk_mono ((h.div_lt hy).trans h.r_lt_one).le hx)
    exact hy h0
  · rw [h.glueMap_disk (self_mem_cdisk x (by linarith [h.R_pos])), 𝒟.zero, h.g_zero x h0, pt_zero]

/-- **The isomorphism of the glued surfaces.** -/
theorem exists_iso : ∃ φ : (𝒟.glueC c k h.agrees).Iso (𝒟₁.glueC c' k' h.agrees'),
    ∀ p ∈ lifts 𝒟 c r, φ.φ (𝒟.proj c p) = 𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R p) := by
  have hn : ∀ x : nodalPts X, c.at' x = 0 →
      𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R x.1) = 𝒟₁.proj c' x.1 ∧
        𝒟₁.proj c' (glueMap 𝒟 𝒟₁ ψ g R (partner x).1) = 𝒟₁.proj c' (partner x).1 := fun x hx => by
    rw [(h.glueMap_nodal hx).2, (h.glueMap_nodal (x := partner x) (by rwa [c.at_partner])).2]
    exact ⟨rfl, rfl⟩
  obtain ⟨φ, hφ⟩ := h.isLiftMap.exists_iso h.agrees h.agrees' (fun p hp => h.glueMap_hol hp)
    (fun i => ⟨by rw [(h.glueMap_marked i).2], (h.glueMap_marked i).1⟩)
    (fun x hx => ⟨(h.glueMap_nodal hx).1, x, (h.zero_iff x).2 hx, hn x hx⟩)
    fun y hy => ⟨y, (h.zero_iff y).1 hy, hn y ((h.zero_iff y).1 hy)⟩
  exact ⟨φ, fun p hp => (hφ _).trans (h.isLiftMap.map_proj hp)⟩

end NeckGluing

end GWMemoir.General
