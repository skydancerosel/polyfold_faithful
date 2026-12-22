import GWMemoir.P1Prop26

/-!
# Limits of the glued objects with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, §2.4 (the glued maps
`⊕_a exp_u(η)`) and Theorem 3.22.  Let `(a_n, η_n)` be points over `0 < |a_n| < 1/2` with
`a_n → a` and `η_n ⇀ η` weakly in `E_{u₀}`, `‖η_n‖ ≤ R`, and let the marked points
`z_n(i) → z(i)` stay in the core.  The maps `M_c ∘ ⊕_{a_n} exp_{u₀}(η_n) ∘ Ψ_{a_n}⁻¹` with the
marked points `Ψ_{a_n}(z_n(i))` have

* for `a = 0` the limit `(S² ⊔ S², z, M_c ∘ exp_{u₀}(η))` (`p1pq_one_zero`);
* for `a ≠ 0` a limit with one component (`p1pq_one_ne`).

## Main results

* `p1pq_WL_NEu`: weak limits in `E_{u₀}`; `P1pqWk`, `p1pq_wk_of_tendsto`;
* `p1pq_pre_conv`: `exp_{u₀}(η_n) → exp_{u₀}(η)` continuously;
* `p1pq_area_zero`: the area vanishes on a component where the map is constant;
* **`p1pq_one_zero`**, **`p1pq_one_ne`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l : Ultrafilter ℕ}

/-! ## 1. Weak convergence -/

/-- **Weak convergence** along `l`. -/
def P1pqWk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : Ultrafilter ℕ) (v : ℕ → E)
    (w : E) : Prop :=
  ∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (v n)) l (𝓝 (f w))

lemma p1pq_wk_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℕ → E} {w : E}
    (h : Tendsto v l (𝓝 w)) : P1pqWk l v w := fun f => (f.continuous.tendsto w).comp h

/-- A convergent sequence is bounded along `l` by any larger bound. -/
lemma p1pq_wk_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : ℕ → E} {w : E} (h : P1pqWk l v w) (T : E →L[ℝ] F) :
    P1pqWk l (fun n => T (v n)) (T w) := fun f => h (f.comp T)

/-! ## 2. The area on a component with constant map -/

/-- **The area of a map vanishes at `x`** if the map is constant on an open and closed set
containing `x`. -/
lemma p1pq_area_zero {m : ℕ} (X : NodalSurface m) (u : X.S → S2) {A : Set X.S} (hA : IsClopen A)
    {x : X.S} (hx : x ∈ A) {q : S2} (h : ∀ y ∈ A, u y = q) : X.area omS2 u x = 0 := by
  have hz : X.surfaceIntegral (fun _ => 0) = 0 := by
    simp [NodalSurface.surfaceIntegral, NodalSurface.chartIntegral]
  unfold NodalSurface.area
  convert hz using 2
  ext y v w
  by_cases hy : y ∈ connectedComponent x
  · have hyA : y ∈ A := hA.connectedComponent_subset hx hy
    have hev : u =ᶠ[𝓝 y] fun _ => q := by
      filter_upwards [hA.isOpen.mem_nhds hyA] with y' hy'
      exact h y' hy'
    simp only [Set.indicator_of_mem hy]
    rw [hev.mfderiv_eq, mfderiv_const]
    change omS2.form (u y) 0 0 = 0
    simp
  · simp [hy]

/-! ## 3. The sections of `E_{u₀}` -/

section NEu

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **Weak limits in `E_{u₀}`.** -/
theorem p1pq_WL_NEu (l : Ultrafilter ℕ) : P1pqWL l ((p1NEuSc hA δ h0 hmono hD) 0) :=
  p1pq_WL_sub (p1pq_WL_blocks (l := l) (p1NAtlas A hA) δ h0 hmono)
    ((blocks (p1NAtlas A hA) δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) 0)
    ((blocks (p1NAtlas A hA) δ h0 hmono).isClosed_levelSub
      (p1n_isScSubspace_Eu hA δ h0 hmono hD).isClosed 0)

/-- **`exp_{u₀}(η_n) → exp_{u₀}(η)` continuously** for `η_n ⇀ η`. -/
theorem p1pq_pre_conv (hδ0 : 0 < δ 0) {v : ℕ → (p1NEuSc hA δ h0 hmono hD) 0}
    {w : (p1NEuSc hA δ h0 hmono hD) 0} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R) (hv : P1pqWk l v w) :
    P1pqU l (fun n => p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (v n)))
      (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD w)) := by
  intro y z hy
  let T : (p1NEuSc hA δ h0 hmono hD) 0 →L[ℝ] (blocks (p1NAtlas A hA) δ h0 hmono) 0 :=
    ((blocks (p1NAtlas A hA) δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) 0).subtypeL
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := fun _ => rfl
  have hT : ∀ x, IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1NEta hA δ h0 hmono hD x) (T x) := fun x => (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have hTw : ∀ f : (blocks (p1NAtlas A hA) δ h0 hmono) 0 →L[ℝ] ℝ,
      Tendsto (fun n => f (T (v n))) l (𝓝 (f (T w))) := p1pq_wk_comp hv T
  have hRT : ∀ n, ‖T (v n)‖ ≤ R := fun n => (hTn _).trans_le (hR n)
  have hc : ∀ x, IsContSection p1NFold (p1NEta hA δ h0 hmono hD x) := fun x =>
    (p1NEta_spec hA δ h0 hmono hD x).1
  clear_value T
  have h1 := p1pq_section_unif contMDiff_p1NFold.continuous hmono hδ0
    (fun n => hc (v n)) (fun n => hT (v n)) (hc w) (hT w) hRT hTw hy
  exact (contMDiff_p1NLocEx.continuous.tendsto _).comp h1

end NEu

/-! ## 4. The marked points before the Möbius normalization -/

/-- **The point `Φ_a(z)`** of the sphere for a point `z` of the core: `y` for `y` on the first
sphere, `χ⁻¹(c(a) σ(p))` for `p` on the second. -/
def p1pqMk (a : ℂ) : S22 → S2 := Sum.elim id fun p => nodeU_chart.symm (nodeSa_c a * sig p)

/-- The inverse of the Möbius map `M_{c(a)}`. -/
def p1pqMinv {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : HolAutS2 :=
  (p1cfMcAut (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).symm

lemma p1pqMinv_φ {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (y : S2) :
    (p1pqMinv ha0 ha).φ y = nodeSa_mobInv (nodeSa_c a) y := by
  have h := (p1cfMcAut (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)).left
    (nodeSa_mobInv (nodeSa_c a) y)
  rw [p1cfMcAut_φ, nodeSa_mob_mobInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)] at h
  exact h

lemma p1pqMinv_mark {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {z : Fin 3 → S22}
    (hc : ∀ i, P1nmInCore (z i)) (i : Fin 3) :
    (p1pqMinv ha0 ha).φ (nodeSaMarkM a z hc i) = p1pqMk a (z i) := by
  rw [p1pqMinv_φ]
  exact nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) _

lemma p1pqMk_inr (a : ℂ) {p : S2} (hp : p ≠ pt 2) : p1pqMk a (Sum.inr p) = p1cgTheta a p := by
  change nodeU_chart.symm (nodeSa_c a * sig p) = _
  by_cases h : p = -pt 2
  · rw [h, nodeSa_sig_neg_pt2, mul_zero, nodeSa_chi_symm_zero, p1cgTheta, gwIso_R_neg_pt2]
    exact (p1cgSc_pt2 a).symm
  · rw [p1cgTheta_of a h fun h' => hp ((nodeSa_chi_eq_zero_iff h).1 h'),
      nodeSa_sig_eq_inv h hp, div_eq_mul_inv]

lemma p1pq_core_disc {z : S22} (h : P1nmInCore z) :
    ¬ nodeSa_disc (Sum.elim id id z) := by
  rcases z with y | y
  · intro hd
    exact h.1 ((nodeSa_mem_Dx y).2 hd)
  · intro hd
    exact h.2 ((nodeSa_mem_Dy y).2 hd)

/-- **The marked points of a sequence**: `z_n(i) → z(i)` on the same sphere, off the node. -/
def P1pqMarks (l : Ultrafilter ℕ) (z : ℕ → Fin 3 → S22) (z₀ : Fin 3 → S22) : Prop :=
  ∀ i, (∃ (y : ℕ → S2) (y₀ : S2), y₀ ≠ pt 2 ∧ Tendsto y l (𝓝 y₀) ∧ z₀ i = Sum.inl y₀ ∧
      ∀ n, z n i = Sum.inl (y n)) ∨
    ∃ (y : ℕ → S2) (y₀ : S2), y₀ ≠ pt 2 ∧ Tendsto y l (𝓝 y₀) ∧ z₀ i = Sum.inr y₀ ∧
      ∀ n, z n i = Sum.inr (y n)

/-! ## 5. The limits -/

section One

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad hA δ h0 hmono hD c r)
  {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (hah : ∀ n, ‖a n‖ < 1 / 2)
  {v : ℕ → (p1NEuSc hA δ h0 hmono hD) 0} {w : (p1NEuSc hA δ h0 hmono hD) 0}
  (hv : ∀ n, ‖v n‖ ≤ r) (hvw : P1pqWk l v w) (hw : ‖w‖ < r)
  {z : ℕ → Fin 3 → S22} (hc : ∀ n i, P1nmInCore (z n i)) {z₀ : Fin 3 → S22}
  (hz₀ : Injective z₀) (hc₀ : ∀ i, P1nmInCore (z₀ i)) (hz : P1pqMarks l z z₀)

local notation "W₀" => p1NPre p1NLoc (p1NEta hA δ h0 hmono hD w)

include hR hw in
lemma p1pq_pre_continuous : Continuous W₀ := by
  have h := (contMDiff_p1MobInv_left c).continuous.comp (hR.zero w hw).1.continuous
  refine h.congr fun x => ?_
  exact p1MobInv_p1Mob c _

lemma p1pq_pre_ghost (y : S2) (hw : P1NGluAdm p1NLoc 1 (δ 0) (p1NEta hA δ h0 hmono hD w)) :
    W₀ (Sum.inr y) ≠ -pt 2 := by
  obtain ⟨ζ, hN⟩ := hw.neck
  have h := (p1NLoc_affine).2 (pt 2) (p1NEta hA δ h0 hmono hD w (Sum.inr y))
    (p1ng_mem_source (pt_ne_neg 2)) (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)
    (by
      rw [tangentCoordChange_self (p1ng_mem_source (pt_ne_neg 2)), ← hN.ghost]
      exact hN.small _)
  exact p1cg_ne_of_mem_source h.2.1

lemma p1pq_pre_main {y : S2} (hy : y ≠ -pt 2) (h1 : ‖nodeU_chart y‖ < 1 / 2) :
    W₀ (Sum.inl y) ≠ -pt 2 := by
  rw [p1nc_main_chart _ (p1ng_mem_source hy) (by rw [p1ng_norm_phi hy]; linarith)]
  exact p1ng_symm_ne _

include hR hw in
/-- The map is not constant on the first sphere. -/
lemma p1pq_pre_ne : ∃ y y', p1Mob c (W₀ (Sum.inl y)) ≠ p1Mob c (W₀ (Sum.inl y')) := by
  by_contra h
  push Not at h
  have h1 := (hR.zero w hw).2.main (pt 0)
  rw [p1pq_area_zero twoSpheres (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD w))
    (A := range (Sum.inl : S2 → S22)) (q := p1Mob c (W₀ (Sum.inl (pt 0))))
    isClopen_range_inl (mem_range_self _) (by rintro _ ⟨y, rfl⟩; exact h y (pt 0))] at h1
  exact lt_irrefl _ h1

/-- The sequence of maps. -/
abbrev p1pqOneU (β : ℝ → ℝ) (c : p1Conf3) (a : ℕ → ℂ) (v : ℕ → (p1NEuSc hA δ h0 hmono hD) 0)
    (n : ℕ) : S2 → S2 := p1NMapSa p1NLoc c β (a n) (p1NEta hA δ h0 hmono hD (v n))

include ha0 hah in
lemma p1pq_oneU (n : ℕ) (y : S2) : p1pqOneU β c a v n y =
    p1Mob c (p1NGl β (a n) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (v n)))
      ((p1pqMinv (ha0 n) (hah n)).φ y)) := by
  rw [p1pqMinv_φ]; rfl

include hδ0 hβ hR ha0 hah hv hvw hw hz₀ hz in
/-- **The limit for `a_n → 0`** is the nodal object `(S² ⊔ S², z, M_c ∘ exp_{u₀}(η))`. -/
theorem p1pq_one_zero {d : ℝ} (ha : Tendsto a l (𝓝 0)) (hone : ∀ i j y y', z₀ i = Sum.inl y →
    z₀ j = Sum.inl y' → i = j) {α : StableMap omS2 3 3 d} {hn}
    (hα : α.dom = twoSpheres.setMarked z₀ hz₀ hn)
    (hu : HEq α.u (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD w))) :
    P1pqNod l (p1pqOneU β c a v) (fun n => nodeSaMarkM (a n) (z n) (hc n)) α := by
  set lA : Fin 3 → S2 := fun i => Sum.elim id (fun _ => pt 2) (z₀ i) with hlA
  set lG : Fin 3 → S2 := fun i => Sum.elim (fun _ => pt 2) id (z₀ i) with hlG
  have hadm := hR.glu w hw
  have hmA : ∀ i, Tendsto (fun n => (p1pqMinv (ha0 n) (hah n)).φ
      (nodeSaMarkM (a n) (z n) (hc n) i)) l (𝓝 (lA i)) := by
    intro i
    simp only [p1pqMinv_mark]
    rcases hz i with ⟨y, y₀, hy₀, hy, e₀, e⟩ | ⟨y, y₀, hy₀, hy, e₀, e⟩
    · simp only [hlA, e, e₀]; exact hy
    · simp only [hlA, e, e₀]
      refine (p1pq_Theta_sep ha0 ha hy hy₀).congr' ?_
      filter_upwards [hy.eventually (isOpen_ne.mem_nhds hy₀)] with n hn
      exact (p1pqMk_inr _ hn).symm
  have hmG : ∀ i, Tendsto (fun n => p1cgTheta (a n) ((p1pqMinv (ha0 n) (hah n)).φ
      (nodeSaMarkM (a n) (z n) (hc n) i))) l (𝓝 (lG i)) := by
    intro i
    simp only [p1pqMinv_mark]
    rcases hz i with ⟨y, y₀, hy₀, hy, e₀, e⟩ | ⟨y, y₀, hy₀, hy, e₀, e⟩
    · simp only [hlG, e, e₀]; exact p1pq_Theta_sep ha0 ha hy hy₀
    · simp only [hlG, e, e₀]
      refine hy.congr fun n => ?_
      have := p1pq_core_disc (hc n i)
      rw [e n] at this
      exact (p1cgTheta_core2 (a n) this).symm
  have hside : ∀ i, (lA i = pt 2 ∧ lG i ≠ pt 2) ∨ (lA i ≠ pt 2 ∧ lG i = pt 2) := by
    intro i
    rcases hz i with ⟨y, y₀, hy₀, -, e₀, -⟩ | ⟨y, y₀, hy₀, -, e₀, -⟩
    · right; simp only [hlA, hlG, e₀]; exact ⟨hy₀, rfl⟩
    · left; simp only [hlA, hlG, e₀]; exact ⟨rfl, hy₀⟩
  have hinj : Injective lG := by
    intro i j hij
    rcases hz i with ⟨y, y₀, hy₀, -, e₀, -⟩ | ⟨y, y₀, hy₀, -, e₀, -⟩ <;>
    rcases hz j with ⟨y', y₀', hy₀', -, e₀', -⟩ | ⟨y', y₀', hy₀', -, e₀', -⟩
    · exact hone i j _ _ e₀ e₀'
    · simp only [hlG, e₀, e₀'] at hij; exact absurd hij.symm hy₀'
    · simp only [hlG, e₀, e₀'] at hij; exact absurd hij hy₀
    · simp only [hlG, e₀, e₀'] at hij
      exact hz₀ (by rw [e₀, e₀']; exact congrArg _ hij)
  refine Or.inl ⟨p1pqT1Of hβ ha0 ha (p1pq_pre_conv hδ0 hv hvw) (p1pq_pre_continuous hR hw)
    (p1NPre_matching p1NLoc (p1NEta_spec hA δ h0 hmono hD w).2.1)
    (fun y => p1pq_pre_ghost y hadm) (contMDiff_p1Mob_left c).continuous
    (fun n => p1pqMinv (ha0 n) (hah n)) (p1pq_oneU ha0 hah) lA lG hmA hmG hinj hside
    (p1pq_pre_ne hR hw), z₀, hz₀, hn, hα, hu.trans (heq_of_eq ?_), fun i => ?_⟩
  · funext x
    rcases x with x | x <;> rfl
  · change (lA i = pt 2 ∧ z₀ i = Sum.inr (lG i)) ∨ (lG i = pt 2 ∧ z₀ i = Sum.inl (lA i))
    rcases hz i with ⟨y, y₀, hy₀, -, e₀, -⟩ | ⟨y, y₀, hy₀, -, e₀, -⟩
    · right; simp only [hlA, hlG, e₀]; exact ⟨rfl, rfl⟩
    · left; simp only [hlA, hlG, e₀]; exact ⟨rfl, rfl⟩

include hδ0 hβ hR ha0 hah hv hvw hw hz₀ hc₀ hz in
/-- **For `a_n → a ≠ 0` there is a limit with one component.** -/
theorem p1pq_one_ne {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (hah₀ : ‖a₀‖ < 1 / 2) (ha : Tendsto a l (𝓝 a₀)) :
    Nonempty (P1pqT0 l (p1pqOneU β c a v) (fun n => nodeSaMarkM (a n) (z n) (hc n))) := by
  have hadm := hR.glu w hw
  have hsm := p1ng_small_of p1nf_small ha₀ hah₀
  have hW₀c := p1pq_pre_continuous hR hw
  have hgl : Continuous (p1NGl β a₀ W₀) :=
    p1cg_continuous_gl hβ a₀ hW₀c (r := 1 / 2) (by linarith)
      (fun y hy h => p1pq_pre_main hy h) (fun y => p1pq_pre_ghost y hadm)
  have hconv := p1pq_gl_fixed hβ ha₀ ha ha0 (p1pq_pre_conv hδ0 hv hvw) (r := 1 / 2) (by linarith)
    (fun y hy h => p1pq_pre_main hy h) (fun y => p1pq_pre_ghost y hadm)
  have hg := (contMDiff_p1Mob_left c).continuous
  refine ⟨p1pqT0OfU (fun n => p1pqMinv (ha0 n) (hah n))
    (V := fun n y => p1Mob c (p1NGl β (a n)
      (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (v n))) y))
    (v := fun y => p1Mob c (p1NGl β a₀ W₀ y)) (p1pq_oneU ha0 hah)
    (fun y z hy => (hg.tendsto _).comp (hconv y z hy)) (hg.comp hgl)
    (fun i => p1pqMk a₀ (z₀ i)) (fun i => ?_) fun i j hij => ?_⟩
  · simp only [p1pqMinv_mark]
    rcases hz i with ⟨y, y₀, hy₀, hy, e₀, e⟩ | ⟨y, y₀, hy₀, hy, e₀, e⟩
    · simp only [e, e₀]; exact hy
    · simp only [e, e₀]
      rw [p1pqMk_inr _ hy₀]
      refine (p1pq_Theta_tendsto ha₀ ha ha0 hy).congr' ?_
      filter_upwards [hy.eventually (isOpen_ne.mem_nhds hy₀)] with n hn
      exact (p1pqMk_inr _ hn).symm
  · have h : nodeSa_Phi a₀ (Sum.inl ⟨z₀ i, hc₀ i⟩) = nodeSa_Phi a₀ (Sum.inl ⟨z₀ j, hc₀ j⟩) := hij
    exact hz₀ (congrArg Subtype.val (Sum.inl_injective ((nodeSa_Phi_bijective ha₀ hah₀).1 h)))

end One

end GWMemoir
