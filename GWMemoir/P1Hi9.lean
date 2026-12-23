import GWMemoir.P1Hi8

/-!
# Every stable map with a triple point lies in a chart at a twisted centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13, for the maps to `ℙ¹` of degree one on two spheres with the three marked points on the ghost
sphere.

* **`p1hi_sepT`**: the separation conditions of `P1hgRad` with one constant for all centres near a
  given map of the main sphere;
* `P1hiLow f q`: the lower bound `c|p - ψ(q)|` for the distance of the values of `f` from `f(q)`;
  **`p1hi_sigT`**: the slice condition for all twists with values in a compact set;
* **`p1hi_ok_unifT`**: the radius of the charts is bounded below along the centres of a stable map;
  the bound of the gluing parameter depends on the twist;
* `p1hi_exists_reg_pt`: regular points of a map of class `(3, δ)` with the value outside a finite
  set; `p1hi_low_comp`: the lower bound after a Möbius map of the domain;
* **`p1hi_mem_chart_trip`**: every stable map with a triple point is, up to an automorphism of the
  domain, a point of a chart at a twisted centre over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))
local notation "𝕊" => p1jcSph jStd

/-! ## 1. Separation on the glued spheres -/

section Sep

variable {f : S2 → S2} (h : P1hiRig f)

include h in
/-- **Separation with the constant of `f`**: for all twists `T` whose centre is near `f` on the main
sphere the conditions `sep0`, `sep` of `P1hgRad` hold with one constant `κ`; only the bound of the
gluing parameter depends on `T`. -/
theorem p1hi_sepT {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, ∀ T : P1hdTw twoSpheres,
    (∀ z, dist (p1hfV T (Sum.inl z)) (f z) ≤ κ) →
    (∀ m : HolAutS2, m.φ (pt 2) = pt 2 →
      (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
      ∃ z : S2, 2 * κ ≤ dist (p1hfV T (Sum.inl (m.φ z))) (p1hfV T (Sum.inl z))) ∧
    ∀ {lam κ₀ : ℂ} {t : ℝ}, (∀ k ∈ closedBall κ₀ t, P1TripLam lam k) →
      ∃ s > 0, ∀ a a' : ℂ, a ≠ 0 → ‖a‖ < s → a' ≠ 0 → ‖a'‖ < s →
      ∀ k ∈ closedBall κ₀ t, ∀ k' ∈ closedBall κ₀ t, ∀ m : HolAutS2, m.φ (pt 2) = pt 2 →
      m.φ (nodeU_chart.symm (nodeSa_c a / lam)) = nodeU_chart.symm (nodeSa_c a' / lam) →
      m.φ (nodeU_chart.symm (nodeSa_c a / (lam * k))) =
        nodeU_chart.symm (nodeSa_c a' / (lam * k')) →
      (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
      ∃ z, 2 * κ ≤ dist (p1hgU T a' (m.φ z)) (p1hgU T a z) := by
  obtain ⟨τ, hτ, hsep⟩ := h.sep0 hε
  obtain ⟨τ', hτ', hosc⟩ := h.osc
  set κ := min (τ / 3) (τ' / 4) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have k1 : κ ≤ τ / 3 := min_le_left _ _
  have k2 : κ ≤ τ' / 4 := min_le_right _ _
  refine ⟨κ, hκ0, fun T hT => ⟨fun m m2 hm => ?_, fun {lam κ₀ t} hlam => ?_⟩⟩
  · obtain ⟨z, hz⟩ := hsep m m2 (hm.imp le_of_lt le_of_lt)
    refine ⟨z, ?_⟩
    have h1 := dist_triangle4 (f (m.φ z)) (p1hfV T (Sum.inl (m.φ z))) (p1hfV T (Sum.inl z)) (f z)
    have h2 := hT (m.φ z)
    rw [dist_comm] at h2
    linarith [hT z]
  by_contra hcon
  push Not at hcon
  choose a a' ha0 ha ha0' ha' k hk k' hk' m hm2 e1 e2 hm hd using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hat : Tendsto a l (𝓝 0) := squeeze_zero_norm (fun n => (ha n).le) ht
  have hat' : Tendsto a' l (𝓝 0) := squeeze_zero_norm (fun n => (ha' n).le) ht
  have key : ∀ (y : ℕ → S2) {p q : S2}, Tendsto (fun n => p1hgU T (a n) (y n)) l (𝓝 p) →
      Tendsto (fun n => p1hgU T (a' n) ((m n).φ (y n))) l (𝓝 q) → dist q p ≤ 2 * κ :=
    fun y p q hp hq => le_of_tendsto (hq.dist hp) (Eventually.of_forall fun n => (hd n _).le)
  -- `V` is not near a constant
  have hnc : ∀ (c : S2) (F : Finset S2),
      ¬ ∀ z, z ∉ F → dist (p1hfV T (Sum.inl z)) c ≤ 2 * κ := fun c F h' => by
    obtain ⟨z, hz, h1⟩ := hosc c F
    have h2 := dist_triangle_left (f z) c (p1hfV T (Sum.inl z))
    linarith [h' z hz, hT z]
  have h2 : Tendsto (fun n => (m n).φ (pt 2)) l (𝓝 (pt 2)) := by
    simp only [hm2]; exact tendsto_const_nhds
  rcases p1pq_dich l m with ⟨φ, hφ⟩ | ⟨p, b, hab⟩
  · have f2 : φ.φ (pt 2) = pt 2 := tendsto_nhds_unique (hφ _ _ tendsto_const_nhds) h2
    have hV : ∀ y, dist (p1hfV T (Sum.inl (φ.φ y))) (p1hfV T (Sum.inl y)) ≤ 2 * κ := fun y => by
      by_cases hy : y = pt 2
      · rw [hy, f2, dist_self]; positivity
      · exact key (fun _ => y) (p1hg_U_far ha0 hat tendsto_const_nhds hy)
          (p1hg_U_far ha0' hat' (hφ _ _ tendsto_const_nhds) fun e =>
            hy (p1prop_aut_injective φ (e.trans f2.symm)))
    have hmv : ε ≤ dist (φ.φ (pt 0)) (pt 0) ∨ ε ≤ dist (φ.φ (pt 1)) (pt 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      have e1 : ∀ p : S2, dist (φ.φ p) p < ε → ∀ᶠ n in (l : Filter ℕ), dist ((m n).φ p) p < ε :=
        fun p hp => ((hφ _ _ tendsto_const_nhds).dist tendsto_const_nhds).eventually
          (gt_mem_nhds hp)
      obtain ⟨n, h3, h4⟩ := ((e1 _ hc.1).and (e1 _ hc.2)).exists
      rcases hm n with h | h
      · exact absurd h3 (not_lt.2 h.le)
      · exact absurd h4 (not_lt.2 h.le)
    obtain ⟨z, hz⟩ := hsep φ f2 hmv
    have h1 := dist_triangle4 (f (φ.φ z)) (p1hfV T (Sum.inl (φ.φ z))) (p1hfV T (Sum.inl z)) (f z)
    have h3 := hT (φ.φ z)
    rw [dist_comm] at h3
    linarith [hT z, hV z]
  by_cases hp2 : p = pt 2
  swap
  · have hb : b = pt 2 := tendsto_nhds_unique (hab _ _ tendsto_const_nhds (Ne.symm hp2)) h2
    subst hb
    have hs := hab.symm
    refine hnc (p1hfV T (Sum.inl p)) {pt 2} fun z hz => ?_
    have hz' : z ≠ pt 2 := by simpa using hz
    have h3 : Tendsto (fun n => (m n).ψ z) l (𝓝 p) := hs _ _ tendsto_const_nhds hz'
    refine key (fun n => (m n).ψ z) (p1hg_U_far ha0 hat h3 hp2) ?_
    simp only [HolAutS2.right]
    exact p1hg_U_far ha0' hat' tendsto_const_nhds hz'
  subst hp2
  by_cases hb : b = pt 2
  swap
  · refine hnc (p1hfV T (Sum.inl b)) {pt 2} fun z hz => ?_
    have hz' : z ≠ pt 2 := by simpa using hz
    rw [dist_comm]
    exact key (fun _ => z) (p1hg_U_far ha0 hat tendsto_const_nhds hz')
      (p1hg_U_far ha0' hat' (hab _ _ tendsto_const_nhds hz') hb)
  subst hb
  -- the maps of the ghost sphere
  obtain ⟨κ₁, hκ₁, hl1⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall κ₀ t) hk
  obtain ⟨κ₂, hκ₂, hl2⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall κ₀ t) hk'
  have hl0 : lam ≠ 0 := p1tco_lam_ne_zero (hlam _ hκ₁)
  let g : ℕ → HolAutS2 := fun n =>
    p1MAutComp (p1pqThAut (a n)) (p1MAutComp (m n) (p1pqThAut (a' n)))
  have hg : ∀ n y, (g n).φ y = p1cgTheta (a' n) ((m n).φ (p1cgTheta (a n) y)) := fun n y => rfl
  have hinj : ∀ {κ : ℂ}, P1TripLam lam κ → Injective (![-pt 2, nodeU_chart.symm lam,
      nodeU_chart.symm (lam * κ)] : Fin 3 → S2) := fun h =>
    p1so_inj3 (nodeSa_chi_symm_ne _).symm (nodeSa_chi_symm_ne _).symm
      (p1td_ghost_ne hl0 h.2.1)
  have hdd : ∀ (b : ℂ) {w : ℂ}, w ≠ 0 →
      p1cgTheta b (nodeU_chart.symm (nodeSa_c b / w)) = nodeU_chart.symm w := fun b w hw => by
    rw [← p1cgTheta_chi b hw, p1hg_theta_theta]
  obtain ⟨φ, hφ, -⟩ := p1pq_cv_three (Φ := g) (l := l)
    (x := fun n => ![-pt 2, nodeU_chart.symm lam, nodeU_chart.symm (lam * k n)])
    (hinj (hlam _ hκ₁)) (hinj (hlam _ hκ₂))
    (fun i => by
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact p1pq_chi_symm_tendsto (hl1.const_mul lam))
    (fun i => by
      fin_cases i
      · refine tendsto_const_nhds.congr fun n => ?_
        change (-pt 2 : S2) = (g n).φ (-pt 2)
        rw [hg, p1hg_theta_neg, hm2, p1cgTheta_pt2]
      · refine tendsto_const_nhds.congr fun n => ?_
        change nodeU_chart.symm lam = (g n).φ (nodeU_chart.symm lam)
        rw [hg, p1cgTheta_chi _ hl0, e1, hdd _ hl0]
      · refine (p1pq_chi_symm_tendsto (hl2.const_mul lam)).congr fun n => ?_
        change nodeU_chart.symm (lam * k' n) = (g n).φ (nodeU_chart.symm (lam * k n))
        rw [hg, p1cgTheta_chi _ (mul_ne_zero hl0 (hlam _ (hk n)).1), e2,
          hdd _ (mul_ne_zero hl0 (hlam _ (hk' n)).1)])
  refine hnc (p1hfV T (Sum.inr (φ.φ (pt 2)))) {pt 2} fun z hz => ?_
  have hz' : z ≠ pt 2 := by simpa using hz
  rw [dist_comm]
  refine key (fun _ => z) (p1hg_U_far ha0 hat tendsto_const_nhds hz')
    (p1hg_U_node (hab _ _ tendsto_const_nhds hz') ?_)
  refine (hφ _ _ (p1hg_theta_tendsto ha0 hat hz')).congr fun n => ?_
  rw [hg, p1hg_theta_theta]

end Sep

/-! ## 2. Charts of a uniform size -/

section Size

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The lower bound at a point `q`** of a map of the main sphere. -/
def P1hiLow (f : S2 → S2) (q : S2) : Prop :=
  ∃ c > 0, ∃ t > 0, ∀ p ∈ ball (ψm q) t, c * ‖p - ψm q‖ ≤
    ‖((f ((ψm).symm p) : S2) : E3) - (f q : S2)‖

/-- **The slice condition of the charts at the twists of a compact set**, at a slice point `q`. -/
theorem p1hi_sigT (hs0 : ∀ j, 0 ≤ A.s0 j) {q : S2} (hq : q ≠ pt 2) (hn : ‖ψm q‖ ≤ 2)
    {K : Set p1Conf3} (hK : IsCompact K) {u : S22 → S2}
    (hlow : P1hiLow (fun z => u (Sum.inl z)) q) :
    ∃ ε > 0, ∃ r > 0, ∀ T : P1hdTw twoSpheres, (∀ z, T.c z ∈ K) →
      ∀ x₀ : (p1NEuSc hA δ h0 hmono hD) 0, ‖x₀‖ < r → p1NEta hA δ h0 hmono hD x₀ (Sum.inl q) = 0 →
      p1hfMap0 T (p1NEta hA δ h0 hmono hD x₀) = u →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV T (Sum.inl z)) q) ∧
      ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → p1NEta hA δ h0 hmono hD x (Sum.inl q) = 0 →
        ∀ z : S2, dist z q ≤ ε →
        p1hfMap0 T (p1NEta hA δ h0 hmono hD x) (Sum.inl z) = p1hfV T (Sum.inl q) → z = q := by
  obtain ⟨c, hc, t, ht, hlow⟩ := hlow
  obtain ⟨ε, hε, ε₁, hε₁, H⟩ := p1hi_sig_abs hq hK hc ht
  obtain ⟨r, hr, hfar⟩ := p1np_exists_far4 hA δ h0 hmono hs0 hε₁
  have hN : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      p1NEta hA δ h0 hmono hD x (Sum.inl q) = 0 →
      P1hiNearId q ε₁ fun y : S2 => p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl y) :=
    fun x hx hz => by
      obtain ⟨hcs, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
      refine p1hi_near_of hn ?_ hq (hfar _ x.1 hcs hrep hx)
      change p1NLoc.ex ⟨p1NFold (Sum.inl q), _⟩ = q
      rw [hz]; exact p1NLoc.ex_zero _
  refine ⟨ε, hε, r, hr, fun T hT x₀ hx₀ hz₀ hu => ?_⟩
  have hW := hN x₀ hx₀ hz₀
  have hu' : ∀ z : S2, p1Mob (T.c (Sum.inl z))
      (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x₀) (Sum.inl z)) = u (Sum.inl z) := fun z =>
    congrFun hu (Sum.inl z)
  have huq : p1Mob (T.c (Sum.inl q)) q = u (Sum.inl q) :=
    (congrArg (p1Mob (T.c (Sum.inl q))) (P1hiNearId.base hq hW).symm).trans (hu' q)
  obtain ⟨h1, h2⟩ := H (fun z => T.c (Sum.inl z)) (p1hf_smooth_inl T) (fun z => hT _) _ hW
    (fun p hp => by
      have h3 := hlow p hp
      rw [huq, hu']; exact h3)
  exact ⟨h1, fun x hx hz z hzq hval => h2 _ (hN x hx hz) z hzq hval⟩

/-- **The radius of the charts at a triple point is bounded below along the centres of a stable
map.**  Let `u` be a map of class `(3, δ₀)` on two spheres, of areas `∫ ω` and `0`, with the lower
bound at `e₀` and `e₁`; let `K` be a compact set of triples.  There is `r₀ > 0` such that for every
twist `T` with values in `K` with `u = T · ex_{u₀}(η_{x₀})`, `‖x₀‖ < r₀`, `η_{x₀}(e₀) = 0`, and for every
closed disc of moduli in `Λ_l`, the conditions `P1hgOK` of a chart at the centre `T · u₀` hold for all
radii `r ≤ r₀` of the sections and all small bounds `s` of the gluing parameter. -/
theorem p1hi_ok_unifT (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    {u : S22 → S2} (hreg : P1jcReg twoSpheres 3 (δ 0) u)
    (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA)
    (hghost : twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0)
    (hl0 : P1hiLow (fun z => u (Sum.inl z)) (pt 0)) (hl1 : P1hiLow (fun z => u (Sum.inl z)) (pt 1))
    {K : Set p1Conf3} (hK : IsCompact K) :
    ∃ r₀ > 0, ∀ T : P1hdTw twoSpheres, (∀ z, T.c z ∈ K) →
      ∀ x₀ : (p1NEuSc hA δ h0 hmono hD) 0, ‖x₀‖ < r₀ →
      p1NEta hA δ h0 hmono hD x₀ (Sum.inl (pt 0)) = 0 →
      p1hfMap0 T (p1NEta hA δ h0 hmono hD x₀) = u → ∀ {l κ₀ : ℂ} {t : ℝ} (ht : 0 < t),
      (∀ k ∈ closedBall κ₀ t, P1TripLam l k) →
      ∃ (s₁ s₀ : ℝ) (_ : 0 < s₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ s₀ →
        P1hgOK hA δ h0 hmono hD
          { A := T, l := l, κ₀ := κ₀, t := t, tpos := ht, r := r, pos := hr, s := s, spos := hs,
            s₁ := s₁ } := by
  have hs0' : ∀ j, 0 ≤ A.s0 j := fun j => zero_le_one.trans (hs0 j)
  obtain ⟨r₁, h₁⟩ := p1nf_exists_rad hA δ h0 hmono hD hs0 hδ0 hδ p1Std
  obtain ⟨ε₀, hε₀, ρ₀, hρ₀, hsig0⟩ := p1hi_sigT hA δ h0 hmono hD hs0' pt0_ne_pt2 p1hg_norm_psi_pt0
    hK hl0
  obtain ⟨ε₁, hε₁, ρ₁, hρ₁, hsig1⟩ := p1hi_sigT hA δ h0 hmono hD hs0' p1np_pt1_ne_pt2
    p1np_norm_psi_pt1.le hK hl1
  obtain ⟨c₀, hc₀, hfar0⟩ := p1hf_far_nhds pt0_ne_pt2
  obtain ⟨c₁, hc₁, hfar1⟩ := p1hf_far_nhds p1np_pt1_ne_pt2
  obtain ⟨ε₂, hε₂, hfar0'⟩ := Metric.eventually_nhds_iff.1 hfar0
  obtain ⟨ε₃, hε₃, hfar1'⟩ := Metric.eventually_nhds_iff.1 hfar1
  obtain ⟨ε, hε, le0, le1, le2, le3⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε < ε₂ ∧ ε < ε₃ := by
    refine ⟨min (min ε₀ ε₁) (min ε₂ ε₃) / 2,
      half_pos (lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃)), ?_⟩
    have a0 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have a1 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    have a2 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
    have a3 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hm : 0 < min (min ε₀ ε₁) (min ε₂ ε₃) := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨κ', hκ', hsep⟩ := p1hi_sepT (p1hi_rig_two hreg hδ0 hδ.le hmain) hε
  set κ := min κ' 1 with hκdef
  have hκ : 0 < κ := lt_min hκ' one_pos
  have k0 : κ ≤ κ' := min_le_left _ _
  have k2 : κ ≤ 1 := min_le_right _ _
  obtain ⟨e, he, hmod⟩ := p1hi_mod hK hκ
  obtain ⟨r₃, hr₃, hclo0⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc he
  obtain ⟨r₄, hr₄, hclo⟩ := p1c8_eta_gl_close hA δ h0 hmono hD (half_pos he)
  obtain ⟨R, hR, b1, b2, b3, b4, b5⟩ : ∃ R > 0, R ≤ r₁ ∧ R ≤ ρ₀ ∧ R ≤ ρ₁ ∧ R ≤ r₃ ∧ R ≤ r₄ := by
    refine ⟨min r₁ (min ρ₀ (min ρ₁ (min r₃ r₄))), ?_, ?_⟩
    · exact lt_min h₁.pos (lt_min hρ₀ (lt_min hρ₁ (lt_min hr₃ hr₄)))
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨R, hR, fun T hT x₀ hx₀ hz₀ hu l κ₀ t ht hlam => ?_⟩
  have hnear : ∀ y : S22, dist (u y) (p1hfV T y) < κ := fun y => by
    rw [← hu]; exact hmod _ (hT y) _ _ (hclo0 x₀ (hx₀.trans_le b4) y)
  have harea : ∀ z : twoSpheres.S, twoSpheres.area omS2 u z = twoSpheres.area omS2 (p1hfV T) z :=
    fun z => p1hf_area_near hreg hδ0 hδ.le z (fun y => (p1hfV_smooth T y).of_le (by simp))
      (fun y _ => (hnear y).trans_le k2) fun y hy z' hz' => p1hf_nodal_eq _ z y z' hy hz'
  obtain ⟨hsn, hsg⟩ := hsep T fun z => by
    rw [dist_comm]; exact (hnear (Sum.inl z)).le.trans k0
  obtain ⟨τ₁, hτ₁, hsep1⟩ := hsg hlam
  obtain ⟨i0, hsig0⟩ := hsig0 T hT x₀ (hx₀.trans_le b2) hz₀ hu
  obtain ⟨i1, hsig1⟩ := hsig1 T hT x₀ (hx₀.trans_le b3) (p1NEta_spec hA δ h0 hmono hD x₀).2.2.2 hu
  obtain ⟨ρ, hρ⟩ := p1hf_exists_flat T
  obtain ⟨ρ₂, hρ₂0, f1, f2, f3⟩ : ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ρ₂ ≤ c₀ ∧ ρ₂ ≤ c₁ :=
    ⟨min ρ (min c₀ c₁), lt_min hρ.pos (lt_min hc₀ hc₁), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨s₁, hs₁, hs₁ρ⟩ : ∃ s₁, 0 ≤ s₁ ∧ p1hfRho s₁ ≤ ρ₂ := by
    refine ⟨max 0 (-Real.log ρ₂), le_max_left _ _, ?_⟩
    rw [p1hfRho, ← Real.le_log_iff_exp_le hρ₂0]
    have h1 := le_max_right 0 (-Real.log ρ₂)
    have h2 := le_max_left 0 (-Real.log ρ₂)
    nlinarith [Real.pi_gt_three]
  obtain ⟨s₃, hs₃, hlen⟩ := Neck.Trans257.germ257_len_ge (2 * (s₁ + 1))
  obtain ⟨S, hS, d5, d6, d7⟩ : ∃ S > 0, S ≤ r₄ ∧ S ≤ s₃ ∧ S ≤ τ₁ :=
    ⟨min r₄ (min s₃ τ₁), lt_min hr₄ (lt_min hs₃ hτ₁), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨s₁, S, hS, fun r s hr hs hrr hss => ⟨κ, e, ε, ?_⟩⟩
  exact
    { rad := h₁.mono hr (hrr.trans b1)
      wt := hδ
      cls_main := (harea _).symm.trans hmain
      cls_ghost := (harea _).symm.trans hghost
      inj := by
        rintro q (rfl | rfl)
        · exact i0
        · exact i1
      len := hs₁
      flat := hρ.mono (p1hfRho_pos s₁) (hs₁ρ.trans f1)
      thin := fun a ha0 ha => by
        have := hlen a ha0 (ha.trans_le (hss.trans d6))
        linarith
      κpos := hκ
      κle := k2
      mod := fun y w w' hw => hmod _ (hT y) w w' hw
      clo0 := fun x hx y => hclo0 x (hx.trans_le (hrr.trans b4)) y
      clo := fun hβ a ha0 ha x hx y =>
        hclo hβ a ha0 (ha.trans_le (hss.trans d5)) x (hx.trans_le (hrr.trans b5)) y
      εpos := hε.le
      far := by
        rintro q (rfl | rfl) z hz
        · exact (hfar0' (hz.trans_lt le2)).mono (hs₁ρ.trans f2)
        · exact (hfar1' (hz.trans_lt le3)).mono (hs₁ρ.trans f3)
      sig := by
        rintro q (rfl | rfl) x hx hη z hz hval
        · exact hsig0 x (hx.trans_le (hrr.trans b2)) hη z (hz.trans le0) hval
        · exact hsig1 x (hx.trans_le (hrr.trans b3)) hη z (hz.trans le1) hval
      sep0 := fun m m2 hm' => by
        obtain ⟨z, hz⟩ := hsn m m2 hm'
        exact ⟨z, (mul_le_mul_of_nonneg_left k0 zero_le_two).trans hz⟩
      sep := fun a a' ha0 ha ha0' ha' k hk k' hk' m m2 m3 m4 hm' => by
        obtain ⟨z, hz⟩ := hsep1 a a' ha0 (ha.trans_le (hss.trans d7)) ha0'
          (ha'.trans_le (hss.trans d7)) k (ball_subset_closedBall hk) k'
          (ball_subset_closedBall hk') m m2 m3 m4 hm'
        exact ⟨z, (mul_le_mul_of_nonneg_left k0 zero_le_two).trans hz⟩
      lam := fun k hk => hlam k (ball_subset_closedBall hk) }

end Size

/-! ## 3. Slice points -/

section Slice

/-- **Regular points**: a map of class `(3, δ)` of area `∫ ω` on a component has there, outside any
finite set of values, a point off the nodes with injective derivative. -/
theorem p1hi_exists_reg_pt {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {d : ℝ}
    (hreg : P1jcReg X 3 d u) (hd : 0 < d) (hd' : d ≤ 2 * Real.pi) {x₀ : X.S}
    (hA : X.area omS2 u x₀ = p1soA) {Z : Set S2} (hZ : Z.Finite) :
    ∃ y ∈ connectedComponent x₀, u y ∉ Z ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u y ∧
      Injective (p1soDu X u y) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  obtain ⟨w, hw, hwZ, -, hr⟩ := p1hc_exists_regular (X := X) (u := u)
    X.finite_nodalPts (fun y hy => p1hc_reg_C1 le_rfl hreg y hy) hZ
  have hf := p1hc_fib_finite (X := X) hreg.continuous (isClosed_connectedComponent (x := x₀)) hw
    (hr _)
  have hdeg := p1hc_degree (X := X) (hreg.adm le_rfl hd hd') hreg.continuous
    (isOpen_connectedComponent (x := x₀)) isClosed_connectedComponent hw (hr _)
    (F := hf.toFinset) (fun z => hf.mem_toFinset)
  rw [p1jc_T_one, hA] at hdeg
  have hne : hf.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty, Int.cast_zero, zero_mul] at hdeg
    exact p1soA_pos.ne' hdeg
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hyc, hyw⟩ := hf.mem_toFinset.1 hy
  obtain ⟨h3, h4⟩ := hr (connectedComponent x₀) y hyc hyw
  exact ⟨y, hyc, by rw [hyw]; exact hwZ, h3.self_of_nhds, h4⟩

/-- **The lower bound after a Möbius map of the domain.** -/
theorem p1hi_low_comp {f : S2 → S2} (φ : HolAutS2) {p : S2} (hp : p ≠ pt 2)
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (φ.φ p))
    (hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (φ.φ p))) : P1hiLow (fun z => f (φ.φ z)) p := by
  have hμ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.φ p := (φ.smooth_φ _).mdifferentiableAt (by simp)
  have e := mfderiv_comp p hf hμ
  have hj := p1hf_mob_dinj φ p
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f ∘ φ.φ) p := hf.comp p hμ
  have h2 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f ∘ φ.φ) p) := by
    intro a b hab
    have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) e
    have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) e
    exact hj (hi ((k1.symm.trans hab).trans k2))
  have h3 : P1hiLow (f ∘ φ.φ) p := p1hi_exists_lower_at hp h1 h2
  exact h3

/-- **Two slice points on the main sphere** of a map on two spheres. -/
theorem p1hi_exists_slice2 {u : S22 → S2} {d : ℝ} (hreg : P1jcReg twoSpheres 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi) (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA) :
    ∃ q₀ q₁ : S2, q₀ ≠ q₁ ∧ q₀ ≠ pt 2 ∧ q₁ ≠ pt 2 ∧ ∀ q, q = q₀ ∨ q = q₁ →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z)) q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z)) q) := by
  have key : ∀ Z : Set S2, Z.Finite → ∃ q : S2, u (Sum.inl q) ∉ Z ∧
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z)) q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z)) q) := fun Z hZ => by
    obtain ⟨y, hy, hyZ, hC, hi⟩ := p1hi_exists_reg_pt hreg hd hd' hmain hZ
    have hy' : y ∈ connectedComponent (Sum.inl (pt 0) : S22) := hy
    rw [connectedComponent_inl] at hy'
    obtain ⟨q, rfl⟩ := hy'
    refine ⟨q, hyZ, (contMDiffAt_inl_iff.1 hC).mdifferentiableAt one_ne_zero, ?_⟩
    have h5 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) u q
    intro a b hab
    have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) h5
    have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) h5
    exact hi ((k1.trans hab).trans k2.symm)
  obtain ⟨q₀, h1, h2⟩ := key {u (Sum.inl (pt 2))} (by simp)
  obtain ⟨q₁, h3, h4⟩ := key {u (Sum.inl (pt 2)), u (Sum.inl q₀)} (by simp)
  refine ⟨q₀, q₁, fun e => h3 (by rw [e]; simp), fun e => h1 (by rw [e]; simp),
    fun e => h3 (by rw [e]; simp), ?_⟩
  rintro q (rfl | rfl)
  exacts [h2, h4]

end Slice

/-! ## 4. Every stable map with a triple point lies in a chart -/

section Main

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "ηT" x => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle x)

/-- The section of a point of the tree chart is the section of the point read in `E_{u₀}`. -/
lemma p1hi_eta_tree2 (y : (ntEuSc C) 0) : (ηT y) = ntocEta C y := by
  obtain ⟨hc, -, hr, -⟩ := ntocEta_spec C y
  exact p1NEta_eq _ _ _ _ _ (p1nb_isContSection_iff.1 hc)
    (by rw [p1nbIncl_val]; exact (p1nb_isRep_iff C).1 hr)

variable {C} in
/-- The points `(0, 0, y)`, `‖y‖ < r`, lie in the set `O` of the chart. -/
lemma p1hi_memT {β : ℝ → ℝ} (hβ : IsCutoff β) (D : P1hgDat) {y : (ntEuSc C) 0} (hy : ‖y‖ < D.r) :
    ((0, y) : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) ∈ p1hgO C hβ D := by
  refine ⟨(p1tuO_mem_iff C hβ).2 ⟨?_, (ntO_mem_iff C hβ).2 ⟨?_, ntProj_zero C hβ y, hy⟩, ?_⟩, ?_⟩
  · change D.κ₀ + (0 : ℂ) ∈ _
    rw [add_zero]; exact mem_ball_self D.tpos
  · change ‖(0 : Fin sphTree2.k → ℂ)‖ < _
    rw [norm_zero]; exact ntSpA1_pos C
  · change ‖(0 : Fin sphTree2.k → ℂ)‖ < _
    rw [norm_zero]; exact saA1_pos _
  · change ‖(0 : Fin sphTree2.k → ℂ)‖ < _
    rw [norm_zero]; exact D.spos

/-- **Every stable map with a triple point lies in a chart at a twisted centre.**  Let `u` be a map
of class `(3, δ₀)` on the nodal domain with the marked points `χ⁻¹(l), -e₂, χ⁻¹(lκ₀)` on the ghost
sphere, with matching values at the node, of area `∫ ω` on the main sphere and `0` on the other.  For
every `b > 0` there are a chart `D` with the radius conditions `P1hgOK`, with the data `l`, `κ₀` and
radii `≤ b`, a point `y ∈ E_c`, `‖y‖ < r_D`, and an automorphism `f` of the nodal domain with
`D.A · ex_{u₀}(η_y) = u ∘ f`. -/
theorem p1hi_mem_chart_trip (hσ : ∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) (hE : P1TripObjE0 C)
    (h1 : ∀ j, (ntA2 C).s0 j = 1) {l κ₀ : ℂ} (hl : P1TripLam l κ₀) {u : S22 → S2}
    (hreg : P1jcReg (p1TripDom0F l κ₀ hl) 3 (C.δ 0) u)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : (p1TripDom0F l κ₀ hl).area omS2 u (Sum.inl (pt 0) : S22) = p1soA)
    (hghost : (p1TripDom0F l κ₀ hl).area omS2 u (Sum.inr (pt 0) : S22) = 0) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hgDat) (y : (ntEuSc C) 0) (f : (p1TripDom0F l κ₀ hl).Iso (p1TripDom0F l κ₀ hl)),
      P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ D.l = l ∧ D.κ₀ = κ₀ ∧
      D.r ≤ b ∧ D.s ≤ b ∧ ‖y‖ < D.r ∧ ∀ z : S22, p1hfMap0 D.A (ηT y) z = u (f.φ z) := by
  have hd := C.hδ0
  have hd' : C.δ 0 ≤ 2 * Real.pi := (C.hδ 0).le
  have hreg2 : P1jcReg twoSpheres 3 (C.δ 0) u := ⟨hreg.1, hreg.2, hreg.3⟩
  obtain ⟨q₀, q₁, h01, h02, h12, hq⟩ := p1hi_exists_slice2 hreg2 hd hd' hmain
  obtain ⟨m0, m1, m2⟩ := p1hgConf_mob h01 h02 h12
  set c := p1hgConf q₀ q₁ h01 h02 h12
  set f := p1hgDom hl c m2 with hf
  set u' : S22 → S2 := fun z => u (f.φ z) with hu'
  have hfl : ∀ z : S2, u' (Sum.inl z) = u (Sum.inl ((p1MobAut c).φ z)) := fun z => rfl
  have hfr : ∀ z : S2, u' (Sum.inr z) = u (Sum.inr z) := fun z => rfl
  have hr1 := p1hc_reg_comp f hreg
  have hr' : P1jcReg twoSpheres 3 (C.δ 0) u' := ⟨hr1.1, hr1.2, hr1.3⟩
  have hm' : twoSpheres.area omS2 u' (Sum.inl (pt 0)) = p1soA := by
    refine (p1hc_area_comp f le_rfl hd hd' hreg (Sum.inl (pt 0) : S22)).trans (Eq.trans ?_ hmain)
    exact p1so_area_congr_comp (X := p1TripDom0F l κ₀ hl) (p1hf_inl_comp _ _)
  have hg' : twoSpheres.area omS2 u' (Sum.inr (pt 0)) = 0 :=
    (p1hc_area_comp f le_rfl hd hd' hreg (Sum.inr (pt 0) : S22)).trans hghost
  have hmt : u' (Sum.inl (pt 2)) = u' (Sum.inr (pt 2)) := by
    rw [hfl, hfr]; exact (congrArg (fun q => u (Sum.inl q)) m2).trans hm
  have low : ∀ p, p ≠ pt 2 → (p1Mob c p = q₀ ∨ p1Mob c p = q₁) →
      P1hiLow (fun z => u' (Sum.inl z)) p := fun p hp hpq =>
    p1hi_low_comp (f := fun z => u (Sum.inl z)) (p1MobAut c) hp (hq _ hpq).1 (hq _ hpq).2
  -- the centres
  have hmX : ∀ x y, s(x, y) ∈ sphTree2.X.nodes → u' x = u' y := by
    intro x y hxy
    rw [p1nb_nodes] at hxy
    have h' : s((x : S22), y) = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hxy
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmt
    · exact hmt.symm
  obtain ⟨K, hK, H⟩ := p1hi_centres_of C ntocStd_ntCentre2 (p1hi_reg_tree2 hr') hmX
    (p1hi_appr_two C hσ hr' hd hd' hmt hm' hg')
  obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unifT (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (fun j => (h1 j).ge) hd (C.hδ 0) hr' hm' hg' (low _ pt0_ne_pt2 (Or.inl m0))
    (low _ p1np_pt1_ne_pt2 (Or.inr m1)) hK
  obtain ⟨S, y, hy, hS, he⟩ := H (min r₀ b) (lt_min hr₀ hb)
  have he' : p1hfMap0 (p1hgOfTree S) (ηT y) = u' := by
    rw [p1hi_eta_tree2, ← he, ntCentre2_fold]
    rfl
  obtain ⟨t, ht, hlam⟩ := p1hg_exists_disc hl
  obtain ⟨s₁, s₀, hs₀, hok'⟩ := hok (p1hgOfTree S) hS (p1nbIncl C hle y)
    ((p1nb_norm_incl C hle y).le.trans_lt (hy.trans_le (min_le_left _ _)))
    (p1to_eta_zero C hle hE y) he' ht hlam
  exact ⟨_, y, f, hok' (min r₀ b) (min s₀ b) (lt_min hr₀ hb) (lt_min hs₀ hb) (min_le_left _ _)
    (min_le_left _ _), rfl, rfl, min_le_right _ _, min_le_right _ _, hy, fun z => congrFun he' z⟩

end Main

end GWMemoir
