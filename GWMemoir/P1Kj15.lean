import GWMemoir.P1Kj14

/-!
# The lift on the chain with values in the splicing core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Lemmas
3.14–3.17, for the chain `A – B – C`.

* `p1kjc_same_proj`, `p1kjc_same_proj_eq`: the glued maps of `U_x` depend only on `π_a x` and
  determine it;
* `p1kjc_near`, **`p1kjc_close`**: maps near `U_b` have glued maps near `U_b` on the three spheres;
* **`p1kjc_lift_core`**: the lift with values in the splicing core.  Two target maps inverse to each
  other are treated in `GWMemoir.P1Kj16`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The glued map near the second node -/

section Not

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ}

include hβ in
/-- Beyond the second neck the glueing at the first node plays no role. -/
lemma p1kjc_gl_not {u : chain3.X.S → S2} (h₁ : a₁ ≠ 0) (k₁ : ‖a₁‖ < 1 / 2) (h₂ : a₂ ≠ 0)
    (k₂ : ‖a₂‖ < 1 / 2)
    (hB : ∀ y, p1cgCmp u 1 y ≠ -pt 2) {y : S2} (hy : ¬ p1heSide β a₂ y) :
    p1NGl β a₂ (p1cgGl10 u β a₁) y = p1NGl β a₂ (p1cgW2 u) y := by
  obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ le_rfl hy
  have y3 : ‖nodeU_chart y‖ ≤ 1 := y2.trans (Real.exp_le_one_iff.2 (by
    have := Neck.four_lt_glLength h₂ k₂
    nlinarith [Real.pi_pos]))
  have h := p1cg11_eq_01 u (a₂ := a₂) hβ h₁ k₁ y1 y3 (hB _)
  rw [p1cgGl01_inr, gwIso_R_R] at h
  exact h

/-- The points of the first glued sphere in the coordinates of `A` and `B`. -/
lemma p1kjc_gl10_inl (u : chain3.X.S → S2) (y : S2) :
    p1cgGl10 u β a₁ (Sum.inl y) = p1NGl β a₁ (p1cgW1 u) (p1cgSc a₁ y) := rfl

end Not

/-! ## 2. The projection -/

section Proj

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

include h1 in
/-- **The glued maps depend only on `π_a x`.** -/
theorem p1kjc_same_proj {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) (x : (ntEuSc C) 0) :
    P1kjcSame β a (p1ccUx (ntProj C hβ (p1ccrPar a) x)) (p1ccUx x) := by
  refine ⟨fun h => funext fun y => ?_, fun h' => ?_, fun h' => funext fun y => ?_⟩
  · change p1ccUx _ (NTSph.comp chain3.k 0 y) = p1ccUx _ (NTSph.comp chain3.k 0 y)
    rw [p1ccUx_A, p1ccUx_A]
    congr 2
    refine p1ij_off C h1 hβ a x fun j hj hy => ?_
    rcases p1ij_node_cases C h1 j with rfl | rfl
    · exact hj h
    · rcases p1ij_mem_caps1 C h1 hy with h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
  · by_cases h : a.1 = 0
    · have e : a = 0 := Prod.ext h h'
      rw [e, map_zero, ntProj_zero]
    · rw [p1kjcMid_ne h, p1kjcMid_ne h]
      exact funext fun t => p1ij_gl10_proj C h1 hβ ha h x h' t
  · by_cases h : a.1 = 0
    · rw [p1kjcMid_zero h, p1kjcMid_zero h]
      exact p1cc_gl01_proj C h1 hβ ha h h' x y
    · rw [p1kjcMid_ne h, p1kjcMid_ne h]
      exact p1ij_gl11_proj C h1 hβ ha h x h' y

include h1 hL in
/-- **On the image of `π_a` the glued maps determine the point.** -/
theorem p1kjc_same_inj {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) {x x' : (ntEuSc C) 0}
    (hx : ntProj C hβ (p1ccrPar a) x = x) (hx' : ntProj C hβ (p1ccrPar a) x' = x')
    (h : P1kjcSame β a (p1ccUx x) (p1ccUx x')) : x = x' := by
  have eU : ∀ z, p1ccUx z = ntExp ntCentre3 C.L (ntocEta C z) := fun z => (p1hv2_U hL z).symm
  obtain ⟨hA, hM⟩ := h
  by_cases h₁ : a.1 = 0
  · have hA := hA h₁
    rw [p1kjcMid_zero h₁, p1kjcMid_zero h₁] at hM
    by_cases h₂ : a.2 = 0
    · have hM := hM.1 h₂
      have e : p1ccUx x = p1ccUx x' := by
        refine funext fun z => ?_
        obtain ⟨v, y, rfl⟩ := NTSph.exists_comp z
        have hc : ∀ (i : Fin (chain3.k + 1)) (y : S2),
            p1ccUx x (NTSph.comp chain3.k i y) = p1ccUx x' (NTSph.comp chain3.k i y) := by
          intro i y
          fin_cases i
          · exact congrFun hA y
          · have k := congrFun hM (Sum.inl (rotS ntFlip y))
            change p1ccUx x (NTSph.comp chain3.k 1 (rotS ntFlip (rotS ntFlip y))) =
              p1ccUx x' (NTSph.comp chain3.k 1 (rotS ntFlip (rotS ntFlip y))) at k
            rw [p1cg_flip_flip] at k
            exact k
          · exact congrFun hM (Sum.inr y)
        exact hc v y
      rw [eU, eU] at e
      exact p1ci_map00_inj C hL p1Std
        (congrArg (fun v : chain3.X.S → S2 => fun x => p1Mob p1Std (v x)) e)
    · have hM := hM.2 h₂
      refine p1ci_inj01 C h1 hL hβ p1Std ha hx hx' h₂ ?_
      have e : p1cgGl01 (p1ccUx x) β a.2 = p1cgGl01 (p1ccUx x') β a.2 := funext fun z => by
        rcases z with y | y
        · exact congrFun hA y
        · exact congrFun hM (gwIso_R y)
      rw [eU, eU] at e
      exact congrArg (fun v : twoSpheres.S → S2 => fun x => p1Mob p1Std (v x)) e
  · rw [p1kjcMid_ne h₁, p1kjcMid_ne h₁, eU, eU] at hM
    by_cases h₂ : a.2 = 0
    · exact p1ci_inj10 C h1 hL hβ p1Std ha hx hx' h₁
        (congrArg (fun v : twoSpheres.S → S2 => fun x => p1Mob p1Std (v x)) (hM.1 h₂))
    · exact p1ci_inj11 C h1 hL hβ p1Std ha hx hx' h₁ h₂
        (congrArg (fun v : S2 → S2 => fun x => p1Mob p1Std (v x)) (hM.2 h₂))

lemma p1kjc_idem {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) (x : (ntEuSc C) 0) :
    ntProj C hβ (p1ccrPar a) (ntProj C hβ (p1ccrPar a) x) = ntProj C hβ (p1ccrPar a) x :=
  DFunLike.congr_fun (ntProj_idem C hβ (p1ci_norm_par C ha)) x

include h1 hL in
/-- Points with the same glued maps have the same projection. -/
theorem p1kjc_same_proj_eq {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) {x x' : (ntEuSc C) 0}
    (h : P1kjcSame β a (p1ccUx x) (p1ccUx x')) :
    ntProj C hβ (p1ccrPar a) x = ntProj C hβ (p1ccrPar a) x' :=
  p1kjc_same_inj C h1 hL hβ ha (p1kjc_idem C hβ ha x) (p1kjc_idem C hβ ha x')
    (((p1kjc_same_proj C h1 hβ ha x).trans h).trans (p1kjc_same_proj C h1 hβ ha x').symm)

end Proj

/-! ## 3. Maps near `U_b` -/

section Near

variable (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hL in
/-- **Maps near `U_b`**: for `x` near `0` the map `U_{x + b}` is uniformly near `U_b`. -/
theorem p1kjc_near {b : (ntEuSc C) 0}
    (hb : Continuous fun y => incD (ntCentre3.fold y) (ntocEta C b y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ y, dist (p1ccUx (x + b) y) (p1ccUx b y) < ε := by
  obtain ⟨e, he, h⟩ := p1kj_transl ntCentre3.contMDiff_fold.continuous hb hε
  obtain ⟨r, hr, H⟩ := p1c7_corner_close C he
  rw [hL] at H
  refine ⟨r, hr, fun x hx y => ?_⟩
  have h2 := h y (ntocEta C x y) (H x hx y)
  change dist (p1NLoc.ex ⟨ntCentre3.fold y, ntocEta C (x + b) y⟩) _ < ε
  rw [p1kjc_eta_add]
  exact h2

lemma p1kjc_cont (b : (ntEuSc C) 0) : Continuous (p1ccUx b) := by
  have h1 : Continuous fun y : chain3.X.S =>
      (⟨ntCentre3.fold y, ntocEta C b y⟩ : TangentBundle 𝓘(ℝ, E2) S2) :=
    continuous_iff_continuousAt.2 fun x => (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨ntCentre3.contMDiff_fold.continuous.continuousAt, (ntocEta_spec C b).1 x⟩
  exact contMDiff_p1NLocEx.continuous.comp h1

/-- The matching conditions of a map `U_b`. -/
lemma p1kjc_match (b : (ntEuSc C) 0) :
    p1cgCmp (p1ccUx b) 0 (pt 2) = p1cgCmp (p1ccUx b) 1 (pt 2) ∧
      p1cgCmp (p1ccUx b) 1 (-pt 2) = p1cgCmp (p1ccUx b) 2 (pt 2) :=
  p1cg_matching_nodes (p1cg_ntExp_matching p1NLoc (ntocEta_spec C b).2.1)

lemma p1kjc_src (b : (ntEuSc C) 0) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (y : S2) :
    p1cgCmp (p1ccUx b) v y ∈ (φ₂).source := p1ns_mem_source (p1cc_Ux_ne b hv y)

/-- **The two pairs of spheres** of a map `U_b`. -/
lemma p1kjc_W (b : (ntEuSc C) 0) : Continuous (p1cgW1 (p1ccUx b)) ∧ Continuous (p1cgW2 (p1ccUx b)) ∧
    p1cgW1 (p1ccUx b) (Sum.inl (pt 2)) = p1cgW1 (p1ccUx b) (Sum.inr (pt 2)) ∧
    p1cgW2 (p1ccUx b) (Sum.inl (pt 2)) = p1cgW2 (p1ccUx b) (Sum.inr (pt 2)) := by
  have hc : ∀ i, Continuous (p1cgCmp (p1ccUx b) i) := fun i =>
    (p1kjc_cont C b).comp (NTSph.continuous_comp chain3.k i)
  obtain ⟨m1, m2⟩ := p1kjc_match C b
  refine ⟨(hc 0).sumElim (hc 1), ((hc 1).comp p1cg_continuous_flip).sumElim (hc 2), m1, ?_⟩
  change p1cgCmp (p1ccUx b) 1 (rotS ntFlip (pt 2)) = _
  rw [p1cd_flip_pt2]; exact m2

include hβ in
/-- **The glued maps of a map near `U_b` are near `U_b`** on the three spheres, for small `a`. -/
theorem p1kjc_close (b : (ntEuSc C) 0) {r : ℝ} (hr : 0 < r) : ∃ e > 0, ∃ s > 0, ∀ a : ℂ × ℂ,
    ‖a‖ < s → ∀ x : (ntEuSc C) 0, (∀ y, dist (p1ccUx x y) (p1ccUx b y) < e) →
      P1kjcClose β (p1ccUx b) r a (p1ccUx x) := by
  obtain ⟨c1, c2, m1, m2⟩ := p1kjc_W C b
  obtain ⟨e₁, he₁, s₁, hs₁, H₁⟩ := p1kj_close (β := β) hβ c1 m1
    (fun y => p1kjc_src C b (by decide) y) hr
  obtain ⟨e₂, he₂, s₂, hs₂, H₂⟩ := p1kj_close (β := β) hβ c2 m2
    (fun y => p1kjc_src C b (by decide) y) hr
  refine ⟨min r (min e₁ e₂), by positivity, min (min s₁ s₂) (1 / 2), by positivity,
    fun a ha x hx => ?_⟩
  have hx0 : ∀ i y, dist (p1cgCmp (p1ccUx x) i y) (p1cgCmp (p1ccUx b) i y) < r := fun i y =>
    (hx _).trans_le (min_le_left _ _)
  have k1 := (norm_fst_le a).trans_lt (ha.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have k2 := (norm_snd_le a).trans_lt (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have l1 := (norm_fst_le a).trans_lt (ha.trans_le (min_le_right _ _))
  have l2 := (norm_snd_le a).trans_lt (ha.trans_le (min_le_right _ _))
  have K₁ := H₁ a.1 k1 (p1cgW1 (p1ccUx x)) (fun y => p1kjc_src C x (by decide) y) fun z => by
    have e : min r (min e₁ e₂) ≤ e₁ := (min_le_right _ _).trans (min_le_left _ _)
    rcases z with y | y
    · exact (hx _).trans_le e
    · exact (hx _).trans_le e
  have K₂ := H₂ a.2 k2 (p1cgW2 (p1ccUx x)) (fun y => p1kjc_src C x (by decide) y) fun z => by
    have e : min r (min e₁ e₂) ≤ e₂ := (min_le_right _ _).trans (min_le_right _ _)
    rcases z with y | y
    · exact (hx _).trans_le e
    · exact (hx _).trans_le e
  refine ⟨fun _ y => hx0 0 y, ?_⟩
  by_cases h₁ : a.1 = 0
  · have e : (Sum.elim (p1kjcGm β a.1 (p1cgCmp (p1ccUx b) 0) (p1cgCmp (p1ccUx b) 1))
        (p1cgCmp (p1ccUx b) 2) : twoSpheres.S → S2) = p1cgW2 (p1ccUx b) := funext fun z => by
      rcases z with y | y
      · rw [Sum.elim_inl, p1kjcGm, if_pos h₁, p1cg_R_eq_flip]; rfl
      · rfl
    rw [e, p1kjcMid_zero h₁]; exact K₂
  · rw [p1kjcMid_ne h₁]
    -- the points of the first glued sphere
    have key : ∀ y, dist (p1cgGl10 (p1ccUx x) β a.1 (Sum.inl y))
        (p1kjcGm β a.1 (p1cgCmp (p1ccUx b) 0) (p1cgCmp (p1ccUx b) 1) y) < r := fun y => by
      obtain ⟨q1, q2⟩ := K₁.2 h₁ (p1cgSc a.1 y)
      rw [p1hv1_inv_Sc] at q2
      rw [p1kjcGm, if_neg h₁, p1kjc_gl10_inl]
      split_ifs with hs
      · exact q1 hs
      · exact q2 hs
    refine ⟨fun h₂ z => ?_, fun h₂ y => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · rcases z with y | y
      · exact key y
      · exact hx0 2 y
    · rw [p1kj_gl_side hs]; exact key y
    · rw [p1kjc_gl_not (u := p1ccUx x) hβ h₁ l1 h₂ l2 (fun y => p1cc_Ux_ne x (by decide) y) hs]
      exact (K₂.2 h₂ y).2 hs

end Near

/-! ## 4. The lift into the splicing core -/

section Lift

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)
local notation "π𝐜" => fun (a : ℂ × ℂ) => ntProj C hβ (p1ccrPar a)

/-- The splicing projection of an sc-smooth map is sc-smooth. -/
lemma p1kjc_proj_smooth {V : Set ((ET) 0)} (hV : IsOpen V) {X : (ET) 0 → (ntEuSc C) 0}
    (hX : IsScSmooth V X) (hVs : ∀ s ∈ V, ‖s.1‖ < ntSpA1 C) :
    IsScSmooth (E := ET) (F := ET) V fun s => (s.1, π𝐜 s.1 (X s)) := by
  have ha : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) V fun s : (ET) 0 => s.1 :=
    (ScBanach.prodFstOp (ScBanach.const (ℂ × ℂ)) (ntEuSc C)).isScSmooth (p1nsi_isScDomain hV)
  exact p1ccPrj_smooth (S := ET) C hβ hV
    (p1cc_sm_comp (show ContDiff ℝ ∞ p1kjcq by unfold p1kjcq; fun_prop) hV ha) hX hVs

include hσ hs1 hW hβ in
/-- **The lift with values in the splicing core** on the chain. -/
theorem p1kjc_lift_core : ∃ ρ > 0, ∀ {g₁ g₂ : S2 → S2} {GA GB GC : S2 → S2 → S2},
    P1kjcFam g₁ g₂ GA GB GC → ∀ {b b' : (ntEuSc C) 0}, b ∈ (ntEuSc C).smooth →
    b' ∈ (ntEuSc C).smooth → ∀ {x₀ x₀' : (ntEuSc C) 0}, ‖x₀ + b‖ < ρ → ‖x₀' + b'‖ < ρ →
    (∀ y, p1cgCmp (p1ccUx (x₀' + b')) 0 y = GA y (p1cgCmp (p1ccUx (x₀ + b)) 0 y)) →
    (∀ y, p1cgCmp (p1ccUx (x₀' + b')) 1 y = GB y (p1cgCmp (p1ccUx (x₀ + b)) 1 y)) →
    (∀ y, p1cgCmp (p1ccUx (x₀' + b')) 2 y = GC y (p1cgCmp (p1ccUx (x₀ + b)) 2 y)) →
    ∀ {s₀ r' : ℝ}, 0 < s₀ → ‖x₀'‖ < r' →
    ∃ (V : Set ((ET) 0)) (X : (ET) 0 → (ntEuSc C) 0), IsOpen V ∧ ((0 : ℂ × ℂ), x₀) ∈ V ∧
      IsScSmooth (E := ET) (F := ET) V (fun s => (s.1, X s)) ∧ X ((0 : ℂ × ℂ), x₀) = x₀' ∧
      ∀ s ∈ V, ‖s.1‖ < s₀ ∧ ‖s.1‖ < ntSpA1 C ∧ ‖X s‖ < r' ∧ π𝐜 s.1 (X s) = X s ∧
        P1kjcRel β s.1 GA GB GC (p1ccUx (s.2 + b)) (p1ccUx (X s + b')) := by
  obtain ⟨ρ, hρ, H⟩ := p1kjc_lift hσ hs1 hW hβ
  refine ⟨ρ, hρ, fun {g₁ g₂ GA GB GC} HG {b b'} hb hb' {x₀ x₀'} hx₀ hx₀' rA rB rC {s₀ r'} hs₀ hr' =>
    ?_⟩
  obtain ⟨V, X, hVo, h0V, hX, hX0, hV⟩ := H HG hb hx₀ hx₀' rA rB rC
  set V₁ : Set ((ET) 0) := V ∩ {s | ‖s.1‖ < min s₀ (ntSpA1 C)} with hV₁
  have hV₁o : IsOpen V₁ := hVo.inter (isOpen_lt continuous_fst.norm continuous_const)
  have hV₁d := p1nsi_isScDomain hV₁o
  have hX1 : IsScSmooth V₁ fun s : (ET) 0 => X s - b' :=
    (hX.of_subset hV₁d inter_subset_left).sub hV₁d (p1kj_const hV₁o hb')
  have hY := p1kjc_proj_smooth (C := C) hβ hV₁o hX1 fun s hs => hs.2.trans_le (min_le_right _ _)
  set Y : (ET) 0 → (ntEuSc C) 0 := fun s => π𝐜 s.1 (X s - b') with hYd
  have hY0 : Y ((0 : ℂ × ℂ), x₀) = x₀' := by
    change ntProj C hβ (p1ccrPar (0 : ℂ × ℂ)) (X ((0 : ℂ × ℂ), x₀) - b') = x₀'
    rw [map_zero, ntProj_zero, hX0, add_sub_cancel_right]
  have cY : ContinuousOn (fun s : (ET) 0 => (s.1, Y s)) V₁ := (hY 0).continuousOn_base
  have hWo : IsOpen (V₁ ∩ (fun s : (ET) 0 => (s.1, Y s)) ⁻¹' {v | ‖v.2‖ < r'}) :=
    cY.isOpen_inter_preimage hV₁o (isOpen_lt continuous_snd.norm continuous_const)
  refine ⟨_, Y, hWo, ⟨⟨h0V, ?_⟩, ?_⟩, hY.of_subset (p1nsi_isScDomain hWo) inter_subset_left, hY0,
    fun s hs => ?_⟩
  · change ‖(0 : ℂ × ℂ)‖ < _
    rw [norm_zero]; exact lt_min hs₀ (ntSpA1_pos C)
  · change ‖Y ((0 : ℂ × ℂ), x₀)‖ < r'
    rw [hY0]; exact hr'
  · obtain ⟨⟨hsV, hs1'⟩, hs2⟩ := hs
    have a5 : ‖s.1‖ < ntSpA1 C := lt_of_lt_of_le hs1' (min_le_right _ _)
    have hid := p1kjc_idem C hβ a5
    refine ⟨lt_of_lt_of_le hs1' (min_le_left _ _), a5, hs2, hid _, ?_⟩
    have hpe : π𝐜 s.1 (Y s + b') = π𝐜 s.1 (X s) := by
      change ntProj C hβ (p1ccrPar s.1) (ntProj C hβ (p1ccrPar s.1) (X s - b') + b') = _
      rw [map_add, hid, ← map_add, sub_add_cancel]
    have q1 := p1kjc_same_proj C hs1 hβ a5 (X s)
    have q2 := p1kjc_same_proj C hs1 hβ a5 (Y s + b')
    have hpe' : ntProj C hβ (p1ccrPar s.1) (Y s + b') = ntProj C hβ (p1ccrPar s.1) (X s) := hpe
    rw [hpe'] at q2
    exact (p1kjc_rel_of (hV s hsV)).congr
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ (q1.symm.trans q2)

end Lift

end GWMemoir
