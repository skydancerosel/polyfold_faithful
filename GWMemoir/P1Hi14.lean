import GWMemoir.P1Hi13
import GWMemoir.P1Cls4
import GWMemoir.P1Hy4

/-!
# Countably many charts for the stable maps with a triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, for the type
`trip` of the stable maps of the class `[ℙ¹]`: the three marked points on the ghost sphere.

* `p1hi_reg_pt_dense`: slice points outside a finite set of values, with values in a dense set;
* **`p1hi_lindelof_tree`**: the covering argument for the maps `B · ex(η_x)`, `x ∈ E_c`, on a tree
  of spheres;
* `P1hiSmT Q`: the condition `Q` holds for all small radii `r`, all small discs of moduli and then
  for all small bounds of the gluing parameter;
* **`p1hi_countable_trip`**: countably many charts `(l, κ₀, t, r, s)` with the conditions `P1hgOK`
  and `Q` contain every stable map of the type `trip` over the gluing parameter `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Slice points -/

/-- **Slice points with values in a dense set, outside a finite set.** -/
theorem p1hi_reg_pt_dense {v : S2 → S2}
    (key : ∀ Z : Set S2, Z.Finite → ∃ q, v q ∉ Z ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q)) {W : Set S2} (hW : Dense W) {Z : Set S2}
    (hZ : Z.Finite) : ∃ q, v q ∉ Z ∧ v q ∈ W ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q) := by
  obtain ⟨q₀, h1, h2, h3⟩ := key Z hZ
  exact p1hi_slice_dense h2 h3 hW (h2.continuousAt.eventually (hZ.isClosed.isOpen_compl.mem_nhds h1))

/-- Regular points of a map on two spheres on the main sphere. -/
lemma p1hi_reg_inl {u : S22 → S2} {d : ℝ} (hreg : P1jcReg twoSpheres 3 d u) (hd : 0 < d)
    (hd' : d ≤ 2 * Real.pi) (hmain : twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA) (Z : Set S2)
    (hZ : Z.Finite) : ∃ q : S2, u (Sum.inl q) ∉ Z ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z : S2 => u (Sum.inl z)) q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (Sum.inl z)) q) := by
  obtain ⟨y, hy, hyZ, hC, hi⟩ := p1hi_exists_reg_pt hreg hd hd' hmain hZ
  have hy' : y ∈ connectedComponent (Sum.inl (pt 0) : S22) := hy
  rw [connectedComponent_inl] at hy'
  obtain ⟨q, rfl⟩ := hy'
  refine ⟨q, hyZ, contMDiffAt_inl_iff.1 hC, ?_⟩
  have h5 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) u q
  intro a b hab
  have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) h5
  have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) h5
  exact hi ((k1.trans hab).trans k2.symm)

/-- **Two slice points with values in a dense set**: `v` has different values at `q₀`, `q₁`,
`e₂`. -/
theorem p1hi_two_slices {v : S2 → S2}
    (key : ∀ Z : Set S2, Z.Finite → ∃ q, v q ∉ Z ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v q ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q)) {W : Set S2} (hW : Dense W) :
    ∃ q₀ q₁ : S2, (v q₀ ∈ W ∧ v q₁ ∈ W) ∧ (v q₀ ≠ v (pt 2) ∧ v q₁ ≠ v (pt 2) ∧ v q₀ ≠ v q₁) ∧
      ∀ q, q = q₀ ∨ q = q₁ → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q ∧
        Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q) := by
  obtain ⟨q₀, a1, a2, a3, a4⟩ := p1hi_reg_pt_dense key hW (Z := {v (pt 2)}) (by simp)
  obtain ⟨q₁, b1, b2, b3, b4⟩ := p1hi_reg_pt_dense key hW (Z := {v (pt 2), v q₀}) (by simp)
  rw [mem_singleton_iff] at a1
  rw [mem_insert_iff, mem_singleton_iff, not_or] at b1
  refine ⟨q₀, q₁, ⟨a2, b2⟩, ⟨a1, b1.1, fun e => b1.2 e.symm⟩, ?_⟩
  rintro q (rfl | rfl)
  exacts [⟨a3.mdifferentiableAt one_ne_zero, a4⟩, ⟨b3.mdifferentiableAt one_ne_zero, b4⟩]

/-! ## 2. The covering argument on a tree -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **Countably many charts suffice on a tree of spheres.**  Let `Good` be a set of maps of class
`(3, δ₀)` with matching values, which are approximated by twisted centres and have the same values
at the stabilization points of the tree chart.  If the radius of the charts is bounded below along
the centres of each map in `Good`, then countably many charts contain all of them. -/
theorem p1hi_lindelof_tree (hstd : NTOCStd c) {𝓓 : Type*} (cov : 𝓓 → Set (T.X.S → S2))
    (Good : Set C(T.X.S, S2)) (hG : ∀ u ∈ Good, P1jcReg T.X 3 (C.δ 0) u ∧
      (∀ x y, s(x, y) ∈ T.X.nodes → u x = u y) ∧ P1hiAppr C u)
    (hval : ∀ u ∈ Good, ∀ u' ∈ Good, ∀ l, u (C.σ l) = u' (C.σ l))
    (h3 : ∀ u ∈ Good, ∀ K : Set p1Conf3, IsCompact K → ∃ r₀ > 0, ∀ S : P1hdTw T.X,
      (∀ z, S.c z ∈ K) → ∀ y : (ntEuSc C) 0, ‖y‖ < r₀ →
        S.act (fun z => p1NLoc.ex ⟨c.fold z, ntocEta C y z⟩) = u → ∃ D, ∀ y' : (ntEuSc C) 0,
          ‖y'‖ < r₀ → S.act (fun z => p1NLoc.ex ⟨c.fold z, ntocEta C y' z⟩) ∈ cov D) :
    ∃ 𝒯 : Set 𝓓, 𝒯.Countable ∧ ∀ u ∈ Good, ∃ D ∈ 𝒯, ⇑u ∈ cov D := by
  have := p1hi_secondCountable (ntEuSc C)
  have := p1hi_sc_maps T.X
  refine p1hi_lindelof (p1hi_move_tree C) cov Good
    {B | ∀ u ∈ Good, ∀ l, B.act c.fold (C.σ l) = u (C.σ l)} (fun B => p1hiNear B c.fold)
    (fun B => p1hi_isOpen_near B c.contMDiff_fold.continuous) ?_ ?_ h3
  · intro u hu
    obtain ⟨-, -, K, hK, h1⟩ := hG u hu
    obtain ⟨e, he, h2⟩ := p1hi_near_img hK
    obtain ⟨B, hB, hd, hv⟩ := h1 e he
    exact ⟨B, fun u' hu' l => (hv l).trans (hval u hu u' hu' l), h2 B c.fold u hB hd⟩
  · intro B hB u hu huB
    obtain ⟨hreg, hm, -⟩ := hG u hu
    obtain ⟨x, hx⟩ := p1hi_tree C hstd (p1hi_act_reg B.inv C.h0 hreg hm) huB fun l => by
      have h3 := congrFun (B.inv_act_act c.fold) (C.σ l)
      change p1Mob _ (B.act c.fold (C.σ l)) = _ at h3
      rw [hB u hu] at h3
      exact h3
    refine ⟨x, ?_⟩
    change B.act (fun z => p1NLoc.ex ⟨c.fold z, ntocEta C x z⟩) = _
    rw [funext hx, B.act_inv_act]

end Tree

/-! ## 3. The normalization -/

/-- **The normalized maps on two spheres** with the values `w₀`, `w₁` at the slice points. -/
def p1hiGoodT (d : ℝ) (w₀ w₁ : S2) : Set C(twoSpheres.S, S2) :=
  {u | P1jcReg twoSpheres 3 d u ∧ u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)) ∧
    twoSpheres.area omS2 u (Sum.inl (pt 0)) = p1soA ∧
    twoSpheres.area omS2 u (Sum.inr (pt 0)) = 0 ∧ P1hiLow (fun z => u (Sum.inl z)) (pt 0) ∧
    P1hiLow (fun z => u (Sum.inl z)) (pt 1) ∧ u (Sum.inl (pt 0)) = w₀ ∧ u (Sum.inl (pt 1)) = w₁}

/-- For every `κ ≠ 0, 1` there is a natural number `l` with `κ ∈ Λ_l`. -/
lemma p1hi_exists_nat {l κ : ℂ} (h : P1TripLam l κ) : ∃ n : ℕ, P1TripLam (n : ℂ) κ := by
  have hκ : 0 < ‖κ‖ := norm_pos_iff.2 h.1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + ‖κ‖⁻¹)
  have h1 : 0 < ‖κ‖⁻¹ := inv_pos.2 hκ
  have hexp : Real.exp (-2 * Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  refine ⟨n, h.1, h.2.1, ?_, ?_⟩
  · rw [Complex.norm_natCast]; linarith
  · rw [norm_mul, Complex.norm_natCast]
    have h2 : ‖κ‖⁻¹ * ‖κ‖ < n * ‖κ‖ := mul_lt_mul_of_pos_right (by linarith) hκ
    rw [inv_mul_cancel₀ hκ.ne'] at h2
    linarith

/-- **The normalization of a stable map with a triple point**: up to an isomorphism of the nodal
domains with the same modulus `κ`, the slice points are `e₀`, `e₁`, with values in a given dense
set, and the coordinate of the first marked point is a given `l'` with `κ ∈ Λ_{l'}`. -/
theorem p1hi_norm_trip {d : ℝ} (hd : 0 < d) (hd' : d ≤ 2 * Real.pi) {W : Set S2} (hW : Dense W)
    {l l' κ : ℂ} (hl : P1TripLam l κ) (hl' : P1TripLam l' κ) {u : S22 → S2}
    (hreg : P1jcReg (p1TripDom0F l κ hl) 3 d u) (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : (p1TripDom0F l κ hl).area omS2 u (Sum.inl (pt 0) : S22) = p1soA)
    (hghost : (p1TripDom0F l κ hl).area omS2 u (Sum.inr (pt 0) : S22) = 0) :
    ∃ w₀ ∈ W, ∃ w₁ ∈ W, ∃ u' ∈ p1hiGoodT d w₀ w₁,
      ∃ f : (p1TripDom0F l' κ hl').Iso (p1TripDom0F l κ hl), ∀ z : S22, u' z = u (f.φ z) := by
  have hreg2 : P1jcReg twoSpheres 3 d u := ⟨hreg.1, hreg.2, hreg.3⟩
  obtain ⟨q₀, q₁, ⟨w0, w1⟩, ⟨h02, h12, h01⟩, hq⟩ :=
    p1hi_two_slices (p1hi_reg_inl hreg2 hd hd' hmain) hW
  have k01 : q₀ ≠ q₁ := fun e => h01 (congrArg (fun q : S2 => u (Sum.inl q)) e)
  have k02 : q₀ ≠ pt 2 := fun e => h02 (congrArg (fun q : S2 => u (Sum.inl q)) e)
  have k12 : q₁ ≠ pt 2 := fun e => h12 (congrArg (fun q : S2 => u (Sum.inl q)) e)
  obtain ⟨m0, m1, m2⟩ := p1hgConf_mob k01 k02 k12
  set c := p1hgConf q₀ q₁ k01 k02 k12
  set f := p1clsTDomIso hl' hl (p1MobAut c) m2 with hf
  set u' : S22 → S2 := fun z => u (f.φ z) with hu'
  have hfl : ∀ z : S2, u' (Sum.inl z) = u (Sum.inl ((p1MobAut c).φ z)) := fun z => rfl
  have hr1 := p1hc_reg_comp f hreg
  have hr' : P1jcReg twoSpheres 3 d u' := ⟨hr1.1, hr1.2, hr1.3⟩
  have hm' : twoSpheres.area omS2 u' (Sum.inl (pt 0)) = p1soA := by
    refine (p1hc_area_comp f le_rfl hd hd' hreg (Sum.inl (pt 0) : S22)).trans (Eq.trans ?_ hmain)
    exact p1so_area_congr_comp (X := p1TripDom0F l κ hl) (p1hf_inl_comp _ _)
  have hg' : twoSpheres.area omS2 u' (Sum.inr (pt 0)) = 0 := by
    refine (p1hc_area_comp f le_rfl hd hd' hreg (Sum.inr (pt 0) : S22)).trans (Eq.trans ?_ hghost)
    exact p1so_area_congr_comp (X := p1TripDom0F l κ hl) (p1hf_inr_comp _ _)
  have hmt : u' (Sum.inl (pt 2)) = u' (Sum.inr (pt 2)) := by
    have h2 : u' (Sum.inr (pt 2)) = u (Sum.inr (pt 2)) :=
      congrArg (fun z : S2 => u (Sum.inr z)) (p1cls_scale_pt2 _)
    rw [hfl, h2]
    exact (congrArg (fun q => u (Sum.inl q)) m2).trans hm
  have low : ∀ p, p ≠ pt 2 → (p1Mob c p = q₀ ∨ p1Mob c p = q₁) →
      P1hiLow (fun z => u' (Sum.inl z)) p := fun p hp hpq =>
    p1hi_low_comp (f := fun z => u (Sum.inl z)) (p1MobAut c) hp (hq _ hpq).1 (hq _ hpq).2
  exact ⟨_, w0, _, w1, ⟨u', hr'.continuous⟩, ⟨hr', hmt, hm', hg', low _ pt0_ne_pt2 (Or.inl m0),
    low _ p1np_pt1_ne_pt2 (Or.inr m1), congrArg (fun q => u (Sum.inl q)) m0,
    congrArg (fun q => u (Sum.inl q)) m1⟩, f, fun z => rfl⟩

/-! ## 4. Countably many charts -/

section Main

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

/-- **A condition on the charts which holds for all small radii**: there are `r₁, t₁ > 0` such that
for every chart `D` with `P1hgOK`, `r ≤ r₁`, `t ≤ t₁`, the condition holds after lowering the bound `s`
of the gluing parameter below some `s₀(D) > 0`. -/
def P1hiSmT (Q : P1hgDat → Prop) : Prop :=
  ∃ r₁ > 0, ∃ t₁ > 0, ∀ D : P1hgDat, P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D →
    D.r ≤ r₁ → D.t ≤ t₁ →
    ∃ s₀ > 0, ∀ (s : ℝ) (hs : 0 < s), s ≤ s₀ → s ≤ D.s → Q { D with s := s, spos := hs }

lemma P1hiSmT.and {Q Q' : P1hgDat → Prop} (h : P1hiSmT C Q) (h' : P1hiSmT C Q') :
    P1hiSmT C fun D => Q D ∧ Q' D := by
  obtain ⟨r, hr, t, ht, h⟩ := h
  obtain ⟨r', hr', t', ht', h'⟩ := h'
  refine ⟨min r r', lt_min hr hr', min t t', lt_min ht ht', fun D hO hD hD' => ?_⟩
  obtain ⟨s, hs, k⟩ := h D hO (hD.trans (min_le_left _ _)) (hD'.trans (min_le_left _ _))
  obtain ⟨s', hs', k'⟩ := h' D hO (hD.trans (min_le_right _ _)) (hD'.trans (min_le_right _ _))
  exact ⟨min s s', lt_min hs hs', fun a ha h1 h2 => ⟨k a ha (h1.trans (min_le_left _ _)) h2,
    k' a ha (h1.trans (min_le_right _ _)) h2⟩⟩

/-- A condition on the radii `r` and `t` alone. -/
lemma p1hiSmT_of_rad {Q : ℝ → ℝ → Prop} {r₁ t₁ : ℝ} (hr : 0 < r₁) (ht : 0 < t₁)
    (h : ∀ r t, 0 < r → r ≤ r₁ → 0 < t → t ≤ t₁ → Q r t) : P1hiSmT C fun D => Q D.r D.t :=
  ⟨r₁, hr, t₁, ht, fun D _ hD hD' => ⟨1, one_pos, fun _ _ _ _ => h _ _ D.pos hD D.tpos hD'⟩⟩

/-- The maps in the chart `D` over the gluing parameter `0`. -/
def p1hiCovT (D : P1hgDat) : Set (sphTree2.X.S → S2) :=
  {u | ∃ y : (ntEuSc C) 0, ‖y‖ < D.r ∧
    p1hfMap0 D.A (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle y)) = u}

variable (hσ : ∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) (hE : P1TripObjE0 C)
  (h1 : ∀ j, (ntA2 C).s0 j = 1)

include hσ hE h1 in
/-- **Countably many charts for the normalized maps**, with given `l`, `κ₀`, `t`. -/
theorem p1hi_countable_goodT {Q : P1hgDat → Prop} {r₁ t₁ : ℝ} (hr₁ : 0 < r₁)
    (hQ : ∀ D : P1hgDat, P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D → D.r ≤ r₁ →
      D.t ≤ t₁ → ∃ s₀ > 0, ∀ (s : ℝ) (hs : 0 < s), s ≤ s₀ → s ≤ D.s → Q { D with s := s, spos := hs })
    {l κ₀ : ℂ} {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ t₁) (hlam : ∀ k ∈ closedBall κ₀ t, P1TripLam l k)
    (w₀ w₁ : S2) :
    ∃ T : Set {D : P1hgDat // (P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ Q D) ∧
      D.l = l ∧ D.κ₀ = κ₀ ∧ D.t = t}, T.Countable ∧
      ∀ u ∈ p1hiGoodT (C.δ 0) w₀ w₁, ∃ D ∈ T, ⇑u ∈ p1hiCovT C hle D.1 := by
  have hd := C.hδ0
  have hd' : C.δ 0 ≤ 2 * Real.pi := (C.hδ 0).le
  have he : ∀ (S : P1hdTw sphTree2.X) (y : (ntEuSc C) 0),
      p1hfMap0 (p1hgOfTree S) (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
        (p1nbIncl C hle y)) = S.act fun z => p1NLoc.ex ⟨ntCentre2.fold z, ntocEta C y z⟩ :=
    fun S y => by rw [p1hi_eta_tree2, ntCentre2_fold]; rfl
  refine p1hi_lindelof_tree C ntocStd_ntCentre2 (fun D : {D : P1hgDat //
    (P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ Q D) ∧
      D.l = l ∧ D.κ₀ = κ₀ ∧ D.t = t} => p1hiCovT C hle D.1) (p1hiGoodT (C.δ 0) w₀ w₁) ?_ ?_ ?_
  · rintro u ⟨hreg, hm, hmain, hghost, -⟩
    refine ⟨p1hi_reg_tree2 hreg, fun x y hxy => ?_, p1hi_appr_two C hσ hreg hd hd' hm hmain hghost⟩
    rw [p1nb_nodes] at hxy
    have h' : s((x : S22), y) = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hxy
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · exact hm.symm
  · rintro u ⟨-, -, -, -, -, -, a0, a1⟩ u' ⟨-, -, -, -, -, -, b0, b1⟩ i
    obtain ⟨e, hσ⟩ := hσ
    rw [hσ]
    change u (p1trcSig (Fin.cast e i)) = u' (p1trcSig (Fin.cast e i))
    generalize Fin.cast e i = j
    fin_cases j
    · exact a0.trans b0.symm
    · exact a1.trans b1.symm
  · rintro u ⟨hreg, hm, hmain, hghost, hl0, hl1, -⟩ K hK
    obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unifT (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      (fun j => (h1 j).ge) hd (C.hδ 0) hreg hmain hghost hl0 hl1 hK
    have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
    refine ⟨min r₀ r₁, hr, fun S hS y hy hu => ?_⟩
    obtain ⟨s₁, s₀, hs₀, hok⟩ := hok (p1hgOfTree S) hS (p1nbIncl C hle y)
      ((p1nb_norm_incl C hle y).le.trans_lt (hy.trans_le (min_le_left _ _)))
      (p1to_eta_zero C hle hE y) ((he S y).trans hu) ht hlam
    obtain ⟨s₂, hs₂, hq⟩ := hQ _ (hok _ s₀ hr hs₀ (min_le_left _ _) le_rfl) (min_le_right _ _) ht₁
    have hs : 0 < min s₀ s₂ := lt_min hs₀ hs₂
    exact ⟨⟨_, ⟨hok (min r₀ r₁) (min s₀ s₂) hr hs (min_le_left _ _) (min_le_left _ _),
      hq (min s₀ s₂) hs (min_le_right _ _) (min_le_left _ _)⟩, rfl, rfl, rfl⟩,
      fun y' hy' => ⟨y', hy', he S y'⟩⟩

variable {C} in
/-- The points `(λ, 0, y)`, `|λ| < t`, `‖y‖ < r`, lie in the set `O` of the chart. -/
lemma p1hi_memT' {β : ℝ → ℝ} (hβ : IsCutoff β) (D : P1hgDat) {y : (ntEuSc C) 0} (hy : ‖y‖ < D.r)
    {κ : ℂ} (hκ : κ ∈ ball D.κ₀ D.t) :
    (((κ - D.κ₀, 0), y) : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) ∈ p1hgO C hβ D := by
  refine ⟨(p1tuO_mem_iff C hβ).2 ⟨?_, (ntO_mem_iff C hβ).2 ⟨?_, ntProj_zero C hβ y, hy⟩, ?_⟩, ?_⟩
  · change D.κ₀ + (κ - D.κ₀) ∈ _
    rwa [add_sub_cancel]
  · change ‖(0 : Fin sphTree2.k → ℂ)‖ < _
    rw [norm_zero]; exact ntSpA1_pos C
  · change ‖(0 : Fin sphTree2.k → ℂ)‖ < _
    rw [norm_zero]; exact saA1_pos _
  · change ‖(0 : Fin sphTree2.k → ℂ)‖ < _
    rw [norm_zero]; exact D.spos

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hσ h1 in
/-- **Countably many charts for the stable maps with a triple point.**  Let `Q` be a condition on
the charts which holds for all small radii.  There is a countable set `𝒯` of charts with `P1hgOK` and
`Q` such that every stable map of the type `trip` is isomorphic to an object over `a = 0` of a chart
of `𝒯`. -/
theorem p1hi_countable_trip {Q : P1hgDat → Prop} (hQ : P1hiSmT C Q) :
    ∃ 𝒯 : Set P1hgDat, 𝒯.Countable ∧
      (∀ D ∈ 𝒯, P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ Q D) ∧
      ∀ {α : StableMap omS2 3 3 (C.δ 0)}, P1hcForm .trip α →
        ∃ D ∈ 𝒯, ∃ (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
          (z : p1hgO C hβ D), z.1.1.2 = 0 ∧
            Nonempty (α.Iso (p1hgObj h (p1hgParC hle hE z))) := by
  classical
  obtain ⟨r₁, hr₁, t₁, ht₁, hQ⟩ := hQ
  obtain ⟨W, hWc, hWd⟩ := exists_countable_dense S2
  obtain ⟨Z, hZc, hZd⟩ := exists_countable_dense ℂ
  let P : ℕ → ℂ → ℕ → Prop := fun n κ₀ k => (1 / ((k : ℝ) + 1) ≤ t₁) ∧
    ∀ κ ∈ closedBall κ₀ (1 / ((k : ℝ) + 1)), P1TripLam (n : ℂ) κ
  have key : ∀ (n : ℕ) (κ₀ : ℂ) (k : ℕ) (w₀ w₁ : S2), ∃ T : Set P1hgDat, T.Countable ∧
      (∀ D ∈ T, P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ Q D) ∧
      (P n κ₀ k → ∀ u ∈ p1hiGoodT (C.δ 0) w₀ w₁, ∃ D ∈ T, (D.l = n ∧ D.κ₀ = κ₀ ∧
        D.t = 1 / ((k : ℝ) + 1)) ∧ ⇑u ∈ p1hiCovT C hle D) := fun n κ₀ k w₀ w₁ => by
    by_cases hP : P n κ₀ k
    · obtain ⟨T, hT, h⟩ := p1hi_countable_goodT C hle hσ hE h1 hr₁ hQ Nat.one_div_pos_of_nat hP.1
        hP.2 w₀ w₁
      refine ⟨Subtype.val '' T, hT.image _, ?_, fun _ u hu => ?_⟩
      · rintro _ ⟨D, -, rfl⟩; exact D.2.1
      · obtain ⟨D, hD, h⟩ := h u hu
        exact ⟨D.1, ⟨D, hD, rfl⟩, D.2.2, h⟩
    · exact ⟨∅, countable_empty, fun D hD => absurd hD (notMem_empty _), fun h => absurd h hP⟩
  choose T hT hTQ hTc using key
  refine ⟨⋃ n, ⋃ κ₀ ∈ Z, ⋃ k, ⋃ w₀ ∈ W, ⋃ w₁ ∈ W, T n κ₀ k w₀ w₁, countable_iUnion fun n =>
    hZc.biUnion fun κ₀ _ => countable_iUnion fun k => hWc.biUnion fun w₀ _ =>
      hWc.biUnion fun w₁ _ => hT _ _ _ _ _, fun D hD' => ?_, fun {α} hα => ?_⟩
  · simp only [mem_iUnion] at hD'
    obtain ⟨n, κ₀, -, k, w₀, -, w₁, -, hD'⟩ := hD'
    exact hTQ _ _ _ _ _ D hD'
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd with
  | trip l κ hl =>
  have hgh : p1soK (p1TripDom0F l κ hl) (Sum.inr (pt 0) : S22) ≠
      p1soK (p1TripDom0F l κ hl) (Sum.inl (pt 2) : S22) := fun e => by
    have h1 := p1soK_eq'.1 e
    have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
      h1 ▸ mem_connectedComponent
    rw [connectedComponent_inl] at h2
    obtain ⟨z, hz⟩ := h2
    exact absurd hz (by simp)
  obtain ⟨n, hn⟩ := p1hi_exists_nat hl
  obtain ⟨w₀, hw₀, w₁, hw₁, u', hu', f, hf⟩ := p1hi_norm_trip C.hδ0 (C.hδ 0).le hWd hl hn U.reg
    (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1TripDom0F l κ hl) (p1hf_inl_comp _ _)).trans U.main)
    (U.ghost _ hgh)
  -- the disc of the moduli
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 (p1tco_isOpen_lam_slice (n : ℂ)) κ hn
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (half_pos he) ht₁)
  have hk0 : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
  obtain ⟨κ₀, hκ₀, hκZ⟩ := hZd.exists_dist_lt κ hk0
  have hP : P n κ₀ k := ⟨(hk.trans_le (min_le_right _ _)).le, fun κ' hκ' => hb (by
    rw [mem_closedBall] at hκ'
    rw [mem_ball]
    have h1 := dist_triangle κ' κ₀ κ
    have h2 := hk.trans_le (min_le_left _ _)
    rw [dist_comm] at hκZ
    linarith)⟩
  obtain ⟨D, hDT, ⟨rl, rk, rt⟩, y, hy, hu⟩ := hTc n κ₀ k w₀ w₁ hP u' hu'
  have hκD : κ ∈ ball D.κ₀ D.t := by rw [rk, rt]; exact hκZ
  have hz := p1hi_memT' hβ D hy hκD
  have hOK := (hTQ _ _ _ _ _ D hDT).1
  obtain ⟨g1, g2⟩ := p1hgObj_zero_dom_u hOK (p1hgParC hle hE ⟨_, hz⟩) rfl
  have e1 : (p1hgParC hle hE (⟨_, hz⟩ : p1hgO C hβ D)).κ = κ := add_sub_cancel D.κ₀ κ
  obtain ⟨l₀, κ₁, t, tpos, r, pos, s, spos, s₁⟩ := D
  obtain rfl : _ = (n : ℂ) := rl
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (p1hg_dom0F_congr e1 _ hn)) g2 f
    fun z => (congrFun hu z).trans (hf z)
  refine ⟨_, ?_, hOK, ⟨_, hz⟩, rfl, ⟨F.trans G⟩⟩
  simp only [mem_iUnion]
  exact ⟨n, κ₀, hκ₀, k, w₀, hw₀, w₁, hw₁, hDT⟩

end Main

end GWMemoir
