import GWMemoir.P1WId19

/-!
# The class `(2, δ₀)` and the gluing of forms at one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (hat gluing) and
Section 4.

* `P1WiQ n`, `P1WiVQ n`, `P1WiLQ n`: the classes of forms, maps and families of linear maps at a
  point of `S²`, for a point which is nodal if `n` and is not nodal if `¬ n`;
* **`p1wi_tr_H`**: the map `H` of a gluing at one node (`p1byTr`) sends pairs of forms of class
  `(2, δ)` along the pair of maps to forms of class `(2, δ)` along the glued map;
* **`p1wi_tr_B_inl`**, **`p1wi_tr_B_inr`**: the same for its inverse `B`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The calculus at nodal and other points -/

/-- The class `(2, δ)` at `z`, a nodal point if `n`; at nodal points the value is `0`. -/
def P1WiQ (n : Prop) (δ : ℝ) (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  (n → P1WiN δ u ξ z ∧ ξ z = 0) ∧ (¬ n → P1WiR u ξ z)

/-- The class `3` of maps at `z`, a nodal point if `n`. -/
def P1WiVQ (n : Prop) (f : S2 → S2) (z : S2) : Prop :=
  (n → P1WiV (fun y => (f y : E3)) z) ∧ (¬ n → P1WiU f z)

/-- The class `3` of families of linear maps at `z`, a nodal point if `n`. -/
def P1WiLQ (n : Prop) (u v : S2 → S2) (L : S2 → E2 →L[ℝ] E2) (z : S2) : Prop :=
  (n → P1WiLN u v L z) ∧ (¬ n → P1WiL u v L z)

section Calc

variable {n n' : Prop} {δ : ℝ} {u v w u' v' : S2 → S2} {ξ ζ : S2 → E2 →L[ℝ] E2}
  {L K : S2 → E2 →L[ℝ] E2} {z : S2}

lemma P1WiQ.imp (h : P1WiQ n δ u ξ z) (e : n ↔ n') : P1WiQ n' δ u ξ z := by rwa [← propext e]

lemma P1WiVQ.imp (h : P1WiVQ n u z) (e : n ↔ n') : P1WiVQ n' u z := by rwa [← propext e]

lemma P1WiLQ.imp (h : P1WiLQ n u v L z) (e : n ↔ n') : P1WiLQ n' u v L z := by rwa [← propext e]

theorem P1WiQ.mul (hL : P1WiLQ n u v L z) (h : P1WiQ n δ u ξ z) :
    P1WiQ n δ v (fun y => (L y).comp (ξ y)) z :=
  ⟨fun hn => ⟨(h.1 hn).1.mul (hL.1 hn), by
    change (L z).comp (ξ z) = 0
    rw [(h.1 hn).2, ContinuousLinearMap.comp_zero]⟩, fun hn => (h.2 hn).mul' (hL.2 hn)⟩

theorem P1WiQ.add (h : P1WiQ n δ u ξ z) (h' : P1WiQ n δ u ζ z) :
    P1WiQ n δ u (fun y => ξ y + ζ y) z :=
  ⟨fun hn => ⟨(h.1 hn).1.add (h'.1 hn).1, by
    change ξ z + ζ z = 0
    rw [(h.1 hn).2, (h'.1 hn).2, add_zero]⟩, fun hn => (h.2 hn).add (h'.2 hn)⟩

theorem P1WiQ.fmul {g : S2 → ℝ} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g) (h : P1WiQ n δ u ξ z) :
    P1WiQ n δ u (fun y => g y • ξ y) z :=
  ⟨fun hn => ⟨(h.1 hn).1.fmul hg, by
    change g z • ξ z = 0
    rw [(h.1 hn).2, smul_zero]⟩, fun hn => (h.2 hn).fmul hg⟩

theorem P1WiQ.congr (h : P1WiQ n δ u ξ z) (hu : u =ᶠ[𝓝 z] u') (hξ : ξ =ᶠ[𝓝 z] ζ) :
    P1WiQ n δ u' ζ z :=
  ⟨fun hn => ⟨(h.1 hn).1.congr (hu.filter_mono nhdsWithin_le_nhds)
      (hξ.filter_mono nhdsWithin_le_nhds), by rw [← hξ.self_of_nhds]; exact (h.1 hn).2⟩,
    fun hn => (h.2 hn).congr hu hξ⟩

theorem p1wi_Q_zero (hδ : 0 ≤ δ) : P1WiQ n δ u (fun _ => 0) z :=
  ⟨fun _ => ⟨p1wi_N_zero hδ, rfl⟩, fun _ => p1wi_R_zero⟩

/-- A form which is `0` near `z`. -/
theorem p1wi_Q_of_zero (hδ : 0 ≤ δ) (h : ∀ᶠ y in 𝓝 z, ξ y = 0) : P1WiQ n δ u ξ z :=
  (p1wi_Q_zero hδ).congr (EventuallyEq.refl _ _) (h.mono fun _ hy => hy.symm)

theorem P1WiQ.pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hN : P1WiHd N)
    (h : P1WiQ n δ u ξ (N z)) : P1WiQ n δ (u ∘ N) (zwPull N ξ) z :=
  ⟨fun hn => ⟨(h.1 hn).1.pull N hN, by
    exact ContinuousLinearMap.ext fun v => congrArg (fun L : E2 →L[ℝ] E2 =>
      L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z v)) (h.1 hn).2⟩, fun hn => (h.2 hn).pull N⟩

theorem P1WiVQ.congr (h : P1WiVQ n u z) (hu : u =ᶠ[𝓝 z] u') : P1WiVQ n u' z :=
  ⟨fun hn => (h.1 hn).congr (hu.mono fun _ hy => congrArg Subtype.val hy),
    fun hn => p1wi_hloc_congr (h.2 hn) (hu.mono fun _ hy => congrArg Subtype.val hy)⟩

theorem P1WiVQ.pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hN : P1WiHd N)
    (h : P1WiVQ n u (N z)) : P1WiVQ n (u ∘ N) z :=
  ⟨fun hn => P1WiV.pull N hN (h.1 hn), fun hn => p1wi_hloc_diffeo N (h.2 hn)⟩

theorem P1WiLQ.pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hN : P1WiHd N)
    (h : P1WiLQ n u v L (N z)) : P1WiLQ n (u ∘ N) (v ∘ N) (fun y => L (N y)) z :=
  ⟨fun hn => P1WiV.pull N hN (h.1 hn), fun hn => p1wi_hloc_diffeo N (h.2 hn)⟩

theorem P1WiLQ.comp (hK : P1WiLQ n v w K z) (hL : P1WiLQ n u v L z) :
    P1WiLQ n u w (fun y => (K y).comp (L y)) z :=
  ⟨fun hn => (hK.1 hn).comp (hL.1 hn), fun hn => (hK.2 hn).comp (hL.2 hn)⟩

theorem P1WiLQ.congr (h : P1WiLQ n u v L z) (hu : u =ᶠ[𝓝 z] u') (hv : v =ᶠ[𝓝 z] v')
    (hL : L =ᶠ[𝓝 z] K) : P1WiLQ n u' v' K z := by
  have e : (fun y => p1wiHat (u y) (v y) (L y)) =ᶠ[𝓝 z] fun y => p1wiHat (u' y) (v' y) (K y) := by
    filter_upwards [hu, hv, hL] with y h1 h2 h3
    rw [h1, h2, h3]
  exact ⟨fun hn => P1WiV.congr (h.1 hn) e, fun hn => p1wi_hloc_congr (h.2 hn) e⟩

/-- The transports from the tangent space at `q₀` in the chart at `q₀`. -/
theorem p1wi_LQ_out {q₀ : S2} (hu : P1WiVQ n u z)
    (h : ∀ᶠ y in 𝓝 z, u y ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    P1WiLQ n (fun _ => q₀) u (fun y => tangentCoordChange 𝓘(ℝ, E2) q₀ (u y) (u y)) z :=
  ⟨fun hn => p1wi_LN_of (hu.1 hn) (p1wi_tcc_out_smooth h.self_of_nhds)
      (h.mono fun _ hy => p1wi_tcc_out hy),
    fun hn => p1wi_L_of (hu.2 hn) (p1wi_tcc_out_smooth h.self_of_nhds)
      (h.mono fun _ hy => p1wi_tcc_out hy)⟩

theorem p1wi_LQ_in {q₀ : S2} (hu : P1WiVQ n u z)
    (h : ∀ᶠ y in 𝓝 z, u y ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    P1WiLQ n u (fun _ => q₀) (fun y => tangentCoordChange 𝓘(ℝ, E2) (u y) q₀ (u y)) z :=
  ⟨fun hn => p1wi_LN_of (hu.1 hn) (p1wi_tcc_in_smooth h.self_of_nhds)
      (h.mono fun _ hy => p1wi_tcc_in hy),
    fun hn => p1wi_L_of (hu.2 hn) (p1wi_tcc_in_smooth h.self_of_nhds)
      (h.mono fun _ hy => p1wi_tcc_in hy)⟩

end Calc

/-! ## 2. The gluing at one node -/

section Tr

variable {a : ℂ} (ha : a ∈ t4kΛ)

lemma p1wi_ht_lt {z : S2} {r : ℝ} (h : p1nsHt z < r) : ∀ᶠ y in 𝓝 z, p1nsHt y < r :=
  contMDiff_p1nsHt.continuous.continuousAt.eventually (gt_mem_nhds h)

lemma p1wi_ht_gt {z : S2} {r : ℝ} (h : r < p1nsHt z) : ∀ᶠ y in 𝓝 z, r < p1nsHt y :=
  contMDiff_p1nsHt.continuous.continuousAt.eventually (lt_mem_nhds h)

lemma p1wi_chi_one {y : S2} (h : 43 / 50 < p1nsHt y) : p1bu1Chi y = 1 := by
  by_contra hc
  exact absurd (p1bu1Chi_ht' hc) (not_lt.2 h.le)

lemma p1wi_hd_I : P1WiHd (t4kI a) := fun y v =>
  (congrArg (fun L : E2 →L[ℝ] E2 => L v) (zr_t4kN_holo _ _ _ _ a y)).symm

variable {W : twoSpheres.S → S2} {M Mi : S2 → E2 →L[ℝ] E2} (hF : P1byFr W M Mi)

local notation "TT" => p1byTr ha hF
local notation "GG" => p1NGl stdCutoff a W

lemma p1wi_gl_one {y : S2} (h : zyB a y = 1) : p1NGl stdCutoff a W y = W (Sum.inl y) := by
  by_cases hn : y = -pt 2
  · exact if_pos (Or.inl hn)
  · exact p1NGl_of_one W (by rw [← h]; exact (t4kG_of hn).symm)

/-- `H F = M F₁` where `b_a = 1`. -/
lemma p1wi_H_one {y : S2} (h : zyB a y = 1) (F : Form E2 twoSpheres) :
    (TT).H F y = (M y).comp (F (Sum.inl y)) := by
  by_cases hc : (TT).χ y = 1
  · have hs := hF.src y (by
      have h1 : p1bu1Chi y ≠ 0 := by rw [show p1bu1Chi y = 1 from hc]; exact one_ne_zero
      linarith [p1bu1Chi_ht h1])
    rw [P1Bu1Tr.H_of_eq _ hc, P1Bu1Tr.glu_of_b h]
    refine ContinuousLinearMap.ext fun e => ?_
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1NGl stdCutoff a W y)
      (p1NGl stdCutoff a W y) ((TT).χ y • tangentCoordChange 𝓘(ℝ, E2) (W (Sum.inl y)) (pt 2 : S2)
        (W (Sum.inl y)) (M y (F (Sum.inl y) e))) = _
    rw [hc, one_smul, p1wi_gl_one h]
    exact s2_tcc_inv _ _ hs _
  · exact P1Bu1Tr.H_of_ne _ hc F

/-- `H F = K (b_a Γ F₁ + (1 - b_a) I_a^* F₂)` near the node. -/
lemma p1wi_H_near {y : S2} (h : 43 / 50 < p1nsHt y) (F : Form E2 twoSpheres) :
    (TT).H F y = ((TT).K y).comp (zyB a y • ((TT).Γ y).comp (F (Sum.inl y)) +
      (1 - zyB a y) • zwPull (t4kI a) (fun w => F (Sum.inr w)) y) := by
  have hc : (TT).χ y = 1 := p1wi_chi_one h
  rw [P1Bu1Tr.H_of_eq _ hc]
  congr 1
  change zyB a y • ((TT).χ y • ((TT).Γ y).comp (F (Sum.inl y))) + _ = _
  rw [hc, one_smul]; rfl

/-- `B g = M⁻¹ g` on the first sphere, where `b_a = 1`. -/
lemma p1wi_B_one {y : S2} (h : zyB a y = 1) (g : Form E2 sphere3) :
    (TT).B g (Sum.inl y) = (Mi y).comp (g y) := by
  by_cases hc : (TT).χ y = 1
  · have hs := hF.src y (by
      have h1 : p1bu1Chi y ≠ 0 := by rw [show p1bu1Chi y = 1 from hc]; exact one_ne_zero
      linarith [p1bu1Chi_ht h1])
    rw [P1Bu1Tr.B_inl_of_eq _ hc, h, P1Bu1Tr.F3_one, one_smul]
    refine ContinuousLinearMap.ext fun e => congrArg (Mi y) ?_
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (W (Sum.inl y)) (W (Sum.inl y))
      (tangentCoordChange 𝓘(ℝ, E2) (p1NGl stdCutoff a W y) (pt 2 : S2)
        (p1NGl stdCutoff a W y) (g y e)) = _
    rw [p1wi_gl_one h]
    exact s2_tcc_inv _ _ hs _
  · exact P1Bu1Tr.B_inl_of_ne _ hc g

lemma p1wi_b_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (zyB a) := t4kG_contMDiff _

variable {v₁ : S2 → S2} {N₁ N₂ : Prop} {δ : ℝ} (hδ : 0 ≤ δ)
  (hG : ∀ z, P1WiVQ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) (p1NGl stdCutoff a W) z)
  (hW : ∀ z ≠ pt 2, P1WiVQ (N₁ ∧ z = -pt 2) (fun y => W (Sum.inl y)) z)
  (hM : ∀ z ≠ pt 2, P1WiLQ (N₁ ∧ z = -pt 2) v₁ (fun y => W (Sum.inl y)) M z)
  (hMi : ∀ z ≠ pt 2, P1WiLQ (N₁ ∧ z = -pt 2) (fun y => W (Sum.inl y)) v₁ Mi z)

lemma p1wi_two_ne : (pt 2 : S2) ≠ -pt 2 := fun h => by
  have := congrArg p1nsHt h
  rw [p1nsHt_pt2, p1nsHt_neg_two] at this
  norm_num at this

lemma p1wi_ne_two {z : S2} (h : p1nsHt z < 9 / 10) : z ≠ pt 2 := fun e => by
  rw [e, p1nsHt_pt2] at h; norm_num at h

lemma p1wi_ne_neg {z : S2} (h : ¬ p1nsHt z < 9 / 10) : z ≠ -pt 2 :=
  p1ns_ne_neg_of_ht (by linarith [not_lt.1 h])

include hG hF in
lemma p1wi_K_LQ {z : S2} (h : ¬ p1nsHt z < 9 / 10) :
    P1WiLQ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) (fun _ => pt 2) GG (TT).K z :=
  p1wi_LQ_out (hG z) ((p1wi_ht_gt (r := 43 / 50) (by linarith [not_lt.1 h])).mono fun _ hy =>
    p1by_G_src hF (by linarith))

include hG hF in
lemma p1wi_Ki_LQ {z : S2} (h : ¬ p1nsHt z < 9 / 10) :
    P1WiLQ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) GG (fun _ => pt 2) (TT).Ki z :=
  p1wi_LQ_in (hG z) ((p1wi_ht_gt (r := 43 / 50) (by linarith [not_lt.1 h])).mono fun _ hy =>
    p1by_G_src hF (by linarith))

include hG hM hW in
/-- **The gluing of forms at one node keeps the class `(2, δ)`.** -/
theorem p1wi_tr_H {F : Form E2 twoSpheres}
    (h1 : ∀ z ≠ pt 2, P1WiQ (N₁ ∧ z = -pt 2) δ v₁ (fun y => F (Sum.inl y)) z)
    (h2 : ∀ z ≠ pt 2, P1WiQ (N₂ ∧ z = -pt 2) δ (fun _ => pt 2) (fun y => F (Sum.inr y)) z)
    (z : S2) : P1WiQ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) δ GG ((TT).H F) z := by
  by_cases hz : p1nsHt z < 9 / 10
  · have hne := p1wi_ne_two hz
    have hb : ∀ᶠ y in 𝓝 z, zyB a y = 1 := (p1wi_ht_lt hz).mono fun y hy => p1bv_b_far' ha hy.le
    exact (((h1 z hne).mul (hM z hne)).congr (hb.mono fun y hy => (p1wi_gl_one hy).symm)
      (hb.mono fun y hy => (p1wi_H_one ha hF hy F).symm)).imp
        ⟨Or.inl, fun h => h.elim id fun h => absurd h.2 hne⟩
  · have hz' : 43 / 50 < p1nsHt z := by linarith [not_lt.1 hz]
    have hK := p1wi_K_LQ ha hF hG hz
    refine P1WiQ.congr (P1WiQ.mul hK ?_) (EventuallyEq.refl _ _)
      ((p1wi_ht_gt hz').mono fun y hy => (p1wi_H_near ha hF hy F).symm)
    by_cases h0 : z = pt 2
    · subst h0
      have hb : ∀ᶠ y in 𝓝 (pt 2 : S2), zyB a y = 0 := t4kG_eventually_zero _
      have h3 := (h2 (t4kI a (pt 2)) (by rw [t4kI_pt2 ha]; exact p1wi_two_ne.symm)).pull (t4kI a)
        p1wi_hd_I
      refine (h3.congr (EventuallyEq.refl _ _) (hb.mono fun y hy => ?_)).imp
        ⟨fun h => Or.inr ⟨h.1, rfl⟩, fun h => ?_⟩
      · change _ = zyB a y • _ + (1 - zyB a y) • _
        rw [hy, zero_smul, zero_add, sub_zero, one_smul]
        rfl
      · exact h.elim (fun h => absurd h.2 p1wi_two_ne) fun h => ⟨h.1, t4kI_pt2 ha⟩
    · have hn := p1wi_ne_neg hz
      have hne : t4kI a z ≠ pt 2 := fun h => hn (by rw [← t4kI_invol ha z, h, t4kI_pt2 ha])
      have hF' : ¬ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) := fun h =>
        h.elim (fun h => hn h.2) fun h => h0 h.2
      have e1 : (N₁ ∧ z = -pt 2) ↔ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) :=
        ⟨Or.inl, fun h => absurd h hF'⟩
      have e2 : (N₂ ∧ t4kI a z = -pt 2) ↔ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) :=
        ⟨fun h => absurd (by rw [← t4kI_invol ha z, h.2, t4kI_neg ha]) h0, fun h => absurd h hF'⟩
      have hΓ : P1WiLQ (N₁ ∧ z = -pt 2) v₁ (fun _ => pt 2) (TT).Γ z :=
        (p1wi_LQ_in (hW z h0) ((p1wi_ht_gt hz').mono fun y hy => hF.src y (by linarith))).comp
          (hM z h0)
      have h3 := ((h2 (t4kI a z) hne).pull (t4kI a) p1wi_hd_I).imp e2
      exact ((((h1 z h0).mul hΓ).imp e1).fmul p1wi_b_smooth).add
        (h3.fmul (contMDiff_const.sub p1wi_b_smooth))

lemma p1wi_F3_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => Neck.F3 (zyB a y) :=
  Neck.contDiff_F3.contMDiff.comp p1wi_b_smooth

lemma p1wi_F4_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => Neck.F4 (zyB a y) :=
  Neck.contDiff_F4.contMDiff.comp p1wi_b_smooth

include hδ hG hMi hW in
/-- **The splitting of forms at one node keeps the class `(2, δ)`**, on the first sphere. -/
theorem p1wi_tr_B_inl {g : Form E2 sphere3}
    (h : ∀ z, P1WiQ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) δ GG g z) (z : S2) :
    P1WiQ (N₁ ∧ z = -pt 2 ∨ z = pt 2) δ v₁ (fun y => (TT).B g (Sum.inl y)) z := by
  by_cases hz : p1nsHt z < 9 / 10
  · have hne := p1wi_ne_two hz
    have hb : ∀ᶠ y in 𝓝 z, zyB a y = 1 := (p1wi_ht_lt hz).mono fun y hy => p1bv_b_far' ha hy.le
    have h1 := ((h z).imp (n' := N₁ ∧ z = -pt 2)
      ⟨fun h => h.elim id fun h => absurd h.2 hne, Or.inl⟩).congr
      (hb.mono fun y hy => p1wi_gl_one hy) (EventuallyEq.refl _ _)
    exact (((h1.mul (hMi z hne))).congr (EventuallyEq.refl _ _)
      (hb.mono fun y hy => (p1wi_B_one ha hF hy g).symm)).imp
        ⟨Or.inl, fun h => h.elim id fun h => absurd h hne⟩
  · have hz' : 43 / 50 < p1nsHt z := by linarith [not_lt.1 hz]
    by_cases h0 : z = pt 2
    · subst h0
      exact p1wi_Q_of_zero hδ ((t4kG_eventually_zero _).mono fun y hy => p1by_B_inl_b _ g hy)
    · have hn := p1wi_ne_neg hz
      have hF' : ¬ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) := fun h =>
        h.elim (fun h => hn h.2) fun h => h0 h.2
      have e1 : (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) ↔ (N₁ ∧ z = -pt 2) :=
        ⟨fun h => absurd h hF', Or.inl⟩
      have hΓ : P1WiLQ (N₁ ∧ z = -pt 2) (fun _ => pt 2) v₁ (TT).Γi z :=
        (hMi z h0).comp (p1wi_LQ_out (hW z h0)
          ((p1wi_ht_gt hz').mono fun y hy => hF.src y (by linarith)))
      have h1 := ((((h z).mul (p1wi_Ki_LQ ha hF hG hz)).imp e1).fmul
        (g := fun y => Neck.F3 (zyB a y)) p1wi_F3_smooth).mul hΓ
      exact (h1.congr (EventuallyEq.refl _ _) ((p1wi_ht_gt hz').mono fun y hy =>
        (P1Bu1Tr.B_inl_of_eq (TT) (p1wi_chi_one hy) g).symm)).imp
          ⟨Or.inl, fun h => h.elim id fun h => absurd h h0⟩

include hδ hG in
/-- **The splitting of forms at one node keeps the class `(2, δ)`**, on the second sphere. -/
theorem p1wi_tr_B_inr {g : Form E2 sphere3}
    (h : ∀ z, P1WiQ (N₁ ∧ z = -pt 2 ∨ N₂ ∧ z = pt 2) δ GG g z) (w : S2) :
    P1WiQ (N₂ ∧ w = -pt 2 ∨ w = pt 2) δ (fun _ => pt 2) (fun y => (TT).B g (Sum.inr y)) w := by
  have e : (fun y => (TT).B g (Sum.inr y)) =
      zwPull (t4kI a) fun y => Neck.F4 (zyB a y) • ((TT).Ki y).comp (g y) :=
    funext fun y => ContinuousLinearMap.ext fun v => p1by_B_inr (TT) g y v
  rw [e]
  refine P1WiQ.pull (u := fun _ => pt 2) (t4kI a) p1wi_hd_I ?_
  by_cases hz : p1nsHt (t4kI a w) < 9 / 10
  · refine p1wi_Q_of_zero hδ ((p1wi_ht_lt hz).mono fun y hy => ?_)
    rw [p1bv_b_far' ha hy.le, P1Bu1Tr.F4_one, zero_smul]
  · have h1 := ((h _).mul (p1wi_Ki_LQ ha hF hG hz)).fmul
      (g := fun y => Neck.F4 (zyB a y)) p1wi_F4_smooth
    refine h1.imp ⟨fun h => h.elim (fun h => absurd h.2 (p1wi_ne_neg hz)) fun h => Or.inl ⟨h.1, ?_⟩,
      fun h => h.elim (fun h => Or.inr ⟨h.1, ?_⟩) fun h => absurd ?_ (p1wi_ne_neg hz)⟩
    · rw [← t4kI_invol ha w, h.2, t4kI_pt2 ha]
    · rw [h.2, t4kI_neg ha]
    · rw [h, t4kI_pt2 ha]

end Tr

end GWMemoir
