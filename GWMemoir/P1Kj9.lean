import GWMemoir.P1Kj7
import GWMemoir.P1Hf7

/-!
# Frames of `u*TS²` along the centre of a twisted chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9.
Let `u(y) = T_y ex_{b(y)}(η(y))` on one component, `T` a smooth family of Möbius maps, constant near
the nodal points.  The derivative of `ex` and of `T_y` gives a smooth frame of `u*TS²` in terms of
`b*TS²`; near a nodal point `p` it is `R_y` in the charts `φ` and `ψ`, where `R_y` is the derivative
of `ψ T_p φ⁻¹` at `φ(ex(η(y)))`.  With a cut-off it is changed so that it is the constant `R_p` near
`p`.

* `p1kj_dfam`: the partial derivative of a smooth family of maps of `S²` is smooth;
* `p1kjH`: the family with derivative the frame;
* **`p1kj_frame_step`**: the change near one nodal point;
* **`p1kj_frame`**: the frame on one component.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Partial derivatives of families -/

lemma p1kj_hat_fderiv {f : S2 → S2} {q : S2} (hf : MDifferentiableAt 𝐈 𝐈 f q) :
    p1wiHat q (f q) (mfderiv 𝐈 𝐈 f q) = fderiv ℝ (fun e : E3 => (f (retr e) : E3)) q := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) 𝐈 retr (q : E3) :=
    (contMDiffAt_retr q).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝐈 𝐈 f (retr (q : E3)) := by rw [retr_coe]; exact hf
  have h3 : MDifferentiableAt 𝐈 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (f (retr (q : E3))) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) _).mdifferentiableAt (by simp)
  have e1 := mfderiv_comp (I' := 𝐈) (q : E3) h3 (h2.comp _ h1)
  have e2 := mfderiv_comp (I' := 𝐈) (q : E3) h2 h1
  rw [← mfderiv_eq_fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  have k1 := congrArg (fun L : E3 →L[ℝ] E3 => L w) e1
  have k2 := congrArg (fun L : E3 →L[ℝ] E2 => L w) e2
  have key : ∀ r : S2, r = q → incD (f r) ((mfderiv 𝐈 𝐈 f r : E2 →L[ℝ] E2) (retrD q w)) =
      incD (f q) ((mfderiv 𝐈 𝐈 f q : E2 →L[ℝ] E2) (retrD q w)) := by rintro _ rfl; rfl
  refine (key _ (retr_coe q)).symm.trans ?_
  exact (congrArg (incD (f (retr (q : E3)))) k2).symm.trans k1.symm

/-- **The partial derivative of a smooth family** along a smooth graph. -/
theorem p1kj_dfam {F : S2 → S2 → S2} {c : S2 → S2} {D : Set (S2 × S2)} (hD : IsOpen D)
    (hF : ∀ p ∈ D, ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => F p.1 p.2) p)
    (hc : ContMDiff 𝐈 𝐈 ∞ c) {y₀ : S2} (h0 : (y₀, c y₀) ∈ D) :
    ContMDiffAt 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞
      (fun y => p1wiHat (c y) (F y (c y)) (mfderiv 𝐈 𝐈 (F y) (c y))) y₀ := by
  set κ := extChartAt 𝐈 y₀ with hκ
  set Φ : E2 → E3 → E3 := fun x e => (F (κ.symm x) (retr e) : E3) with hΦ
  have hκ0 : κ.symm (κ y₀) = y₀ := κ.left_inv (mem_extChartAt_source _)
  have hks : ContMDiff 𝐈 𝐈 ∞ κ.symm := contMDiff_s2_symm _
  have hcs : ContDiffAt ℝ ∞ (fun x => (c (κ.symm x) : E3)) (κ y₀) :=
    (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp (hc.comp hks)) _).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (uncurry Φ) (κ y₀, (c (κ.symm (κ y₀)) : E3)) := by
    rw [hκ0]
    have h2 : ContMDiffAt 𝓘(ℝ, E2 × E3) (𝐈.prod 𝐈) ∞
        (fun q : E2 × E3 => (κ.symm q.1, retr q.2)) (κ y₀, (c y₀ : E3)) :=
      (ContMDiffAt.comp (κ y₀, (c y₀ : E3)) (hks _) contDiff_fst.contMDiff.contMDiffAt).prodMk
        (ContMDiffAt.comp (g := retr) (κ y₀, (c y₀ : E3)) (contMDiffAt_retr (c y₀))
          contDiff_snd.contMDiff.contMDiffAt)
    have h3 : ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => F p.1 p.2)
        (κ.symm (κ y₀), retr (c y₀ : E3)) := by
      rw [hκ0, retr_coe]; exact hF _ h0
    have h4 := ContMDiffAt.comp (g := fun p : S2 × S2 => F p.1 p.2)
      (f := fun q : E2 × E3 => (κ.symm q.1, retr q.2)) (κ y₀, (c y₀ : E3)) h3 h2
    exact ((contMDiff_coe_sphere (m := ∞) (n := 2) _).comp _ h4).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (Φ x) (c (κ.symm x) : E3)) (κ y₀) :=
    ContDiffAt.fderiv (g := fun x => (c (κ.symm x) : E3)) h1 hcs (by simp)
  have h3 : ContMDiffAt 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞
      (fun y => fderiv ℝ (Φ (κ y)) (c (κ.symm (κ y)) : E3)) y₀ :=
    ContMDiffAt.comp (g := fun x => fderiv ℝ (Φ x) (c (κ.symm x) : E3)) y₀ h2.contMDiffAt
      contMDiffAt_extChartAt
  refine h3.congr_of_eventuallyEq ?_
  have hDo : IsOpen {y | (y, c y) ∈ D} := hD.preimage (continuous_id.prodMk hc.continuous)
  filter_upwards [hDo.mem_nhds h0, (isOpen_extChartAt_source (I := 𝐈) y₀).mem_nhds
    (mem_extChartAt_source _)] with y hy hy'
  have e : κ.symm (κ y) = y := κ.left_inv hy'
  rw [e, p1kj_hat_fderiv (f := F y) (((hF _ hy).comp (c y) (f := fun z => (y, z))
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)), hΦ]
  simp only [e]

/-! ## 2. The change of a frame near one point -/

/-- The injectivity of `R_y + χ(R - R_y)` for `R_y` near `R`. -/
lemma p1kj_inj_near {R : E2 →L[ℝ] E2} (hR : Injective R) : ∃ δ > 0, ∀ (S : E2 →L[ℝ] E2) (t : ℝ),
    ‖S - R‖ < δ → 0 ≤ t → t ≤ 1 → Injective (S + t • (R - S)) := by
  obtain ⟨K, hK, hKR⟩ := LinearMap.exists_antilipschitzWith (R : E2 →ₗ[ℝ] E2)
    (LinearMap.ker_eq_bot.2 hR)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(K : ℝ)⁻¹, by positivity, fun S t hS h0 h1 => ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hne
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hne
  have a1 : ‖v‖ ≤ K * ‖R v‖ := by simpa using hKR.le_mul_dist v 0
  have a2 : R v = (1 - t) • ((R - S) v) := by
    have : S v + t • (R v - S v) = 0 := hv
    have e : R v = (1 - t) • (R v - S v) + (S v + t • (R v - S v)) := by module
    rw [this, add_zero] at e
    exact e
  have a3 : ‖R v‖ ≤ ‖S - R‖ * ‖v‖ := by
    rw [a2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc (1 - t) * ‖(R - S) v‖ ≤ 1 * ‖(R - S) v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ‖R - S‖ * ‖v‖ := by rw [one_mul]; exact (R - S).le_opNorm v
      _ = _ := by rw [norm_sub_rev]
  have a4 : ‖v‖ < ‖v‖ := by
    calc ‖v‖ ≤ K * (‖S - R‖ * ‖v‖) := a1.trans (mul_le_mul_of_nonneg_left a3 hK'.le)
      _ < K * ((K : ℝ)⁻¹ * ‖v‖) := by gcongr
      _ = ‖v‖ := by rw [← mul_assoc, mul_inv_cancel₀ hK'.ne', one_mul]
  exact lt_irrefl _ a4

/-- **The change of a frame near one point.** -/
theorem p1kj_frame_step {b u : S2 → S2} {Θ Θ₁ : S2 → E2 →L[ℝ] E2}
    (hΘ : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (u y) (Θ y))
    (hi : ∀ y, Injective (Θ y)) {p : S2}
    (hΘ₁ : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞
      (fun y => p1wiHat (b y) (u y) (Θ₁ y)) y) {B Γ₀ S : S2 → E2 →L[ℝ] E2} {R : E2 →L[ℝ] E2}
    (hR : Injective R) (hΓ : ∀ᶠ y in 𝓝 p, Injective (Γ₀ y)) (hS : Tendsto S (𝓝 p) (𝓝 R))
    (h0 : ∀ᶠ y in 𝓝 p, (B y).comp (Θ y) = (S y).comp (Γ₀ y))
    (h1 : ∀ᶠ y in 𝓝 p, (B y).comp (Θ₁ y) = R.comp (Γ₀ y)) (Z : Finset S2) (hZ : p ∉ Z) :
    ∃ Θ' : S2 → E2 →L[ℝ] E2,
      (ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (u y) (Θ' y)) ∧
      (∀ y, Injective (Θ' y)) ∧ (∀ᶠ y in 𝓝 p, (B y).comp (Θ' y) = R.comp (Γ₀ y)) ∧
      ∀ q ∈ Z, ∀ᶠ y in 𝓝 q, Θ' y = Θ y := by
  obtain ⟨δ, hδ, hinj⟩ := p1kj_inj_near hR
  have hSn : ∀ᶠ y in 𝓝 p, ‖S y - R‖ < δ := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hS)
    exact this.eventually (gt_mem_nhds hδ)
  have hZn : (↑Z : Set S2)ᶜ ∈ 𝓝 p := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hZ
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝐈) p).mem_iff.1
    (inter_mem (hΘ₁.and (hΓ.and (hSn.and (h0.and h1)))) hZn)
  have hoff : ∀ y ∉ tsupport f, f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  refine ⟨fun y => Θ y + f y • (Θ₁ y - Θ y), ?_, fun y => ?_, ?_, fun q hq => ?_⟩
  · have e : (fun y => p1wiHat (b y) (u y) (Θ y + f y • (Θ₁ y - Θ y))) = fun y =>
        p1wiHat (b y) (u y) (Θ y) +
          f y • (p1wiHat (b y) (u y) (Θ₁ y) - p1wiHat (b y) (u y) (Θ y)) := funext fun y => by
      rw [p1wiHat_add, p1wiHat_smul]
      congr 2
      ext1 w
      simp [p1wiHat_apply]
    rw [e]
    refine hΘ.add (contMDiff_of_tsupport fun y hy => ?_)
    exact (f.contMDiff y).smul (((hf (tsupport_smul_subset_left _ _ hy)).1.1).sub (hΘ y))
  · by_cases hy : y ∈ tsupport f
    · obtain ⟨⟨-, a1, a2, a3, a4⟩, -⟩ := hf hy
      have k := (hinj (S y) (f y) a2 f.nonneg f.le_one).comp a1
      refine Injective.of_comp (f := B y) ?_
      have e : (B y) ∘ (Θ y + f y • (Θ₁ y - Θ y)) = (S y + f y • (R - S y)) ∘ (Γ₀ y) :=
        funext fun v => by
          have b1 := congrArg (fun L : E2 →L[ℝ] E2 => L v) a3
          have b2 := congrArg (fun L : E2 →L[ℝ] E2 => L v) a4
          simp only [ContinuousLinearMap.comp_apply] at b1 b2
          simp only [comp_apply, add_apply, smul_apply,
            sub_apply, map_add, map_smul, map_sub, b1, b2]
      rw [e]; exact k
    · change Injective (Θ y + f y • (Θ₁ y - Θ y))
      rw [hoff y hy, zero_smul, add_zero]; exact hi y
  · filter_upwards [f.eventuallyEq_one, h1] with y e1 e2
    have e1' : f y = 1 := e1
    rw [e1', one_smul, add_sub_cancel]; exact e2
  · have : q ∉ tsupport f := fun h => (hf h).2 hq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with y e
    have e' : f y = 0 := e
    rw [e', zero_smul, add_zero]

/-! ## 3. The frame from the derivative of the family -/

/-- The family `H_y(z) = T_y ex_{b(y)}(ex_{b(y)}⁻¹(z) + η(y))`. -/
def p1kjH (b : S2 → S2) (η : S2 → E2) (T : S2 → p1Conf3) (y z : S2) : S2 :=
  p1Mob (T y) (p1NLoc.ex ⟨b y, p1NLocInv (b y) z + η y⟩)

/-- The derivative of `ψ t φ⁻¹` at `φ(w)`. -/
def p1kjRn (ψ : OpenPartialHomeomorph S2 E2) (t : p1Conf3) (w : S2) : E2 →L[ℝ] E2 :=
  fderiv ℝ (fun x : E2 => ψ (p1Mob t ((φ₂).symm x))) (φ₂ w)

lemma p1kj_mob_sm (t : p1Conf3) (w : S2) : ContMDiffAt 𝐈 𝐈 ∞ (fun w => p1Mob t w) w :=
  ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2) (f := fun w => (t, w)) w
    (contMDiff_p1Mob _) (contMDiffAt_const.prodMk contMDiffAt_id)

lemma p1kj_ex_sm (q : S2) (x : E2) : ContMDiffAt 𝐈 𝐈 ∞ (fun v : E2 => p1NLoc.ex ⟨q, v⟩) x := by
  have h3 : ContMDiffAt 𝐈 (𝐈.tangent) ∞ (fun v : E2 => (⟨q, retrD q (incD q v)⟩ :
      TangentBundle 𝐈 S2)) x :=
    p1kj_tot contMDiffAt_const (incD q).contDiff.contDiffAt.contMDiffAt
  refine ((contMDiff_p1NLocEx _).comp _ h3).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  change p1NLocEx ⟨q, v⟩ = p1NLocEx ⟨q, retrD q (incD q v)⟩
  rw [retrD_incD]

lemma p1kjH_b (b : S2 → S2) (η : S2 → E2) (T : S2 → p1Conf3) (y : S2) :
    p1kjH b η T y (b y) = p1Mob (T y) (p1NLoc.ex ⟨b y, η y⟩) := by
  rw [p1kjH, p1kj_inv_self, zero_add]

section Frame

variable {b : S2 → S2} {η : S2 → E2} {T : S2 → p1Conf3} (hb : ContMDiff 𝐈 𝐈 ∞ b)
  (hη : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun y => incD (b y) (η y)) (hT : ContMDiff 𝐈 p1I3 ∞ T)

/-- The domain of the family. -/
def p1kjHD (b : S2 → S2) : Set (S2 × S2) := {p | p.2 ∈ p1NLocImg (b p.1)}

include hb in
lemma isOpen_p1kjHD : IsOpen (p1kjHD b) :=
  p1hi_isOpen_dom.preimage ((hb.continuous.comp continuous_fst).prodMk continuous_snd)

include hb hη hT in
lemma p1kjH_smooth {p : S2 × S2} (hp : p ∈ p1kjHD b) :
    ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => p1kjH b η T p.1 p.2) p := by
  have h1 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (b p.1 : E3)) p :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp (hb.comp contMDiff_fst)) p
  have h2 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (p.2 : E3)) p :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp contMDiff_snd) p
  have hV : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞
      (fun p : S2 × S2 => p1hk1V ((b p.1 : E3), (p.2 : E3))) p :=
    ContMDiffAt.comp (g := p1hk1V) (f := fun p : S2 × S2 => ((b p.1 : E3), (p.2 : E3))) p
      (p1hk1V_smooth hp).contMDiffAt (h1.prodMk_space h2)
  have hE : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => incD (b p.1) (η p.1)) p :=
    (hη.comp contMDiff_fst) p
  have h3 := (contMDiff_p1NLocEx _).comp p
    (p1kj_tot ((hb.comp contMDiff_fst) p) (hV.add hE))
  have h4 : ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞
      (fun p : S2 × S2 => p1NLocEx ⟨b p.1, p1NLocInv (b p.1) p.2 + η p.1⟩) p := by
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    change _ = p1NLocEx ⟨b r.1, retrD (b r.1) (p1hk1V ((b r.1 : E3), (r.2 : E3)) +
      incD (b r.1) (η r.1))⟩
    rw [map_add, retrD_incD]; rfl
  exact ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun p : S2 × S2 => (T p.1, p1NLocEx ⟨b p.1, p1NLocInv (b p.1) p.2 + η p.1⟩)) p
    (contMDiff_p1Mob _) (((hT p.1).comp p contMDiffAt_fst).prodMk h4)

include hb hη hT in
lemma p1kjH_md (y : S2) : MDifferentiableAt 𝐈 𝐈 (p1kjH b η T y) (b y) :=
  (ContMDiffAt.comp (g := fun p : S2 × S2 => p1kjH b η T p.1 p.2) (b y) (f := fun z => (y, z))
    (p1kjH_smooth hb hη hT (p1kj_self_img (b y)))
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

include hb hη hT in
/-- **The derivative of the family is injective.** -/
lemma p1kjH_inj (y : S2) : Injective (mfderiv 𝐈 𝐈 (p1kjH b η T y) (b y)) := by
  -- a left inverse near `b y`
  set K : S2 → S2 := fun w =>
    p1NLoc.ex ⟨b y, p1NLocInv (b y) (p1Mob (p1hdInv (T y)) w) - η y⟩ with hK
  have hKH : ∀ z ∈ p1NLocImg (b y), K (p1kjH b η T y z) = z := fun z hz => by
    have h1 : p1NLocInv (b y) (p1NLoc.ex ⟨b y, p1NLocInv (b y) z + η y⟩) =
      p1NLocInv (b y) z + η y := p1NLocInv_ex _ _
    rw [hK, p1kjH]
    simp only
    rw [p1Mob_p1hdInv, p1MobInv_p1Mob, h1, add_sub_cancel_right]
    exact p1NLoc_ex_inv hz
  have hK0 : p1Mob (p1hdInv (T y)) (p1kjH b η T y (b y)) = p1NLoc.ex ⟨b y, η y⟩ := by
    rw [p1kjH_b, p1Mob_p1hdInv, p1MobInv_p1Mob]
  have hKd : MDifferentiableAt 𝐈 𝐈 K (p1kjH b η T y (b y)) := by
    have k1 : ContMDiffAt 𝐈 𝐈 ∞ (fun w => p1Mob (p1hdInv (T y)) w) (p1kjH b η T y (b y)) :=
      p1kj_mob_sm _ _
    have k2 : ContMDiffAt 𝐈 𝐈 ∞ (p1NLocInv (b y))
        (p1Mob (p1hdInv (T y)) (p1kjH b η T y (b y))) := by
      rw [hK0]; exact p1kj_inv_smooth (p1NLocEx_mem_img _ _)
    have k3 := (ContMDiffAt.comp (g := p1NLocInv (b y)) _ k2 k1)
    have k4 : ContMDiffAt 𝐈 𝐈 ∞ (fun v : E2 => p1NLoc.ex ⟨b y, v - η y⟩)
        (p1NLocInv (b y) (p1Mob (p1hdInv (T y)) (p1kjH b η T y (b y)))) :=
      ContMDiffAt.comp (g := fun v : E2 => p1NLoc.ex ⟨b y, v⟩) (f := fun v : E2 => v - η y) _
        (p1kj_ex_sm _ _) (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    exact (ContMDiffAt.comp (g := fun v : E2 => p1NLoc.ex ⟨b y, v - η y⟩)
      (f := fun w => p1NLocInv (b y) (p1Mob (p1hdInv (T y)) w)) (p1kjH b η T y (b y))
      k4 k3).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp (I' := 𝐈) (b y) hKd (p1kjH_md hb hη hT y)
  have h3 : K ∘ p1kjH b η T y =ᶠ[𝓝 (b y)] id := by
    filter_upwards [(p1kj_isOpen_img (b y)).mem_nhds (p1kj_self_img (b y))] with z hz using hKH z hz
  rw [h3.mfderiv_eq, mfderiv_id] at h2
  intro v w hvw
  have k := fun v => congrArg (fun L : TangentSpace 𝐈 (b y) →L[ℝ] TangentSpace 𝐈 (b y) => L v) h2
  have a1 : v = mfderiv 𝐈 𝐈 K (p1kjH b η T y (b y)) (mfderiv 𝐈 𝐈 (p1kjH b η T y) (b y) v) := k v
  have a2 : w = mfderiv 𝐈 𝐈 K (p1kjH b η T y (b y)) (mfderiv 𝐈 𝐈 (p1kjH b η T y) (b y) w) := k w
  rw [a1, a2, hvw]

/-! ## 4. The frame near a nodal point -/

/-- `ψ t φ⁻¹` is smooth at `φ(w)` if `t w` lies in the domain of `ψ`. -/
lemma p1kj_g_sm {ψ : OpenPartialHomeomorph S2 E2} (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    {t : p1Conf3} {w : S2} (hw : w ∈ (φ₂).source) (hs : p1Mob t w ∈ ψ.source) :
    ContDiffAt ℝ ∞ (fun x : E2 => ψ (p1Mob t ((φ₂).symm x))) (φ₂ w) := by
  have e : (φ₂).symm (φ₂ w) = w := (φ₂).left_inv hw
  have h1 : ContMDiffAt 𝐈 𝐈 ∞ (fun z => p1Mob t z) ((φ₂).symm (φ₂ w)) := p1kj_mob_sm _ _
  have h2 : ContMDiffAt 𝐈 𝐈 ∞ ψ (p1Mob t ((φ₂).symm (φ₂ w))) := by
    rw [e]; exact (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hs)
  exact (ContMDiffAt.comp (g := ψ) (φ₂ w) h2
    (ContMDiffAt.comp (g := fun z => p1Mob t z) (φ₂ w) h1 (p1kj_e2_sm _))).contDiffAt

lemma p1kj_W_chart {q : S2} (hq : q ∈ (φ₂).source) (hq1 : ‖φ₂ q‖ < 1) (v : E2) :
    p1NLoc.ex ⟨q, v⟩ ∈ (φ₂).source ∧
      φ₂ (p1NLoc.ex ⟨q, v⟩) = φ₂ q + tangentCoordChange 𝐈 q (pt 2 : S2) q v := by
  have hc := p1lCen_of_chart_lt hq hq1
  refine ⟨p1hi_img_source hc (p1NLocEx_mem_img _ _) hq, ?_⟩
  rw [p1NLoc_chart hq hc]
  exact (φ₂).right_inv (by rw [S2_target]; trivial)

include hb hη hT in
/-- **The frame in the charts `φ` and `ψ`** near a nodal point. -/
theorem p1kjH_near {y : S2} {ψ : OpenPartialHomeomorph S2 E2}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) (hq : b y ∈ (φ₂).source) (hq1 : ‖φ₂ (b y)‖ < 1)
    (hs : p1kjH b η T y (b y) ∈ ψ.source) (v : E2) :
    (mfderiv 𝐈 𝐈 ψ (p1kjH b η T y (b y)) (mfderiv 𝐈 𝐈 (p1kjH b η T y) (b y) v) : E2) =
      p1kjRn ψ (T y) (p1NLoc.ex ⟨b y, η y⟩) (tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y) v) := by
  obtain ⟨hWs, hWc⟩ := p1kj_W_chart hq hq1 (η y)
  set w := p1NLoc.ex ⟨b y, η y⟩ with hw
  set g : E2 → E2 := fun x => ψ (p1Mob (T y) ((φ₂).symm x)) with hg
  set k : E2 := φ₂ w - φ₂ (b y) with hk
  have hs' : p1Mob (T y) w ∈ ψ.source := by rw [p1kjH_b] at hs; exact hs
  have hgd : DifferentiableAt ℝ g (φ₂ w) := (p1kj_g_sm hψ hWs hs').differentiableAt (by simp)
  have hkw : φ₂ (b y) + k = φ₂ w := by rw [hk]; abel
  have hφd : MDifferentiableAt 𝐈 𝐈 φ₂ (b y) := s2_mdifferentiableAt_chart _ _ hq
  have e1 : ψ ∘ p1kjH b η T y =ᶠ[𝓝 (b y)] (fun x => g (x + k)) ∘ φ₂ := by
    filter_upwards [(p1kj_isOpen_img (b y)).mem_nhds (p1kj_self_img (b y))] with z hz
    have hc := p1lCen_of_chart_lt hq hq1
    change ψ (p1Mob (T y) (p1NLoc.ex ⟨b y, p1NLocInv (b y) z + η y⟩)) =
      ψ (p1Mob (T y) ((φ₂).symm (φ₂ z + k)))
    rw [p1NLoc_chart hq hc, map_add, p1hi_read_affine hq hc hz, hk, hWc]
    congr 3
    abel
  have d1 := mfderiv_comp (I' := 𝐈) (b y)
    (((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)) (p1kjH_md hb hη hT y)
  have hgk : HasFDerivAt (fun x => g (x + k)) (fderiv ℝ g (φ₂ w)) (φ₂ (b y)) := by
    have h := hgd.hasFDerivAt
    rw [← hkw] at h
    rw [← hkw]
    exact (hasFDerivAt_comp_add_right k).2 h
  have d2 := mfderiv_comp (I' := 𝐈) (b y) hgk.differentiableAt.mdifferentiableAt hφd
  rw [e1.mfderiv_eq] at d1
  have d3 := congrArg (fun L : TangentSpace 𝐈 (b y) →L[ℝ] E2 => L v) (d1.symm.trans d2)
  refine Eq.trans d3 ?_
  change (mfderiv 𝐈 𝐈 (fun x => g (x + k)) (φ₂ (b y)) : E2 →L[ℝ] E2)
    ((mfderiv 𝐈 𝐈 φ₂ (b y) : E2 →L[ℝ] E2) v) = _
  rw [mfderiv_eq_fderiv, hgk.fderiv, s2_mfderiv_chart _ _ hq]
  rfl

lemma p1kj_tcc_inj {q : S2} (hq : q ∈ (φ₂).source) :
    Injective (tangentCoordChange 𝐈 q (pt 2 : S2) q) := fun v w h => by
  have k := fun v : E2 => (tangentCoordChange_comp (I := 𝐈) (w := q) (x := (pt 2 : S2)) (y := q)
    (z := q) (v := v) ⟨⟨mem_extChartAt_source _, hq⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  rw [← k v, h, k w]

lemma p1kj_atlas_inj {ψ : OpenPartialHomeomorph S2 E2} (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    {q : S2} (hq : q ∈ ψ.source) : Injective (mfderiv 𝐈 𝐈 ψ q) :=
  OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
    ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩ hq

include hb hη hT in
/-- `R_p` is injective. -/
lemma p1kjRn_inj {p : S2} {ψ : OpenPartialHomeomorph S2 E2}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) (hbp : b p = pt 2)
    (hs : p1Mob (T p) (p1NLoc.ex ⟨b p, η p⟩) ∈ ψ.source) :
    Injective (p1kjRn ψ (T p) (p1NLoc.ex ⟨b p, η p⟩)) := by
  have hq : b p ∈ (φ₂).source := by rw [hbp]; exact mem_extChartAt_source _
  have hs' : p1kjH b η T p (b p) ∈ ψ.source := by rw [p1kjH_b]; exact hs
  have h := p1kjH_near hb hη hT hψ hq (by rw [hbp, p1kj_chart_e2, norm_zero]; exact one_pos) hs'
  have hid : ∀ v : E2, tangentCoordChange 𝐈 (b p) (pt 2 : S2) (b p) v = v := fun v => by
    rw [hbp]; exact tangentCoordChange_self (mem_extChartAt_source _)
  intro v w hvw
  refine p1kjH_inj hb hη hT p (p1kj_atlas_inj hψ hs' ?_)
  refine (h v).trans (Eq.trans ?_ (h w).symm)
  rw [hid, hid]; exact hvw

/-- The vector `(Tψ)⁻¹ R Γ_y v`. -/
def p1kjTh (b u : S2 → S2) (ψ : OpenPartialHomeomorph S2 E2) (R : E2 →L[ℝ] E2) (y : S2) :
    E2 →L[ℝ] E2 :=
  (retrD (u y)).comp ((fderiv ℝ (fun x : E2 => (ψ.symm x : E3)) (ψ (u y))).comp
    (R.comp (tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y))))

lemma p1kj_symm_sm {ψ : OpenPartialHomeomorph S2 E2} (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    {q : S2} (hq : q ∈ ψ.source) : ContDiffAt ℝ ∞ (fun x : E2 => (ψ.symm x : E3)) (ψ q) :=
  ((contMDiff_coe_sphere (m := ∞) (n := 2) _).comp (ψ q)
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hq)))).contDiffAt

lemma p1kjTh_dpsi {u : S2 → S2} {ψ : OpenPartialHomeomorph S2 E2}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) (R : E2 →L[ℝ] E2) {y : S2} (hq : u y ∈ ψ.source) :
    (show E2 →L[ℝ] E2 from mfderiv 𝐈 𝐈 ψ (u y)).comp (p1kjTh b u ψ R y) =
      R.comp (tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y)) := by
  set k : E2 → E3 := fun x => (ψ.symm x : E3) with hk
  have hks : k (ψ (u y)) = u y := by rw [hk]; simp only; rw [ψ.left_inv hq]
  have h1 : MDifferentiableAt 𝐈 𝓘(ℝ, E3) k (ψ (u y)) :=
    ((p1kj_symm_sm hψ hq).differentiableAt (by simp)).mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, E3) 𝐈 retr (k (ψ (u y))) := by
    rw [hks]; exact (contMDiffAt_retr _).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝐈 𝐈 ψ (retr (k (ψ (u y)))) := by
    rw [hks, retr_coe]
    exact ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have e1 := mfderiv_comp (I' := 𝐈) (ψ (u y)) h3 (h2.comp _ h1)
  have e2 := mfderiv_comp (I' := 𝓘(ℝ, E3)) (ψ (u y)) h2 h1
  have e3 : ψ ∘ (retr ∘ k) =ᶠ[𝓝 (ψ (u y))] id := by
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hq)] with x hx
    change ψ (retr (ψ.symm x : E3)) = x
    rw [retr_coe, ψ.right_inv hx]
  rw [e3.mfderiv_eq, mfderiv_id] at e1
  refine ContinuousLinearMap.ext fun v => ?_
  set x : E2 := R (tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y) v) with hx
  have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L x) e1
  have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L x) e2
  have key : ∀ (e : E3) (r : S2), e = u y → r = u y →
      (mfderiv 𝐈 𝐈 ψ r : E2 →L[ℝ] E2) ((mfderiv 𝓘(ℝ, E3) 𝐈 retr e : E3 →L[ℝ] E2)
        (fderiv ℝ k (ψ (u y)) x)) =
      (mfderiv 𝐈 𝐈 ψ (u y) : E2 →L[ℝ] E2) (retrD (u y) (fderiv ℝ k (ψ (u y)) x)) := by
    rintro _ _ rfl rfl; rfl
  change (mfderiv 𝐈 𝐈 ψ (u y) : E2 →L[ℝ] E2) (retrD (u y) (fderiv ℝ k (ψ (u y)) x)) = x
  refine (key (k (ψ (u y))) (retr (k (ψ (u y)))) hks (by rw [hks, retr_coe])).symm.trans ?_
  have k3 : (mfderiv 𝐈 𝓘(ℝ, E3) k (ψ (u y)) : E2 →L[ℝ] E3) = fderiv ℝ k (ψ (u y)) :=
    mfderiv_eq_fderiv
  rw [← k3]
  exact (congrArg (mfderiv 𝐈 𝐈 ψ (retr (k (ψ (u y))))) k2).symm.trans k1.symm

include hb in
lemma p1kjTh_smooth {u : S2 → S2} (hu : ContMDiff 𝐈 𝐈 ∞ u) {ψ : OpenPartialHomeomorph S2 E2}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) (R : E2 →L[ℝ] E2) {y : S2} (hq : u y ∈ ψ.source)
    (hby : b y ∈ (φ₂).source) : ContMDiffAt 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞
      (fun y => p1wiHat (b y) (u y) (p1kjTh b u ψ R y)) y := by
  have hbo : ∀ᶠ r in 𝓝 y, b r ∈ (φ₂).source :=
    hb.continuous.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝐈) (pt 2 : S2)).mem_nhds hby)
  have e : (fun y => p1wiHat (b y) (u y) (p1kjTh b u ψ R y)) =ᶠ[𝓝 y] fun y =>
      (p1wiP (u y)).comp ((fderiv ℝ (fun x : E2 => (ψ.symm x : E3)) (ψ (u y))).comp
        (R.comp (p1wiT1 (pt 2) (b y)))) := by
    filter_upwards [hbo] with r hr
    refine ContinuousLinearMap.ext fun w => ?_
    rw [p1wiT1_eq hr]
    exact p1wi_incD_retrD _ _
  refine ContMDiffAt.congr_of_eventuallyEq ?_ e
  have h1 : ContMDiffAt 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun y => p1wiP (u y)) y :=
    ContMDiffAt.comp (g := p1wiP) (f := fun y => (u y : E3)) y
      contDiff_p1wiP.contMDiff.contMDiffAt (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hu) y)
  have h2 : ContMDiffAt 𝐈 𝓘(ℝ, E2 →L[ℝ] E3) ∞
      (fun y => fderiv ℝ (fun x : E2 => (ψ.symm x : E3)) (ψ (u y))) y :=
    ContMDiffAt.comp (g := fun x : E2 => fderiv ℝ (fun x : E2 => (ψ.symm x : E3)) x)
      (f := fun y => ψ (u y)) y ((p1kj_symm_sm hψ hq).fderiv_right (by simp)).contMDiffAt
      (((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hq)).comp y (hu y))
  have h3 : ContMDiffAt 𝐈 𝓘(ℝ, E3 →L[ℝ] E2) ∞ (fun y => p1wiT1 (pt 2) (b y)) y :=
    ContMDiffAt.comp (g := p1wiT1 (pt 2)) (f := fun y => (b y : E3)) y
      (p1wiT1_smooth hby).self_of_nhds.contMDiffAt
      (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hb) y)
  exact h1.clm_comp (h2.clm_comp (contMDiffAt_const.clm_comp h3))

include hb hη hT in
/-- **The frame on one component.** -/
theorem p1kj_frame (P : Finset S2) (hTP : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, T y = T p)
    (hbP : ∀ p ∈ P, b p = pt 2) {ψ : S2 → OpenPartialHomeomorph S2 E2}
    (hψ : ∀ p ∈ P, ψ p ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    (hs : ∀ p ∈ P, p1Mob (T p) (p1NLoc.ex ⟨b p, η p⟩) ∈ (ψ p).source) :
    ∃ Θ : S2 → E2 →L[ℝ] E2,
      (ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
        p1wiHat (b y) (p1Mob (T y) (p1NLoc.ex ⟨b y, η y⟩)) (Θ y)) ∧ (∀ y, Injective (Θ y)) ∧
      ∀ p ∈ P, ∀ᶠ y in 𝓝 p, ∀ v : E2,
        (mfderiv 𝐈 𝐈 (ψ p) (p1Mob (T y) (p1NLoc.ex ⟨b y, η y⟩)) (Θ y v) : E2) =
          p1kjRn (ψ p) (T p) (p1NLoc.ex ⟨b p, η p⟩)
            (tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y) v) := by
  classical
  set u : S2 → S2 := fun y => p1Mob (T y) (p1NLoc.ex ⟨b y, η y⟩) with hu
  have huH : ∀ y, p1kjH b η T y (b y) = u y := p1kjH_b b η T
  have hWs : ContMDiff 𝐈 𝐈 ∞ fun y => p1NLoc.ex ⟨b y, η y⟩ := fun y => by
    refine ((contMDiff_p1NLocEx _).comp y (p1kj_tot (hb y) (hη y))).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    change p1NLocEx ⟨b r, η r⟩ = p1NLocEx ⟨b r, retrD (b r) (incD (b r) (η r))⟩
    rw [retrD_incD]
  have hus : ContMDiff 𝐈 𝐈 ∞ u := fun y =>
    ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun y => (T y, p1NLoc.ex ⟨b y, η y⟩)) y (contMDiff_p1Mob _) ((hT y).prodMk (hWs y))
  set Θ₀ : S2 → E2 →L[ℝ] E2 := fun y => mfderiv 𝐈 𝐈 (p1kjH b η T y) (b y) with hΘ₀
  have h0s : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (u y) (Θ₀ y) := fun y => by
    have h := p1kj_dfam (F := p1kjH b η T) (isOpen_p1kjHD hb) (fun p hp => p1kjH_smooth hb hη hT hp)
      hb (y₀ := y) (p1kj_self_img _)
    simp only [huH] at h
    exact h
  -- the relations near a nodal point
  have hnear : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, b y ∈ (φ₂).source ∧ ‖φ₂ (b y)‖ < 1 ∧ u y ∈ (ψ p).source ∧
      T y = T p := fun p hp => by
    have hbs : b p ∈ (φ₂).source := by rw [hbP p hp]; exact mem_extChartAt_source _
    have a1 := hb.continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (I := 𝐈) (pt 2 : S2)).mem_nhds hbs)
    have a2 : ∀ᶠ y in 𝓝 p, ‖φ₂ (b y)‖ < 1 :=
      (ContinuousAt.comp (g := fun q => ‖φ₂ q‖) (continuousAt_extChartAt' hbs).norm hb.continuous.continuousAt).eventually
        (gt_mem_nhds (by
          simp only [comp_apply, hbP p hp, p1kj_chart_e2, norm_zero]; exact one_pos))
    have a3 := hus.continuous.continuousAt.eventually ((ψ p).open_source.mem_nhds (hs p hp))
    filter_upwards [a1, a2, a3, hTP p hp] with y b1 b2 b3 b4 using ⟨b1, b2, b3, b4⟩
  suffices H : ∀ P' ⊆ P, ∃ Θ : S2 → E2 →L[ℝ] E2,
      (ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y => p1wiHat (b y) (u y) (Θ y)) ∧
      (∀ y, Injective (Θ y)) ∧ (∀ p ∈ P', ∀ᶠ y in 𝓝 p,
        (show E2 →L[ℝ] E2 from mfderiv 𝐈 𝐈 (ψ p) (u y)).comp (Θ y) =
          (p1kjRn (ψ p) (T p) (p1NLoc.ex ⟨b p, η p⟩)).comp
            (tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y))) ∧
      ∀ p ∈ P \ P', ∀ᶠ y in 𝓝 p, Θ y = Θ₀ y by
    obtain ⟨Θ, k1, k2, k3, -⟩ := H P subset_rfl
    exact ⟨Θ, k1, k2, fun p hp => (k3 p hp).mono fun y hy v =>
      congrArg (fun L : E2 →L[ℝ] E2 => L v) hy⟩
  intro P'
  induction P' using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨Θ₀, h0s, fun y => p1kjH_inj hb hη hT y, fun p hp => absurd hp (Finset.notMem_empty p),
      fun p _ => Eventually.of_forall fun _ => rfl⟩
  | insert p P' hpP' ih =>
    intro hsub
    have hp : p ∈ P := hsub (Finset.mem_insert_self _ _)
    obtain ⟨Θ, k1, k2, k3, k4⟩ := ih ((Finset.subset_insert _ _).trans hsub)
    have hWp : p1NLoc.ex ⟨b p, η p⟩ ∈ (φ₂).source :=
      (p1kj_W_chart (by rw [hbP p hp]; exact mem_extChartAt_source _)
        (by rw [hbP p hp, p1kj_chart_e2, norm_zero]; exact one_pos) _).1
    have hRt : Tendsto (fun y => p1kjRn (ψ p) (T p) (p1NLoc.ex ⟨b y, η y⟩)) (𝓝 p)
        (𝓝 (p1kjRn (ψ p) (T p) (p1NLoc.ex ⟨b p, η p⟩))) := by
      have c1 : ContinuousAt (fun x => fderiv ℝ (fun x : E2 => ψ p (p1Mob (T p) ((φ₂).symm x))) x)
          (φ₂ (p1NLoc.ex ⟨b p, η p⟩)) :=
        ((p1kj_g_sm (hψ p hp) hWp (hs p hp)).fderiv_right (m := 0) (by simp)).continuousAt
      have c2 : ContinuousAt (fun y => φ₂ (p1NLoc.ex ⟨b y, η y⟩)) p :=
        ContinuousAt.comp (g := φ₂) (continuousAt_extChartAt' hWp) hWs.continuous.continuousAt
      exact ContinuousAt.comp (g := fun x => fderiv ℝ
        (fun x : E2 => ψ p (p1Mob (T p) ((φ₂).symm x))) x) c1 c2
    obtain ⟨Θ', m1, m2, m3, m4⟩ := p1kj_frame_step k1 k2
      (Θ₁ := p1kjTh b u (ψ p) (p1kjRn (ψ p) (T p) (p1NLoc.ex ⟨b p, η p⟩)))
      ((hnear p hp).mono fun y hy => p1kjTh_smooth hb hus (hψ p hp) _ hy.2.2.1 hy.1)
      (B := fun y => mfderiv 𝐈 𝐈 (ψ p) (u y))
      (Γ₀ := fun y => tangentCoordChange 𝐈 (b y) (pt 2 : S2) (b y))
      (S := fun y => p1kjRn (ψ p) (T p) (p1NLoc.ex ⟨b y, η y⟩))
      (p1kjRn_inj hb hη hT (hψ p hp) (hbP p hp) (hs p hp))
      ((hnear p hp).mono fun y hy => p1kj_tcc_inj hy.1) hRt
      (by
        filter_upwards [hnear p hp, k4 p (Finset.mem_sdiff.2 ⟨hp, hpP'⟩)] with y hy hy'
        refine ContinuousLinearMap.ext fun v => ?_
        have h := p1kjH_near hb hη hT (hψ p hp) hy.1 hy.2.1 (by rw [huH]; exact hy.2.2.1) v
        rw [huH, hy.2.2.2] at h
        rw [hy']
        exact h)
      ((hnear p hp).mono fun y hy => p1kjTh_dpsi (hψ p hp) _ hy.2.2.1) (P.erase p)
      (Finset.notMem_erase _ _)
    refine ⟨Θ', m1, m2, fun q hq => ?_, fun q hq => ?_⟩
    · rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact m3
      · have hne : q ≠ p := fun h => hpP' (h ▸ hq')
        filter_upwards [k3 q hq', m4 q (Finset.mem_erase.2 ⟨hne, hsub hq⟩)] with y e1 e2
        rw [e2]; exact e1
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
      have hne : q ≠ p := fun h => h2 (h ▸ Finset.mem_insert_self _ _)
      filter_upwards [k4 q (Finset.mem_sdiff.2 ⟨h1, fun h => h2 (Finset.mem_insert_of_mem h)⟩),
        m4 q (Finset.mem_erase.2 ⟨hne, h1⟩)] with y e1 e2
      rw [e2, e1]

end Frame

end GWMemoir
