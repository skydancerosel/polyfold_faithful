import GWMemoir.P1Hk1
import GWMemoir.P1CCa18

/-!
# The charts at a twisted nodal centre: the moved stabilization point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12: the change
of the good parametrizations.

Let `U_x(y) = M_{C(y)}(exp_y(η_x(y)))` on the main sphere, `C` a smooth family of Möbius maps
(`p1hk1U`).

* **`p1hk2_mdiff`**: `U_x` is differentiable off the node;
* **`p1hk2_moved`**: if `U_{x₀}(Q) = t`, `Q ≠ e₂`, and `dU_{x₀}(Q)` is injective, there is an
  sc-smooth `w(x) ∈ ℂ` near `x₀` with `U_x(p1ttU (w x)) = t` and `p1ttU (w x₀) = Q`;
* `P1hfRad.ε_pos`, **`P1hfOK.nondeg`**: for the chart at a twisted centre `dU_x(e₁)` is injective
  for all `‖x‖ < r`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength famDom)

/-! ## 1. The readings of the maps on the main sphere -/

section Read

/-- The point `M_{C(q)}(N(K(q, A, Z)))`, `q = ψ_z⁻¹(X)`. -/
def p1hk2Pz (C : S2 → p1Conf3) (z : S2) (w : E2 × E3 × E2) : S2 :=
  p1Mob (C ((extChartAt 𝓘(ℝ, E2) z).symm w.1)) (p1ng1Pz p1Std z w)

lemma p1hk2_symm_smooth (z : S2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm := fun X =>
  (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (s2_mem_target _ X))

lemma p1hk2_contMDiffAt_Pz {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) (z : S2)
    {w : E2 × E3 × E2}
    (hw : p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E2 × E3 × E2) 𝓘(ℝ, E2) ∞ (p1hk2Pz C z) w := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2 × E3 × E2) 𝓘(ℝ, E2) ∞
      (fun w : E2 × E3 × E2 => (extChartAt 𝓘(ℝ, E2) z).symm w.1) w :=
    (p1hk2_symm_smooth z _).comp w contDiff_fst.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E2 × E3 × E2) p1I3 ∞
      (fun w : E2 × E3 × E2 => C ((extChartAt 𝓘(ℝ, E2) z).symm w.1)) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := C) _ (hC _) h1
  exact p1hd_mob_smoothAt h2 (p1ng1_contMDiffAt_Pz p1Std z hw)

/-- The open set on which the reading in the chart at `t` is smooth. -/
def p1hk2Wz (C : S2 → p1Conf3) (z t : S2) : Set (E2 × E3 × E2) :=
  {w | p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0 ∧
    p1hk2Pz C z w ∈ (extChartAt 𝓘(ℝ, E2) t).source}

lemma isOpen_p1hk2Wz {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) (z t : S2) :
    IsOpen (p1hk2Wz C z t) := by
  have hKE : Continuous fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2 :=
    continuous_iff_continuousAt.2 fun q => (contMDiffAt_p1nnKE q.1 q.2.1 q.2.2).continuousAt
  have h0 : Continuous fun w : E2 × E3 × E2 => ((extChartAt 𝓘(ℝ, E2) z).symm w.1, w.2) :=
    ((p1hk2_symm_smooth z).continuous.comp continuous_fst).prodMk continuous_snd
  have hK : Continuous fun w : E2 × E3 × E2 =>
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 := by
    have h := hKE.comp h0
    exact h
  have h1 : IsOpen {w : E2 × E3 × E2 |
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0} :=
    isOpen_ne_fun hK continuous_const
  have h2 : ContinuousOn (p1hk2Pz C z) {w : E2 × E3 × E2 |
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0} := fun w hw => by
    have h3 := (p1hk2_contMDiffAt_Pz hC z hw).continuousAt
    exact h3.continuousWithinAt
  have h4 := h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) t)
  exact h4

lemma contDiffOn_p1hk2Wz {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) (z t : S2) :
    ContDiffOn ℝ ∞ (fun w => extChartAt 𝓘(ℝ, E2) t (p1hk2Pz C z w)) (p1hk2Wz C z t) := by
  intro w hw
  have h1 := ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) t) w
    (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hw.2))
    (p1hk2_contMDiffAt_Pz hC z hw.1)
  exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt

/-- The derivative of the readings in charts is injective where the derivative is. -/
lemma p1hk2_read_inj {U : S2 → S2} {z t Q : S2} {X₀ : E2}
    (hX : (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q) (hU : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U Q)
    (ht : U Q ∈ (extChartAt 𝓘(ℝ, E2) t).source)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U Q)) :
    Injective (fderiv ℝ (fun X => extChartAt 𝓘(ℝ, E2) t (U ((extChartAt 𝓘(ℝ, E2) z).symm X)))
      X₀) := by
  subst hX
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm X₀ :=
    (p1hk2_symm_smooth z X₀).mdifferentiableAt (by simp)
  have hst : ∀ (z y : S2), y ∈ (extChartAt 𝓘(ℝ, E2) z).source →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) y := fun z y hy =>
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source 𝓘(ℝ, E2)])).mdifferentiableAt
      (by simp)
  have hXs : (extChartAt 𝓘(ℝ, E2) z).symm X₀ ∈ (extChartAt 𝓘(ℝ, E2) z).source :=
    s2_symm_mem_source z X₀
  have i1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z).symm X₀) := by
    have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) X₀ (hst z _ hXs) hs
    have e : (extChartAt 𝓘(ℝ, E2) z) ∘ (extChartAt 𝓘(ℝ, E2) z).symm = id := funext fun X =>
      (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z X)
    rw [e, mfderiv_id] at h
    intro v v' hv
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L v) h
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L v') h
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) _) hv
  have i2 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) t)
      (U ((extChartAt 𝓘(ℝ, E2) z).symm X₀))) := by
    have h' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) t).symm
        (extChartAt 𝓘(ℝ, E2) t (U ((extChartAt 𝓘(ℝ, E2) z).symm X₀))) :=
      (p1hk2_symm_smooth t _).mdifferentiableAt (by simp)
    have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) _ h' (hst t _ ht)
    have e : (extChartAt 𝓘(ℝ, E2) t).symm ∘ (extChartAt 𝓘(ℝ, E2) t)
        =ᶠ[𝓝 (U ((extChartAt 𝓘(ℝ, E2) z).symm X₀))] id := by
      filter_upwards [(isOpen_extChartAt_source t).mem_nhds ht] with y hy
      exact (extChartAt 𝓘(ℝ, E2) t).left_inv hy
    rw [e.mfderiv_eq, mfderiv_id] at h
    intro v v' hv
    have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L v) h
    have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L v') h
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) t).symm _) hv
  have hc := mfderiv_comp (I' := 𝓘(ℝ, E2)) X₀ (hst t _ ht) (hU.comp X₀ hs)
  rw [mfderiv_comp (I' := 𝓘(ℝ, E2)) X₀ hU hs, mfderiv_eq_fderiv] at hc
  have key := i2.comp (hinj.comp i1)
  intro v v' hv
  refine key ?_
  have h1 := congrArg (fun L : E2 →L[ℝ] E2 => L v) hc
  have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L v') hc
  exact h1.symm.trans (hv.trans h2)

/-- A map with a smooth reading through a differentiable function is differentiable. -/
lemma p1hk2_mdiff_aux {U : S2 → S2} {P : E2 × E3 × E2 → S2} {R : E2 → E3 × E2} {z Q : S2} {X₀ : E2}
    (hP : ContMDiffAt 𝓘(ℝ, E2 × E3 × E2) 𝓘(ℝ, E2) ∞ P (X₀, R X₀)) (hR : DifferentiableAt ℝ R X₀)
    (hX : (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q) {B : Set E2} (hB : IsOpen B) (hXB : X₀ ∈ B)
    (hval : ∀ X ∈ B, P (X, R X) = U ((extChartAt 𝓘(ℝ, E2) z).symm X)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U Q := by
  have hQs : Q ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [← hX]; exact s2_symm_mem_source z X₀
  have hQX : extChartAt 𝓘(ℝ, E2) z Q = X₀ := by
    rw [← hX]; exact (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z X₀)
  have hR' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 × E3 × E2) (fun X => (X, R X)) X₀ := by
    have h := DifferentiableAt.prodMk (𝕜 := ℝ) (differentiableAt_id (x := X₀)) hR
    exact h.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (P ∘ fun X => (X, R X)) X₀ :=
    MDifferentiableAt.comp (I' := 𝓘(ℝ, E2 × E3 × E2)) X₀ (hP.mdifferentiableAt (by simp)) hR'
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) Q :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source 𝓘(ℝ, E2)])).mdifferentiableAt
      (by simp)
  have h2' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (P ∘ fun X => (X, R X))
      (extChartAt 𝓘(ℝ, E2) z Q) := by rw [hQX]; exact h2
  have h4 := h2'.comp Q hφ
  refine h4.congr_of_eventuallyEq ?_
  have hB : ∀ᶠ y in 𝓝 Q, extChartAt 𝓘(ℝ, E2) z y ∈ B :=
    hφ.continuousAt.preimage_mem_nhds (hB.mem_nhds (by rw [hQX]; exact hXB))
  filter_upwards [hB, (isOpen_extChartAt_source z).mem_nhds hQs] with y hy hy'
  have h3 := hval _ hy
  rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hy'] at h3
  exact h3.symm

end Read

/-! ## 2. The moved point -/

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "UU" => p1hk1U hA δ h0 hmono hD

lemma p1hk2_val (C : S2 → p1Conf3) {H : ℝ} (hH1 : H < 1) (z : S2) (x : EU 0) {X : E2}
    (hX : p1nsHt ((extChartAt 𝓘(ℝ, E2) z).symm X) ≤ H) :
    p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm X) (p1ng1RAZ hA δ h0 hmono hD H z x X).1
      (p1ng1RAZ hA δ h0 hmono hD H z x X).2 ≠ 0 ∧
    p1hk2Pz C z (X, p1ng1RAZ hA δ h0 hmono hD H z x X) =
      UU C x ((extChartAt 𝓘(ℝ, E2) z).symm X) := by
  obtain ⟨k1, k2⟩ := p1ng1_retr_RAZ hA δ h0 hmono hD hH1 p1Std z x hX
  refine ⟨k1, ?_⟩
  rw [p1hk2Pz, k2]
  exact congrArg (p1Mob _) (p1Mob_std _)

include hG h1 in
/-- **The maps on the main sphere are differentiable off the node.** -/
theorem p1hk2_mdiff {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) (x : EU 0) {Q : S2}
    (hQ : Q ≠ pt 2) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UU C x) Q := by
  obtain ⟨H, z, B, X₀, hH1, hBo, hX₀B, hX₀Q, hBH, -, hRr⟩ :=
    p1ng1_exists_reading hA δ h0 hmono hD hG h1 hQ
  exact p1hk2_mdiff_aux (P := p1hk2Pz C z) (R := p1ng1RAZ hA δ h0 hmono hD H z x)
    (p1hk2_contMDiffAt_Pz hC z (p1hk2_val hA δ h0 hmono hD C hH1 z x (hBH X₀ hX₀B)).1)
    (hRr x X₀ hX₀B).1 hX₀Q hBo hX₀B fun X hX =>
      (p1hk2_val hA δ h0 hmono hD C hH1 z x (hBH X hX)).2

include hG h1 in
/-- **The moved point near `x₀`.** -/
theorem p1hk2_moved {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) {x₀ : EU 0} {Q t : S2}
    (hQ2 : Q ≠ pt 2) (ht : UU C x₀ Q = t)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UU C x₀) Q)) :
    ∃ (O : Set (EU 0)) (w : EU 0 → ℂ), IsOpen O ∧ x₀ ∈ O ∧
      IsScSmooth (F := ScBanach.const ℂ) O w ∧ p1ttU (w x₀) = Q ∧
      ∀ x ∈ O, UU C x (p1ttU (w x)) = t := by
  obtain ⟨H, z, B, X₀, hH1, hBo, hX₀B, hX₀Q, hBH, hRd, hRr⟩ :=
    p1ng1_exists_reading hA δ h0 hmono hD hG h1 hQ2
  set R := p1ng1RAZ hA δ h0 hmono hD H z with hR
  set Φ : E2 × E3 × E2 → E2 := fun w => extChartAt 𝓘(ℝ, E2) t (p1hk2Pz C z w) with hΦ
  have hWo := isOpen_p1hk2Wz hC z t
  have hval : ∀ x, ∀ X ∈ B, p1hk2Pz C z (X, R x X) =
      UU C x ((extChartAt 𝓘(ℝ, E2) z).symm X) := fun x X hX =>
    (p1hk2_val hA δ h0 hmono hD C hH1 z x (hBH X hX)).2
  have hW₀ : (X₀, R x₀ X₀) ∈ p1hk2Wz C z t := by
    refine ⟨(p1hk2_val hA δ h0 hmono hD C hH1 z x₀ (hBH X₀ hX₀B)).1, ?_⟩
    rw [hval x₀ X₀ hX₀B, hX₀Q, ht]
    exact mem_extChartAt_source t
  -- the derivative
  have hinj₀ := p1hk2_read_inj hX₀Q (p1hk2_mdiff hA δ h0 hmono hD hG h1 hC x₀ hQ2)
    (t := t) (by rw [ht]; exact mem_extChartAt_source t) hinj
  have hev : (fun X => Φ (X, R x₀ X)) =ᶠ[𝓝 X₀]
      fun X => extChartAt 𝓘(ℝ, E2) t (UU C x₀ ((extChartAt 𝓘(ℝ, E2) z).symm X)) := by
    filter_upwards [hBo.mem_nhds hX₀B] with X hX
    change extChartAt 𝓘(ℝ, E2) t _ = extChartAt 𝓘(ℝ, E2) t _
    rw [hval x₀ X hX]
  rw [← hev.fderiv_eq] at hinj₀
  -- the coordinate `1/χ` at the moved point
  have hcs := p1hk2_symm_smooth z
  have hop : IsOpen {X : E2 | (extChartAt 𝓘(ℝ, E2) z).symm X ≠ pt 2} :=
    isOpen_compl_singleton.preimage hcs.continuous
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hop X₀ (by rw [mem_ofPred_eq, hX₀Q]; exact hQ2)
  have hZ : ∀ X, ‖X - X₀‖ < r →
      ContDiffAt ℝ ∞ (fun X => p1ttUi ((extChartAt 𝓘(ℝ, E2) z).symm X)) X := fun X hX => by
    have h1 : (extChartAt 𝓘(ℝ, E2) z).symm X ≠ pt 2 := hrb (by rwa [mem_ball, dist_eq_norm])
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := p1ttUi) X
      (contMDiffAt_p1ttUi h1) hcs.contMDiffAt)
  obtain ⟨O, e', v, hO, hx₀O, he, her, hv₀, hvs, -, hvc, hvsc⟩ :=
    p1ng1_sharp hBo hRd (fun x X hX => (hRr x X hX).1) (fun x X hX => (hRr x X hX).2.1)
      (fun x X hX => (hRr x X hX).2.2) hWo (contDiffOn_p1hk2Wz hC z t) hX₀B hW₀ hinj₀
      (r := r / 2) (by positivity)
  have hsol : ∀ x ∈ O, UU C x ((extChartAt 𝓘(ℝ, E2) z).symm (v x)) = t := by
    intro x hx
    obtain ⟨-, k1, k2, k3⟩ := hvs x hx
    have k4 := k2.2
    rw [hval x _ k1] at k4
    refine (extChartAt 𝓘(ℝ, E2) t).injOn k4 (mem_extChartAt_source t) ?_
    change extChartAt 𝓘(ℝ, E2) t (p1hk2Pz C z (v x, R x (v x))) =
      extChartAt 𝓘(ℝ, E2) t (p1hk2Pz C z (X₀, R x₀ X₀)) at k3
    rwa [hval x _ k1, hval x₀ _ hX₀B, hX₀Q, ht] at k3
  have hZe : ∀ x ∈ O, p1ttU (p1nexZe X₀ r
      (fun X => p1ttUi ((extChartAt 𝓘(ℝ, E2) z).symm X)) (v x)) =
        (extChartAt 𝓘(ℝ, E2) z).symm (v x) := fun x hx => by
    have k1 : ‖v x - X₀‖ ≤ r / 2 := by
      have := mem_closedBall.1 (hvs x hx).1
      rw [dist_eq_norm] at this
      exact this.trans her.le
    rw [p1nexZe_eq hr _ k1]
    exact p1ttU_Ui (hrb (by rw [mem_ball, dist_eq_norm]; linarith))
  exact ⟨O, _, hO, hx₀O, p1cc_sm_comp (p1nex_contDiff_Ze hr hZ) hO hvsc,
    by rw [hZe x₀ hx₀O, hv₀, hX₀Q], fun x hx => by rw [hZe x hx]; exact hsol x hx⟩

end Moved

/-! ## 3. The derivative at `e₁` in the charts -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {D : P1hfDat} {κ e ε : ℝ}

lemma p1hk2_U_map0 (T : P1hdTw twoSpheres) (x : (p1NEuSc hA δ h0 hmono hD) 0) (y : S2) :
    p1hk1U hA δ h0 hmono hD (fun y => T.c (Sum.inl y)) x y =
      p1hfMap0 T (p1NEta hA δ h0 hmono hD x) (Sum.inl y) := rfl

/-- The Möbius maps with `e₀ ↦ e₀`, `e₂ ↦ e₂` and `e₁ ↦ q`. -/
def p1hk2Ro (q : S2) (h0 : q ≠ pt 0) (h2 : q ≠ pt 2) : p1Conf3 :=
  ⟨(pt 0, q, pt 2), h0.symm, fun h => absurd (pt_injective h) (by decide), h2⟩

/-- **The radius `ε` of the slice is positive.** -/
theorem P1hfRad.ε_pos (h : P1hfRad hA δ h0 hmono hD D κ e ε) : 0 < ε := by
  refine lt_of_le_of_ne h.ε_nonneg fun hε => ?_
  -- near the identity the centre changes by less than `2κ`
  have hVc : Continuous fun y : S2 => p1hfV D.A (Sum.inl y) :=
    (p1hfV_smooth D.A).continuous.comp continuous_inl
  have hG : Continuous fun p : p1Conf3 × S2 =>
      dist (p1hfV D.A (Sum.inl (p1Mob p.1 p.2))) (p1hfV D.A (Sum.inl p.2)) :=
    (hVc.comp contMDiff_p1Mob.continuous).dist (hVc.comp continuous_snd)
  have h1 : ∀ᶠ c in 𝓝 p1Std, ∀ z ∈ (univ : Set S2),
      dist (p1hfV D.A (Sum.inl (p1Mob c z))) (p1hfV D.A (Sum.inl z)) < 2 * κ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    refine hG.continuousAt.eventually (gt_mem_nhds ?_)
    change dist (p1hfV D.A (Sum.inl (p1Mob p1Std z))) (p1hfV D.A (Sum.inl z)) < 2 * κ
    rw [p1Mob_std, dist_self]; linarith [h.κpos]
  obtain ⟨N, hN, hNo, hN1⟩ := _root_.mem_nhds_iff.1 h1
  -- the maps which move `e₁` a little
  have hin : Topology.IsInducing (Subtype.val : p1Conf3 → S2 × S2 × S2) :=
    Topology.IsInducing.subtypeVal
  obtain ⟨N', hN'o, rfl⟩ := hin.isOpen_iff.1 hNo
  have h2 : ∀ᶠ q in 𝓝 (pt 1 : S2), (pt 0, q, pt 2) ∈ N' := by
    have hc : Continuous fun q : S2 => ((pt 0, q, pt 2) : S2 × S2 × S2) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hN'o.mem_nhds hN1)
  have h30 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 0 :=
    isOpen_ne.mem_nhds fun h => absurd (pt_injective h) (by decide)
  have h32 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 2 :=
    isOpen_ne.mem_nhds fun h => absurd (pt_injective h) (by decide)
  have h3 : ∀ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 0 ∧ q ≠ pt 2 := h30.and h32
  -- a point near `e₁`
  have h4 : ∃ᶠ q in 𝓝 (pt 1 : S2), q ≠ pt 1 := by
    have hX : Tendsto (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).symm
        (𝓝[≠] (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1))) (𝓝 (pt 1 : S2)) := by
      have h5 := (p1hk2_symm_smooth (pt 1)).continuous.tendsto
        (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1))
      rw [extChartAt_to_inv] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine hX.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with X hX' h5
    refine hX' ?_
    have h6 := congrArg (extChartAt 𝓘(ℝ, E2) (pt 1 : S2)) h5
    rwa [(extChartAt 𝓘(ℝ, E2) (pt 1 : S2)).right_inv (s2_mem_target _ X)] at h6
  obtain ⟨q, hq1, hqN, hq0, hq2⟩ := (h4.and_eventually (h2.and h3)).exists
  set c := p1hk2Ro q hq0 hq2 with hc
  have e0 : p1Mob c (pt 0) = pt 0 := p1Mob_eval c 0
  have e1 : p1Mob c (pt 1) = q := p1Mob_eval c 1
  have e2 : p1Mob c (pt 2) = pt 2 := p1Mob_eval c 2
  have e2' : p1MobInv c (pt 2) = pt 2 := by
    have h5 := p1MobInv_p1Mob c (pt 2)
    rwa [e2] at h5
  have hρ := (p1hfRho_pos D.s₁).le
  obtain ⟨z, -, -, hz⟩ := h.sep (p1MobAut c) e0
    (by change dist (p1Mob c (pt 2)) (pt 2) ≤ _; rw [e2, dist_self]; exact hρ)
    (by change dist (p1MobInv c (pt 2)) (pt 2) ≤ _; rw [e2', dist_self]; exact hρ)
    (by change ε < dist (p1Mob c (pt 1)) (pt 1); rw [e1, ← hε]; exact dist_pos.2 hq1)
  exact absurd (hN (show c ∈ _ from hqN) z (mem_univ _)) (not_lt.2 hz)

/-- **In the chart at a twisted centre the derivative of every map at `e₁` is injective.** -/
theorem P1hfOK.nondeg (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) (hO : P1hfOK hA δ h0 hmono hD D)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1hk1U hA δ h0 hmono hD (fun y => D.A.c (Sum.inl y)) x) (pt 1)) := by
  obtain ⟨κ, e, ε, h⟩ := hO
  exact p1hk1_nondeg hA δ h0 hmono hD h.wt (p1hf_smooth_inl D.A) h.ε_pos h.sig hx
    (p1hk2_mdiff hA δ h0 hmono hD hG h1 (p1hf_smooth_inl D.A) x
      fun h => absurd (pt_injective h) (by decide))

end Chart

end GWMemoir
