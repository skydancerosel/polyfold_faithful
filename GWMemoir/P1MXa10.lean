import GWMemoir.P1MXa9

/-!
# The hypotheses of the neck theorem are satisfiable

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58) and
Lemmas 3.14–3.17.

* **`p1mx_neck_tt_witness`**: a joint witness for all hypotheses of `GWMemoir.p1mx_neck_tt`, with
  those on the far part `T` for every `σ`: one atlas, the target change `g = id`, the coefficients
  `κ₁ = κ₂ = 0`, `Q₊ = Q₋ = 1`, the zero section, `P(a) = (a, 0)`, `T = 0`.
-/

open Set Filter Topology Polyfold Metric
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The constant neck data `κ₁ = κ₂ = 0`, `Q₊ = Q₋ = 1`. -/
lemma p1mx_nk_one : p1ccNk (univ : Set (ℂ × ℂ)) (0 : ℂ) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun _ => 1) :=
  ⟨isOpen_univ, mem_univ _, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    one_ne_zero, fun _ _ => rfl, fun _ _ => rfl⟩

/-- For `L = 1`, `q = r = 0` the Möbius transformation is the identity. -/
lemma p1mx_mob_one {L q r : ℂ} (hL : L = 1) (hq : q = 0) (hr : r = 0) (y : S2) :
    p1Mob (p1ng1GhT L q r) y = y := by
  subst hL hq hr
  refine p1mx_eq_of_chi (p1mx_continuous_mob _) continuous_id finite_empty (fun w _ => ?_) y
  rw [p1ng1_mob_ghT one_ne_zero (by simp) (by simp)]
  simp

section W

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hs1 : ∀ j, A.s0 j = 1)

local notation "ηA" => p1NEta hA δ h0 hmono hD

include hs1 in
/-- **Joint witness for the neck theorem.** -/
theorem p1mx_neck_tt_witness :
    ∃ (K1 K2 Dp Dm : ℂ × ℂ → ℂ) (M : ℝ) (Vw : Set ℂ) (Us : Set ((ScBanach.const ℂ) 0))
      (N₂ : Set ((p1NEuSc hA δ h0 hmono hD) 0)),
      P1mxCoef (0 : ℂ) (p1ccB (fun _ => 1) (fun _ => 1)) K1 K2 Dp Dm M Vw ∧ IsOpen Us ∧
      IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const ℂ) Us (fun a => a) ∧
      IsScSmooth (E := ScBanach.const ℂ) (F := p1NEuSc hA δ h0 hmono hD) Us (fun _ => 0) ∧
      IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const (ℂ × ℂ)) Us
        (fun a : ℂ => (a, (0 : ℂ))) ∧
      (0 : ℂ) ∈ Us ∧
      (∀ a ∈ Us, p1ccB (fun _ => 1) (fun _ => 1) ((a, (0 : ℂ)) : ℂ × ℂ) = a) ∧
      (∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηA 0) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4) ∧
      IsOpen N₂ ∧ (0 : (p1NEuSc hA δ h0 hmono hD) 0) ∈ N₂ ∧
      (∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηA x) ζ) ∧
      (∀ v ∈ (univ : Set E2), (id ((φp).symm v) : S2) ∈ (φp).source) ∧
      (∀ v ∈ (univ : Set E2), id v = φp (id ((φp).symm v) : S2)) ∧
      ∀ σ : ℝ, (∀ a ∈ Us, P1mxBand id (p1Mob (p1ttCf K1 K2 Dp ((a, (0 : ℂ)) : ℂ × ℂ)))
          (p1Mob (p1ttCg K1 K2 Dm ((a, (0 : ℂ)) : ℂ × ℂ))) (ηA 0) (ηA 0) σ) ∧
        P1mxLow (ηA 0) (ηA 0) (σ + 1) ∧
        P1mxSidesC id (p1Mob (p1ttCf K1 K2 Dp ((0 : ℂ), (0 : ℂ))))
          (p1Mob (p1ttCg K1 K2 Dm ((0 : ℂ), (0 : ℂ)))) (ηA 0) (ηA 0) σ := by
  obtain ⟨K1, K2, Dp, Dm, M, r, hr, -, hC, hval⟩ := p1mx_coef_of_nk p1mx_nk_one
  obtain ⟨r₁, hr₁, hneck⟩ := p1ng1_exists_neck hA (δ := δ) (h0 := h0) (hmono := hmono) hD
    fun j => (hs1 j).ge
  have hUo : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have hUd : IsScDomain (ScBanach.const ℂ) (ball (0 : ℂ) r) := p1nsi_isScDomain hUo
  have hmem : ∀ a ∈ ball (0 : ℂ) r, ((a, (0 : ℂ)) : ℂ × ℂ) ∈ ball ((0 : ℂ), (0 : ℂ)) r :=
    fun a ha => by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt ha (by rw [dist_self]; exact hr)
  have hf : ∀ a ∈ ball (0 : ℂ) r, ∀ y,
      p1Mob (p1ttCf K1 K2 Dp ((a, (0 : ℂ)) : ℂ × ℂ)) y = y := fun a ha y => by
    obtain ⟨e1, e2, e3, -⟩ := hval _ (hmem a ha)
    exact p1mx_mob_one e3 (by rw [e1, zero_mul]) e2 y
  have hg : ∀ a ∈ ball (0 : ℂ) r, ∀ y,
      p1Mob (p1ttCg K1 K2 Dm ((a, (0 : ℂ)) : ℂ × ℂ)) y = y := fun a ha y => by
    obtain ⟨e1, e2, -, e4, -⟩ := hval _ (hmem a ha)
    exact p1mx_mob_one e4 (by rw [e2, zero_mul]) e1 y
  have ht : (φp).target = univ := S2_target _
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  refine ⟨K1, K2, Dp, Dm, M, ball 0 r, ball (0 : ℂ) r, ball 0 r₁, hC, hUo,
    IsScSmooth.of_contDiffOn_finiteDimensional hUd contDiff_id.contDiffOn,
    isScSmooth_const_of_mem_smooth hUd (Submodule.zero_mem _),
    IsScSmooth.of_contDiffOn_finiteDimensional hUd
      (contDiff_id.prodMk contDiff_const).contDiffOn, h00, fun a _ => ?_,
    hneck 0 (by rw [norm_zero]; exact hr₁), isOpen_ball, mem_ball_self hr₁, fun x hx => ?_,
    fun v _ => (φp).map_target (by rw [ht]; exact mem_univ v),
    fun v _ => ((φp).right_inv (by rw [ht]; exact mem_univ v)).symm,
    fun σ => ⟨fun a ha s _ t => ?_, fun y _ => ⟨rfl, rfl⟩, fun s _ t => ?_⟩⟩
  · change p1pm (1 * 1) a = a
    rw [mul_one, p1pm_one]
  · obtain ⟨ζ, hζ, -⟩ := hneck x (by rwa [mem_ball_zero_iff] at hx)
    exact ⟨ζ, hζ⟩
  · rw [hf a ha, hg a ha]; exact ⟨rfl, rfl⟩
  · rw [hf 0 h00, hg 0 h00]; exact ⟨rfl, rfl⟩

end W

end GWMemoir
