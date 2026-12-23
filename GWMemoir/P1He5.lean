import GWMemoir.P1He4
import GWMemoir.P1TCa5

/-!
# The second sphere of a pair, for a target map depending on the parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

* **`p1he_exists_ext`**: a smooth extension of the reading `(κ, y, v) ↦ φ(G_{κ,y}(φ⁻¹ v))` from a
  neighbourhood of the compact set of the points `(κ₀, y, θ(y))`;
* **`p1he_near_O`**: the readings of the sections near `x₀` stay in such a neighbourhood;
* `p1he_sec_main`, `p1he_sec_ghost`: the values of the new section where the cut-off is `1`;
* `p1he_b_pt`, `p1he_b_one`, `p1he_b_ne`: the points of the neck where the weight of the first
  sphere is `1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. The extension of the reading of the target map -/

/-- **A smooth extension of the reading of `G_{κ,y}` in the chart at `e₂`** from a neighbourhood of
the points `(κ₀, y, θ(y))`. -/
theorem p1he_exists_ext {Λ : Set Pa} (hΛ : IsOpen Λ) {Gg : Pa → S2 → S2 → S2}
    (hG : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => Gg q.1 q.2.1 q.2.2) (κ, y, w)) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    {θ : S2 → E2} (hθ : Continuous θ) (hθs : ∀ y, Gg κ₀ y ((φp).symm (θ y)) ∈ (φp).source) :
    ∃ (O : Set (Pa × S2 × E2)) (Ge : Pa → S2 → E2 → E2), IsOpen O ∧ (∀ y, (κ₀, y, θ y) ∈ O) ∧
      ContMDiff (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
        (fun q : Pa × S2 × E2 => Ge q.1 q.2.1 q.2.2) ∧
      ∀ q ∈ O, q.1 ∈ Λ ∧ Gg q.1 q.2.1 ((φp).symm q.2.2) ∈ (φp).source ∧
        Ge q.1 q.2.1 q.2.2 = φp (Gg q.1 q.2.1 ((φp).symm q.2.2)) := by
  set F : Pa × S2 × E2 → S2 := fun q => Gg q.1 q.2.1 ((φp).symm q.2.2) with hF
  have hFs : ∀ q : Pa × S2 × E2, q.1 ∈ Λ →
      ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞ F q := fun q hq => by
    have h1 : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
        (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
        (fun q : Pa × S2 × E2 => (q.1, q.2.1, (φp).symm q.2.2)) q := by
      have hy : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
          (fun q : Pa × S2 × E2 => q.2.1) q := contMDiffAt_fst.comp q contMDiffAt_snd
      have hv : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
          (fun q : Pa × S2 × E2 => q.2.2) q := contMDiffAt_snd.comp q contMDiffAt_snd
      exact contMDiffAt_fst.prodMk (hy.prodMk ((contMDiff_s2_symm (pt 2)).contMDiffAt.comp q hv))
    exact ContMDiffAt.comp (g := fun q : Pa × S2 × S2 => Gg q.1 q.2.1 q.2.2)
      (I' := 𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) q (hG _ hq _ _) h1
  set U : Set (Pa × S2 × E2) := {q | q.1 ∈ Λ} ∩ F ⁻¹' (φp).source with hU
  have hUo : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage
      (fun q hq => (hFs q hq).continuousAt.continuousWithinAt) (hΛ.preimage continuous_fst)
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2))
  set K : Set (Pa × S2 × E2) := range fun y : S2 => (κ₀, y, θ y) with hK
  have hKc : IsCompact K :=
    isCompact_range (continuous_const.prodMk (continuous_id.prodMk hθ))
  have hKU : K ⊆ U := by
    rintro _ ⟨y, rfl⟩
    exact ⟨hκ₀, hθs y⟩
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hKc hUo hKU
  obtain ⟨K₂, hK₂, hK₁₂, hK₂U⟩ := exists_compact_between hK₁ hUo hK₁U
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
    (s := (interior K₂)ᶜ) (t := K₁) isOpen_interior.isClosed_compl hK₁.isClosed
    (disjoint_left.2 fun v hv hv' => hv (hK₁₂ hv'))
  refine ⟨interior K₁, fun κ y v => f (κ, y, v) • φp (F (κ, y, v)), isOpen_interior,
    fun y => hKK₁ ⟨y, rfl⟩, fun q => ?_, fun q hq => ?_⟩
  · by_cases hq : q ∈ U
    · have h1 : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
          (fun q => φp (F q)) q :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (contMDiffAt_extChartAt' (by
          rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hq.2)) (hFs q hq.1)
      exact f.contMDiff.contMDiffAt.smul h1
    · refine (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
      filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds fun h => hq (hK₂U h)] with w hw
      have h0 : f w = 0 := hf0 fun h => hw (interior_subset h)
      change f w • φp (F w) = 0
      rw [h0, zero_smul]
  · have hqU := hK₁U (interior_subset hq)
    have h1 : f q = 1 := hf1 (interior_subset hq)
    refine ⟨hqU.1, hqU.2, ?_⟩
    change f q • φp (F q) = _
    rw [h1, one_smul]

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- The reading of the section on the second sphere is continuous. -/
lemma p1he_continuous_ghost (x : EU 0) :
    Continuous fun y : S2 => φp (p1NPre p1NLoc (ηe x) (Sum.inr y)) :=
  (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
    ((p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1).comp continuous_inr)
    fun y => p1ng1_inr_source _ y

/-- **The readings on the second sphere, for the parameters and sections near a given one.** -/
theorem p1he_near_O (hs0 : ∀ j, 1 ≤ A.s0 j) {Λ : Set Pa} {cg : Pa → p1Conf3}
    (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) {x₀ : EU 0}
    {O : Set (Pa × S2 × E2)} (hO : IsOpen O)
    (h : ∀ y, (κ₀, y, φp (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1Mob (cg κ₀) y)))) ∈ O) :
    ∀ᶠ p : Pa × EU 0 in 𝓝 (κ₀, x₀), ∀ y,
      (p.1, y, φp (p1NPre p1NLoc (ηe p.2) (Sum.inr (p1Mob (cg p.1) y)))) ∈ O := by
  have key : ∀ᶠ p : Pa × EU 0 in 𝓝 (κ₀, x₀), ∀ y ∈ (univ : Set S2),
      (p.1, y, φp (p1NPre p1NLoc (ηe p.2) (Sum.inr (p1Mob (cg p.1) y)))) ∈ O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y₀ _ => ?_
    have hM : ContinuousAt (fun z : (Pa × EU 0) × S2 => p1Mob (cg z.1.1) z.2) ((κ₀, x₀), y₀) :=
      ContinuousAt.comp (g := fun q : Pa × S2 => p1Mob (cg q.1) q.2)
        (f := fun z : (Pa × EU 0) × S2 => (z.1.1, z.2))
        (contMDiffAt_p1nf4Mu hcg hκ₀ y₀).continuousAt
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
    have hθ : ContinuousAt (fun z : (Pa × EU 0) × S2 =>
        φp (p1NPre p1NLoc (ηe z.1.2) (Sum.inr (p1Mob (cg z.1.1) z.2)))) ((κ₀, x₀), y₀) := by
      refine Metric.continuousAt_iff'.2 fun ε hε => ?_
      have e1 := ((p1he_continuous_ghost hA δ h0 hmono hD x₀).continuousAt
        (x := p1Mob (cg κ₀) y₀)).comp (f := fun z : (Pa × EU 0) × S2 => p1Mob (cg z.1.1) z.2)
        (x := ((κ₀, x₀), y₀)) hM
      have e2 := Metric.continuousAt_iff'.1 e1 (ε / 2) (half_pos hε)
      have e3 : ∀ᶠ z : (Pa × EU 0) × S2 in 𝓝 ((κ₀, x₀), y₀), _ :=
        ((continuous_snd.comp continuous_fst).tendsto ((κ₀, x₀), y₀)).eventually
          (p1ng1_near_sub hA δ h0 hmono hD hs0 (half_pos hε) x₀)
      filter_upwards [e2, e3] with z h2 h3
      have h4 := h3.2 (p1Mob (cg z.1.1) z.2)
      rw [← dist_eq_norm] at h4
      exact (dist_triangle _ _ _).trans_lt (by
        have := add_lt_add h4 h2
        rwa [add_halves] at this)
    exact ((((continuous_fst.comp continuous_fst).continuousAt).prodMk
      (continuous_snd.continuousAt.prodMk hθ))).eventually (hO.mem_nhds (h y₀))
  filter_upwards [key] with p hp y using hp y (mem_univ y)

/-! ## 2. The values of the new section where the cut-off is `1` -/

variable {cf cg : Pa → p1Conf3} {gf : Pa → S2 → S2 → S2}

lemma p1he_sec_main {χ : S2 → ℝ} {κ : Pa} {x : EU 0} {η' : Section E2 twoSpheres}
    {Gf : Pa → S2 → E2 → E2}
    (hT : η' = p1heSec hA δ h0 hmono hD cf cg gf Gf χ κ x) {y : S2} (h1 : χ y = 1)
    (hy : p1heT hA δ h0 hmono hD cf gf κ x y ∈ p1NLocImg y) :
    p1NPre p1NLoc η' (Sum.inl y) =
      gf κ y (p1NPre p1NLoc (ηe x) (Sum.inl (p1Mob (cf κ) y))) := by
  have e : η' (Sum.inl y) = p1NLocInv y (p1heT hA δ h0 hmono hD cf gf κ x y) := by
    rw [hT]
    change χ y • _ = _
    rw [h1, one_smul]
  exact (congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e).trans (p1NLoc_ex_inv hy)

lemma p1he_sec_ghost {Ge : Pa → S2 → E2 → E2} {Gg : Pa → S2 → S2 → S2} {χ : S2 → ℝ} {κ : Pa}
    {x : EU 0} {η' : Section E2 twoSpheres}
    (hT : η' = p1heSec hA δ h0 hmono hD cf cg gf Ge χ κ x) {y : S2} (h1 : χ y = 1)
    (hs : Gg κ y (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y))) ∈ (φp).source)
    (hO : Ge κ y (φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y)))) =
      φp (Gg κ y (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y))))) :
    p1NPre p1NLoc η' (Sum.inr y) =
      Gg κ y (p1NPre p1NLoc (ηe x) (Sum.inr (p1Mob (cg κ) y))) := by
  set y' := p1Mob (cg κ) y with hy'
  have e : η' (Sum.inr y) = φp (Gg κ y (p1NPre p1NLoc (ηe x) (Sum.inr y'))) := by
    rw [hT]
    change χ y • Ge κ y (ηe x (Sum.inr y')) = _
    have e0 : (ηe x (Sum.inr y') : E2) = φp (p1NPre p1NLoc (ηe x) (Sum.inr y')) :=
      (p1ng1_loc_inr _ _).symm
    rw [h1, one_smul]
    exact (congrArg (Ge κ y) e0).trans hO
  refine (φp).injOn (p1ng1_inr_source _ _) hs ?_
  rw [p1ng1_loc_inr, e]

end Two

/-! ## 3. The weight of the first sphere on the neck -/

section Weight

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma p1he_b_pt (β : ℝ → ℝ) (R s t : ℝ) :
    nodeSec_b β R (nodeU_chart (p1ng1Pt s t)) = β (s - R / 2) := by
  have h : nodeU_chart (p1ng1Pt s t) = expPolar (s + 1, t) := by
    rw [p1ng1Pt, nodeSa_chi_chi_symm]
  rw [h, nodeSec_b, if_neg (expPolar_ne_zero _), norm_expPolar, Real.log_exp]
  have : -(-2 * Real.pi * (s + 1, t).1) / (2 * Real.pi) - 1 = s := by
    have := Real.pi_ne_zero
    field_simp
    simp
  rw [this]
  rfl

include hβ in
lemma p1he_b_one {R s t : ℝ} (h : nodeSec_b β R (nodeU_chart (p1ng1Pt s t)) = 1) :
    s < R / 2 + 1 := by
  rw [p1he_b_pt] at h
  by_contra hc
  have h1 := hβ.symm (s - R / 2)
  rw [hβ.one_of_le _ (by linarith), h] at h1
  norm_num at h1

include hβ in
lemma p1he_b_ne {R s t : ℝ} (h : nodeSec_b β R (nodeU_chart (p1ng1Pt s t)) ≠ 1) :
    R / 2 - 1 < s := by
  rw [p1he_b_pt] at h
  by_contra hc
  exact h (hβ.one_of_le _ (by linarith))

end Weight

end GWMemoir
