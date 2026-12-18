import GWMemoir.P1Cls7C
import GWMemoir.P1Cls7
import GWMemoir.NTBundleG2Mob
import GWMemoir.P1TSmTo1
import GWMemoir.Germ257Thm

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the holomorphic chart objects over
`a ≠ 0` of small chart norm are smooth Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
§3.1 (Definition 3.9, p. 70), for genus `0`, three marked points, `Q = S² = ℙ¹`, `J = jStd`.
Over a gluing parameter `a ≠ 0` the object of a ghost-bubble chart `N_s` and of a chart `T` at
`D₁₂₃` is a marked sphere `(S², w)` with the map
  `u = M_c ∘ G ∘ Ψ_a⁻¹`,  `G = ⊕_a exp_{u₀}(η)` (`p1NGl`),
`Ψ_a = M_{c(a)}` a holomorphic automorphism of `S²`.  The glued map `G` is uniformly close to
the identity once `|a|` and the chart norm `‖η‖` are small: off the neck `G = exp_{u₀}(η)` on the
main sphere, close to the identity by the `C⁰` bound of the sections; in the neck (a disc around
`e₂` whose chart radius `2 e^{-πR}` tends to `0` with `a`) both glued values lie near `e₂`, and so
does their cut-off interpolation in the chart at `e₂`.  `G` is differentiable (the object is of
class `C¹`, `p1NGlu_contMDiff`) and, when the object is holomorphic, `∂̄_{jStd} G = 0`
(`p1ng2_dbar_mob_iff`).  A holomorphic map close to the identity is a Möbius map
(`p1cls_mob_near_id`), so `u` is a holomorphic automorphism of `S²`, and the object is in the
smooth normal form `P1ClsSmNF` (the domain isomorphism `M_W⁻¹`, `W` the marked points).

## Main results

* `p1c8_exists_a0`: `2 e^{-π R(a)} < t` for `0 < |a| < a₀`;
* `p1c8_gl_ball_at`: the cut-off interpolation keeps a ball of the chart at `e₂`, pointwise;
* **`p1c8_gl_close`**: for every `ε > 0` there are `ε' > 0`, `a₀ > 0` such that `⊕_a W` is
  within `ε` of the identity whenever `0 < |a| < a₀`, `W` is within `ε'` of the identity on the
  main sphere and of `e₂` on the ghost;
* **`p1c8_eta_gl_close`**: the same for `W = exp_{u₀}(η_x)` with `‖x‖ < r`, `|a| < r`;
* **`p1c8_gl_mob`**: there is `ε > 0` such that a `C¹` map `M_c ∘ G ∘ Ψ_a⁻¹` with
  `∂̄_{jStd} = 0` and `G` within `ε` of the identity is a holomorphic automorphism of `S²`;
* `p1c8_smNF_of_aut`, `p1c8_dbar_of_sph`: a stable map on a marked sphere whose map is a
  holomorphic automorphism is in the smooth normal form; holomorphy read on `sphere3`;
* **`p1c8_N_nf`**: there is `r > 0` such that every holomorphic object `p1nfObj s h x` of a
  ghost-bubble chart with `0 < |a| < r` and `‖η‖ < r` is in the smooth normal form;
* **`p1c8_T_nf`**: the same for the objects `p1TripObjF h hR x` of the charts at `D₁₂₃`;
* **`p1c8_N_nf_all`**, **`p1c8_T_nf_all`**: with `p1c7_N0_nf`, `p1c7_TripObjF_nf`: every
  holomorphic object of these charts with `|a|, ‖η‖ < r` is `P1ClsNF ∨ P1ClsDNF`;
* witnesses: `p1c8_smNF_of_aut_hyps` (the marked sphere of `sphere3` with `M_p`),
  `p1c8_gl_close_hyps` (`W = u₀`), and the centres of the charts for the combined statements.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Long necks -/

/-- `2 e^{-πR} < t` for `R ≥ 2/t`. -/
lemma p1c8_exp_lt {t R : ℝ} (ht : 0 < t) (hR : 2 / t ≤ R) :
    2 * Real.exp (-Real.pi * R) < t := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have h1 := Real.add_one_le_exp (Real.pi * R)
  have hpi := Real.pi_gt_three
  have h2 : 2 / t < Real.exp (Real.pi * R) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) hR0]
  have h3 : 2 < Real.exp (Real.pi * R) * t := (div_lt_iff₀ ht).1 h2
  have he := Real.exp_pos (Real.pi * R)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ he]
  linarith [mul_comm (Real.exp (Real.pi * R)) t]

/-- **The neck of `S_a` is thin for small `a`**: `2 e^{-π R(a)} < t` for `0 < |a| < a₀`. -/
lemma p1c8_exists_a0 {t : ℝ} (ht : 0 < t) :
    ∃ a₀ > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < a₀ → 2 * Real.exp (-Real.pi * glLength a) < t := by
  obtain ⟨ε, hε, h⟩ := Neck.Trans257.germ257_len_ge (2 / t)
  exact ⟨ε, hε, fun a ha0 ha => p1c8_exp_lt ht (h a ha0 ha)⟩

/-! ## 2. The glued map is close to the identity -/

section Close

/-- **The gluing keeps a ball of the chart at `e₂`, pointwise**: if `W(y)` on the first sphere
and every value of `W` on the second sphere lie in the source of `φ_{e₂}` with chart value in
`B(w₀, ρ)`, then so does `⊕_a W (y)`, `y ≠ -e₂`. -/
lemma p1c8_gl_ball_at {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ) {W : twoSpheres.S → S2} {w₀ : E2}
    {ρ : ℝ} {y : S2} (hy : y ≠ -pt 2)
    (h1 : W (Sum.inl y) ∈ (φe).source ∧ φe (W (Sum.inl y)) ∈ ball w₀ ρ)
    (h2 : ∀ z, W (Sum.inr z) ∈ (φe).source ∧ φe (W (Sum.inr z)) ∈ ball w₀ ρ) :
    p1NGl β a W y ∈ (φe).source ∧ φe (p1NGl β a W y) ∈ ball w₀ ρ := by
  unfold p1NGl
  split_ifs with h
  · exact h1
  · have hG : nodeSec_G β a (fun x => φe (W x)) y ∈ ball w₀ ρ := by
      unfold nodeSec_G
      split_ifs with h3
      · exact absurd h3 hy
      · exact (h2 _).2
      · have hb := p1c7_b_mem hβ (glLength a) (nodeU_chart y)
        exact convex_ball w₀ ρ h1.2 (h2 _).2 hb.1 (sub_nonneg.2 hb.2) (add_sub_cancel _ _)
    have hmem : nodeSec_G β a (fun x => φe (W x)) y ∈ (φe).target := by
      rw [S2_target]; exact mem_univ _
    exact ⟨(φe).map_target hmem, by rw [(φe).right_inv hmem]; exact hG⟩

/-- **The glued map is close to a map contracting the neck to `e₂`**: for every `ε > 0` there
are `ε' > 0` and `a₀ > 0` such that for every cut-off `β`, every `0 < |a| < a₀`, every map `F`
of `S²` sending the points `y ≠ -e₂` with `‖φ_{e₂}(y)‖ < ε'` into `B(e₂, ε')`, and every `W` with
`d(W(y, main), F(y)) < ε'` and `d(W(z, ghost), e₂) < ε'`, `d(⊕_a W (y), F(y)) < ε` for all
`y`. -/
theorem p1c8_gl_closeF {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∃ a₀ > 0, ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a : ℂ, a ≠ 0 → ‖a‖ < a₀ →
      ∀ (F : S2 → S2) (W : twoSpheres.S → S2),
        (∀ y, y ≠ -pt 2 → ‖φe y‖ < ε' → dist (F y) (pt 2) < ε') →
        (∀ y, dist (W (Sum.inl y)) (F y) < ε') →
        (∀ z, dist (W (Sum.inr z)) (pt 2) < ε') → ∀ y, dist (p1NGl β a W y) (F y) < ε := by
  obtain ⟨ρ, hρ, ε₁, hε₁, hin, hout⟩ := p1c7_ball_rad (half_pos hε)
  set ε' := min (ε / 2) (ε₁ / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (half_pos hε₁)
  obtain ⟨a₀, ha₀, hsm⟩ := p1c8_exists_a0 hε'0
  refine ⟨ε', hε'0, a₀, ha₀, fun {β} hβ a ha0 ha F W hF hW1 hW2 y => ?_⟩
  have ht := hsm a ha0 ha
  have h1' : ε' ≤ ε / 2 := min_le_left _ _
  have h2' : ε' ≤ ε₁ / 2 := min_le_right _ _
  by_cases hf : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φe y‖
  · rw [p1NGl_of_far hβ a W hf]
    exact (hW1 y).trans_le (h1'.trans (by linarith))
  · have hy : y ≠ -pt 2 := fun e => hf (Or.inl e)
    have hφ : ‖φe y‖ ≤ 2 * Real.exp (-Real.pi * glLength a) := not_lt.1 fun h => hf (Or.inr h)
    have hFy : dist (F y) (pt 2) < ε' := hF y hy (hφ.trans_lt ht)
    have h1 : W (Sum.inl y) ∈ (φe).source ∧ φe (W (Sum.inl y)) ∈ ball (φe (pt 2)) ρ := by
      refine hin _ ?_
      calc dist (W (Sum.inl y)) (pt 2) ≤ dist (W (Sum.inl y)) (F y) + dist (F y) (pt 2) :=
            dist_triangle _ _ _
        _ < ε' + ε' := add_lt_add (hW1 y) hFy
        _ ≤ ε₁ := by linarith
    have h2 : ∀ z, W (Sum.inr z) ∈ (φe).source ∧ φe (W (Sum.inr z)) ∈ ball (φe (pt 2)) ρ :=
      fun z => hin _ ((hW2 z).trans_le (by linarith))
    obtain ⟨hs, hb⟩ := p1c8_gl_ball_at hβ a hy h1 h2
    have hG := hout _ hs hb
    calc dist (p1NGl β a W y) (F y) ≤ dist (p1NGl β a W y) (pt 2) + dist (F y) (pt 2) :=
          dist_triangle_right _ _ _
      _ < ε / 2 + ε' := add_lt_add hG hFy
      _ ≤ ε := by linarith

/-- The identity sends the points `y ≠ -e₂` with `‖φ_{e₂}(y)‖ < t` into `B(e₂, t)`. -/
lemma p1c8_id_neck {t : ℝ} (y : S2) (hy : y ≠ -pt 2) (h : ‖φe y‖ < t) : dist y (pt 2) < t := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (nb_norm_sub_le_phi hy).trans_lt h

/-- **The glued map is close to the identity**: for every `ε > 0` there are `ε' > 0` and
`a₀ > 0` such that for every cut-off `β`, every `0 < |a| < a₀` and every `W` with
`d(W(y, main), y) < ε'` and `d(W(z, ghost), e₂) < ε'`, `d(⊕_a W (y), y) < ε` for all `y`. -/
theorem p1c8_gl_close {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∃ a₀ > 0, ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a : ℂ, a ≠ 0 → ‖a‖ < a₀ →
      ∀ W : twoSpheres.S → S2, (∀ y, dist (W (Sum.inl y)) y < ε') →
        (∀ z, dist (W (Sum.inr z)) (pt 2) < ε') → ∀ y, dist (p1NGl β a W y) y < ε := by
  obtain ⟨ε', hε', a₀, ha₀, H⟩ := p1c8_gl_closeF hε
  exact ⟨ε', hε', a₀, ha₀, fun hβ a ha0 ha W hW1 hW2 =>
    H hβ a ha0 ha id W (fun y hy h => p1c8_id_neck y hy h) hW1 hW2⟩

/-- **The hypotheses of `p1c8_gl_close` are met** by the centre `u₀ = p1NFold` (the identity on
the main sphere, `e₂` on the ghost), for every `ε' > 0`. -/
theorem p1c8_gl_close_hyps {ε' : ℝ} (hε' : 0 < ε') :
    (∀ y, dist (p1NFold (Sum.inl y)) y < ε') ∧ ∀ z, dist (p1NFold (Sum.inr z)) (pt 2) < ε' :=
  ⟨fun y => by rw [p1NFold_inl, dist_self]; exact hε',
    fun z => by rw [p1NFold_inr, dist_self]; exact hε'⟩

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- **The glued maps of small sections are close to the identity**: for every `ε > 0` there is
`r > 0` such that for every cut-off `β`, `0 < |a| < r` and `x ∈ E_{u₀}` with `‖x‖ < r`,
`d(⊕_a exp_{u₀}(η_x) (y), y) < ε` for all `y`. -/
theorem p1c8_eta_gl_close {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a : ℂ, a ≠ 0 → ‖a‖ < r →
      ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
        ∀ y, dist (p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) y) y < ε := by
  obtain ⟨ε', hε', a₀, ha₀, H⟩ := p1c8_gl_close hε
  obtain ⟨r, hr, hcl⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc hε'
  refine ⟨min r a₀, lt_min hr ha₀, fun {β} hβ a ha0 ha x hx =>
    H hβ a ha0 (ha.trans_le (min_le_right _ _)) _ (fun y => ?_) (fun z => ?_)⟩
  · have := hcl x (hx.trans_le (min_le_left _ _)) (Sum.inl y)
    rwa [p1NFold_inl] at this
  · have := hcl x (hx.trans_le (min_le_left _ _)) (Sum.inr z)
    rwa [p1NFold_inr] at this

end Close

/-! ## 3. The glued map is a Möbius map -/

section Mob

/-- **A holomorphic chart map over `a ≠ 0` with glued map close to the identity is a holomorphic
automorphism of `S²`**: there is `ε > 0` such that for every local addition `L`, centre `c`,
cut-off `β`, `0 < |a| < 1/2` and section `η`, if `u = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` is `C¹`
with `∂̄_{jStd} u = 0` and `d(⊕_a exp_{u₀}(η) (y), y) < ε` for all `y`, then `u = Ψ.φ` for a
holomorphic automorphism `Ψ` (`Ψ = M_c ∘ M_q ∘ Ψ_a⁻¹`, `⊕_a exp_{u₀}(η) = M_q`). -/
theorem p1c8_gl_mob : ∃ ε > 0, ∀ {L : LocalAddition E2 S2} {c : p1Conf3} {β : ℝ → ℝ} {a : ℂ}
    {η : Section E2 twoSpheres}, a ≠ 0 → ‖a‖ < 1 / 2 →
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1NMapSa L c β a η) →
    sphere3.dbar jStd (p1NMapSa L c β a η) = 0 →
    (∀ y, dist (p1NGl β a (p1NPre L η) y) y < ε) →
    ∃ Ψ : HolAutS2, ∀ y, Ψ.φ y = p1NMapSa L c β a η y := by
  obtain ⟨ε, hε, H⟩ := p1cls_mob_near_id
  refine ⟨ε, hε, fun {L c β a η} ha0 ha hC1 hcr hcl => ?_⟩
  set G := p1NGl β a (p1NPre L η) with hG
  set M := p1cfMcAut (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) with hM
  have hMψ : ∀ y, M.ψ y = nodeSa_mobInv (nodeSa_c a) y := fun y => p1ngMobInv_apply ha0 ha y
  have hGe : ∀ y, G y = p1MobInv c (p1NMapSa L c β a η (M.φ y)) := fun y => by
    have e : nodeSa_mobInv (nodeSa_c a) (M.φ y) = y := (hMψ _).symm.trans (M.left y)
    simp only [p1NMapSa, Function.comp_apply, e, p1MobInv_p1Mob, hG]
  have hGd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y := fun y => by
    have e : G = fun y => p1MobInv c (p1NMapSa L c β a η (M.φ y)) := funext hGe
    rw [e]
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M.φ y :=
      (M.smooth_φ y).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NMapSa L c β a η) (M.φ y) :=
      (hC1 (M.φ y)).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobInv c)
        (p1NMapSa L c β a η (M.φ y)) :=
      ((contMDiff_p1MobInv_left c) _).mdifferentiableAt (by simp)
    exact h3.comp y (h2.comp y h1)
  have hcr' : sphere3.dbar jStd (G ∘ nodeSa_mobInv (nodeSa_c a)) = 0 :=
    (p1nc_dbar_zero_iff sphere3 c (G ∘ nodeSa_mobInv (nodeSa_c a))).1 hcr
  have hGh : sphere3.dbar jStd G = 0 := (p1ng2_dbar_mob_iff ha0 ha hGd).1 hcr'
  obtain ⟨hq, eq⟩ := H G hGd hGh hcl
  refine ⟨p1MAutComp M.symm (p1MAutComp (p1MobAut ⟨p1clsTrip G, hq⟩) (p1MobAut c)),
    fun y => ?_⟩
  change p1Mob c (p1Mob ⟨p1clsTrip G, hq⟩ (M.ψ y)) =
    p1Mob c (G (nodeSa_mobInv (nodeSa_c a) y))
  rw [hMψ]
  exact (congrArg (p1Mob c) (congrFun eq _)).symm

end Mob

/-! ## 4. Stable maps on a marked sphere -/

section Sph

/-- **Holomorphy of a stable map on a marked sphere, read on `sphere3`.** -/
theorem p1c8_dbar_of_sph {d : ℝ} {α : StableMap omS2 3 3 d} {w : Fin 3 → S2} {hw : Injective w}
    (hd : α.dom = p1nmSph w hw) {U : S2 → S2} (hu : HEq α.u U)
    (hhol : α.IsHolomorphic jStd) : sphere3.dbar jStd U = 0 := by
  obtain ⟨dom, u, _, _, _, _, _, _⟩ := α
  dsimp only at hd hu
  subst hd
  obtain rfl := eq_of_heq hu
  exact funext fun z => hhol z

/-- **A stable map on a marked sphere whose map is a holomorphic automorphism is in the smooth
normal form**: if `α.dom = (S², w)` and `α.u = Ψ.φ`, then `α ≅ (sphere3, M_p)` along `M_W⁻¹`,
`W` the triple `w` and `p = (Ψ(w₀), Ψ(w₁), Ψ(w₂))`. -/
theorem p1c8_smNF_of_aut {d : ℝ} {α : StableMap omS2 3 3 d} {w : Fin 3 → S2} {hw : Injective w}
    (hd : α.dom = p1nmSph w hw) {U : S2 → S2} (hu : HEq α.u U) (Ψ : HolAutS2)
    (hΨ : ∀ y, Ψ.φ y = U y) : ∃ p, P1ClsSmNF α p := by
  obtain ⟨dom, u, _, _, _, _, _, _⟩ := α
  dsimp only at hd hu
  subst hd
  obtain rfl := eq_of_heq hu
  have hne : ∀ {i j : Fin 3}, i ≠ j → w i ≠ w j := fun hij e => hij (hw e)
  let W : p1Conf3 := ⟨(w 0, w 1, w 2), hne (by decide), hne (by decide), hne (by decide)⟩
  have hW : ∀ i, p1Pt W i = w i := fun i => by fin_cases i <;> rfl
  let Ψ' := p1MAutComp (p1MobAut W) Ψ
  have hinj : Injective Ψ'.φ := Function.LeftInverse.injective Ψ'.left
  have hne' : ∀ {i j : Fin 3}, i ≠ j → Ψ'.φ (pt i) ≠ Ψ'.φ (pt j) := fun hij e =>
    hij (pt_injective (hinj e))
  let p : p1Conf3 := ⟨(Ψ'.φ (pt 0), Ψ'.φ (pt 1), Ψ'.φ (pt 2)), hne' (by decide),
    hne' (by decide), hne' (by decide)⟩
  have hp : Ψ'.φ = p1Mob p := p1Mob_unique p Ψ' fun i => by fin_cases i <;> rfl
  refine ⟨p, p1nstDomIso W hW, fun y => ?_⟩
  change p1Mob p (p1MobInv W y) = _
  rw [← hp]
  change Ψ.φ (p1Mob W (p1MobInv W y)) = _
  exact (congrArg Ψ.φ (p1Mob_p1MobInv W y)).trans (hΨ y)

/-- **The hypotheses of `p1c8_smNF_of_aut` are met** by `(sphere3, M_p)`: `sphere3` is the marked
sphere of `(e₀, e₁, e₂)` and `M_p` is a holomorphic automorphism. -/
theorem p1c8_smNF_of_aut_hyps (p : p1Conf3) (d : ℝ) :
    (p1MobStableMap p d).dom = p1nmSph (fun i => pt i) pt_injective ∧
      HEq (p1MobStableMap p d).u (p1Mob p) ∧ ∀ y, (p1MobAut p).φ y = p1Mob p y :=
  ⟨rfl, HEq.rfl, fun _ => rfl⟩

end Sph

/-! ## 5. The objects of the ghost-bubble charts and of the charts at `D₁₂₃` over `a ≠ 0` -/

section Obj

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- **The map of an admissible holomorphic object over `a ≠ 0` with small glued map is a
holomorphic automorphism.** -/
theorem p1c8_obj_aut : ∃ r > 0, ∀ {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}, P1NFRad hA δ h0 hmono hD c rc →
    ∀ x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc, x.1.1 ≠ 0 → ‖x.1.1‖ < r → ‖x.1.2‖ < r →
      sphere3.dbar jStd (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) = 0 →
      ∃ Ψ : HolAutS2, ∀ y,
        Ψ.φ y = p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) y := by
  obtain ⟨ε, hε, Hmob⟩ := p1c8_gl_mob
  obtain ⟨r, hr, Hcl⟩ := p1c8_eta_gl_close hA δ h0 hmono hD hε
  refine ⟨r, hr, fun {c hG hσ hδ0 β hβ rc} h x ha0 ha hx hcr => ?_⟩
  have hh := p1to_half x
  have hadm := h.glu x.1.2 (p1to_lt x)
  obtain ⟨ζ, hN⟩ := hadm.neck
  have hC1 := p1NGlu_contMDiff hβ p1NLoc_affine c ha0 hh (p1ng_small_of p1nf_small ha0 hh) hN
    hadm.main
  exact Hmob ha0 hh hC1 hcr (Hcl hβ x.1.1 ha0 ha x.1.2 hx)

/-- **The holomorphic objects over `a ≠ 0` of the ghost-bubble charts of small chart norm are
smooth Möbius maps**: there is `r > 0` such that for every stratum `s`, centre `c` and radius
`h`, every `jStd`-holomorphic object `p1nfObj s h x` with `0 < |a| < r` and `‖η‖ < r`,
`x = (a, η)`, is in the smooth normal form `P1ClsSmNF`. -/
theorem p1c8_N_nf : ∃ r > 0, ∀ (s : Fin 3) {c : p1Conf3} {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    x.1.1 ≠ 0 → ‖x.1.1‖ < r → ‖x.1.2‖ < r → (p1nfObj s h x).IsHolomorphic jStd →
      ∃ p, P1ClsSmNF (p1nfObj s h x) p := by
  obtain ⟨r, hr, H⟩ := p1c8_obj_aut hA δ h0 hmono hD
  refine ⟨r, hr, fun s {c hG hσ hδ0 β hβ rc} h x ha0 ha hx hhol => ?_⟩
  have hd := p1nst_obj_ne s h x ha0
  obtain ⟨Ψ, hΨ⟩ := H h x ha0 ha hx (p1c8_dbar_of_sph hd.1 hd.2 hhol)
  exact p1c8_smNF_of_aut hd.1 hd.2 Ψ hΨ

/-- **The holomorphic objects over `a ≠ 0` of the charts at `D₁₂₃` of small chart norm are smooth
Möbius maps**: there is `r > 0` such that every `jStd`-holomorphic object `p1TripObjF h hR x`
with `0 < |a| < r` and `‖η‖ < r` is in the smooth normal form `P1ClsSmNF`. -/
theorem p1c8_T_nf : ∃ r > 0, ∀ {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    x.1.1 ≠ 0 → ‖x.1.1‖ < r → ‖x.1.2‖ < r → (p1TripObjF h hR x).IsHolomorphic jStd →
      ∃ p, P1ClsSmNF (p1TripObjF h hR x) p := by
  obtain ⟨r, hr, H⟩ := p1c8_obj_aut hA δ h0 hmono hD
  refine ⟨r, hr, fun {c hG hσ hδ0 β hβ l κ} h {rc} hR x ha0 ha hx hhol => ?_⟩
  have hd1 : (p1TripObjF h hR x).dom = _ :=
    (p1TripObjF_dom_ne h hR x ha0).trans (p1TripDomSaF_eq_sph _ _ h)
  have hd2 : HEq (p1TripObjF h hR x).u
      (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) :=
    (p1TripObj_ne_dom_u h hR x ha0).2
  obtain ⟨Ψ, hΨ⟩ := H hR x ha0 ha hx (p1c8_dbar_of_sph hd1 hd2 hhol)
  exact p1c8_smNF_of_aut hd1 hd2 Ψ hΨ

/-- **Every holomorphic object of a ghost-bubble chart of small chart norm is in normal form**:
for every stratum `s` and centre `c` there is `r > 0` such that every `jStd`-holomorphic object
`p1nfObj s h x`, `x = (a, η)` with `|a| < r` and `‖η‖ < r`, satisfies `P1ClsNF ∨ P1ClsDNF`
(the ghost-bubble normal form over `a = 0`, `p1c7_N0_nf`, and the smooth one over `a ≠ 0`). -/
theorem p1c8_N_nf_all (s : Fin 3) (c : p1Conf3) : ∃ r > 0, ∀ {hG : GlueCharts A}
    {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    ‖x.1.1‖ < r → ‖x.1.2‖ < r → (p1nfObj s h x).IsHolomorphic jStd →
      P1ClsNF (p1nfObj s h x) ∨ P1ClsDNF (p1nfObj s h x) := by
  obtain ⟨r₁, hr₁, H0⟩ := p1c7_N0_nf hA δ h0 hmono hD s c
  obtain ⟨r₂, hr₂, H1⟩ := p1c8_N_nf hA δ h0 hmono hD
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun {hG hσ hδ0 β hβ rc} h x ha hx hhol => ?_⟩
  by_cases ha0 : x.1.1 = 0
  · obtain ⟨c', hc'⟩ := H0 h x ha0 (hx.trans_le (min_le_left _ _)) hhol
    exact Or.inl (Or.inr ⟨s, c', hc'⟩)
  · obtain ⟨p, hp⟩ := H1 s h x ha0 (ha.trans_le (min_le_right _ _))
      (hx.trans_le (min_le_right _ _)) hhol
    exact Or.inl (Or.inl ⟨p, hp⟩)

/-- **The hypotheses of `p1c8_N_nf_all` are met** at the centre `(0, 0)` of every chart, for
every `r > 0`. -/
theorem p1c8_N_nf_all_hyps (s : Fin 3) {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {rc : ℝ} (h : P1NFRad hA δ h0 hmono hD c rc)
    (hd : δ 0 < 2 * Real.pi) {r : ℝ} (hr : 0 < r) :
    ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos).1.1‖ < r ∧
      ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos).1.2‖ < r ∧
      (p1nfObj s h (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)).IsHolomorphic jStd := by
  obtain ⟨h1, h2, h3⟩ := p1c7_N0_nf_hyps hA δ h0 hmono hD s h hd hr
  exact ⟨by rw [h1, norm_zero]; exact hr, h2, h3⟩

/-- **Every holomorphic object of a chart at `D₁₂₃` of small chart norm is in normal form**: for
every centre `c` there is `r > 0` such that every `jStd`-holomorphic object `p1TripObjF h hR x`,
`x = (a, η)` with `|a| < r` and `‖η‖ < r`, satisfies `P1ClsNF ∨ P1ClsDNF` (the normal form
`P1ClsTNF` over `a = 0`, `p1c7_TripObjF_nf`, and the smooth one over `a ≠ 0`). -/
theorem p1c8_T_nf_all (c : p1Conf3) : ∃ r > 0, ∀ {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ rc),
    ‖x.1.1‖ < r → ‖x.1.2‖ < r → (p1TripObjF h hR x).IsHolomorphic jStd →
      P1ClsNF (p1TripObjF h hR x) ∨ P1ClsDNF (p1TripObjF h hR x) := by
  obtain ⟨r₁, hr₁, H0⟩ := p1c7_TripObjF_nf hA δ h0 hmono hD c
  obtain ⟨r₂, hr₂, H1⟩ := p1c8_T_nf hA δ h0 hmono hD
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun {hG hσ hδ0 β hβ l κ} h {rc} hR x ha hx hhol => ?_⟩
  by_cases ha0 : x.1.1 = 0
  · obtain ⟨c', hc'⟩ := H0 h hR x ha0 (hx.trans_le (min_le_left _ _)) hhol
    exact Or.inr (Or.inl ⟨l, κ, h, c', hc'⟩)
  · obtain ⟨p, hp⟩ := H1 h hR x ha0 (ha.trans_le (min_le_right _ _))
      (hx.trans_le (min_le_right _ _)) hhol
    exact Or.inl (Or.inl ⟨p, hp⟩)

/-- **The hypotheses of `p1c8_T_nf_all` are met** at the centre `(0, 0)` of every chart, for
every `r > 0`. -/
theorem p1c8_T_nf_all_hyps {c : p1Conf3} {hG : GlueCharts A} {hσ : P1NSigDisc A}
    {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β} {l κ : ℂ} (h : P1TripLam l κ) {rc : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c rc) {r : ℝ} (hr : 0 < r) :
    ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos).1.1‖ < r ∧
      ‖(p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos).1.2‖ < r ∧
      (p1TripObjF h hR (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hR.pos)).IsHolomorphic jStd := by
  obtain ⟨h1, h2, h3⟩ := p1c7_TripObjF_nf_hyps hA δ h0 hmono hD h hR hr
  exact ⟨by rw [h1, norm_zero]; exact hr, h2, h3⟩

end Obj

end GWMemoir
