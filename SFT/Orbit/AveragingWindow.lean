import SFT.Orbit.CoretractionDescent

/-!
# The part of a glued map near the middle circle, and the set `W ⊂ Y`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.3: Definition 3.40 and Lemma 3.41; blueprint 9.2, 9.4,
9.5.

A good averaging coordinate `Φ : U → S¹` for `γ₀ ∈ [γ]` is fixed (`AveragingCoordinate`, Definition 3.37).  For `(a, w) ∈ Ẋ`,
`R = φ(|a|)`, the middle part `M_a³` of `Z_a` consists of the points with `|s - R/2| ≤ 3`.

* `continuous_valP_uncurry`, `exists_small_valP` and the same for `valN`: the values `h^x(s, t)` are continuous in `(h, s, t)`, and
  small for large `s`, uniformly for `h` near a given element.  The second statement uses `δ₀ > 0`.
* `zPt x̂ ŷ a p`: the point of `Z_a` with the coordinate `p = (s, t)`; `zPt_change`: change of the decorations.
* **`winMap x̂ ŷ z`**: the continuous map `(s, t) ↦ w(R/2 + s, t)`, `|s| ≤ 3`, of `z = (a, w)`; `winMap_xCut`: its formula in the
  coordinates `𝑓(a, w)`; `winMap_change`: change of the decorations; `continuous_winMap`; **`winMap_gluedPt`**: for
  `z = ⊕̄(r, q + h)` it is `q^x + β(s) h^x + β(-s) h^y`.
* **`wSet`**: the set `W = ∂Z ∪ {(r, (a, w)) : w̄(M_a³) ⊂ U, deg(Φ ∘ w̄(s, ·)) = k}` (Definition 3.40); `mem_wSet_glued_iff`: one
  pair of decorations is enough; `node_mem_wSet`; **`isOpen_uSet`**, **`isOpen_wSet`** (Lemma 3.41): the preimage `uSet` of `W`
  under `⊕̄ : V → Y` is open, and `W` is open.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair
open SFT.Orbit (SobModel)

/-! ## 1. The values of an element of `H^{3,δ}` -/

section Eval

/-- The sup-norm is bounded by the norm of `H^{k,d}`, `k ≥ 2`. -/
lemma abs_repC_le {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H k hd) (x : ℝ × S1),
    |repC hk u x| ≤ C * ‖u‖ := by
  refine ⟨3 * ‖(inclH hd hd hk le_rfl : H k hd →L[ℝ] H 2 hd)‖, by positivity, fun u x => ?_⟩
  obtain ⟨s, t⟩ := x
  obtain ⟨t, rfl⟩ := coeCircle_surj t
  rw [repC_coe, mul_assoc]
  exact (gwIsoQ_repH_bound _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num))

lemma abs_fnC_le {I J : Set ℝ} {E : ScBanach} (M : SobModel I E) (hI : HalfSet I J) (hk : 2 ≤ M.k 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : E 0) (p : J × S1), |fnC J M (m := 0) hk w p| ≤ C * ‖w‖ := by
  obtain ⟨C₁, h1, h2⟩ := (M.π 0).exists_preimage_norm_le (M.surj 0)
  obtain ⟨C₂, h3, h4⟩ := abs_repC_le (hd := M.δ_nonneg 0) hk
  refine ⟨C₂ * C₁, by positivity, fun w p => ?_⟩
  obtain ⟨u, rfl, h5⟩ := h2 w
  rw [fnC_π M hI hk, restrC_apply, mul_assoc]
  exact (h4 u _).trans (mul_le_mul_of_nonneg_left h5 h3)

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (N) in
/-- `ofCrd` as a continuous linear map. -/
def ofCrdL : (Option (Fin N) → ℝ) →L[ℝ] Tgt N := LinearMap.toContinuousLinearMap
  { toFun := ofCrd
    map_add' := fun a b => crd_ext fun i => by simp
    map_smul' := fun c a => crd_ext fun i => by simp }

lemma ofCrdL_apply (a : Option (Fin N) → ℝ) : ofCrdL N a = ofCrd a := rfl

lemma norm_valP_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : (orbitSc N δ h0 hmono) 0) (p : HalfP), ‖valP w p‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, h⟩ := abs_fnC_le (modP δ h0 hmono) halfPos (two_le_three_add 0)
  refine ⟨‖ofCrdL N‖ * C, by positivity, fun w p => ?_⟩
  rw [mul_assoc]
  refine ((ofCrdL N).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h (w i).1 p).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (norm_fst_le (w i)).trans (norm_le_pi_norm w i)

lemma norm_valN_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : (orbitSc N δ h0 hmono) 0) (p : HalfN), ‖valN w p‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, h⟩ := abs_fnC_le (modN δ h0 hmono) halfNeg (two_le_three_add 0)
  refine ⟨‖ofCrdL N‖ * C, by positivity, fun w p => ?_⟩
  rw [mul_assoc]
  refine ((ofCrdL N).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h (w i).2 p).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (norm_snd_le (w i)).trans (norm_le_pi_norm w i)

/-- An abstract form: values which are linear in `w`, bounded by `C ‖w‖`, and continuous for fixed `w`. -/
private lemma continuous_eval_aux {E P F : Type*} [NormedAddCommGroup E] [TopologicalSpace P] [NormedAddCommGroup F]
    {v : E → P → F} (hadd : ∀ w w' p, v (w + w') p = v w p + v w' p) {C : ℝ} (hC : ∀ w p, ‖v w p‖ ≤ C * ‖w‖)
    (hc : ∀ w, Continuous (v w)) : Continuous fun q : E × P => v q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  have e : (fun q : E × P => v q.1 q.2) = fun q => v (q.1 - q₀.1) q.2 + v q₀.1 q.2 := by
    funext q; rw [← hadd, sub_add_cancel]
  have h1 : Tendsto (fun q : E × P => v (q.1 - q₀.1) q.2) (𝓝 q₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun q => hC _ _) ?_
    have : Continuous fun q : E × P => C * ‖q.1 - q₀.1‖ := by fun_prop
    simpa using this.tendsto q₀
  have h2 : Tendsto (fun q : E × P => v q₀.1 q.2) (𝓝 q₀) (𝓝 (v q₀.1 q₀.2)) :=
    ((hc q₀.1).comp continuous_snd).tendsto q₀
  have h3 := h1.add h2
  rw [zero_add] at h3
  rw [ContinuousAt, e]
  simpa only [sub_self, ← hadd, zero_add] using h3

/-- **`h^x(s, t)` is continuous in all variables.** -/
theorem continuous_valP_uncurry : Continuous fun q : (orbitSc N δ h0 hmono) 0 × HalfP => valP q.1 q.2 := by
  obtain ⟨C, -, h⟩ := norm_valP_le (N := N) (δ := δ) (h0 := h0) (hmono := hmono)
  exact continuous_eval_aux valP_add_sc h continuous_valP

theorem continuous_valN_uncurry : Continuous fun q : (orbitSc N δ h0 hmono) 0 × HalfN => valN q.1 q.2 := by
  obtain ⟨C, -, h⟩ := norm_valN_le (N := N) (δ := δ) (h0 := h0) (hmono := hmono)
  exact continuous_eval_aux valN_add_sc h continuous_valN

private lemma exists_small_aux {E : Type*} [NormedAddCommGroup E] {J : Set ℝ} {v : E → J × S1 → Tgt N}
    (hadd : ∀ w w' p, v (w + w') p = v w p + v w' p) {C : ℝ} (hC : ∀ w p, ‖v w p‖ ≤ C * ‖w‖) {d : ℝ} {hd : 0 ≤ d} {n : ℕ}
    {hn : 2 ≤ n} (hd0 : 0 < d) (hm : ∀ w, v w ∈ halfMapsV N J hd hn) (w₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ᶠ w in 𝓝 w₀, ∀ p : J × S1, S ≤ |(p.1 : ℝ)| → ‖v w p‖ < ε := by
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 ((ofCrdL N).continuous.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  choose S hS using fun i => exists_lt_of_mem hd0 (hm w₀ i) hη
  refine ⟨∑ i, |S i|, ?_⟩
  have h2 : Tendsto (fun w : E => C * ‖w - w₀‖) (𝓝 w₀) (𝓝 0) := by
    have : Continuous fun w : E => C * ‖w - w₀‖ := by fun_prop
    simpa using this.tendsto w₀
  filter_upwards [h2.eventually (gt_mem_nhds (half_pos hε))] with w hw p hp
  have h3 : ‖v w₀ p‖ < ε / 2 := by
    have h4 : ‖(fun i => crd i (v w₀ p)) - 0‖ < η := by
      rw [sub_zero]
      refine (pi_norm_lt_iff hη).2 fun i => hS i p (le_trans ?_ hp)
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |S i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    have h5 := h1 (by rwa [dist_eq_norm])
    rwa [map_zero, dist_zero_right, ofCrdL_apply, ofCrd_crd] at h5
  have h6 : v w p = v (w - w₀) p + v w₀ p := by rw [← hadd, sub_add_cancel]
  rw [h6]
  linarith [norm_add_le (v (w - w₀) p) (v w₀ p), hC (w - w₀) p]

/-- **`h^x(s, t)` is small for large `s`**, uniformly in `t` and in a neighbourhood of `h₀`; `δ₀ > 0` is used. -/
theorem exists_small_valP (hδ : 0 < δ 0) (w₀ : (orbitSc N δ h0 hmono) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ᶠ w in 𝓝 w₀, ∀ p : HalfP, S ≤ |(p.1 : ℝ)| → ‖valP w p‖ < ε := by
  obtain ⟨C, -, h⟩ := norm_valP_le (N := N) (δ := δ) (h0 := h0) (hmono := hmono)
  exact exists_small_aux valP_add_sc h (hd := δ_nonneg δ h0 hmono 0) (hn := two_le_three_add 0) hδ valP_mem w₀ hε

theorem exists_small_valN (hδ : 0 < δ 0) (w₀ : (orbitSc N δ h0 hmono) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ᶠ w in 𝓝 w₀, ∀ p : HalfN, S ≤ |(p.1 : ℝ)| → ‖valN w p‖ < ε := by
  obtain ⟨C, -, h⟩ := norm_valN_le (N := N) (δ := δ) (h0 := h0) (hmono := hmono)
  exact exists_small_aux valN_add_sc h (hd := δ_nonneg δ h0 hmono 0) (hn := two_le_three_add 0) hδ valN_mem w₀ hε

end Eval

/-! ## 2. The middle part of a glued map -/

section Window

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `α = |α| e^{-2πiϑ}`. -/
lemma eq_mul_cis_glTwist (w : ℂ) : w = (‖w‖ : ℂ) * cis (-(glTwist w : S1)) := by
  conv_lhs => rw [glTwist_spec w]
  rw [← AddCircle.coe_neg, cis_coe]
  congr 2; push_cast; ring

/-- The twist, as an element of `S¹`, is determined by `α = |α| e^{-2πiϑ}`. -/
lemma glTwist_eq_of_eq {w : ℂ} (h : w ≠ 0) {θ : S1} (e : w = (‖w‖ : ℂ) * cis (-θ)) : (glTwist w : S1) = θ := by
  have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  exact neg_injective (cis_injective (mul_left_cancel₀ h1 ((eq_mul_cis_glTwist w).symm.trans e)))

/-- **The twist for other decorations.** -/
lemma coe_glTwist_coord_change (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) {a : D.GluePar} (ha : a.abs ≠ 0) :
    (glTwist (GluePar.coord x₁ y₁ a) : S1) =
      (glTwist (GluePar.coord x₀ y₀ a) : S1) + ((x₁ -ᵥ x₀) + (y₁ -ᵥ y₀)) := by
  refine glTwist_eq_of_eq (coord_ne_zero x₁ y₁ ha) ?_
  have h := GluePar.chart_change x₀ x₁ y₀ y₁ a
  rw [GluePar.coe_chart, GluePar.coe_chart] at h
  rw [GluePar.norm_coord, h]
  conv_lhs => rw [eq_mul_cis_glTwist (GluePar.coord x₀ y₀ a), GluePar.norm_coord]
  rw [mul_left_comm, ← cis_add]
  congr 2
  rw [← neg_vsub_eq_vsub_rev x₁ x₀, ← neg_vsub_eq_vsub_rev y₁ y₀]
  abel

lemma continuousOn_coe_glTwist : ContinuousOn (fun α : ℂ => (glTwist α : S1)) {0}ᶜ := fun α₀ h => by
  obtain ⟨O, θ, hO, h0, -, hθ, h1⟩ := exists_twist_branch (α₀ := α₀) h
  have h2 : ContinuousAt (fun α => (θ α : S1)) α₀ :=
    continuous_coeCircle.continuousAt.comp (hθ.continuousOn.continuousAt (hO.mem_nhds h0))
  exact (h2.congr (by filter_upwards [hO.mem_nhds h0] with α hα using h1 α hα)).continuousWithinAt

lemma continuousOn_glLength : ContinuousOn glLength {0}ᶜ :=
  contDiffOn_expProfile.continuousOn.comp continuous_norm.continuousOn fun _ h => norm_pos_iff.2 h

/-- `R = φ(|a|)` is large for small `|a|`. -/
lemma exists_lt_expProfile (S : ℝ) : ∃ ρ > 0, ∀ r, 0 < r → r < ρ → S < expProfile r := by
  have h : Tendsto expProfile (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero)
  obtain ⟨ρ, hρ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (eventually_gt_atTop S))
  exact ⟨ρ, hρ, fun r h2 h3 => h1 ⟨h2, h3⟩⟩

variable (β) in
/-- **The function** `β(s) h^x(R/2 + s, t) + β(-s) h^y(s - R/2, t - ϑ)`, for `α = |α| e^{-2πiϑ}`, `R = φ(|α|)`: the values of `⊕_a(h)`
at the distance `s` from the middle circle. -/
def winFun (v : (xSc o) 0) (s : ℝ) (t : S1) : Tgt N :=
  β s • valP v.2 (projIci 0 (glLength v.1 / 2 + s), t) +
    β (-s) • valN v.2 (projIic 0 (s - glLength v.1 / 2), t - (glTwist v.1 : S1))

private lemma cont_projIci : Continuous (projIci (0 : ℝ)) := (continuous_const.max continuous_id).subtype_mk _

private lemma cont_projIic : Continuous (projIic (0 : ℝ)) := (continuous_const.min continuous_id).subtype_mk _

include hβ in
lemma continuousOn_winFun : ContinuousOn (fun q : (xSc o) 0 × (ℝ × S1) => winFun β q.1 q.2.1 q.2.2) (xDom o ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : (xSc o) 0 × (ℝ × S1) => glLength q.1.1) (xDom o ×ˢ univ) :=
    continuousOn_glLength.comp (continuous_fst.comp continuous_fst).continuousOn fun q hq => hq.1.1
  have h2 : ContinuousOn (fun q : (xSc o) 0 × (ℝ × S1) => (glTwist q.1.1 : S1)) (xDom o ×ˢ univ) :=
    continuousOn_coe_glTwist.comp (continuous_fst.comp continuous_fst).continuousOn fun q hq => hq.1.1
  have hh : Continuous fun q : (xSc o) 0 × (ℝ × S1) => (q.1.2 : (WeightedOrbit.sc o) 0) := continuous_snd.comp continuous_fst
  have hs : Continuous fun q : (xSc o) 0 × (ℝ × S1) => q.2.1 := continuous_fst.comp continuous_snd
  have ht : Continuous fun q : (xSc o) 0 × (ℝ × S1) => q.2.2 := continuous_snd.comp continuous_snd
  have h3 := cont_projIci.comp_continuousOn ((h1.div_const 2).add hs.continuousOn)
  have h4 := cont_projIic.comp_continuousOn (hs.continuousOn.sub (h1.div_const 2))
  have h5 := (continuous_valP_uncurry (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)).comp_continuousOn
    (hh.continuousOn.prodMk (h3.prodMk ht.continuousOn))
  have h6 := (continuous_valN_uncurry (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)).comp_continuousOn
    (hh.continuousOn.prodMk (h4.prodMk (ht.continuousOn.sub h2)))
  exact ((hβ.smooth.continuous.comp hs).continuousOn.smul h5).add
    ((hβ.smooth.continuous.comp hs.neg).continuousOn.smul h6)

lemma winFun_add (α : ℂ) (h h' : (WeightedOrbit.sc o) 0) (s : ℝ) (t : S1) :
    winFun β ((α, h + h') : (xSc o) 0) s t = winFun β ((α, h) : (xSc o) 0) s t + winFun β ((α, h') : (xSc o) 0) s t := by
  simp only [winFun]
  rw [valP_add, valN_add, smul_add, smul_add, add_add_add_comm]

lemma three_lt_of_mem {v : (xSc o) 0} (hv : v ∈ xDom o) : 3 < glLength v.1 / 2 := three_lt_half hv.1 hv.2

include hβ in
/-- The orbit cylinder: the pair `β_{-2} · q` gives the middle part of `q`. -/
lemma winFun_cutQ {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {α : ℂ} (hα : α ≠ 0 ∧ ‖α‖ < 1 / 4) {c m ϑ : ℝ}
    (hϑ : (glTwist α : S1) = ϑ) {s : ℝ} (hs : s ∈ Icc (-3 : ℝ) 3) (t : S1) :
    winFun β ((α, cutQ hβ hγ₀ (glLength α, c, m, ϑ)) : (xSc o) 0) s t = orbQ o γ₀ c (m : S1) (glLength α / 2 + s) t := by
  have h3 := three_lt_half hα.1 hα.2
  rw [winFun]
  simp only
  rw [valP_cutQ, valN_cutQ, projIci_of_mem (mem_Ici.2 (by linarith [hs.1])), projIic_of_mem (mem_Iic.2 (by linarith [hs.2])),
    smul_smul, smul_smul]
  simp only
  have e1 : glLength α / 2 + s - glLength α / 2 - 2 = s - 2 := by ring
  have e2 : -(s - glLength α / 2) - glLength α / 2 - 2 = -s - 2 := by ring
  have e3 : s - glLength α / 2 + glLength α = glLength α / 2 + s := by ring
  rw [e1, e2, e3, hϑ, sub_add_cancel, mul_comm, β2_mul hβ, mul_comm, β2_mul hβ]
  exact beta_add hβ s _

include hβ in
/-- **The middle part is small near `a = 0`**, uniformly near a given `h₀`; here `δ₀ > 0` is used. -/
lemma exists_small_winFun (h₀ : (WeightedOrbit.sc o) 0) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ᶠ h in 𝓝 h₀, ∀ α : ℂ, α ≠ 0 → ‖α‖ < ρ →
    ∀ s ∈ Icc (-3 : ℝ) 3, ∀ t, ‖winFun β ((α, h) : (xSc o) 0) s t‖ < ε := by
  obtain ⟨S, hS⟩ := exists_small_valP (h0 := o.δ_pos.le) (hmono := o.δ_mono) o.δ_pos h₀ hε
  obtain ⟨S', hS'⟩ := exists_small_valN (h0 := o.δ_pos.le) (hmono := o.δ_mono) o.δ_pos h₀ hε
  obtain ⟨ρ, hρ, h1⟩ := exists_lt_expProfile (2 * (|S| + |S'| + 3))
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hS, hS'] with h a1 a2 α hα hα' s hs t
  have h2 : 2 * (|S| + |S'| + 3) < glLength α := h1 _ (norm_pos_iff.2 hα) hα'
  have b1 : 0 ≤ β s := (hβ.mem s).1
  have b2 : 0 ≤ β (-s) := (hβ.mem (-s)).1
  have b3 : β s + β (-s) = 1 := by linarith [hβ.symm s]
  have p1 : 0 ≤ glLength α / 2 + s := by linarith [hs.1, abs_nonneg S, abs_nonneg S']
  have p2 : s - glLength α / 2 ≤ 0 := by linarith [hs.2, abs_nonneg S, abs_nonneg S']
  have c1 := a1 (projIci 0 (glLength α / 2 + s), t) (by
    rw [projIci_of_mem (mem_Ici.2 p1), abs_of_nonneg p1]
    linarith [hs.1, le_abs_self S, abs_nonneg S'])
  have c2 := a2 (projIic 0 (s - glLength α / 2), t - (glTwist α : S1)) (by
    rw [projIic_of_mem (mem_Iic.2 p2), abs_of_nonpos p2]
    linarith [hs.2, le_abs_self S', abs_nonneg S])
  rw [winFun]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg b1, Real.norm_of_nonneg b2]
  simp only at c1 c2 ⊢
  rcases b1.eq_or_lt with b | b
  · rw [← b, zero_add] at b3
    rw [← b, b3, zero_mul, zero_add, one_mul]; exact c2
  · nlinarith [mul_lt_mul_of_pos_left c1 b, mul_le_mul_of_nonneg_left c2.le b2]

/-! ### The points of `Z_a`, and the window -/

/-- **The point of `Z_a` with the coordinate** `p = (s, t)` for the decorations `x̂`, `ŷ`: `(σ⁺_x̂(s,t), σ⁻_ŷ(s - R, t - ϑ))`, i.e.
`σ^{+,a}_x̂(s, t)`. -/
def zPt (x : D.X.Dec) (y : D.Y.Dec) (a : D.GluePar) (p : HalfP) (h : p.1.1 ≤ expProfile a.abs) : D.X.Pt × D.Y.Pt :=
  twoPt x y p (lowPt (expProfile a.abs) (glTwist (GluePar.coord x y a) : S1) p h)

/-- **Change of the decorations**: the point depends on `x̂` only, and `t` is changed by a rotation. -/
lemma zPt_change (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec) {a : D.GluePar} (ha : a.abs ≠ 0) (p : HalfP)
    (h : p.1.1 ≤ expProfile a.abs) : zPt x₁ y₁ a p h = zPt x₀ y₀ a (p.1, p.2 - (x₁ -ᵥ x₀)) h := by
  have h1 : sigmaP x₁ p = sigmaP x₀ (p.1, p.2 - (x₁ -ᵥ x₀)) := by
    conv_lhs => rw [← vsub_vadd x₁ x₀, sigmaP_vadd]
    rw [turnP, sub_eq_add_neg]
  have h2 : ∀ p' : HalfN, sigmaN y₁ p' = sigmaN y₀ (p'.1, p'.2 + (y₁ -ᵥ y₀)) := fun p' => by
    conv_lhs => rw [← vsub_vadd y₁ y₀, sigmaN_vadd]
    rfl
  refine Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val ((h2 _).trans ?_))
  refine congrArg (sigmaN y₀) (Prod.ext rfl ?_)
  change p.2 - (glTwist (GluePar.coord x₁ y₁ a) : S1) + (y₁ -ᵥ y₀) =
    p.2 - (x₁ -ᵥ x₀) - (glTwist (GluePar.coord x₀ y₀ a) : S1)
  rw [coe_glTwist_coord_change x₀ x₁ y₀ y₁ ha]
  abel

lemma three_lt_abs {a : D.GluePar} (ha : a.abs ≠ 0) : 3 < expProfile a.abs / 2 := by
  have h := coord_mem (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec) ha
  have h1 := three_lt_half h.1 h.2
  rwa [glLength_coord] at h1

/-- The point `(R/2 + s, t)`, `|s| ≤ 3`. -/
def winPt {a : D.GluePar} (ha : a.abs ≠ 0) (q : Icc (-3 : ℝ) 3 × S1) : HalfP :=
  (⟨expProfile a.abs / 2 + q.1, mem_Ici.2 (by linarith [three_lt_abs ha, q.1.2.1])⟩, q.2)

lemma winPt_le {a : D.GluePar} (ha : a.abs ≠ 0) (q : Icc (-3 : ℝ) 3 × S1) : (winPt ha q).1.1 ≤ expProfile a.abs := by
  change expProfile a.abs / 2 + (q.1 : ℝ) ≤ _
  linarith [three_lt_abs ha, q.1.2.2]

variable (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec)

/-- The values of `⊕_a(h)` at the points of `Z_a`. -/
lemma map_oplus_zPt {v : (xSc o) 0} (hv : v ∈ xDom o) {a : D.GluePar} (e : XDot.par hβ (oplus hβ x₀ y₀ v) = a) (p : HalfP)
    (h : p.1.1 ≤ expProfile a.abs) (h' : p.1.1 ≤ glLength v.1) :
    XDot.map hβ (oplus hβ x₀ y₀ v) (zPt x₀ y₀ a p h) = glueVal β v.1 v.2 p h' := by
  subst e
  have e1 : GluePar.coord x₀ y₀ (XDot.par hβ (oplus hβ x₀ y₀ v)) = v.1 := coord_param x₀ y₀ hv
  have e2 : expProfile (XDot.par hβ (oplus hβ x₀ y₀ v)).abs = glLength v.1 := by rw [← glLength_coord x₀ y₀, e1]
  refine (glueFun_twoPt β (XDot.abs_ne hβ (oplus hβ x₀ y₀ v)) _ _ x₀ y₀ p h).trans ?_
  rw [diskFun_fst, diskFun_snd, glueVal]
  simp only [e1, e2]

/-- **The values of `w` at the points of `Z_a`**, in the coordinates `𝑓(a, w)`. -/
lemma map_zPt (z : XDot D o hβ) (p : HalfP) (h : p.1.1 ≤ expProfile (XDot.par hβ z).abs)
    (h' : p.1.1 ≤ glLength (xCut hβ x₀ y₀ z).1) :
    XDot.map hβ z (zPt x₀ y₀ (XDot.par hβ z) p h) = glueVal β (xCut hβ x₀ y₀ z).1 (xCut hβ x₀ y₀ z).2 p h' := by
  have e := oplus_xCut hβ x₀ y₀ z
  have h1 := map_oplus_zPt hβ x₀ y₀ (xCut_mem hβ x₀ y₀ z) (congrArg (XDot.par hβ) e) p h h'
  exact (congrFun (congrArg (XDot.map hβ) e) _).symm.trans h1

lemma glueVal_winPt {v : (xSc o) 0} (hv : v ∈ xDom o) (q : Icc (-3 : ℝ) 3 × S1) {p : HalfP}
    (hp : p.1.1 = glLength v.1 / 2 + q.1) (hp' : p.2 = q.2) (h : p.1.1 ≤ glLength v.1) :
    glueVal β v.1 v.2 p h = winFun β v q.1 q.2 := by
  obtain ⟨⟨s, hs⟩, t⟩ := p
  obtain ⟨s', t'⟩ := q
  obtain rfl : s = glLength v.1 / 2 + s' := hp
  obtain rfl : t = t' := hp'
  have h3 := three_lt_of_mem hv
  have e1 : glLength v.1 / 2 + (s' : ℝ) - glLength v.1 / 2 = s' := by ring
  rw [glueVal, winFun, projIci_of_mem hs, projIic_of_mem (mem_Iic.2 (by linarith [s'.2.2]))]
  simp only [e1]
  congr 3
  refine Prod.ext (Subtype.ext ?_) rfl
  change glLength v.1 / 2 + (s' : ℝ) - glLength v.1 = s' - glLength v.1 / 2
  ring

/-- `(s, t) ↦ w(R/2 + s, t)` in the coordinates `𝑓(a, w)`. -/
lemma map_winPt (z : XDot D o hβ) (q : Icc (-3 : ℝ) 3 × S1) :
    XDot.map hβ z (zPt x₀ y₀ (XDot.par hβ z) (winPt (XDot.abs_ne hβ z) q) (winPt_le _ q)) =
      winFun β (xCut hβ x₀ y₀ z) q.1 q.2 := by
  have e : glLength (xCut hβ x₀ y₀ z).1 = expProfile (XDot.par hβ z).abs := glLength_coord x₀ y₀ _
  have h : (winPt (XDot.abs_ne hβ z) q).1.1 ≤ glLength (xCut hβ x₀ y₀ z).1 := by rw [e]; exact winPt_le _ q
  rw [map_zPt hβ x₀ y₀ z _ _ h]
  exact glueVal_winPt (xCut_mem hβ x₀ y₀ z) q (by rw [e]; rfl) rfl h

/-- **The middle part of `(a, w)`**: the map `(s, t) ↦ w ∘ σ^{+,a}_x̂(R/2 + s, t)`, `|s| ≤ 3`.  For `s = 0` these are the middle values
`μ_x̂(w)` of the text. -/
def winMap (z : XDot D o hβ) : C(Icc (-3 : ℝ) 3 × S1, Tgt N) where
  toFun q := XDot.map hβ z (zPt x₀ y₀ (XDot.par hβ z) (winPt (XDot.abs_ne hβ z) q) (winPt_le _ q))
  continuous_toFun := by
    simp only [map_winPt]
    exact (continuousOn_winFun hβ).comp_continuous (f := fun q : Icc (-3 : ℝ) 3 × S1 => (xCut hβ x₀ y₀ z, ((q.1 : ℝ), q.2)))
      (by fun_prop) fun q => ⟨xCut_mem hβ x₀ y₀ z, mem_univ _⟩

lemma winMap_apply (z : XDot D o hβ) (q : Icc (-3 : ℝ) 3 × S1) : winMap hβ x₀ y₀ z q =
    XDot.map hβ z (zPt x₀ y₀ (XDot.par hβ z) (winPt (XDot.abs_ne hβ z) q) (winPt_le _ q)) := rfl

lemma winMap_xCut (z : XDot D o hβ) (q : Icc (-3 : ℝ) 3 × S1) :
    winMap hβ x₀ y₀ z q = winFun β (xCut hβ x₀ y₀ z) q.1 q.2 := map_winPt hβ x₀ y₀ z q

lemma winMap_oplus {v : (xSc o) 0} (hv : v ∈ xDom o) (q : Icc (-3 : ℝ) 3 × S1) :
    winMap hβ x₀ y₀ (oplus hβ x₀ y₀ v) q = winFun β v q.1 q.2 := by
  have e1 : GluePar.coord x₀ y₀ (XDot.par hβ (oplus hβ x₀ y₀ v)) = v.1 := coord_param x₀ y₀ hv
  have e2 : expProfile (XDot.par hβ (oplus hβ x₀ y₀ v)).abs = glLength v.1 := by rw [← glLength_coord x₀ y₀, e1]
  have h : (winPt (XDot.abs_ne hβ (oplus hβ x₀ y₀ v)) q).1.1 ≤ glLength v.1 := by rw [← e2]; exact winPt_le _ q
  rw [winMap_apply, map_oplus_zPt hβ x₀ y₀ hv rfl _ _ h]
  exact glueVal_winPt hv q (by rw [← e2]; rfl) rfl h

/-- **Change of the decorations** (blueprint 9.2): `μ(s, t)` becomes `μ(s, t - τ)` for `x̂₁ = τ ∗ x̂₀`. -/
lemma winMap_change (z : XDot D o hβ) (q : Icc (-3 : ℝ) 3 × S1) :
    winMap hβ x₁ y₁ z q = winMap hβ x₀ y₀ z (q.1, q.2 - (x₁ -ᵥ x₀)) :=
  congrArg (XDot.map hβ z) (zPt_change x₀ x₁ y₀ y₁ (XDot.abs_ne hβ z) _ _)

/-- The middle part depends continuously on `(a, w)`, in the sup-norm. -/
theorem continuous_winMap : Continuous (winMap (D := D) (o := o) hβ x₀ y₀) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : (uncurry fun (z : XDot D o hβ) (q : Icc (-3 : ℝ) 3 × S1) => winMap hβ x₀ y₀ z q) =
      fun q => winFun β (xCut hβ x₀ y₀ q.1) q.2.1 q.2.2 := funext fun q => winMap_xCut hβ x₀ y₀ q.1 q.2
  change Continuous (uncurry fun (z : XDot D o hβ) (q : Icc (-3 : ℝ) 3 × S1) => winMap hβ x₀ y₀ z q)
  rw [h]
  have h1 : Continuous (xCut (D := D) (o := o) hβ x₀ y₀) := continuousOn_univ.1 (isScSmoothMap_xCut hβ x₀ y₀).continuousOn
  exact (continuousOn_winFun hβ).comp_continuous
    (f := fun q : XDot D o hβ × (Icc (-3 : ℝ) 3 × S1) => (xCut hβ x₀ y₀ q.1, ((q.2.1 : ℝ), q.2.2)))
    ((h1.comp continuous_fst).prodMk (by fun_prop)) fun q => ⟨xCut_mem hβ x₀ y₀ q.1, mem_univ _⟩

/-- **The middle part of `⊕̄(r, q + h)`**: `q^x + ⊕_a(h)`, with `R`, `ϑ` given by the gluing parameter `a = a(r, q)`. -/
theorem winMap_gluedPt {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {r : Ico (0 : ℝ) 1} {p : (zdSc o) 0}
    (h : (r, zdLift hγ₀ x₀ y₀ p) ∈ vPos D o) (q : Icc (-3 : ℝ) 3 × S1) :
    winMap hβ x₀ y₀ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p)) q =
      orbQ o γ₀ p.1.1 (p.1.2.2.1 : S1) (glLength (parGl o.T ((r : ℝ), p.1)) / 2 + q.1) q.2 +
        winFun β ((parGl o.T ((r : ℝ), p.1), p.2) : (xSc o) 0) q.1 q.2 := by
  have e1 : GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ p)) = parGl o.T ((r : ℝ), p.1) := coord_aBar_zdLift hγ₀ x₀ y₀ h.1
  have hα : parGl o.T ((r : ℝ), p.1) ≠ 0 ∧ ‖parGl o.T ((r : ℝ), p.1)‖ < 1 / 4 := by
    rw [← e1]; exact coord_mem x₀ y₀ (abs_aBar_ne h)
  have e2 : (parQ o.T ((r : ℝ), p.1)).1 = glLength (parGl o.T ((r : ℝ), p.1)) := by
    rw [← expProfile_aBar_zdLift hγ₀ x₀ y₀ h, ← e1, glLength_coord]
  have e3 : (glTwist (parGl o.T ((r : ℝ), p.1)) : S1) = (p.1.2.2.2 : S1) := by
    rw [← e1]; exact coe_glTwist_aBar hγ₀ x₀ y₀ h
  have e4 : parQ o.T ((r : ℝ), p.1) = (glLength (parGl o.T ((r : ℝ), p.1)), p.1.1, p.1.2.2.1, p.1.2.2.2) :=
    Prod.ext e2 rfl
  rw [gluedPt_zdLift hβ hγ₀ x₀ y₀ h, winMap_oplus hβ x₀ y₀ hα, winFun_add, e4, winFun_cutQ hβ hγ₀ hα e3 q.1.2]

end Window

/-! ## 3. The set `W` -/

section W

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀))

variable (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec)

/-- The component `w̄` in `ℝᴺ` of the middle part. -/
def winLoop (z : XDot D o hβ) : C(Icc (-3 : ℝ) 3 × S1, RN N) := ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ (winMap hβ x₀ y₀ z)

lemma winLoop_apply (z : XDot D o hβ) (q : Icc (-3 : ℝ) 3 × S1) : winLoop hβ x₀ y₀ z q = (winMap hβ x₀ y₀ z q).2 := rfl

lemma continuous_winLoop : Continuous (winLoop (D := D) (o := o) hβ x₀ y₀) :=
  (ContinuousMap.continuous_postcomp _).comp (continuous_winMap hβ x₀ y₀)

/-- The condition `w̄(M_a³) ⊂ U`, `deg(Φ ∘ w̄(s, ·)) = k` does not depend on the decorations. -/
lemma winLoop_mem_change {z : XDot D o hβ} (h : winLoop hβ x₀ y₀ z ∈ windowLoops (Icc (-3 : ℝ) 3) A.toFun A.domain o.k) :
    winLoop hβ x₁ y₁ z ∈ windowLoops (Icc (-3 : ℝ) 3) A.toFun A.domain o.k := by
  have e : ∀ q, winLoop hβ x₁ y₁ z q = winLoop hβ x₀ y₀ z (q.1, q.2 - (x₁ -ᵥ x₀)) := fun q =>
    congrArg Prod.snd (winMap_change hβ x₀ x₁ y₀ y₁ z q)
  refine ⟨fun q => by rw [e]; exact h.1 _, fun s => ?_⟩
  have h1 := (h.2 s).rotate (x₁ -ᵥ x₀)
  simp only [e]
  exact h1

/-- **The set `W ⊂ Y`** (Notes II, Definition 3.40): all points `(0, u)`, and the points `(r, (a, w))` for which `w̄` maps the middle
part `M_a³` into `U`, and the loops `Φ ∘ w̄(s, ·)`, `|s - R/2| ≤ 3`, have degree `k`. -/
def wSet : Set (YD D o hβ) := {y | ∀ z : XD D o hβ, y = YD.glued hβ z → ∀ (x : D.X.Dec) (y : D.Y.Dec),
  winLoop hβ x y z.2 ∈ windowLoops (Icc (-3 : ℝ) 3) A.toFun A.domain o.k}

/-- **`W` contains `∂Z`.** -/
theorem node_mem_wSet (u : ZD D o) : YD.node hβ u ∈ wSet hβ hγ₀ A := fun _ h => absurd h (YD.node_ne_glued hβ _ _)

theorem mem_wSet_glued_iff (z : XD D o hβ) : YD.glued hβ z ∈ wSet hβ hγ₀ A ↔
    winLoop hβ x₀ y₀ z.2 ∈ windowLoops (Icc (-3 : ℝ) 3) A.toFun A.domain o.k := by
  refine ⟨fun h => h z rfl x₀ y₀, fun h z' h' x y => ?_⟩
  obtain rfl := YD.glued_injective hβ h'
  exact winLoop_mem_change hβ hγ₀ A x₀ x y₀ y h

/-- **The set `𝒰 = V ∩ ⊕̄⁻¹(W)`** (Notes II, (3.15)). -/
def uSet : Set (Ico (0 : ℝ) 1 × ZD D o) := vSet D o ∩ glueBar hβ ⁻¹' wSet hβ hγ₀ A

lemma uSet_subset : uSet hβ hγ₀ A ⊆ vSet D o := inter_subset_left

/-- `𝒰` contains all points with `r = 0`. -/
theorem zero_mem_uSet {r : Ico (0 : ℝ) 1} (hr : (r : ℝ) = 0) (u : ZD D o) : (r, u) ∈ uSet hβ hγ₀ A :=
  ⟨zero_mem_vSet hr u, by
    change glueBar hβ (r, u) ∈ wSet hβ hγ₀ A
    rw [glueBar_node hβ hr]; exact node_mem_wSet hβ hγ₀ A u⟩

lemma mem_uSet_iff_of_pos {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vPos D o) : q ∈ uSet hβ hγ₀ A ↔
    winLoop hβ x₀ y₀ (gluedPt hβ q) ∈ windowLoops (Icc (-3 : ℝ) 3) A.toFun A.domain o.k := by
  have h : q ∈ uSet hβ hγ₀ A ↔ glueBar hβ q ∈ wSet hβ hγ₀ A := ⟨fun h => h.2, fun h => ⟨hq.1, h⟩⟩
  rw [h, glueBar_glued hβ hq.2]
  exact mem_wSet_glued_iff hβ hγ₀ A x₀ y₀ _

/-- **Small middle parts lie in `W`**: if `⊕_a(h)` is small on `M_a³` then `⊕̄(r, q + h) ∈ W`. -/
theorem exists_small_mem_uSet : ∃ ε > 0, ∀ (r : Ico (0 : ℝ) 1) (p : (zdSc o) 0), (r, zdLift hγ₀ x₀ y₀ p) ∈ vPos D o →
    (∀ s ∈ Icc (-3 : ℝ) 3, ∀ t, ‖winFun β ((parGl o.T ((r : ℝ), p.1), p.2) : (xSc o) 0) s t‖ < ε) →
      (r, zdLift hγ₀ x₀ y₀ p) ∈ uSet hβ hγ₀ A := by
  obtain ⟨ε, hε, h1⟩ := A.exists_coveredLoop_add_mem
  refine ⟨ε, hε, fun r p hp h2 => (mem_uSet_iff_of_pos hβ hγ₀ A x₀ y₀ hp).2 ?_⟩
  have key : ∀ s : Icc (-3 : ℝ) 3, (winLoop hβ x₀ y₀ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p))).comp
      (⟨fun t => (s, t), by fun_prop⟩ : C(S1, Icc (-3 : ℝ) 3 × S1)) ∈ degreeLoops A.toFun A.domain o.k := fun s => by
    set w := (winLoop hβ x₀ y₀ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ p))).comp
      (⟨fun t => (s, t), by fun_prop⟩ : C(S1, Icc (-3 : ℝ) 3 × S1))
    have e : w = coveredLoop (orbitLoop hγ₀) o.k (p.1.2.2.1 : S1) + (w - coveredLoop (orbitLoop hγ₀) o.k (p.1.2.2.1 : S1)) := by
      abel
    rw [e]
    refine (h1 o.k _ _ fun t => ?_).2
    have e2 : (w - coveredLoop (orbitLoop hγ₀) o.k (p.1.2.2.1 : S1)) t =
        (winFun β ((parGl o.T ((r : ℝ), p.1), p.2) : (xSc o) 0) s t).2 := by
      have e3 := congrArg Prod.snd (winMap_gluedPt hβ x₀ y₀ hγ₀ hp (s, t))
      change w t - γ₀ ((o.k : ℤ) • t + (p.1.2.2.1 : S1)) = _
      refine (congrArg (· - _) e3).trans ?_
      change γ₀ (o.k • t + (p.1.2.2.1 : S1)) + _ - _ = _
      rw [natCast_zsmul, add_sub_cancel_left]
    rw [e2]
    exact (norm_snd_le _).trans_lt (h2 s s.2 t)
  exact ⟨fun q => (key q.1).1 q.2, fun s => (key s).2⟩

/-- **Lemma 3.41: `𝒰` is open** in `[0,1) × Z_D`. -/
theorem isOpen_uSet : IsOpen (uSet (D := D) hβ hγ₀ A) := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ => ?_
  rcases q₀.1.2.1.eq_or_lt with h0 | h0
  · obtain ⟨W, κ, hu, hκ, hl⟩ := exists_zdLift_section hγ₀ x₀ y₀ q₀.2
    obtain ⟨ε, hε, h1⟩ := exists_small_mem_uSet hβ hγ₀ A x₀ y₀
    obtain ⟨ρ, hρ, h2⟩ := exists_small_winFun (o := o) hβ (κ q₀.2).2 hε
    have hW : ∀ᶠ q : Ico (0 : ℝ) 1 × ZD D o in 𝓝 q₀, q.2 ∈ W := continuous_snd.continuousAt (hκ.isOpen.mem_nhds hu)
    have c1 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => κ q.2) q₀ :=
      ContinuousAt.comp (f := Prod.snd) (hκ.continuousOn.continuousAt (hκ.isOpen.mem_nhds hu)) continuousAt_snd
    have c2 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => (κ q.2).2) q₀ := continuous_snd.continuousAt.comp c1
    have c3 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => (((q.1 : ℝ), (κ q.2).1) : ℝ × W4)) q₀ :=
      (continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk (continuous_fst.continuousAt.comp c1)
    have hp : (((q₀.1 : ℝ), (κ q₀.2).1) : ℝ × W4) ∈ parOpen o.T :=
      mem_parOpen hγ₀ x₀ y₀ (r := q₀.1) (p := κ q₀.2) (by rw [hl _ hu]; exact hq₀.1)
    have c4 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => ‖parGl o.T ((q.1 : ℝ), (κ q.2).1)‖) q₀ :=
      (((contDiffOn_parGl o.T).continuousOn.continuousAt ((isOpen_parOpen o.T).mem_nhds hp)).comp
        (f := fun q : Ico (0 : ℝ) 1 × ZD D o => (((q.1 : ℝ), (κ q.2).1) : ℝ × W4)) c3).norm
    have e0 : ‖parGl o.T ((q₀.1 : ℝ), (κ q₀.2).1)‖ < ρ := by
      rw [parGl, (orbitGluing_eq_zero_iff hp.1 _).2 h0.symm, norm_zero]; exact hρ
    filter_upwards [hW, c2.eventually h2, c4.eventually (gt_mem_nhds e0), isOpen_vSet.mem_nhds hq₀.1] with q a1 a2 a3 a4
    rcases q.1.2.1.eq_or_lt with h | h
    · exact zero_mem_uSet hβ hγ₀ A h.symm q.2
    · have a5 : (q.1, zdLift hγ₀ x₀ y₀ (κ q.2)) ∈ vPos D o := by rw [hl _ a1]; exact ⟨a4, h⟩
      have a6 := h1 q.1 (κ q.2) a5 (a2 _ (parGl_mem ⟨mem_parOpen hγ₀ x₀ y₀ a5.1, h⟩).1 a3)
      rwa [hl _ a1] at a6
  · have h1 : q₀ ∈ vPos D o := ⟨hq₀.1, h0⟩
    have c : ContinuousAt (fun q => winLoop hβ x₀ y₀ (gluedPt hβ q)) q₀ :=
      ((continuous_winLoop hβ x₀ y₀).comp_continuousOn (isScSmoothOn_gluedPt hβ).continuousOn).continuousAt
        (isOpen_vPos.mem_nhds h1)
    have hO := isOpen_windowLoops (K := Icc (-3 : ℝ) 3) A.isOpen_domain A.continuousOn o.k
    filter_upwards [isOpen_vPos.mem_nhds h1, c (hO.mem_nhds ((mem_uSet_iff_of_pos hβ hγ₀ A x₀ y₀ h1).1 hq₀))] with q a1 a2
    exact (mem_uSet_iff_of_pos hβ hγ₀ A x₀ y₀ a1).2 a2

/-- **`W` is open in `Y`** for the quotient topology of `⊕̄` (Notes II, Lemma 3.41). -/
theorem isOpen_wSet : IsOpen (wSet (D := D) hβ hγ₀ A) := by
  refine (isOpen_yd_iff hβ).2 ?_
  have e : (fun p : vSet D o => glueBar hβ p.1) ⁻¹' wSet hβ hγ₀ A = Subtype.val ⁻¹' uSet hβ hγ₀ A :=
    Set.ext fun p => ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩
  rw [e]
  exact (isOpen_uSet hβ hγ₀ A).preimage continuous_subtype_val

/-- **`Y = W ∪ X`.** -/
theorem wSet_union_range : wSet hβ hγ₀ A ∪ range (YD.glued (D := D) (o := o) hβ) = univ :=
  eq_univ_of_forall fun y => by
    induction y using YD.ind with
    | h0 u => exact Or.inl (node_mem_wSet hβ hγ₀ A u)
    | h1 z => exact Or.inr ⟨z, rfl⟩

end W

end SFT
