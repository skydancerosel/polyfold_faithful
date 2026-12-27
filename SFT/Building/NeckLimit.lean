import SFT.Building.NeckCoord
import SFT.Building.NeckCorrection

/-!
# Coordinates on the necks of a converging sequence of surfaces

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.4 and 4.5: the condition CRS2, stated there for the complex structures, is expressed here by holomorphic coordinates.

Let `f_n` be embeddings of the punctured disc `{0 < |z| < 16}` into the surfaces `Z_n`, such that the structures `f_n^* j_n` converge to `i` in `C^∞` on compact subsets.

* `SidesSeq Z f`: one or several such sequences, with disjoint images without special points.
* `SidesSeq.exists_rawSides`: for large `n` they are holomorphic after a small change of the variable.
* **`exists_curve_charts`**: if `f_{0,n}` and `f_{1,n}` converge at the puncture to the same closed curve of `Z_n`, there are holomorphic charts with `V_0⁻¹(z) = V_1⁻¹(c_n / z)`, `c_n → 0`, in which `f_{0,n}`, `f_{1,n}` converge to the identity.
* **`exists_point_charts`**: if `f_n` converges at the puncture to a point `y_n` of `Z_n`, there are holomorphic charts `V_n` with `V_n(y_n) = 0` in which `f_n` converges to the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.General.NeckSystem

noncomputable section

namespace SFT

/-! ## 1. A sequence of conditions -/

/-- If `P j n` holds for each `j` and large `n`, then `P (j_n) n` holds for large `n` and some sequence `j_n → ∞`. -/
theorem exists_slow_seq {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P j n) : ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, P (j n) n := by
  classical
  choose M hM using fun j => eventually_atTop.1 (h j)
  refine ⟨fun n => Nat.findGreatest (fun j => M j ≤ n) n, tendsto_atTop.2 fun J => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max J (M J))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (M 0)] with n hn
    exact hM _ _ (Nat.findGreatest_spec (P := fun j => M j ≤ n) (Nat.zero_le n) hn)

/-! ## 2. The data -/

variable {m N : ℕ} {Z : ℕ → NodalSurface m}

/-- **Embeddings `f_{e,n}` of `{0 < |z| < 16}` into `Z_n`** for large `n`, with disjoint images without special points, such that the structures `A_n = f_{e,n}^* j_n` converge to `i` in `C^∞` near every point. -/
structure SidesSeq (Z : ℕ → NodalSurface m) (f : Fin N → ∀ n, ℂ → (Z n).S) : Prop where
  smooth : ∀ᶠ n in atTop, ∀ e z, 0 < ‖z‖ → ‖z‖ < 16 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (f e n) z
  dinj : ∀ᶠ n in atTop, ∀ e z, 0 < ‖z‖ → ‖z‖ < 16 → Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (f e n) z)
  inj : ∀ᶠ n in atTop, ∀ e e' z z', 0 < ‖z‖ → ‖z‖ < 16 → 0 < ‖z'‖ → ‖z'‖ < 16 → f e n z = f e' n z' → e = e' ∧ z = z'
  nodal : ∀ᶠ n in atTop, ∀ e z, 0 < ‖z‖ → ‖z‖ < 16 → f e n z ∉ nodalPts (Z n)
  marked : ∀ᶠ n in atTop, ∀ e z i, 0 < ‖z‖ → ‖z‖ < 16 → (Z n).marked i ≠ f e n z
  str : ∀ e z₀, 0 < ‖z₀‖ → ‖z₀‖ < 16 → ∃ A : ℕ → ℂ → ℂ →L[ℝ] ℂ,
    (∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 z₀, ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (f e p.1) p.2 : ℂ →L[ℝ] E2) (A p.1 p.2 w) = (Z p.1).j.J (f e p.1 p.2) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (f e p.1) p.2 : ℂ →L[ℝ] E2) w)) ∧
    PointJetConv ⊤ atTop A (fun _ => mulIC) z₀

/-- The structure of the surface in the coordinates of an injective linear map. -/
theorem exists_pullStr (L : ℂ →L[ℝ] E2) (hL : Injective L) (J : E2 →L[ℝ] E2) (hJ : ∀ v, J (J v) = -v) : ∃ B : ℂ →L[ℝ] ℂ, (∀ v, L (B v) = J (L v)) ∧ ∀ v, B (B v) = -v := by
  let T := LinearEquiv.ofInjectiveOfFinrankEq (L : ℂ →ₗ[ℝ] E2) hL (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])
  have hT : ∀ v, L (T.symm v) = v := fun v => T.apply_symm_apply v
  let B : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ((T.symm : E2 →ₗ[ℝ] ℂ) ∘ₗ ((J.comp L : ℂ →L[ℝ] E2) : ℂ →ₗ[ℝ] E2))
  have hB : ∀ v, L (B v) = J (L v) := fun v => hT _
  exact ⟨B, hB, fun v => hL (by rw [hB, hB, hJ, map_neg])⟩

namespace SidesSeq

variable {f : Fin N → ∀ n, ℂ → (Z n).S} (h : SidesSeq Z f)

include h in
/-- The structures on the whole punctured disc. -/
theorem exists_str (e : Fin N) : ∃ K : ℕ → ℂ → ℂ →L[ℝ] ℂ, (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 16 → PointJetConv ⊤ atTop K (fun _ => nodeBel_Jc) z) ∧ (∀ n z v, K n z (K n z v) = -v) ∧
    ∀ᶠ n in atTop, ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 16 → ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (f e n) z : ℂ →L[ℝ] E2) (K n z v) = (Z n).j.J (f e n z) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (f e n) z : ℂ →L[ℝ] E2) v) := by
  classical
  let D : ∀ n, ℂ → ℂ →L[ℝ] E2 := fun n z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (f e n) z
  let G : ℕ → ℂ → (ℂ →L[ℝ] ℂ) → Prop := fun n z B => (∀ v, D n z (B v) = (Z n).j.J (f e n z) (D n z v)) ∧ ∀ v, B (B v) = -v
  let K : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n z => if h : ∃ B, G n z B then h.choose else nodeBel_Jc
  have hJ : ∀ n x v, (Z n).j.J x ((Z n).j.J x v) = -v := fun n x v => congrArg (fun T : E2 →L[ℝ] E2 => T v) ((Z n).j.sq x)
  have hK : ∀ n z, Injective (D n z) → G n z (K n z) := fun n z hi => by
    have h1 : ∃ B, G n z B := exists_pullStr (D n z) hi ((Z n).j.J (f e n z)) (hJ n _)
    have h2 : K n z = h1.choose := dif_pos h1
    rw [h2]; exact h1.choose_spec
  refine ⟨K, fun z hz hz' => ?_, fun n z v => ?_, ?_⟩
  · obtain ⟨A, h1, h2⟩ := h.str e z hz hz'
    refine (h2.congr (f' := K) (g' := fun _ => nodeBel_Jc) ?_ (Eventually.of_forall fun _ => ContinuousLinearMap.ext fun v => rfl))
    have h3 : ∀ᶠ w : ℂ in 𝓝 z, 0 < ‖w‖ ∧ ‖w‖ < 16 := ((continuous_norm.tendsto z).eventually_const_lt hz).and ((continuous_norm.tendsto z).eventually_lt_const hz')
    filter_upwards [h1, tendsto_fst.eventually h.dinj, tendsto_snd.eventually h3] with p a1 a2 a3
    have a4 : Injective (D p.1 p.2) := a2 e p.2 a3.1 a3.2
    exact ContinuousLinearMap.ext fun v => a4 (((hK p.1 p.2 a4).1 v).trans (a1 v).symm)
  · by_cases h1 : ∃ B, G n z B
    · have h2 : K n z = h1.choose := dif_pos h1
      rw [h2]; exact h1.choose_spec.2 v
    · have h2 : K n z = nodeBel_Jc := dif_neg h1
      rw [h2, nodeBel_Jc_apply, nodeBel_Jc_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  · filter_upwards [h.dinj] with n hn z hz hz' v
    exact (hK n z (hn e z hz hz')).1 v

include h in
/-- **For large `n` the maps are holomorphic after a small change of the variable.** -/
theorem exists_rawSides {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) : ∀ᶠ n in atTop, ∃ g : Fin N → ℂ ≃ₜ ℂ, RawSides (Z n) (fun e => f e n) g η := by
  have key : ∀ e, ∃ g : ℕ → ℂ ≃ₜ ℂ, ∀ᶠ n in atTop, (∀ z, ‖g n z - z‖ ≤ η / 4) ∧ ∀ ζ : ℂ, η < ‖ζ‖ → ‖ζ‖ < 31 / 2 → HolInto (Z n) (fun ζ => f e n ((g n).symm ζ)) ζ := fun e => by
    obtain ⟨K, k1, k2, k3⟩ := h.exists_str e
    obtain ⟨g, g1, β, g2, g3⟩ := exists_correction (l := atTop) (r₀ := 16) (a := η / 2) (b := 63 / 4) k1 (fun n z _ _ => k2 n z) (by linarith) (by linarith) (by norm_num)
    refine ⟨g, ?_⟩
    filter_upwards [g1, g3, g2.eventually_le_const (show (0 : ℝ) < η / 4 by linarith), h.smooth, k3] with n a1 a2 a3 a4 a5
    have b0 : ∀ z, ‖g n z - z‖ ≤ η / 4 := fun z => (a2 z).trans a3
    refine ⟨b0, fun ζ hζ hζ' => ?_⟩
    have hO : IsOpen {z : ℂ | η / 2 < ‖z‖ ∧ ‖z‖ < 63 / 4} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    refine holInto_comp_symm (K := K n) hO (fun z hz => (a4 e z (by linarith [hz.1]) (by linarith [hz.2])).mdifferentiableAt (by simp)) (fun z hz v => a5 z (by linarith [hz.1]) (by linarith [hz.2]) v) a1.1 a1.2.1 (fun z hz => a1.2.2 z hz.1 hz.2) ?_
    have b1 := b0 ((g n).symm ζ)
    rw [(g n).apply_symm_apply] at b1
    have b2 := norm_sub_norm_le ζ ((g n).symm ζ)
    have b3 := norm_sub_norm_le ((g n).symm ζ) ζ
    rw [norm_sub_rev] at b3
    exact ⟨by linarith, by linarith⟩
  choose g hg using key
  filter_upwards [eventually_all.2 hg, h.smooth, h.inj, h.nodal, h.marked] with n a1 a2 a3 a4 a5
  have hr : ∀ e ζ, η < ‖ζ‖ → ‖ζ‖ < 31 / 2 → 0 < ‖(g e n).symm ζ‖ ∧ ‖(g e n).symm ζ‖ < 16 := fun e ζ hζ hζ' => by
    have b1 := (a1 e).1 ((g e n).symm ζ)
    rw [(g e n).apply_symm_apply] at b1
    have b2 := norm_sub_norm_le ζ ((g e n).symm ζ)
    have b3 := norm_sub_norm_le ((g e n).symm ζ) ζ
    rw [norm_sub_rev] at b3
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun e => g e n, ⟨⟨hη, hη2, fun e ζ hζ hζ' => (a1 e).2 ζ hζ hζ', fun e e' ζ ζ' h1 h2 h3 h4 h5 => ?_, fun e ζ hζ hζ' => ?_, fun e ζ i hζ hζ' => ?_⟩, fun e z hz hz' => (a2 e z hz hz').continuousAt, a3, fun e z => (a1 e).1 z⟩⟩
  · obtain ⟨rfl, h6⟩ := a3 e e' _ _ (hr e ζ h1 h2).1 (hr e ζ h1 h2).2 (hr e' ζ' h3 h4).1 (hr e' ζ' h3 h4).2 h5
    exact ⟨rfl, (g e n).symm.injective h6⟩
  · exact a4 e _ (hr e ζ hζ hζ').1 (hr e ζ hζ hζ').2
  · exact a5 e _ i (hr e ζ hζ hζ').1 (hr e ζ hζ hζ').2

end SidesSeq

/-! ## 3. The main theorems -/

/-- The sequence of the parameters. -/
def etaSeq (j : ℕ) : ℝ := (8 * extC * (j + 1))⁻¹

theorem extC_mul_etaSeq (j : ℕ) : extC * etaSeq j = (8 * ((j : ℝ) + 1))⁻¹ := by
  have := one_le_extC
  rw [etaSeq]; field_simp

theorem etaSeq_pos (j : ℕ) : 0 < etaSeq j := by have := one_le_extC; rw [etaSeq]; positivity

theorem etaSeq_bound (j : ℕ) : 8 * (extC * etaSeq j) ≤ 1 := by
  rw [extC_mul_etaSeq, mul_inv, mul_inv_cancel_left₀ (by norm_num)]
  exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

theorem etaSeq_le (j : ℕ) : etaSeq j ≤ 1 / 2 := by nlinarith [etaSeq_bound j, one_le_extC, etaSeq_pos j]

theorem tendsto_etaSeq : Tendsto (fun j => extC * etaSeq j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => 8 * ((j : ℝ) + 1)) atTop atTop := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  exact h1.inv_tendsto_atTop.congr fun j => (extC_mul_etaSeq j).symm

/-- **Coordinates on the necks.**  Let both sides converge at the puncture to the same closed curve `Γ_n` of `Z_n`.  Then there are `c_n → 0`, `c_n ≠ 0`, and holomorphic charts `V_{0,n}`, `V_{1,n}` onto `{|c_n| / 2 < |z| < 2}` with
`V_{0,n}⁻¹(z) = V_{1,n}⁻¹(c_n / z)`, such that `V_{e,n} ∘ f_{e,n}` and its inverse converge to the identity, uniformly on compact subsets of `{0 < |z| < 2}`. -/
theorem exists_curve_charts {f : Fin 2 → ∀ n, ℂ → (Z n).S} (h : SidesSeq Z f) {Γ : ∀ n, Circle → (Z n).S} {r : ℕ → Circle} (hc : ∀ᶠ n in atTop, Continuous (Γ n) ∧ Injective (Γ n))
    (h0 : ∀ᶠ n in atTop, RayLim (f 0 n) (Γ n)) (h1 : ∀ᶠ n in atTop, RayLim (f 1 n) fun θ => Γ n (r n * θ⁻¹)) (hne : ∀ᶠ n in atTop, ∀ e z θ, 0 < ‖z‖ → ‖z‖ < 16 → f e n z ≠ Γ n θ)
    (hop : ∀ᶠ n in atTop, IsOpen (range (Γ n) ∪ ⋃ e, f e n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1})) :
    ∃ (c : ℕ → ℂ) (V : Fin 2 → ∀ n, OpenPartialHomeomorph (Z n).S ℂ), Tendsto c atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, c n ≠ 0 ∧ (∀ e, P1soHolChart (Z n) (V e n)) ∧ (∀ e, (V e n).target = {z | ‖c n‖ / 2 < ‖z‖ ∧ ‖z‖ < 2}) ∧ (∀ e, (V e n).source ⊆ range (Γ n) ∪ ⋃ e, f e n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6}) ∧
        ∀ z, ‖c n‖ / 2 < ‖z‖ → ‖z‖ < 2 → (V 0 n).symm z = (V 1 n).symm (c n / z)) ∧
      (∀ e κ ε, 0 < κ → 0 < ε → ∀ᶠ n in atTop, ∀ z, κ ≤ ‖z‖ → ‖z‖ ≤ 2 - κ → f e n z ∈ (V e n).source ∧ ‖V e n (f e n z) - z‖ ≤ ε) ∧
      ∀ e κ ε, 0 < κ → 0 < ε → ∀ᶠ n in atTop, ∀ z, κ ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ ε ∧ (V e n).symm z = f e n z' := by
  classical
  let G : ℕ → ∀ n, ℂ → (Fin 2 → OpenPartialHomeomorph (Z n).S ℂ) → Prop := fun j n c V => c ≠ 0 ∧ ‖c‖ ≤ extC * etaSeq j ∧ (∀ e, P1soHolChart (Z n) (V e)) ∧ (∀ e, (V e).target = {z | ‖c‖ / 2 < ‖z‖ ∧ ‖z‖ < 2}) ∧
      (∀ e, (V e).source ⊆ range (Γ n) ∪ ⋃ e, f e n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6}) ∧ (∀ z, ‖c‖ / 2 < ‖z‖ → ‖z‖ < 2 → (V 0).symm z = (V 1).symm (c / z)) ∧
      (∀ e z, 4 * (extC * etaSeq j) ≤ ‖z‖ → ‖z‖ + 2 * (extC * etaSeq j) < 2 → f e n z ∈ (V e).source ∧ ‖V e (f e n z) - z‖ ≤ 2 * (extC * etaSeq j)) ∧
      ∀ e z, 4 * (extC * etaSeq j) ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ 2 * (extC * etaSeq j) ∧ (V e).symm z = f e n z'
  obtain ⟨j, hj, hG⟩ := exists_slow_seq (P := fun j n => ∃ c V, G j n c V) fun j => by
    filter_upwards [h.exists_rawSides (etaSeq_pos j) (etaSeq_le j), hc, h0, h1, hne, hop] with n ⟨g, a0⟩ a1 a2 a3 a4 a5
    exact a0.curve_coords (etaSeq_bound j) a1.1 a1.2 a2 a3 a4 a5
  have hN : ∀ n, Nonempty (OpenPartialHomeomorph (Z n).S ℂ) := fun n => ⟨(exists_holChart (Z n) (Z n).j (Γ n 1)).choose⟩
  let c : ℕ → ℂ := fun n => if h : ∃ c V, G (j n) n c V then h.choose else 0
  let V : Fin 2 → ∀ n, OpenPartialHomeomorph (Z n).S ℂ := fun e n => if h : ∃ c V, G (j n) n c V then h.choose_spec.choose e else (hN n).some
  have hV : ∀ᶠ n in atTop, G (j n) n (c n) fun e => V e n := by
    filter_upwards [hG] with n hn
    have e1 : c n = hn.choose := dif_pos hn
    have e2 : (fun e => V e n) = hn.choose_spec.choose := funext fun e => dif_pos hn
    rw [e1, e2]; exact hn.choose_spec.choose_spec
  have hη := tendsto_etaSeq.comp hj
  have hsm : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in atTop, 4 * (extC * etaSeq (j n)) < κ := fun κ hκ => by
    filter_upwards [hη.eventually_lt_const (show 0 < κ / 4 by linarith)] with n hn
    have hn : extC * etaSeq (j n) < κ / 4 := hn
    linarith
  have hp : ∀ i, 0 < extC * etaSeq i := fun i => mul_pos (by linarith [one_le_extC]) (etaSeq_pos i)
  refine ⟨c, V, ?_, ?_, fun e κ ε hκ hε => ?_, fun e κ ε hκ hε => ?_⟩
  · exact squeeze_zero_norm' (hV.mono fun n hn => hn.2.1) hη
  · filter_upwards [hV] with n hn using ⟨hn.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1⟩
  · filter_upwards [hV, hsm κ hκ, hsm ε hε] with n hn a1 a2 z hz hz'
    have a3 := hp (j n)
    obtain ⟨b1, b2⟩ := hn.2.2.2.2.2.2.1 e z (by linarith) (by linarith)
    exact ⟨b1, by linarith⟩
  · filter_upwards [hV, hsm κ hκ, hsm ε hε] with n hn a1 a2 z hz hz'
    have a3 := hp (j n)
    obtain ⟨z', b1, b2⟩ := hn.2.2.2.2.2.2.2 e z (by linarith) hz'
    exact ⟨z', by linarith, b2⟩

/-- **Coordinates at a point.**  Let `f_n` converge at the puncture to a point `y_n` of `Z_n`.  Then there are holomorphic charts `V_n` onto `{|z| < 2}` with `V_n(y_n) = 0`, such that `V_n ∘ f_n` and its inverse converge to the identity,
uniformly on compact subsets of `{0 < |z| < 2}`. -/
theorem exists_point_charts {f : ∀ n, ℂ → (Z n).S} (h : SidesSeq (N := 1) Z fun _ => f) {y : ∀ n, (Z n).S} (h0 : ∀ᶠ n in atTop, Tendsto (f n) (𝓝[≠] 0) (𝓝 (y n))) (hne : ∀ᶠ n in atTop, ∀ z, 0 < ‖z‖ → ‖z‖ < 16 → f n z ≠ y n)
    (hop : ∀ᶠ n in atTop, IsOpen (insert (y n) (f n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1}))) :
    ∃ V : ∀ n, OpenPartialHomeomorph (Z n).S ℂ,
      (∀ᶠ n in atTop, P1soHolChart (Z n) (V n) ∧ (V n).target = {z | ‖z‖ < 2} ∧ y n ∈ (V n).source ∧ V n (y n) = 0 ∧ (V n).source ⊆ insert (y n) (f n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6})) ∧
      (∀ κ ε, 0 < κ → 0 < ε → ∀ᶠ n in atTop, ∀ z, κ ≤ ‖z‖ → ‖z‖ ≤ 2 - κ → f n z ∈ (V n).source ∧ ‖V n (f n z) - z‖ ≤ ε) ∧
      ∀ κ ε, 0 < κ → 0 < ε → ∀ᶠ n in atTop, ∀ z, κ ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ ε ∧ (V n).symm z = f n z' := by
  classical
  let G : ℕ → ∀ n, OpenPartialHomeomorph (Z n).S ℂ → Prop := fun j n V => P1soHolChart (Z n) V ∧ V.target = {z | ‖z‖ < 2} ∧ y n ∈ V.source ∧ V (y n) = 0 ∧ V.source ⊆ insert (y n) (f n '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6}) ∧
      (∀ z, 4 * (extC * etaSeq j) ≤ ‖z‖ → ‖z‖ + 2 * (extC * etaSeq j) < 2 → f n z ∈ V.source ∧ ‖V (f n z) - z‖ ≤ 2 * (extC * etaSeq j)) ∧
      ∀ z, 4 * (extC * etaSeq j) ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ 2 * (extC * etaSeq j) ∧ V.symm z = f n z'
  obtain ⟨j, hj, hG⟩ := exists_slow_seq (P := fun j n => ∃ V, G j n V) fun j => by
    filter_upwards [h.exists_rawSides (etaSeq_pos j) (etaSeq_le j), h0, hne, hop] with n ⟨g, a0⟩ a1 a2 a3
    exact a0.node_coords (etaSeq_bound j) a1 a2 a3
  have hN : ∀ n, Nonempty (OpenPartialHomeomorph (Z n).S ℂ) := fun n => ⟨(exists_holChart (Z n) (Z n).j (y n)).choose⟩
  let V : ∀ n, OpenPartialHomeomorph (Z n).S ℂ := fun n => if h : ∃ V, G (j n) n V then h.choose else (hN n).some
  have hV : ∀ᶠ n in atTop, G (j n) n (V n) := by
    filter_upwards [hG] with n hn
    have e1 : V n = hn.choose := dif_pos hn
    rw [e1]; exact hn.choose_spec
  have hη := tendsto_etaSeq.comp hj
  have hsm : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in atTop, 4 * (extC * etaSeq (j n)) < κ := fun κ hκ => by
    filter_upwards [hη.eventually_lt_const (show 0 < κ / 4 by linarith)] with n hn
    have hn : extC * etaSeq (j n) < κ / 4 := hn
    linarith
  have hp : ∀ i, 0 < extC * etaSeq i := fun i => mul_pos (by linarith [one_le_extC]) (etaSeq_pos i)
  refine ⟨V, ?_, fun κ ε hκ hε => ?_, fun κ ε hκ hε => ?_⟩
  · filter_upwards [hV] with n hn using ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩
  · filter_upwards [hV, hsm κ hκ, hsm ε hε] with n hn a1 a2 z hz hz'
    have a3 := hp (j n)
    obtain ⟨b1, b2⟩ := hn.2.2.2.2.2.1 z (by linarith) (by linarith)
    exact ⟨b1, by linarith⟩
  · filter_upwards [hV, hsm κ hκ, hsm ε hε] with n hn a1 a2 z hz hz'
    have a3 := hp (j n)
    obtain ⟨z', b1, b2⟩ := hn.2.2.2.2.2.2 z (by linarith) hz'
    exact ⟨z', by linarith, b2⟩

end SFT
