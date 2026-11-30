import GWMemoir.GwIsoTorusHolo

/-!
# The glued maps `⊕_a η` on the torus `S_a` at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued map
`⊕_a(h⁺, h⁻)` of p. 45), §3.1 (the glued maps `⊕_a η` of a section along the nodal map, p. 66)
and Definition 3.11 (p. 68), at the nodal pair `{e₂, -e₂}` of `sphereNode`, for
`0 < |a| < 1/2`, on the glued surface `S_a` of `GWMemoir.GwIsoTorusSurf`.

For a map `η : S² → E` (the section along the constant map `u ≡ 0` into `Q = E`), the positive
polar reading at `x = e₂` and the negative polar reading at `y = -e₂` are
`h⁺(s, t) = η(χ⁻¹(e^{-2π(s + 1 + it)}))` and `h⁻(s', t') = η(σ⁻¹(e^{2π(s' - 1 + it')}))`
(`gwIsoG_hp`, `gwIsoG_hm`), in the neck charts `χ` at `e₂` and `σ = χ ∘ R` at `-e₂` of the
plumbing of `S_a`.

* **`gwIsoG_u`**: `⊕_a η : S_a → E` is `η` on the core `S² \ (D_x ∪ D_y)` and the memoir's
  `⊕_a(h⁺, h⁻) = β_a h⁺ + (1 - β_a) h⁻(· - R, · - ϑ)` (`Neck.glue`) on the neck `Z_a`;
  `gwIsoG_u_cyl` writes it out.
* `gwIsoG_Gl`: the same map read on `ℂ` through `ζ = s + 1 + it`, namely
  `β(Re ζ - 1 - R/2) η(χ⁻¹(e^{-2πζ})) + (1 - β(Re ζ - 1 - R/2)) η(σ⁻¹(e^{-2π(λ - ζ)}))`,
  `λ = L + iϑ`.
* **`gwIsoG_lift_eq`**: `⊕_a η ∘ Φ_a⁻¹ ∘ π = gwIsoG_Gl` on the strip `-1 < Re ζ < L`; with the
  periodicity of `π`, **`gwIsoG_lift_eventually`**: near every `ζ₀` the lift of `⊕_a η` to `ℂ`
  is a translate of `gwIsoG_Gl`.
* **`gwIsoG_u_R`**: `⊕_a(η ∘ R) = (⊕_a η) ∘ R_a`, for a cut-off with `β(-s) + β(s) = 1`; this is
  the identity `Ψ(g ∗ (a, v)) = Ψ(a, v) ∘ g_a` of Definition 3.11 for `g = R`, `g ∗ a = a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The neck charts and `R` -/

/-- `R(χ⁻¹(z)) = σ⁻¹(z)`. -/
lemma gwIsoG_R_chi_symm (z : ℂ) : gwIso_R (nodeU_chart.symm z) = sig.symm z := by
  have hp : nodeU_chart.symm z ≠ -pt 2 := nodeSa_chi_symm_ne z
  have hR : gwIso_R (nodeU_chart.symm z) ≠ pt 2 := by
    intro h
    apply hp
    rw [← gwIso_R_R (nodeU_chart.symm z), h, gwIso_R_pt2]
  have hs : sig (gwIso_R (nodeU_chart.symm z)) = z := by
    rw [gwIsoT_sig_R hp, nodeSa_chi_chi_symm]
  have h := sig.left_inv ((mem_sig_source_iff _).2 hR)
  rw [hs] at h
  exact h.symm

/-- `R(σ⁻¹(z)) = χ⁻¹(z)`. -/
lemma gwIsoG_R_sig_symm (z : ℂ) : gwIso_R (sig.symm z) = nodeU_chart.symm z := by
  rw [← gwIsoG_R_chi_symm, gwIso_R_R]

/-- `σ⁻¹(w) = χ⁻¹(1/w)` for `w ≠ 0`. -/
lemma gwIsoG_sig_symm_eq {w : ℂ} (hw : w ≠ 0) : sig.symm w = nodeU_chart.symm w⁻¹ := by
  set y := sig.symm w
  have hy2 : y ≠ pt 2 := (mem_sig_source_iff _).1 (sig.map_target (mem_univ w))
  have hyn : y ≠ -pt 2 := by
    intro h
    apply hw
    rw [← sig.right_inv (mem_univ w)]
    change sig y = 0
    rw [h, nodeSa_sig_neg_pt2]
  have hs : sig y = (nodeU_chart y)⁻¹ := nodeSa_sig_eq_inv hyn hy2
  have hw' : sig y = w := sig.right_inv (mem_univ w)
  rw [hw'] at hs
  rw [hs, inv_inv, nodeSa_chi_symm_chi hyn]

/-- `e^{-2π(s + 1 + it)}` as a complex exponential. -/
lemma gwIsoG_ep_coe (s t : ℝ) :
    nodeU_ep (s, (t : S1)) = Complex.exp (-2 * Real.pi * (⟨s + 1, t⟩ : ℂ)) := by
  rw [nodeU_ep, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp
  · simp

/-! ## 2. The glued map -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The positive polar reading at `e₂`**: `h⁺(s, t) = η(χ⁻¹(e^{-2π(s + 1 + it)}))`, `s ≥ 0`. -/
def gwIsoG_hp (η : S2 → E) : HalfP → E := fun z => η (nodeU_chart.symm (nodeU_ep (z.1.1, z.2)))

/-- **The negative polar reading at `-e₂`**: `h⁻(s', t') = η(σ⁻¹(e^{2π(s' - 1 + it')}))`,
`s' ≤ 0`. -/
def gwIsoG_hm (η : S2 → E) : HalfN → E := fun z => η (sig.symm (nodeU_ep (-z.1.1, -z.2)))

/-- **The glued map `⊕_a η : S_a → E`** at the self-node: `η` on the core, and the memoir's
`⊕_a(h⁺, h⁻)` (`Neck.glue`, p. 45) on the neck `Z_a`. -/
def gwIsoG_u (β : ℝ → ℝ) (a : ℂ) (η : S2 → E) : gwIsoT_Sa a → E :=
  Sum.elim (fun p => η p.1) (glue β (glLength a) (glTwist a) (gwIsoG_hp η, gwIsoG_hm η))

variable {β : ℝ → ℝ} {a : ℂ} {η : S2 → E}

lemma gwIsoG_u_core (p : gwIsoT_Core) : gwIsoG_u β a η (Sum.inl p) = η p.1 := rfl

/-- **The glued map on the neck**: at `[s, t] ∈ Z_a`,
`β(s - R/2) η(χ⁻¹(e^{-2π(s+1+it)})) + (1 - β(s - R/2)) η(σ⁻¹(e^{-2π(R-s+1+i(ϑ-t))}))`. -/
lemma gwIsoG_u_cyl (z : Zcyl (glLength a)) :
    gwIsoG_u β a η (Sum.inr z) =
      β (z.1.1 - glLength a / 2) • η (nodeU_chart.symm (nodeU_ep (z.1.1, z.2))) +
      (1 - β (z.1.1 - glLength a / 2)) •
        η (sig.symm (nodeU_ep (glLength a - z.1.1, (glTwist a : S1) - z.2))) := by
  obtain ⟨⟨s, hs0, hsR⟩, t⟩ := z
  change βa β (glLength a) s • extP (gwIsoG_hp η) (s, t) + (1 - βa β (glLength a) s) •
    extN (gwIsoG_hm η) (sh (glLength a) (glTwist a) (s, t)) = _
  rw [extP_of_nonneg _ hs0]
  simp only [sh]
  rw [extN_of_nonpos _ (by linarith : s - glLength a ≤ 0)]
  simp only [gwIsoG_hp, gwIsoG_hm, βa]
  have e : ((-(s - glLength a), -(t - (glTwist a : S1))) : ℝ × S1) =
      (glLength a - s, (glTwist a : S1) - t) := Prod.ext (by simp only; ring) (by simp only; abel)
  rw [e]

/-! ## 3. `⊕_a(η ∘ R) = (⊕_a η) ∘ R_a` -/

/-- **The glued map of `η ∘ R` is the glued map of `η` composed with `R_a`** (Definition 3.11
for `g = R`, with `R ∗ a = a` in the neck charts `χ`, `χ ∘ R`). -/
theorem gwIsoG_u_R (hβ : IsCutoff β) (x : gwIsoT_Sa a) :
    gwIsoG_u β a (fun y => η (gwIso_R y)) x = gwIsoG_u β a η (gwIsoT_Rsa a x) := by
  rcases x with p | z
  · rfl
  · rw [gwIsoT_Rsa_cyl, gwIsoG_u_cyl, gwIsoG_u_cyl]
    simp only [gwIsoG_R_chi_symm, gwIsoG_R_sig_symm]
    obtain ⟨⟨s, hs0, hsR⟩, t⟩ := z
    change β (s - glLength a / 2) • η (sig.symm (nodeU_ep (s, t))) +
        (1 - β (s - glLength a / 2)) •
          η (nodeU_chart.symm (nodeU_ep (glLength a - s, (glTwist a : S1) - t))) =
      β (glLength a - s - glLength a / 2) •
          η (nodeU_chart.symm (nodeU_ep (glLength a - s, (glTwist a : S1) - t))) +
        (1 - β (glLength a - s - glLength a / 2)) •
          η (sig.symm (nodeU_ep (glLength a - (glLength a - s),
            (glTwist a : S1) - ((glTwist a : S1) - t))))
    have e1 : glLength a - s - glLength a / 2 = -(s - glLength a / 2) := by ring
    have e2 : (glLength a - (glLength a - s), (glTwist a : S1) - ((glTwist a : S1) - t)) =
        (s, t) := Prod.ext (by simp only; ring) (by simp only; abel)
    have e3 : β (-(s - glLength a / 2)) = 1 - β (s - glLength a / 2) := by
      have := hβ.symm (s - glLength a / 2); linarith
    rw [e1, e2, e3, sub_sub_cancel, add_comm]

/-! ## 4. The glued map read on `ℂ` -/

/-- The period `λ = L + iϑ` of `T_a = ℂ / (iℤ + λℤ)`. -/
def gwIsoG_lam (a : ℂ) : ℂ := ⟨(gwIsoT_P a).L, (gwIsoT_P a).ϑ⟩

lemma gwIsoG_pi_lam : gwIsoT_pi (gwIsoT_P a) (gwIsoG_lam a) = 0 :=
  (gwIsoT_pi_eq_zero_iff _ _).2 ⟨0, 1, by simp [gwIsoG_lam]⟩

lemma gwIsoG_pi_sub_zsmul (ζ : ℂ) (n : ℤ) :
    gwIsoT_pi (gwIsoT_P a) (ζ - n * gwIsoG_lam a) = gwIsoT_pi (gwIsoT_P a) ζ := by
  rw [map_sub, ← zsmul_eq_mul, map_zsmul, gwIsoG_pi_lam, smul_zero, sub_zero]

/-- **The glued map read in `ζ = s + 1 + it`**, on all of `ℂ`:
`β(Re ζ - 1 - R/2) η(χ⁻¹(e^{-2πζ})) + (1 - β(Re ζ - 1 - R/2)) η(σ⁻¹(e^{-2π(λ - ζ)}))`. -/
def gwIsoG_Gl (β : ℝ → ℝ) (a : ℂ) (η : S2 → E) (ζ : ℂ) : E :=
  β (ζ.re - 1 - glLength a / 2) • η (nodeU_chart.symm (Complex.exp (-2 * Real.pi * ζ))) +
    (1 - β (ζ.re - 1 - glLength a / 2)) •
      η (sig.symm (Complex.exp (-2 * Real.pi * (gwIsoG_lam a - ζ))))

variable (β) in
/-- **The lift of `⊕_a η` to `ℂ`**: `ζ ↦ (⊕_a η)(Φ_a⁻¹(π(ζ)))`. -/
def gwIsoG_lift (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (η : S2 → E) (ζ : ℂ) : E :=
  gwIsoG_u β a η ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ))

section Lift

variable (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

lemma gwIsoG_lift_sub (ζ : ℂ) (n : ℤ) :
    gwIsoG_lift β ha0 ha η (ζ - n * gwIsoG_lam a) = gwIsoG_lift β ha0 ha η ζ := by
  rw [gwIsoG_lift, gwIsoG_lift, gwIsoG_pi_sub_zsmul]

lemma gwIsoG_lam_re {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (gwIsoG_lam a).re = glLength a + 2 := gwIsoT_P_L ha0 ha

lemma gwIsoG_beta_one {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hβ : IsCutoff β) {r : ℝ}
    (hr : r < 1) :
    β (r - 1 - glLength a / 2) = 1 := by
  have := four_lt_glLength ha0 ha
  exact hβ.one_of_le _ (by linarith)

include hβ in
/-- On the strip `-1 < Re ζ ≤ L - 1` the lift of `⊕_a η` is `gwIsoG_Gl`. -/
theorem gwIsoG_lift_eq_of_le {ζ : ℂ} (h1 : -1 < ζ.re) (h2 : ζ.re ≤ (gwIsoT_P a).L - 1) :
    gwIsoG_lift β ha0 ha η ζ = gwIsoG_Gl β a η ζ := by
  have hq : ((ζ.re, (ζ.im : S1)) : ℝ × S1) ∈ gwIsoT_FD (gwIsoT_P a) := ⟨h1, h2⟩
  obtain ⟨x, hx⟩ := gwIsoT_coord_onto ha0 ha hq
  have hΦ : gwIsoT_Phi a x = gwIsoT_pi (gwIsoT_P a) ζ := by
    rw [gwIsoT_Phi, hx, gwIsoT_kap_coe]
  have hxe : (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ) = x :=
    (Equiv.symm_apply_eq _).2 hΦ.symm
  rw [gwIsoG_lift, hxe]
  have hexp : Complex.exp (-2 * Real.pi * ζ) = nodeU_ep (ζ.re - 1, (ζ.im : S1)) := by
    rw [gwIsoG_ep_coe]
    congr 2
    apply Complex.ext <;> simp
  rcases x with p | z
  · have hcm := gwIsoT_coord_core_mem p
    have hx' : ((gwIsoT_q (nodeU_chart p.1)).1 + 1, (gwIsoT_q (nodeU_chart p.1)).2) =
        (ζ.re, (ζ.im : S1)) := hx
    have hq1 : gwIsoT_q (nodeU_chart p.1) = (ζ.re - 1, (ζ.im : S1)) := by
      have := Prod.ext_iff.1 hx'
      exact Prod.ext (by simp only at this ⊢; linarith [this.1]) this.2
    have hre : ζ.re < 1 := by
      have := hcm.2; rw [show (gwIsoT_q (nodeU_chart p.1)).1 + 1 = ζ.re from
        congrArg Prod.fst hx'] at this; exact this
    have hχ : nodeU_chart p.1 = Complex.exp (-2 * Real.pi * ζ) := by
      rw [hexp, ← hq1, gwIsoT_ep_q (gwIsoT_chi_ne_zero p)]
    have hn : p.1 ≠ -pt 2 := ((gwIsoT_core_iff p.1).1 p.2).1
    rw [gwIsoG_u_core, gwIsoG_Gl, gwIsoG_beta_one ha0 ha hβ hre, sub_self, zero_smul, add_zero,
      one_smul, ← hχ, nodeSa_chi_symm_chi hn]
  · have hx' : (z.1.1 + 1, z.2) = (ζ.re, (ζ.im : S1)) := hx
    have hs : z.1.1 = ζ.re - 1 := by linarith [congrArg Prod.fst hx']
    have ht : z.2 = (ζ.im : S1) := congrArg Prod.snd hx'
    rw [gwIsoG_u_cyl, gwIsoG_Gl, hs, ht, ← hexp, ← AddCircle.coe_sub, gwIsoG_ep_coe]
    have e : -2 * (Real.pi : ℂ) * (⟨glLength a - (ζ.re - 1) + 1, glTwist a - ζ.im⟩ : ℂ) =
        -2 * Real.pi * (gwIsoG_lam a - ζ) := by
      congr 1
      apply Complex.ext
      · simp only [Complex.sub_re, gwIsoG_lam_re ha0 ha]; ring
      · simp [gwIsoG_lam, gwIsoT_P]
    rw [e]

include hβ in
/-- **On the strip `-1 < Re ζ < L` the lift of `⊕_a η` to `ℂ` is `gwIsoG_Gl`.** -/
theorem gwIsoG_lift_eq {ζ : ℂ} (h1 : -1 < ζ.re) (h2 : ζ.re < (gwIsoT_P a).L) :
    gwIsoG_lift β ha0 ha η ζ = gwIsoG_Gl β a η ζ := by
  by_cases h3 : ζ.re ≤ (gwIsoT_P a).L - 1
  · exact gwIsoG_lift_eq_of_le hβ ha0 ha h1 h3
  push Not at h3
  have hR := four_lt_glLength ha0 ha
  have hL : (gwIsoT_P a).L = glLength a + 2 := gwIsoT_P_L ha0 ha
  have hre : (ζ - gwIsoG_lam a).re = ζ.re - (gwIsoT_P a).L := by
    rw [Complex.sub_re]; rfl
  have e1 := gwIsoG_lift_sub (β := β) ha0 ha (η := η) ζ 1
  rw [Int.cast_one, one_mul] at e1
  rw [← e1, gwIsoG_lift_eq_of_le hβ ha0 ha (by rw [hre]; linarith) (by rw [hre]; linarith)]
  have hb0 : β (ζ.re - 1 - glLength a / 2) = 0 := hβ.zero_of_ge (by linarith)
  have hb1 : β ((ζ - gwIsoG_lam a).re - 1 - glLength a / 2) = 1 :=
    gwIsoG_beta_one ha0 ha hβ (by rw [hre]; linarith)
  rw [gwIsoG_Gl, gwIsoG_Gl, hb0, hb1, sub_self, zero_smul, add_zero, one_smul, zero_smul,
    zero_add, sub_zero, one_smul, gwIsoG_sig_symm_eq (Complex.exp_ne_zero _),
    ← Complex.exp_neg]
  congr 3
  ring

include hβ in
/-- **Near every point the lift of `⊕_a η` is a translate of `gwIsoG_Gl`.** -/
theorem gwIsoG_lift_eventually (ζ₀ : ℂ) : ∃ n : ℤ,
    gwIsoG_lift β ha0 ha η =ᶠ[𝓝 ζ₀] fun ζ => gwIsoG_Gl β a η (ζ - n * gwIsoG_lam a) := by
  have hL0 : 0 < (gwIsoT_P a).L := gwIsoT_L_pos _
  set n : ℤ := ⌊(ζ₀.re + 1 / 2) / (gwIsoT_P a).L⌋
  have h1 : (n : ℝ) * (gwIsoT_P a).L ≤ ζ₀.re + 1 / 2 := by
    have := Int.floor_le ((ζ₀.re + 1 / 2) / (gwIsoT_P a).L)
    rwa [le_div_iff₀ hL0] at this
  have h2 : ζ₀.re + 1 / 2 < ((n : ℝ) + 1) * (gwIsoT_P a).L := by
    have := Int.lt_floor_add_one ((ζ₀.re + 1 / 2) / (gwIsoT_P a).L)
    rwa [div_lt_iff₀ hL0] at this
  refine ⟨n, ?_⟩
  filter_upwards [Metric.ball_mem_nhds ζ₀ (by norm_num : (0 : ℝ) < 1 / 2)] with ζ hζ
  have hd : |ζ.re - ζ₀.re| < 1 / 2 := by
    have := Complex.abs_re_le_norm (ζ - ζ₀)
    rw [Complex.sub_re] at this
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    linarith
  have hre : (ζ - n * gwIsoG_lam a).re = ζ.re - n * (gwIsoT_P a).L := by
    simp [gwIsoG_lam]
  rw [← gwIsoG_lift_sub (β := β) ha0 ha ζ n]
  refine gwIsoG_lift_eq hβ ha0 ha ?_ ?_ <;> rw [hre] <;> rw [abs_lt] at hd <;> nlinarith

end Lift

end GWMemoir
