import GWMemoir.P1NN87
import GWMemoir.P1NN75

/-!
# Two ghost-bubble charts of one stratum: the domain map of the main regions along the inverse
# gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

For the parameter `κ = (a′, v)` of the transition (`GWMemoir.p1nexPar`), with the inverse data `h`
of `GWMemoir.p1nexIB`, the target has the gluing parameter `c = h(c(a′), Z v)`
(`GWMemoir.p1ney_cZ_B`) and the Möbius parameter `P` with `χ(P) = π(c, Z v)`
(`GWMemoir.p1nc_lf_chi_p`).  The domain map `M_c⁻¹ ∘ μ_P⁻¹ ∘ M_{c(a′)}` of the main regions is
`M_{p(κ)}` for the triple `p(κ) = p1nf4Dom (c(a′)) c P` of `GWMemoir.P1NN87`:

* `p1nf4P`, `p1nf4Cf`: the Möbius parameter and the triple of the domain map at `κ`;
* `p1nf4LamC`, **`p1nf4_cf_hcf`**: on the open set `Λ` where `h` is `C^∞`, `|c(a′)|, |c| < 1`,
  `Z v ≠ c`, `λ(c, Z v) ≠ 0` and `1 + (λ − 1)i ≠ 0`, the family `κ ↦ p(κ)` is `C^∞`: the
  hypothesis `hcf` of `GWMemoir.P1NN83`–`P1NN89`;
* **`p1nf4_cf_Np`**: for `a′ ≠ 0` the domain map inverts the inverse neck map,
  `M_{p(κ)}(χ⁻¹ E₊ w) = χ⁻¹ E₊(N₊(κ, w))` (`GWMemoir.p1ney_Np_sphere`);
* `p1nf4_lamC_witness`: at `a′ = 0`, `Z v = i`, `h = 0` the point lies in `Λ` and `p(κ)` is the
  standard triple.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open GWMemoir.Neck GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

/-! ## 1. Smoothness of `π(c, z)` -/

/-- **`π(c, z)` is complex-analytic** where `z ≠ c` and `1 + (λ(c, z) − 1)i ≠ 0`. -/
theorem p1nf4_contDiffAt_pi {c z : ℂ} (hzc : z ≠ c) (hD : p1ncLfDen c z ≠ 0) :
    ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => p1ncLfPi q.1 q.2) (c, z) := by
  have hf : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => q.1) (c, z) := contDiffAt_fst
  have hs : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => q.2) (c, z) := contDiffAt_snd
  have hden : (fun q : ℂ × ℂ => (1 - Complex.I) * (q.2 - q.1)) (c, z) ≠ 0 :=
    mul_ne_zero nodeSa_one_sub_I_ne (sub_ne_zero.2 hzc)
  have hL : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => p1ncLfLam q.1 q.2) (c, z) :=
    contDiffAt_const.sub (((contDiffAt_const.sub hf).mul (hs.sub contDiffAt_const)).div
      (contDiffAt_const.mul (hs.sub hf)) hden)
  exact (hL.mul contDiffAt_const).div (contDiffAt_const.add ((hL.sub contDiffAt_const).mul
    contDiffAt_const)) hD

/-- `λ(c, z)` is continuous where `z ≠ c`. -/
lemma p1nf4_continuousAt_lam {c z : ℂ} (hzc : z ≠ c) :
    ContinuousAt (fun q : ℂ × ℂ => p1ncLfLam q.1 q.2) (c, z) := by
  have hf : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => q.1) (c, z) := contDiffAt_fst
  have hs : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => q.2) (c, z) := contDiffAt_snd
  have hden : (fun q : ℂ × ℂ => (1 - Complex.I) * (q.2 - q.1)) (c, z) ≠ 0 :=
    mul_ne_zero nodeSa_one_sub_I_ne (sub_ne_zero.2 hzc)
  have hL : ContDiffAt ℂ ∞ (fun q : ℂ × ℂ => p1ncLfLam q.1 q.2) (c, z) :=
    contDiffAt_const.sub (((contDiffAt_const.sub hf).mul (hs.sub contDiffAt_const)).div
      (contDiffAt_const.mul (hs.sub hf)) hden)
  exact hL.continuousAt

/-! ## 2. The Möbius parameter and the triple of the domain map -/

section Par

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The Möbius parameter** `P(κ) = χ⁻¹ π(c, Z v)`, `c = h(c(a′), Z v)`, at `κ = (a′, v)`. -/
def p1nf4P (h : ℂ × ℂ → ℂ) (Z : W → ℂ) (κ : ℂ × W) : S2 :=
  nodeU_chart.symm (p1ncLfPi (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2))

/-- **The triple of the domain map** `M_c⁻¹ ∘ μ_P⁻¹ ∘ M_{c(a′)}` at `κ = (a′, v)`. -/
def p1nf4Cf (h : ℂ × ℂ → ℂ) (Z : W → ℂ) (κ : ℂ × W) : p1Conf3 :=
  p1nf4Dom (sdnl_cZ κ.1) (h (sdnl_cZ κ.1, Z κ.2)) (p1nf4P h Z κ)

/-- **The set of parameters** where `(c(a′), Z v) ∈ O`, `|c(a′)|, |c| < 1`, `Z v ≠ c`,
`λ(c, Z v) ≠ 0` and `1 + (λ(c, Z v) − 1)i ≠ 0`, `c = h(c(a′), Z v)`. -/
def p1nf4LamC (h : ℂ × ℂ → ℂ) (Z : W → ℂ) (O : Set (ℂ × ℂ)) : Set (ℂ × W) :=
  {κ | (sdnl_cZ κ.1, Z κ.2) ∈ O ∧ ‖sdnl_cZ κ.1‖ < 1 ∧ ‖h (sdnl_cZ κ.1, Z κ.2)‖ < 1 ∧
    Z κ.2 ≠ h (sdnl_cZ κ.1, Z κ.2) ∧ p1ncLfLam (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2) ≠ 0 ∧
    p1ncLfDen (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2) ≠ 0}

lemma p1nf4_P_ne {h : ℂ × ℂ → ℂ} {Z : W → ℂ} {κ : ℂ × W}
    (hl : p1ncLfLam (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2) ≠ 0)
    (hD : p1ncLfDen (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2) ≠ 0) :
    p1nf4P h Z κ ≠ pt 0 ∧ p1nf4P h Z κ ≠ pt 2 ∧ p1nf4P h Z κ ≠ -pt 2 := by
  have hD' : 1 + (p1ncLfLam (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2) - 1) * Complex.I ≠ 0 := hD
  have h1 := p1nc_m_I_ne_one hD'
  have h0 := p1nc_m_I_ne_zero hl hD'
  refine ⟨fun e => h1 ?_, fun e => h0 ?_, nodeSa_chi_symm_ne _⟩
  · have := congrArg nodeU_chart e
    rw [p1nf4P, nodeSa_chi_chi_symm, nodeU_chart_pt0] at this
    exact this
  · have := congrArg nodeU_chart e
    rw [p1nf4P, nodeSa_chi_chi_symm, p1cf_chi_pt2] at this
    exact this

variable {h : ℂ × ℂ → ℂ} {Z : W → ℂ} {O : Set (ℂ × ℂ)}

/-- **`κ ↦ P(κ)` is `C^∞`** on `p1nf4LamC h Z O`, for `h` `C^∞` on `O` and `Z` `C^∞`. -/
theorem contMDiffAt_p1nf4P (hh : ∀ x ∈ O, ContDiffAt ℝ ∞ h x) (hZ : ContDiff ℝ ∞ Z)
    {κ : ℂ × W} (hκ : κ ∈ p1nf4LamC h Z O) :
    ContMDiffAt 𝓘(ℝ, ℂ × W) 𝓘(ℝ, E2) ∞ (p1nf4P h Z) κ := by
  obtain ⟨hO, -, -, hzc, -, hD⟩ := hκ
  have hf : ContDiff ℝ ∞ (fun κ : ℂ × W => (sdnl_cZ κ.1, Z κ.2)) :=
    (sdnl_contDiff_cZ.comp contDiff_fst).prodMk (hZ.comp contDiff_snd)
  have hg : ContDiffAt ℝ ∞ (fun κ : ℂ × W => (h (sdnl_cZ κ.1, Z κ.2), Z κ.2)) κ :=
    ((hh _ hO).comp κ hf.contDiffAt).prodMk (hZ.comp contDiff_snd).contDiffAt
  have hπ : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => p1ncLfPi q.1 q.2)
      (h (sdnl_cZ κ.1, Z κ.2), Z κ.2) :=
    (p1nf4_contDiffAt_pi hzc hD).restrict_scalars ℝ
  have hc := ContDiffAt.comp (g := fun q : ℂ × ℂ => p1ncLfPi q.1 q.2) κ hπ hg
  have e : p1nf4P h Z = nodeU_chart.symm ∘ ((fun q : ℂ × ℂ => p1ncLfPi q.1 q.2) ∘
      (fun κ : ℂ × W => (h (sdnl_cZ κ.1, Z κ.2), Z κ.2))) := by
    funext κ'
    rfl
  rw [e]
  exact contMDiff_p1nf4_chiSymm.contMDiffAt.comp κ hc.contMDiffAt

/-- **The set of parameters is open**, for `O` open, `h` `C^∞` on `O` and `Z` continuous. -/
theorem isOpen_p1nf4LamC (hOo : IsOpen O) (hh : ∀ x ∈ O, ContDiffAt ℝ ∞ h x)
    (hZ : Continuous Z) : IsOpen (p1nf4LamC h Z O) := by
  rw [isOpen_iff_mem_nhds]
  intro κ hκ
  obtain ⟨hO, h1, h2, hzc, hl, hD⟩ := hκ
  have hf : Continuous (fun κ : ℂ × W => (sdnl_cZ κ.1, Z κ.2)) :=
    (sdnl_contDiff_cZ.continuous.comp continuous_fst).prodMk (hZ.comp continuous_snd)
  have hc : ContinuousAt (fun κ : ℂ × W => h (sdnl_cZ κ.1, Z κ.2)) κ :=
    ContinuousAt.comp (g := h) (hh _ hO).continuousAt hf.continuousAt
  have hz : ContinuousAt (fun κ : ℂ × W => Z κ.2) κ := (hZ.comp continuous_snd).continuousAt
  have hcz : ContinuousAt (fun κ : ℂ × W => (h (sdnl_cZ κ.1, Z κ.2), Z κ.2)) κ := hc.prodMk hz
  have hL0 := ContinuousAt.comp (g := fun q : ℂ × ℂ => p1ncLfLam q.1 q.2)
    (f := fun κ : ℂ × W => (h (sdnl_cZ κ.1, Z κ.2), Z κ.2)) (x := κ)
    (p1nf4_continuousAt_lam hzc) hcz
  have hL : ContinuousAt (fun κ : ℂ × W => p1ncLfLam (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2)) κ := by
    have e : (fun κ : ℂ × W => p1ncLfLam (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2)) =
        (fun q : ℂ × ℂ => p1ncLfLam q.1 q.2) ∘
          (fun κ : ℂ × W => (h (sdnl_cZ κ.1, Z κ.2), Z κ.2)) := by
      funext κ'
      rfl
    rw [e]
    exact hL0
  have hDc : ContinuousAt (fun κ : ℂ × W => p1ncLfDen (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2)) κ := by
    have e : (fun κ : ℂ × W => p1ncLfDen (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2)) =
        fun κ : ℂ × W => 1 + (p1ncLfLam (h (sdnl_cZ κ.1, Z κ.2)) (Z κ.2) - 1) * Complex.I := by
      funext κ'
      rfl
    rw [e]
    exact continuousAt_const.add ((hL.sub continuousAt_const).mul continuousAt_const)
  have e1 : ∀ᶠ κ' in 𝓝 κ, (sdnl_cZ κ'.1, Z κ'.2) ∈ O :=
    hf.continuousAt.preimage_mem_nhds (hOo.mem_nhds hO)
  have e2 : ∀ᶠ κ' : ℂ × W in 𝓝 κ, ‖sdnl_cZ κ'.1‖ < 1 :=
    ((continuous_norm.comp (sdnl_contDiff_cZ.continuous.comp continuous_fst)).continuousAt
      ).eventually (gt_mem_nhds h1)
  have e3 : ∀ᶠ κ' : ℂ × W in 𝓝 κ, ‖h (sdnl_cZ κ'.1, Z κ'.2)‖ < 1 :=
    (continuous_norm.continuousAt.comp hc).eventually (gt_mem_nhds h2)
  have e4 : ∀ᶠ κ' : ℂ × W in 𝓝 κ, Z κ'.2 - h (sdnl_cZ κ'.1, Z κ'.2) ≠ 0 :=
    (hz.sub hc).eventually_ne (sub_ne_zero.2 hzc)
  filter_upwards [e1, e2, e3, e4, hL.eventually_ne hl, hDc.eventually_ne hD] with
    κ' a1 a2 a3 a4 a5 a6
  exact ⟨a1, a2, a3, sub_ne_zero.1 a4, a5, a6⟩

/-- **The hypothesis `hcf` of `GWMemoir.P1NN83`–`P1NN89`** for the triple of the domain map: on
the open set `p1nf4LamC h Z O` the family `κ ↦ p(κ)` is `C^∞`. -/
theorem p1nf4_cf_hcf (hOo : IsOpen O) (hh : ∀ x ∈ O, ContDiffAt ℝ ∞ h x)
    (hZ : ContDiff ℝ ∞ Z) :
    IsOpen (p1nf4LamC h Z O) ∧
      ∀ κ ∈ p1nf4LamC h Z O, ContMDiffAt 𝓘(ℝ, ℂ × W) p1I3 ∞ (p1nf4Cf h Z) κ := by
  refine ⟨isOpen_p1nf4LamC hOo hh hZ.continuous, fun κ hκ => ?_⟩
  obtain ⟨hO, h1, h2, hzc, hl, hD⟩ := hκ
  obtain ⟨hP0, hP2, -⟩ := p1nf4_P_ne (κ := κ) hl hD
  have hc₁ : ContMDiffAt 𝓘(ℝ, ℂ × W) 𝓘(ℝ, ℂ) ∞ (fun κ : ℂ × W => sdnl_cZ κ.1) κ :=
    (sdnl_contDiff_cZ.comp contDiff_fst).contMDiff.contMDiffAt
  have hf : ContDiff ℝ ∞ (fun κ : ℂ × W => (sdnl_cZ κ.1, Z κ.2)) :=
    (sdnl_contDiff_cZ.comp contDiff_fst).prodMk (hZ.comp contDiff_snd)
  have hc₂ : ContMDiffAt 𝓘(ℝ, ℂ × W) 𝓘(ℝ, ℂ) ∞ (fun κ : ℂ × W => h (sdnl_cZ κ.1, Z κ.2)) κ :=
    ((hh _ hO).comp κ hf.contDiffAt).contMDiffAt
  exact contMDiffAt_p1nf4Dom hc₁ hc₂ (contMDiffAt_p1nf4P hh hZ ⟨hO, h1, h2, hzc, hl, hD⟩)
    h1 h2 hP0 hP2

end Par

/-! ## 3. The domain map inverts the inverse neck map -/

section Np

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {z₀ : ℂ} {h : ℂ × ℂ → ℂ} {ρ : ℝ} {Z : W → ℂ} {ε : ℝ} {V : Set W} {h₁ : ℝ} {M : ℝ}

/-- **The domain map inverts the inverse neck map**: under the hypotheses of
`GWMemoir.p1ney_Np_sphere`, with `a′ ≠ 0`, `|c(a′)|, |c| < 1`, `λ(c, Z v) ≠ 0` and
`1 + (λ(c, Z v) − 1)i ≠ 0`, `M_{p(κ)}(χ⁻¹ E₊ w) = χ⁻¹ E₊(N₊(κ, w))`. -/
theorem p1nf4_cf_Np (hρ : 0 < ρ) (hIB : p1nexIB z₀ h ρ)
    (Hy : p1ncLfHyp ε V h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
      (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
      (p1ncLfKc z₀ ρ (p1nexSm h) Z) M)
    {p : ℂ × W} (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (h1 : ‖sdnl_cZ p.1‖ ≤ ρ / 4)
    (h2 : ‖Z p.2 - z₀‖ ≤ ρ / 4) {w : ℂ} (hw : w ∈ h257_stripP h₁ p.1)
    (hn1 : ‖sdnl_cZ p.1‖ < 1) (hn2 : ‖h (sdnl_cZ p.1, Z p.2)‖ < 1)
    (hl0 : p1ncLfLam (h (sdnl_cZ p.1, Z p.2)) (Z p.2) ≠ 0)
    (hD : p1ncLfDen (h (sdnl_cZ p.1, Z p.2)) (Z p.2) ≠ 0) :
    p1Mob (p1nf4Cf h Z p) (nodeU_chart.symm (p1ncLfEp w)) =
      nodeU_chart.symm (p1ncLfEp (p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
        (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) p w)) := by
  obtain ⟨hP0, hP2, hPn⟩ := p1nf4_P_ne (κ := p) hl0 hD
  have hD' : 1 + (p1ncLfLam (h (sdnl_cZ p.1, Z p.2)) (Z p.2) - 1) * Complex.I ≠ 0 := hD
  have hlam : p1nnLam (nodeU_chart (p1nf4P h Z p)) =
      p1ncLfLam (h (sdnl_cZ p.1, Z p.2)) (Z p.2) := by
    rw [p1nf4P, nodeSa_chi_chi_symm, p1ncLfPi]
    exact p1nc_lam_m_I hD'
  have key := p1ney_Np_sphere hρ hIB Hy hp ha h1 h2 hw (P := p1nf4P h Z p) (hP0 := hP0)
    (hP2 := hP2) hPn hlam hl0
  have hb := Hy.b_ne p hp ha
  have hcB : nodeSa_c (p1nexB h Z p) = h (sdnl_cZ p.1, Z p.2) := by
    rw [← sdnl_cZ_eq hb]; exact p1ney_cZ_B hρ hIB Hy hp h1 h2
  rw [hcB, ← sdnl_cZ_eq ha] at key
  set ζ := nodeU_chart.symm (p1ncLfEp (p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
    (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z) p w)) with hζ
  rw [← key, p1nf4Cf, p1nf4_mob_dom hn1 hn2 hP0 hP2,
    nodeSa_mob_mobInv (p1tco_ne_one hn1) (p1tco_ne_I hn1), p1nnMu, p1MobInv_p1Mob,
    nodeSa_mobInv_mob (p1tco_ne_one hn2) (p1tco_ne_I hn2)]

end Np

/-! ## 4. Witness -/

/-- **Witness**: for `h = 0` on `O = univ` and `Z = i`, the point `κ = (0, 0)` lies in
`p1nf4LamC h Z O`, where `P(κ) = e₁` and `p(κ)` is the standard triple. -/
theorem p1nf4_lamC_witness :
    ((0 : ℂ), (0 : E2)) ∈ p1nf4LamC (fun _ : ℂ × ℂ => (0 : ℂ)) (fun _ : E2 => Complex.I) univ ∧
      p1nf4P (fun _ : ℂ × ℂ => (0 : ℂ)) (fun _ : E2 => Complex.I) ((0 : ℂ), (0 : E2)) = pt 1 ∧
      ∀ y, p1Mob (p1nf4Cf (fun _ : ℂ × ℂ => (0 : ℂ)) (fun _ : E2 => Complex.I)
        ((0 : ℂ), (0 : E2))) y = y := by
  have hP : p1nf4P (fun _ : ℂ × ℂ => (0 : ℂ)) (fun _ : E2 => Complex.I) ((0 : ℂ), (0 : E2)) =
      pt 1 := by
    rw [p1nf4P, p1nc_lfPi_I, nodeSa_chi_symm_I]
  refine ⟨⟨mem_univ _, ?_, ?_, ?_, ?_, ?_⟩, hP, fun y => ?_⟩
  · rw [sdnl_cZ_zero, norm_zero]; exact one_pos
  · rw [norm_zero]; exact one_pos
  · exact Complex.I_ne_zero
  · dsimp only; rw [p1nc_lfLam_I]; exact one_ne_zero
  · change 1 + (p1ncLfLam 0 Complex.I - 1) * Complex.I ≠ 0
    rw [p1nc_lfLam_I, sub_self, zero_mul, add_zero]; exact one_ne_zero
  · have e := (p1nf4_dom_zero y).1
    rw [p1nf4Cf, hP]
    dsimp only
    rw [sdnl_cZ_zero]
    exact e

end GWMemoir
