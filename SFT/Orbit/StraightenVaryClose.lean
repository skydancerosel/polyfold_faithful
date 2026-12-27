import SFT.Orbit.StraightenVaryFamily

/-!
# The lower part of a glued element, closed by a disk with a given coordinate

The setting is that of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Appendix B.  An element `y` of `Y` has a map on the neck, with the coordinate `z` near the lower puncture and
the gluing constant `c`; the coordinate at the upper puncture is `w = c/z`.  Two disks with coordinates `h(z)`, `g(w)` which are glued by `h g = const` give on the neck a coordinate
whose inverse has the form `z ↦ z exp(U(z, c/z))`.  The functions `h`, `g` may depend on finitely many parameters which are sc-smooth functions of `y`.

* `DiscFamily.idFam`: the constant family `id`.
* **`exists_straightening_vary`**: let `λ : Y → W` be sc-smooth near a nodal element `(0, u)` and `U(w, z, ζ)` smooth near `(λ(0, u), 0, 0)`, `U = 0` there, holomorphic in `z` for `ζ = 0`.
  For all large `L` there is a map `κ : Y → EndX`, sc-smooth on an open set which contains `(0, u)`, with the values: `κ(y)(z) = ũ^x(z)` for `s ≤ 4`,
  `κ(y)(z) = ũ^x(z exp(U(λ(y), z, c(y)/z)))` for `s₀ ≤ s ≤ L + 1`, and a trivial cylinder for `s ≥ L + 3`.  The number `s₀` does not depend on `L`.
* `logShift_hypotheses`: the example `U = log(1 + η ζ)`, with `z exp(U(η, z, c/z)) = z + η c`.

The target `EndX` is the space for the fixed coordinate `z`.  The hypothesis on the weights is `δ_m < 2π`; there is no hypothesis on the upper map `ũ^y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

section Id

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The constant family `id`.** -/
def DiscFamily.idFam (O : Set W) : DiscFamily W O where
  G y := y.2
  smooth _ _ _ := contDiffAt_snd
  holo _ _ := Eventually.of_forall fun _ => differentiableAt_fun_id
  zero _ _ := rfl
  ne_zero _ _ _ h := h
  imm _ _ z := by rw [fderiv_fun_id]; exact injective_id
  eq_self _ _ _ _ := rfl
  maps _ _ _ h := h

lemma discMov_idFam (O : Set W) (w : W) (p : HalfP) : discMov (DiscFamily.idFam O) w p = p := upP_logP_discZ p

/-- `W ⊕ V` with constant levels. -/
def constPairOp (W V : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ScOperator ((ScBanach.const W).prod (ScBanach.const V)) (ScBanach.const (W × V)) where
  lvl _ := ContinuousLinearMap.id ℝ (W × V)
  incl_comm _ _ := rfl

end Id

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

include A in
/-- **The straightening with a coordinate which depends on the element and on the gluing constant.**  See the text at the top of the file. -/
theorem exists_straightening_vary (hδ : ∀ m, o.δ m < 2 * Real.pi) {lam : YD D o hβ → W} {V : Set (YD D o hβ)}
    (hlam : (yPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const W)) lam V) {u : ZD D o} (hu : YD.node hβ u ∈ V) {U : W × (ℂ × ℂ) → ℂ}
    (hU : ∀ᶠ y in 𝓝 (lam (YD.node hβ u), ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ U y)
    (hol : ∀ᶠ y : W × ℂ in 𝓝 (lam (YD.node hβ u), (0 : ℂ)), DifferentiableAt ℂ (fun z => U (y.1, (z, 0))) y.2) (h0 : U (lam (YD.node hβ u), (0, 0)) = 0) :
    ∃ s₀ : ℝ, ∀ᶠ L in atTop, ∃ (𝒲 : Set (YD D o hβ)) (κ : YD D o hβ → EndX D o) (K : ℝ), IsOpen 𝒲 ∧ YD.node hβ u ∈ 𝒲 ∧ 𝒲 ⊆ V ∩ longNeck hβ K ∧
      (yPolyfold D o hβ).IsScSmoothOn (endXPolyfold D o) κ 𝒲 ∧ ∀ y ∈ 𝒲,
        (∀ p : HalfP, p.1.1 ≤ 4 → (κ y).1 (sigmaP x₀ p) = (lowX hβ hγ₀ x₀ y₀ y).1 (sigmaP x₀ p)) ∧
        (∀ p : HalfP, s₀ ≤ p.1.1 → p.1.1 ≤ L + 1 → ∃ p' : HalfP, p' = upP (logP (discZ p * Complex.exp (U (lam y, (discZ p, neckC hβ x₀ y₀ y / discZ p))))) ∧
          p'.1.1 ≤ K + 3 ∧ (κ y).1 (sigmaP x₀ p) = (lowX hβ hγ₀ x₀ y₀ y).1 (sigmaP x₀ p')) ∧
        ∃ (c : ℝ) (m : S1), ∀ p : HalfP, L + 3 ≤ p.1.1 → (κ y).1 (sigmaP x₀ p) = orbQ o γ₀ c m p.1.1 p.2 := by
  obtain ⟨ε, g₀, hε, hfam⟩ := exists_discFamily hU hol h0
  have lim : Tendsto radS atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  obtain ⟨s₀, hs₀⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  -- the parameter `(λ, c)`
  let mu : YD D o hβ → W × ℂ := fun y => (lam y, neckC hβ x₀ y₀ y)
  have hmu : (yPolyfold D o hβ).IsScSmoothOn (scPolyfold (ScBanach.const (W × ℂ))) mu V :=
    IsScSmoothOn.comp (isScSmoothMap_op (constPairOp W ℂ)) (isScSmoothOn_sc_pair hlam ((isScSmoothMap_neckC hβ x₀ y₀).mono hlam.isOpen (subset_univ _))) (mapsTo_univ _ _)
  -- the element at the node does not depend on the depth
  obtain ⟨O₀, Γ₀, -, hO₀, hw₀, hg₀, -, -, -⟩ := hfam (ε / 2) (half_pos hε) (half_lt_self hε)
  have hev : ∀ᶠ L in atTop, chg Γ₀ x₀ (mu (YD.node hβ u)) (resX u) ∈ domX hγ₀ A x₀ L :=
    ((eventually_mem_domX hγ₀ A x₀ (chg Γ₀ x₀ (mu (YD.node hβ u)) (resX u))).curry).mono fun _ h => h.self_of_nhds
  refine ⟨s₀, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 26, (lim.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).eventually (gt_mem_nhds hε)] with L h1 hL h2
  have h2 : radS (L + 1) < ε := h2
  obtain ⟨O, Γ, -, hO, hw, hg, -, hv, -⟩ := hfam (radS (L + 1)) (Real.exp_pos _) h2
  obtain ⟨K, O', hO's, hK, hO', hw', hR⟩ := Γ.exists_reach hO hw L
  have hL0 : 0 < L := by linarith
  have e1 : chg (Γ.restr hO's) x₀ (mu (YD.node hβ u)) (resX u) = chg Γ₀ x₀ (mu (YD.node hβ u)) (resX u) := endX_ext x₀ fun p => by
    have e2 : discMov (Γ.restr hO's) (mu (YD.node hβ u)) p = discMov Γ₀ (mu (YD.node hβ u)) p := congrArg (fun z => upP (logP z)) ((hg _).trans (hg₀ _).symm)
    have a1 := chg_apply (Γ := Γ.restr hO's) (w := mu (YD.node hβ u)) x₀ hO' hδ hw' (resX u) p
    have a2 := chg_apply (Γ := Γ₀) (w := mu (YD.node hβ u)) x₀ hO₀ hδ hw₀ (resX u) p
    exact a1.trans ((congrArg (fun q => (resX u).1 (sigmaP x₀ q)) e2).trans a2.symm)
  refine ⟨kapVDom hβ hγ₀ A x₀ y₀ (Γ.restr hO's) mu L K V, kapV hβ hγ₀ A x₀ y₀ (Γ.restr hO's) (DiscFamily.idFam O') mu L, K,
    isOpen_kapVDom hβ hγ₀ A x₀ y₀ hO' hδ hmu hL hK hR, ⟨hu, hw', node_mem_longNeck hβ K u, ?_⟩, fun y hy => ⟨hy.1, hy.2.2.1⟩,
    isScSmoothOn_kapV hβ hγ₀ A x₀ y₀ hO' hδ hmu hL hK hR, fun y hy => ⟨fun p hp => ?_, fun p hp hp' => ?_, ?_⟩⟩
  · change chg (Γ.restr hO's) x₀ (mu (YD.node hβ u)) (resX u) ∈ _
    rw [e1]; exact h1
  · rw [kapV_visible hβ hγ₀ A x₀ y₀ hO' hδ hL0 hy.2.1 (by rw [discMov_idFam]; linarith), discMov_idFam, discMov_of_le hy.2.1 hp]
  · refine ⟨discMov (Γ.restr hO's) (mu y) p, ?_, hR _ hy.2.1 p (by linarith), ?_⟩
    · exact congrArg (fun z => upP (logP z)) (hv (mu y) (hO's hy.2.1) (discZ p) (by rw [norm_discZ]; exact radS_le.2 hp')
        (by rw [norm_discZ]; exact (radS_le.2 hp).trans hs₀.le))
    · rw [kapV_visible hβ hγ₀ A x₀ y₀ hO' hδ hL0 hy.2.1 (by rw [discMov_idFam]; exact hp'), discMov_idFam]
  · obtain ⟨c, m, h⟩ := kapV_cylinder hβ hγ₀ A x₀ y₀ (Γ₁ := Γ.restr hO's) (Γ₂ := DiscFamily.idFam O') hO' hδ hL0 hy.2.1
    exact ⟨c, m, fun p hp => by have := h p (by rwa [discMov_idFam]); rwa [discMov_idFam] at this⟩

/-- **Example** for the hypotheses on `U`, near every parameter `η₀ ∈ ℂ`: `U(η, z, ζ) = log(1 + η ζ)`.  Here `z exp(U(η, z, c/z)) = z + η c`: the disk system with the coordinates
`z` and `w/(1 + η w)` in place of `z`, `w`, see `discChange`. -/
theorem logShift_hypotheses (η₀ : ℂ) : (∀ᶠ y in 𝓝 (η₀, ((0 : ℂ), (0 : ℂ))), ContDiffAt ℝ ∞ (fun y : ℂ × (ℂ × ℂ) => Complex.log (1 + y.1 * y.2.2)) y) ∧
    (∀ᶠ y : ℂ × ℂ in 𝓝 (η₀, (0 : ℂ)), DifferentiableAt ℂ (fun _ : ℂ => Complex.log (1 + y.1 * 0)) y.2) ∧ Complex.log (1 + η₀ * 0) = 0 ∧
    ∀ η z c : ℂ, z ≠ 0 → z + η * c ≠ 0 → z * Complex.exp (Complex.log (1 + η * (c / z))) = z + η * c := by
  have hc : Continuous fun y : ℂ × (ℂ × ℂ) => 1 + y.1 * y.2.2 := by fun_prop
  refine ⟨?_, Eventually.of_forall fun _ => differentiableAt_const _, by simp, fun η z c hz h => ?_⟩
  · filter_upwards [(hc.tendsto (η₀, ((0 : ℂ), (0 : ℂ)))).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.one_mem_slitPlane]))] with y hy
    have h1 : ContDiffAt ℝ ∞ (fun y : ℂ × (ℂ × ℂ) => 1 + y.1 * y.2.2) y := by fun_prop
    exact ((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp y h1
  · have e : 1 + η * (c / z) = (z + η * c) / z := by field_simp
    rw [e, Complex.exp_log (div_ne_zero h hz), mul_div_cancel₀ _ hz]

end SFT
