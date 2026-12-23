import GWMemoir.P1Hw6

/-!
# The moved point for twists which depend on a parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73).

* **`p1hw_moved`**: the moved point `Q(κ, x)` with `M_{c(κ, Q)}(exp_{u₀}(η_x)(Q)) = t` near a
  solution with injective derivative is sc-smooth in `(κ, x)`, for a family `c(κ, y)` smooth in the
  finite-dimensional parameter `κ` and in the point `y`;
* **`p1hw_moved_src`**: the same for a family of maps `V(s)` on the main sphere, given below every
  height by sections.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "UU" => p1hk1U hA δ h0 hmono hD

/-! ## 1. The reading with a parameter -/

/-- The point `M_{c(κ, q)}(N(K(q, A, Z)))`, `q = ψ_z⁻¹(X)`. -/
def p1hwPz (c : Q → S2 → p1Conf3) (z : S2) (w : E2 × (E3 × E2) × Q) : S2 :=
  p1Mob (c w.2.2 ((extChartAt 𝓘(ℝ, E2) z).symm w.1)) (p1ng1Pz p1Std z (w.1, w.2.1))

/-- The open set on which the reading with a parameter in the chart at `t` is smooth. -/
def p1hwWz (c : Q → S2 → p1Conf3) (Λ : Set Q) (z t : S2) : Set (E2 × (E3 × E2) × Q) :=
  {w | (p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1.1 w.2.1.2 ≠ 0 ∧ w.2.2 ∈ Λ) ∧
    p1hwPz c z w ∈ (extChartAt 𝓘(ℝ, E2) t).source}

section Read

variable {c : Q → S2 → p1Conf3} {Λ : Set Q} (hΛ : IsOpen Λ)
  (hc : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
    (fun q : Q × S2 => c q.1 q.2) (κ, y))

include hc in
lemma p1hw_contMDiffAt_Pz (z : S2) {w : E2 × (E3 × E2) × Q}
    (hw : p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1.1 w.2.1.2 ≠ 0) (hκ : w.2.2 ∈ Λ) :
    ContMDiffAt 𝓘(ℝ, E2 × (E3 × E2) × Q) 𝓘(ℝ, E2) ∞ (p1hwPz c z) w := by
  have e1 : ContDiff ℝ ∞ fun w : E2 × (E3 × E2) × Q => w.1 := by fun_prop
  have e2 : ContDiff ℝ ∞ fun w : E2 × (E3 × E2) × Q => w.2.2 := by fun_prop
  have e3 : ContDiff ℝ ∞ fun w : E2 × (E3 × E2) × Q => ((w.1, w.2.1) : E2 × E3 × E2) := by fun_prop
  have h2 : ContMDiffAt 𝓘(ℝ, E2 × (E3 × E2) × Q) 𝓘(ℝ, E2) ∞
      (fun w : E2 × (E3 × E2) × Q => (extChartAt 𝓘(ℝ, E2) z).symm w.1) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) w (p1hk2_symm_smooth z _) e1.contMDiff.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, E2 × (E3 × E2) × Q) p1I3 ∞
      (fun w : E2 × (E3 × E2) × Q => c w.2.2 ((extChartAt 𝓘(ℝ, E2) z).symm w.1)) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) (g := fun q : Q × S2 => c q.1 q.2)
      (f := fun w : E2 × (E3 × E2) × Q =>
        ((w.2.2, (extChartAt 𝓘(ℝ, E2) z).symm w.1) : Q × S2)) w (hc _ hκ _)
      (e2.contMDiff.contMDiffAt.prodMk h2)
  have h4 : ContMDiffAt 𝓘(ℝ, E2 × (E3 × E2) × Q) 𝓘(ℝ, E2) ∞
      (fun w : E2 × (E3 × E2) × Q => p1ng1Pz p1Std z (w.1, w.2.1)) w :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2 × E3 × E2)) (g := p1ng1Pz p1Std z) w
      (p1ng1_contMDiffAt_Pz p1Std z hw) e3.contMDiff.contMDiffAt
  exact p1hd_mob_smoothAt h3 h4

include hΛ hc in
lemma p1hw_isOpen_Wz (z t : S2) : IsOpen (p1hwWz c Λ z t) := by
  have hKE : Continuous fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2 :=
    continuous_iff_continuousAt.2 fun q => (contMDiffAt_p1nnKE q.1 q.2.1 q.2.2).continuousAt
  have h0 : Continuous fun w : E2 × (E3 × E2) × Q =>
      (((extChartAt 𝓘(ℝ, E2) z).symm w.1, w.2.1) : S2 × E3 × E2) :=
    ((p1hk2_symm_smooth z).continuous.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)
  have hK : Continuous fun w : E2 × (E3 × E2) × Q =>
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1.1 w.2.1.2 := by
    have h := hKE.comp h0
    exact h
  have h1 : IsOpen {w : E2 × (E3 × E2) × Q |
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1.1 w.2.1.2 ≠ 0 ∧ w.2.2 ∈ Λ} :=
    (isOpen_ne_fun hK continuous_const).inter
      (hΛ.preimage (continuous_snd.comp continuous_snd))
  have h2 : ContinuousOn (p1hwPz c z) {w : E2 × (E3 × E2) × Q |
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1.1 w.2.1.2 ≠ 0 ∧ w.2.2 ∈ Λ} := fun w hw => by
    have h3 := (p1hw_contMDiffAt_Pz hc z hw.1 hw.2).continuousAt
    exact h3.continuousWithinAt
  exact h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) t)

include hc in
lemma p1hw_contDiffOn_Wz (z t : S2) :
    ContDiffOn ℝ ∞ (fun w => extChartAt 𝓘(ℝ, E2) t (p1hwPz c z w)) (p1hwWz c Λ z t) := by
  intro w hw
  have h1 := ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) t) w
    (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hw.2))
    (p1hw_contMDiffAt_Pz hc z hw.1.1 hw.1.2)
  exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt

/-! ## 2. The moved point -/

include hG h1 hΛ hc in
/-- **The moved point near `(κ₀, x₀)`.** -/
theorem p1hw_moved {κ₀ : Q} (hκ₀ : κ₀ ∈ Λ) (hc₀ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (c κ₀)) {x₀ : EU 0}
    {q t : S2} (hq2 : q ≠ pt 2) (ht : UU (c κ₀) x₀ q = t)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (UU (c κ₀) x₀) q)) :
    ∃ (O : Set (((ScBanach.const Q).prod EU) 0)) (w : ((ScBanach.const Q).prod EU) 0 → ℂ),
      IsOpen O ∧ (κ₀, x₀) ∈ O ∧ IsScSmooth (F := ScBanach.const ℂ) O w ∧
      p1ttU (w (κ₀, x₀)) = q ∧ ∀ v ∈ O, UU (c v.1) v.2 (p1ttU (w v)) = t := by
  obtain ⟨H, z, B, X₀, hH1, hBo, hX₀B, hX₀Q, hBH, hRd, hRr⟩ :=
    p1ng1_exists_reading hA δ h0 hmono hD hG h1 hq2
  set R := p1ng1RAZ hA δ h0 hmono hD H z with hR
  let S' : ScBanach := (ScBanach.const Q).prod EU
  let R' : S' 0 → E2 → (E3 × E2) × Q := fun v X => (R v.2 X, v.1)
  set Φ : E2 × (E3 × E2) × Q → E2 := fun w => extChartAt 𝓘(ℝ, E2) t (p1hwPz c z w) with hΦ
  have hWo := p1hw_isOpen_Wz hΛ hc z t
  have hval : ∀ v : S' 0, ∀ X ∈ B, p1hwPz c z (X, R' v X) =
      UU (c v.1) v.2 ((extChartAt 𝓘(ℝ, E2) z).symm X) := fun v X hX =>
    (p1hk2_val hA δ h0 hmono hD (c v.1) hH1 z v.2 (hBH X hX)).2
  have hW₀ : (X₀, R' (κ₀, x₀) X₀) ∈ p1hwWz c Λ z t := by
    refine ⟨⟨(p1hk2_val hA δ h0 hmono hD (c κ₀) hH1 z x₀ (hBH X₀ hX₀B)).1, hκ₀⟩, ?_⟩
    rw [hval (κ₀, x₀) X₀ hX₀B, hX₀Q]
    change UU (c κ₀) x₀ q ∈ _
    rw [ht]
    exact mem_extChartAt_source t
  -- the derivative
  have hinj₀ := p1hk2_read_inj hX₀Q (p1hk2_mdiff hA δ h0 hmono hD hG h1 hc₀ x₀ hq2)
    (t := t) (by rw [ht]; exact mem_extChartAt_source t) hinj
  have hev : (fun X => Φ (X, R' (κ₀, x₀) X)) =ᶠ[𝓝 X₀]
      fun X => extChartAt 𝓘(ℝ, E2) t (UU (c κ₀) x₀ ((extChartAt 𝓘(ℝ, E2) z).symm X)) := by
    filter_upwards [hBo.mem_nhds hX₀B] with X hX
    change extChartAt 𝓘(ℝ, E2) t _ = extChartAt 𝓘(ℝ, E2) t _
    rw [hval (κ₀, x₀) X hX]
  rw [← hev.fderiv_eq] at hinj₀
  -- the coordinate `1/χ` at the moved point
  have hcs := p1hk2_symm_smooth z
  have hop : IsOpen {X : E2 | (extChartAt 𝓘(ℝ, E2) z).symm X ≠ pt 2} :=
    isOpen_compl_singleton.preimage hcs.continuous
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hop X₀ (by rw [mem_ofPred_eq, hX₀Q]; exact hq2)
  have hZ : ∀ X, ‖X - X₀‖ < r →
      ContDiffAt ℝ ∞ (fun X => p1ttUi ((extChartAt 𝓘(ℝ, E2) z).symm X)) X := fun X hX => by
    have h1 : (extChartAt 𝓘(ℝ, E2) z).symm X ≠ pt 2 := hrb (by rwa [mem_ball, dist_eq_norm])
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := p1ttUi) X
      (contMDiffAt_p1ttUi h1) hcs.contMDiffAt)
  -- the reading with the parameter
  have hBd : IsOpen (famDom EU B) := hBo.preimage continuous_fst
  have hBd' : IsOpen (famDom S' B) := hBo.preimage continuous_fst
  have hRd' : IsScSmooth (F := ScBanach.const ((E3 × E2) × Q)) (famDom S' B)
      fun v : ((ScBanach.const E2).prod S') 0 => R' v.2 v.1 := by
    have hd := p1nsi_isScDomain hBd'
    have a1 : IsScSmooth (F := ScBanach.const E2) (famDom S' B)
        fun v : ((ScBanach.const E2).prod S') 0 => v.1 :=
      ((ScBanach.const E2).prodFstOp S').isScSmooth hd
    have a2 : IsScSmooth (F := S') (famDom S' B)
        fun v : ((ScBanach.const E2).prod S') 0 => v.2 :=
      ((ScBanach.const E2).prodSndOp S').isScSmooth hd
    have a3 : IsScSmooth (F := EU) (famDom S' B)
        fun v : ((ScBanach.const E2).prod S') 0 => v.2.2 :=
      IsScSmooth.comp hd (p1nsi_isScDomain isOpen_univ)
        (((ScBanach.const Q).prodSndOp EU).isScSmooth (p1nsi_isScDomain isOpen_univ)) a2
        fun _ _ => mem_univ _
    have a4 : IsScSmooth (F := ScBanach.const Q) (famDom S' B)
        fun v : ((ScBanach.const E2).prod S') 0 => v.2.1 :=
      IsScSmooth.comp hd (p1nsi_isScDomain isOpen_univ)
        (((ScBanach.const Q).prodFstOp EU).isScSmooth (p1nsi_isScDomain isOpen_univ)) a2
        fun _ _ => mem_univ _
    have a5 := IsScSmooth.comp hd (p1nsi_isScDomain hBd) hRd (a1.scPair hd a3) fun v hv => hv
    exact a5.scPair hd a4
  have hRdiff : ∀ v : S' 0, ∀ X ∈ B, DifferentiableAt ℝ (R' v) X := fun v X hX =>
    (hRr v.2 X hX).1.prodMk (differentiableAt_const _)
  have hsw : ∀ (v : S' 0) (X : E2), ContinuousAt
      (fun p : S' 0 × E2 => ((p.1.2, p.2) : EU 0 × E2)) (v, X) := fun v X =>
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hRc : ∀ v : S' 0, ∀ X ∈ B, ContinuousAt (fun p : S' 0 × E2 => R' p.1 p.2) (v, X) :=
      fun v X hX => by
    have b1 := ContinuousAt.comp (g := fun p : EU 0 × E2 => R p.1 p.2)
      (f := fun p : S' 0 × E2 => ((p.1.2, p.2) : EU 0 × E2)) (x := (v, X))
      (hRr v.2 X hX).2.1 (hsw v X)
    exact b1.prodMk (continuous_fst.comp continuous_fst).continuousAt
  have hRc' : ∀ v : S' 0, ∀ X ∈ B,
      ContinuousAt (fun p : S' 0 × E2 => fderiv ℝ (R' p.1) p.2) (v, X) := fun v X hX => by
    have b1 := ContinuousAt.comp (g := fun p : EU 0 × E2 => fderiv ℝ (R p.1) p.2)
      (f := fun p : S' 0 × E2 => ((p.1.2, p.2) : EU 0 × E2)) (x := (v, X))
      (hRr v.2 X hX).2.2 (hsw v X)
    have b2 : ContinuousAt (fun p : S' 0 × E2 =>
        (ContinuousLinearMap.inl ℝ (E3 × E2) Q).comp (fderiv ℝ (R p.1.2) p.2)) (v, X) :=
      continuousAt_const.clm_comp b1
    refine b2.congr ?_
    filter_upwards [(hBo.preimage continuous_snd).mem_nhds
      (show (v, X) ∈ (Prod.snd : S' 0 × E2 → E2) ⁻¹' B from hX)] with p hp
    have b3 := ((hRr p.1.2 p.2 hp).1.hasFDerivAt.prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (p.1.1 : Q) p.2)).fderiv
    refine Eq.trans ?_ b3.symm
    ext v <;> simp
  obtain ⟨O, e', v, hO, hx₀O, he, her, hv₀, hvs, -, hvc, hvsc⟩ :=
    p1ng1_sharp (S := S') hBo hRd' hRdiff hRc hRc' hWo (p1hw_contDiffOn_Wz hc z t) hX₀B hW₀
      hinj₀ (r := r / 2) (by positivity)
  have hsol : ∀ x ∈ O, UU (c x.1) x.2 ((extChartAt 𝓘(ℝ, E2) z).symm (v x)) = t := by
    intro x hx
    obtain ⟨-, k1, k2, k3⟩ := hvs x hx
    have k4 := k2.2
    rw [hval x _ k1] at k4
    refine (extChartAt 𝓘(ℝ, E2) t).injOn k4 (mem_extChartAt_source t) ?_
    change extChartAt 𝓘(ℝ, E2) t (p1hwPz c z (v x, R' x (v x))) =
      extChartAt 𝓘(ℝ, E2) t (p1hwPz c z (X₀, R' (κ₀, x₀) X₀)) at k3
    rw [hval x _ k1, hval (κ₀, x₀) _ hX₀B, hX₀Q] at k3
    exact k3.trans (congrArg _ ht)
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
    by rw [hZe _ hx₀O, hv₀, hX₀Q], fun x hx => by rw [hZe x hx]; exact hsol x hx⟩

include hG h1 hΛ hc in
/-- **The moved point for a family of maps `V(s)` on the main sphere.** -/
theorem p1hw_moved_src {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (HV : P1ncFar hA δ h0 hmono hD U s₀ V θ) {l : S 0 → Q}
    (hls : IsScSmooth (F := ScBanach.const Q) U l) (hκ₀ : l s₀ ∈ Λ)
    (hc₀ : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (c (l s₀))) {q t : S2} (hq2 : q ≠ pt 2)
    (ht : p1Mob (c (l s₀) q) (V s₀ q) = t)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun y => p1Mob (c (l s₀) y) (V s₀ y)) q)) :
    ∃ (O : Set (S 0)) (w : S 0 → ℂ), IsOpen O ∧ s₀ ∈ O ∧ O ⊆ U ∧
      IsScSmooth (F := ScBanach.const ℂ) O w ∧ p1ttU (w s₀) = q ∧
      ∀ s ∈ O, p1Mob (c (l s) (p1ttU (w s))) (V s (p1ttU (w s))) = t := by
  have hq1 : p1nsHt q < 1 := not_le.1 fun h => hq2 (p1ng1_eq_pt2_of_ht h)
  obtain ⟨H, hHQ, hH1⟩ := exists_between hq1
  obtain ⟨U', hU', hs₀, hU'U, X, hX, hXV⟩ := HV.ex H hH1
  have hlow : ∀ᶠ y in 𝓝 q, p1nsHt y ≤ H :=
    (contMDiff_p1nsHt.continuous.continuousAt.eventually (gt_mem_nhds hHQ)).mono fun y hy => hy.le
  have hev : UU (c (l s₀)) (X s₀) =ᶠ[𝓝 q] fun y => p1Mob (c (l s₀) y) (V s₀ y) :=
    hlow.mono fun y hy => congrArg (p1Mob (c (l s₀) y)) ((hXV s₀ hs₀).1 y hy)
  obtain ⟨O, w, hO, hO₀, hw, hw₀, hwt⟩ := p1hw_moved hA δ h0 hmono hD hG h1 hΛ hc hκ₀ hc₀
    (x₀ := X s₀) (q := q) (t := t) hq2 (hev.self_of_nhds.trans ht) (by
      rw [hev.mfderiv_eq]; exact hinj)
  have hU'd := p1nsi_isScDomain hU'
  have hφ : IsScSmooth (F := (ScBanach.const Q).prod EU) U' fun s => (l s, X s) :=
    (hls.of_subset hU'd hU'U).scPair hU'd hX
  have hφc : ContinuousOn (fun s => ((l s, X s) : ((ScBanach.const Q).prod EU) 0)) U' :=
    (hφ 0).continuousOn_base
  have hO₁o := hφc.isOpen_inter_preimage hU' hO
  have hO₁d := p1nsi_isScDomain hO₁o
  have hws := IsScSmooth.comp hO₁d (p1nsi_isScDomain hO) hw (hφ.of_subset hO₁d inter_subset_left)
    fun s hs => hs.2
  have hwc := (hws 0).continuousOn_base
  -- the points stay below the height `H`
  have hop : IsOpen {v : ℂ | p1nsHt (p1ttU v) < H} :=
    isOpen_lt (contMDiff_p1nsHt.continuous.comp contMDiff_p1ttU.continuous) continuous_const
  refine ⟨_, fun s => w (l s, X s), hwc.isOpen_inter_preimage hO₁o hop, ⟨⟨hs₀, hO₀⟩, ?_⟩,
    fun s hs => hU'U hs.1.1,
    hws.of_subset (p1nsi_isScDomain (hwc.isOpen_inter_preimage hO₁o hop)) inter_subset_left, hw₀,
    fun s hs => ?_⟩
  · change p1nsHt (p1ttU (w (l s₀, X s₀))) < H
    rw [hw₀]; exact hHQ
  · have h := hwt _ hs.1.2
    exact (congrArg (p1Mob _) ((hXV s hs.1.1).1 _ (le_of_lt hs.2)).symm).trans h

end Read

end GWMemoir
