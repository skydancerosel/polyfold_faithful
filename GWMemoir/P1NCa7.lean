import GWMemoir.P1NCa6

/-!
# The moved points for maps known below every height

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73), for the
transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node.

Let `M_{κ'} ∘ V' = M_κ ∘ V(s₀) ∘ D` on the first sphere.  The points `1/w₀(s)`, `1/w₁(s)` which
`M_κ ∘ V(s)` maps to `κ'₀`, `κ'₁` are sc-smooth in `s`.

* `p1nc1_nondeg`, `p1nc1_moved1`: `GWMemoir.p1tt_nondeg`, `GWMemoir.p1tt_moved1` for a relation near
  the point only, with a section of another atlas on the side of the target;
* **`p1nc1_moved_one`**: one moved point for `V(s)` as in `GWMemoir.P1ncFar`;
* **`p1nc1_moved`**: the two moved points for `V(s)` as in `GWMemoir.P1ncFar`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "EUB" => p1NEuSc hB δ h0 hmono hDB

/-- **The derivative at the moved point is injective**, for a relation near `P`
with a section of another atlas. -/
theorem p1nc1_nondeg {z : S2} {c c' : p1Conf3} {t : S2} {x₀ : EU 0} {x₀' : EUB 0} {X₀ : E2}
    (hd : DifferentiableAt ℝ (p1nnF z c t x₀) X₀) {e : p1Conf3} {P Q : S2}
    (hPQ : p1Mob e P = Q) (hXQ : (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q)
    (hrel : ∀ᶠ y in 𝓝 P, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1Mob e y)))
    {z' : S2} {κ' : E2} (hκ' : (extChartAt 𝓘(ℝ, E2) z').symm κ' = P)
    (hinj : Injective (fderiv ℝ (p1nnF z' c' t x₀') κ')) :
    Injective (fderiv ℝ (p1nnF z c t x₀) X₀) := by
  set θ : E2 → E2 := p1nnV0 z' (e) z with hθ
  have hQ' : p1Mob (e) ((extChartAt 𝓘(ℝ, E2) z').symm κ') = Q := by
    rw [hκ', hPQ]
  have hQs : p1Mob (e) ((extChartAt 𝓘(ℝ, E2) z').symm κ') ∈
      (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [hQ', ← hXQ]; exact s2_symm_mem_source z X₀
  have hθ0 : θ κ' = X₀ := by
    change extChartAt 𝓘(ℝ, E2) z (p1Mob _ _) = X₀
    rw [hQ', ← hXQ]
    exact (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z X₀)
  have hθd : DifferentiableAt ℝ θ κ' :=
    (p1nn_V0_contDiffAt z' (e) z hQs).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (p1nnF z c t x₀) (θ κ') := by
    rw [hθ0]; exact hd
  have hev : p1nnF z' c' t x₀' =ᶠ[𝓝 κ'] p1nnF z c t x₀ ∘ θ := by
    have hcs : Continuous (extChartAt 𝓘(ℝ, E2) z').symm := p1nn_continuous_symm z'
    rw [← hκ'] at hrel
    filter_upwards [(p1nn_continuous_M z' (e)).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hQs), hcs.continuousAt.eventually hrel] with X hX hX'
    have e' : (extChartAt 𝓘(ℝ, E2) z).symm (θ X) =
        p1Mob e ((extChartAt 𝓘(ℝ, E2) z').symm X) :=
      (extChartAt 𝓘(ℝ, E2) z).left_inv hX
    change extChartAt 𝓘(ℝ, E2) t (p1nnU0 c' x₀' (Sum.inl ((extChartAt 𝓘(ℝ, E2) z').symm X))) =
      extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x₀ (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (θ X))))
    rw [e', hX']
  rw [hev.fderiv_eq, fderiv_comp κ' hFd hθd, hθ0] at hinj
  have hsurj : Surjective ((fderiv ℝ (p1nnF z c t x₀) X₀).comp (fderiv ℝ θ κ')) :=
    LinearMap.surjective_of_injective (f := ((fderiv ℝ (p1nnF z c t x₀) X₀).comp
      (fderiv ℝ θ κ')).toLinearMap) hinj
  have h2 : Surjective (fderiv ℝ (p1nnF z c t x₀) X₀) := fun w => by
    obtain ⟨u, hu⟩ := hsurj w
    exact ⟨_, hu⟩
  exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ (p1nnF z c t x₀) X₀).toLinearMap)).2 h2

variable (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)

include hG h1 in
/-- **The moved point near `x₀`**, for a relation near `P`. -/
theorem p1nc1_moved1 {c c' : p1Conf3} {t : S2} {x₀ : EU 0} {x₀' : EUB 0} {e : p1Conf3} {P Q : S2}
    (hPQ : p1Mob e P = Q) (hQ2 : Q ≠ pt 2)
    (hrel : ∀ᶠ y in 𝓝 P, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1Mob e y)))
    (ht : p1nnU0 c x₀ (Sum.inl Q) = t) {z' : S2} {κ' : E2}
    (hκ' : (extChartAt 𝓘(ℝ, E2) z').symm κ' = P)
    (hinj : Injective (fderiv ℝ (p1nnF z' c' t x₀') κ')) :
    P1ttMoved hA δ h0 hmono hD c t x₀ Q := by
  obtain ⟨H, z, B, X₀, hH1, hBo, hX₀B, hX₀Q, hBH, hRd, hRr⟩ :=
    p1ng1_exists_reading hA δ h0 hmono hD hG h1 hQ2
  set R := p1ng1RAZ hA δ h0 hmono hD H z with hR
  set Φ : E2 × E3 × E2 → E2 := fun w => extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z w) with hΦ
  have hWo := isOpen_p1ng1Wz c z t
  have hval : ∀ x, ∀ X ∈ B, p1ng1Pz c z (X, R x X) =
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) := fun x X hX =>
    (p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x (hBH X hX)).2
  have hW₀ : (X₀, R x₀ X₀) ∈ p1ng1Wz c z t := by
    refine ⟨(p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x₀ (hBH X₀ hX₀B)).1, ?_⟩
    rw [hval x₀ X₀ hX₀B, hX₀Q, ht]
    exact mem_extChartAt_source t
  -- the derivative
  have hev : (fun X => Φ (X, R x₀ X)) =ᶠ[𝓝 X₀] p1nnF z c t x₀ := by
    filter_upwards [hBo.mem_nhds hX₀B] with X hX
    change extChartAt 𝓘(ℝ, E2) t _ = extChartAt 𝓘(ℝ, E2) t _
    rw [hval x₀ X hX]
  have hd : DifferentiableAt ℝ (p1nnF z c t x₀) X₀ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    have h2 := ((contDiffOn_p1ng1Wz c z t).contDiffAt (hWo.mem_nhds hW₀)).differentiableAt
      (by simp)
    exact DifferentiableAt.comp (g := Φ) (f := fun X => (X, R x₀ X)) X₀ h2
      (differentiableAt_id.prodMk (hRr x₀ X₀ hX₀B).1)
  have hinj₀ := p1nc1_nondeg hA δ h0 hmono hD hB hDB hd hPQ hX₀Q hrel hκ' hinj
  rw [← hev.fderiv_eq] at hinj₀
  -- the coordinate `1/χ` at the moved point
  have hcs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm := fun X =>
    (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))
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
      (fun x X hX => (hRr x X hX).2.2) hWo (contDiffOn_p1ng1Wz c z t) hX₀B hW₀ hinj₀
      (r := r / 2) (by positivity)
  have hsol : ∀ x ∈ O, p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (v x))) = t := by
    intro x hx
    obtain ⟨-, k1, k2, k3⟩ := hvs x hx
    have k4 := k2.2
    rw [hval x _ k1] at k4
    refine (extChartAt 𝓘(ℝ, E2) t).injOn k4 (mem_extChartAt_source t) ?_
    change extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z (v x, R x (v x))) =
      extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z (X₀, R x₀ X₀)) at k3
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
  exact ⟨O, v, _, hO, hx₀O, hvc, hvsc, p1nex_contDiff_Ze hr hZ, by rw [hZe x₀ hx₀O, hv₀, hX₀Q],
    fun x hx => by rw [hZe x hx]; exact hsol x hx⟩

include hG h1 in
/-- **The moved point** of `e_i`, `i ≠ 2`, for maps `V(s)` given below every height. -/
theorem p1nc1_moved_one {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (HV : P1ncFar hA δ h0 hmono hD U s₀ V θ) {κ κ' e : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) {x₀' : EUB 0} {i : Fin 3} (hi : i ≠ 2)
    (hrel : ∀ᶠ y in 𝓝 (pt i), p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x₀') (Sum.inl y) =
      p1ng1Tg κ κ' (V s₀ (p1Mob e y)))
    (hfix : p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x₀') (Sum.inl (pt i)) = pt i)
    (hn : ∃ (z : S2) (k : E2), (extChartAt 𝓘(ℝ, E2) z).symm k = pt i ∧
      Injective (fderiv ℝ (p1nnF z κ' (p1Pt κ' i) x₀') k)) :
    ∃ (U' : Set (S 0)) (w : S 0 → ℂ), IsOpen U' ∧ s₀ ∈ U' ∧
      U' ⊆ U ∧ IsScSmooth (F := ScBanach.const ℂ) U' w ∧ p1ttU (w s₀) = p1Mob e (pt i) ∧
      ∀ s ∈ U', p1ng1Tg κ κ' (V s (p1ttU (w s))) = pt i := by
  have hTg : ∀ {u v : S2}, p1ng1Tg κ κ' u = v ↔ p1Mob κ u = p1Mob κ' v := fun {u v} => by
    rw [p1ng1Tg]
    exact ⟨fun h => by rw [← h, p1Mob_p1MobInv], fun h => by rw [h, p1MobInv_p1Mob]⟩
  have hne : p1Mob e (pt i) ≠ pt 2 := fun h =>
    hi (pt_injective (p1Mob_injective e (h.trans he2.symm)))
  obtain ⟨H, hH, hH1⟩ := exists_between (p1ng1_ht_lt_one hne)
  obtain ⟨U₁, hU₁o, hs₁, hU₁U, X, hXs, hX⟩ := HV.ex H hH1
  obtain ⟨z', k', hk', hinj⟩ := hn
  have hU0 : ∀ s ∈ U₁, ∀ y, p1nsHt y ≤ H →
      p1nnU0 κ (X s) (Sum.inl y) = p1Mob κ (V s y) := fun s hs y hy =>
    congrArg (p1Mob κ) ((hX s hs).1 y hy)
  have hlow : ∀ᶠ y in 𝓝 (pt i), p1nsHt (p1Mob e y) < H :=
    (contMDiff_p1nsHt.continuous.comp (p1mx_continuous_mob e)).continuousAt.eventually
      (gt_mem_nhds hH)
  have hrel' : ∀ᶠ y in 𝓝 (pt i), p1nnU0 κ' x₀' (Sum.inl y) =
      p1nnU0 κ (X s₀) (Sum.inl (p1Mob e y)) := by
    filter_upwards [hrel, hlow] with y h1 h2
    rw [hU0 s₀ hs₁ _ h2.le]
    exact (hTg.1 h1.symm).symm
  have ht : p1nnU0 κ (X s₀) (Sum.inl (p1Mob e (pt i))) = p1Pt κ' i := by
    rw [← hrel'.self_of_nhds, ← p1Mob_eval]
    exact congrArg (p1Mob κ') (hfix)
  obtain ⟨O, v, Z, hO, hO₀, hvc, hvs, hZ, hb, hv⟩ := p1nc1_moved1 hA δ h0 hmono hD hB hDB hG h1
    (P := pt i) rfl hne hrel' ht hk' hinj
  have hXc : ContinuousOn X U₁ := hXs.isSc1.isSc0.continuousOn_base
  have hUo := hXc.isOpen_inter_preimage hU₁o hO
  have hUd := p1nsi_isScDomain hUo
  have hws : IsScSmooth (F := ScBanach.const ℂ) (U₁ ∩ X ⁻¹' O) fun s => Z (v (X s)) :=
    p1cc_sm_comp hZ hUo (IsScSmooth.comp hUd (p1nsi_isScDomain hO) hvs
      (hXs.of_subset hUd inter_subset_left) fun s hs => hs.2)
  have hwc : ContinuousOn (fun s => Z (v (X s))) (U₁ ∩ X ⁻¹' O) :=
    hws.isSc1.isSc0.continuousOn_base
  have hcU : Continuous fun u : ℂ => p1nsHt (p1ttU u) :=
    contMDiff_p1nsHt.continuous.comp contMDiff_p1ttU.continuous
  refine ⟨(U₁ ∩ X ⁻¹' O) ∩ (fun s => Z (v (X s))) ⁻¹' {u | p1nsHt (p1ttU u) < H},
    fun s => Z (v (X s)), hwc.isOpen_inter_preimage hUo (isOpen_lt hcU continuous_const),
    ⟨⟨hs₁, hO₀⟩, by change p1nsHt (p1ttU (Z (v (X s₀)))) < H; rw [hb]; exact hH⟩,
    fun s hs => hU₁U hs.1.1, hws.of_subset (p1nsi_isScDomain
      (hwc.isOpen_inter_preimage hUo (isOpen_lt hcU continuous_const))) inter_subset_left, hb,
    fun s hs => ?_⟩
  have h2 := hv (X s) hs.1.2
  rw [hU0 s hs.1.1 _ (le_of_lt hs.2), ← p1Mob_eval] at h2
  exact hTg.2 h2

include hG h1 in
/-- **The two moved points** for maps `V(s)` given below every height. -/
theorem p1nc1_moved {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (HV : P1ncFar hA δ h0 hmono hD U s₀ V θ) {κ κ' e : p1Conf3}
    (he2 : p1Mob e (pt 2) = pt 2) {x₀' : EUB 0}
    (hrel : ∀ i : Fin 3, i ≠ 2 → ∀ᶠ y in 𝓝 (pt i),
      p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x₀') (Sum.inl y) =
        p1ng1Tg κ κ' (V s₀ (p1Mob e y)))
    (hfix : ∀ i : Fin 3, i ≠ 2 → p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x₀')
      (Sum.inl (pt i)) = pt i)
    (hn : ∀ i : Fin 3, i ≠ 2 → ∃ (z : S2) (k : E2), (extChartAt 𝓘(ℝ, E2) z).symm k = pt i ∧
      Injective (fderiv ℝ (p1nnF z κ' (p1Pt κ' i) x₀') k)) :
    ∃ (U' : Set (S 0)) (w : S 0 → ℂ × ℂ), IsOpen U' ∧ s₀ ∈ U' ∧ U' ⊆ U ∧
      IsScSmooth (F := ScBanach.const (ℂ × ℂ)) U' w ∧ (w s₀).1 ≠ (w s₀).2 ∧
      p1Mob e (pt 0) = p1ttU (w s₀).1 ∧ p1Mob e (pt 1) = p1ttU (w s₀).2 ∧
      ∀ s ∈ U', p1ng1Tg κ κ' (V s (p1ttU (w s).1)) = pt 0 ∧
        p1ng1Tg κ κ' (V s (p1ttU (w s).2)) = pt 1 := by
  have key := fun (i : Fin 3) (hi : i ≠ 2) =>
    p1nc1_moved_one hA δ h0 hmono hD hB hDB hG h1 HV he2 hi
    (hrel i hi) (hfix i hi) (hn i hi)
  obtain ⟨U₀, w₀, o0, m0, u0, s0, b0, p0⟩ := key 0 (by decide)
  obtain ⟨U₁, w₁, o1, m1, u1, s1, b1, p1⟩ := key 1 (by decide)
  have hd := p1nsi_isScDomain (o0.inter o1)
  refine ⟨U₀ ∩ U₁, fun s => (w₀ s, w₁ s), o0.inter o1, ⟨m0, m1⟩, fun s hs => u0 hs.1, ?_,
    fun h => ?_, b0.symm, b1.symm, fun s hs => ⟨p0 s hs.1, p1 s hs.2⟩⟩
  · have e1 := p1cc_sm_comp (f := fun v : ℂ => (v, (0 : ℂ))) (by fun_prop) (o0.inter o1)
      (s0.of_subset hd inter_subset_left)
    have e2 := p1cc_sm_comp (f := fun v : ℂ => ((0 : ℂ), v)) (by fun_prop) (o0.inter o1)
      (s1.of_subset hd inter_subset_right)
    refine IsScSmooth.congr hd (fun s _ => ?_) (e1.add hd e2)
    change (w₀ s + 0, 0 + w₁ s) = _
    rw [add_zero, zero_add]
  · have h2 : p1Mob e (pt 0) = p1Mob e (pt 1) := by rw [← b0, ← b1]; exact congrArg p1ttU h
    exact absurd (pt_injective (p1Mob_injective e h2)) (by decide)

end Moved

end GWMemoir
