import SFT.Building.StraightenSplitJoin

/-!
# Decomposition of glued surfaces: a cylinder which is kept

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

A component of a glued surface which is glued from cylinders only, with a free end `g₁(0)` on the cylinder `C`. After the removal of the other cylinders `Θ` is a bijection of `C` onto this component.

* **`EndDiscs.IsCyl.disjoint_of_sep`**: if no point outside of the cylinders is mapped to the component of `Θ(g₁(0))`, then nothing is glued at `C`.
* **`EndDiscs.IsCyl.image_eq`**: then `Θ` is injective on `C`, and `Θ(C)` is the component.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric

noncomputable section

namespace SFT

variable {S T E : Type} {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} {C : Set S} {e₁ e₂ : E} {g₁ g₂ : ℂ → S} {s : ℂ}

/-- The coordinate at `e₂` in the parameter `t` of `g₁`. -/
theorem EndDiscs.IsCyl.val_other (hC : 𝔇.IsCyl C e₁ e₂ g₁ g₂ s) (hd : Disjoint (𝔇.D e₁) (𝔇.D e₂)) {t : ℂ} (ht : g₁ t ∈ 𝔇.D e₂) : t ≠ 0 ∧ 𝔇.h e₂ (g₁ t) = s * t⁻¹ := by
  have h0 : t ≠ 0 := by
    rintro rfl
    exact Set.disjoint_left.1 hd ((hC.disc₁ 0).2 (by rw [mul_zero, norm_zero]; exact one_pos)) ht
  have h1 : g₁ t = g₂ t⁻¹ := (hC.eq_iff t t⁻¹).2 (mul_inv_cancel₀ h0)
  refine ⟨h0, ?_⟩
  rw [h1] at ht ⊢
  exact hC.val₂ _ ((hC.disc₂ _).1 ht)

/-- **Nothing is glued at the cylinder `C`**, if the points of the other discs, as far as `|h_e| > m`, are not mapped to the component of `Θ(g₁(0))`. -/
theorem EndDiscs.IsCyl.disjoint_of_sep [TopologicalSpace S] [TopologicalSpace T] (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 𝔇.IsCyl C e₁ e₂ g₁ g₂ s) (hd : Disjoint (𝔇.D e₁) (𝔇.D e₂)) (hg : Continuous g₁)
    (hΘ : ContinuousOn Θ (𝔓.dom 𝔇 r U)) (hCU : C ⊆ U) (h₁ : e₁ ∈ 𝔓.A → 𝔓.c e₁ = 0) (hoff : ∀ e ∈ 𝔓.A, e ≠ e₁ → e ≠ e₂ → Disjoint (𝔇.D e) C) {m : ℝ} (hm : m < r)
    (hsep : ∀ e ∈ 𝔓.A, e ≠ e₁ → e ≠ e₂ → ∀ q ∈ 𝔇.D e, m < ‖𝔇.h e q‖ → Θ q ∉ connectedComponent (Θ (g₁ 0))) : ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → Disjoint (𝔇.D e) C := by
  intro e he h0
  by_cases a1 : e = e₁
  · exact absurd (h₁ (a1 ▸ he)) (a1 ▸ h0)
  by_cases a2 : e = e₂
  swap
  · exact hoff e he a1 a2
  subst a2
  exfalso
  have hσ := H.pairs.mem e he
  have hcσ := H.pairs.c_σ e he
  have b2 : 𝔓.σ e ≠ e := H.pairs.ne e he
  have b1 : 𝔓.σ e ≠ e₁ := fun h => h0 (hcσ.symm.trans ((congrArg 𝔓.c h).trans (h₁ (h ▸ hσ))))
  have hc0 : 0 < ‖𝔓.c e‖ := norm_pos_iff.2 h0
  have hcr : ‖𝔓.c e‖ / r < r := by rw [div_lt_iff₀ hr, ← sq]; exact H.pairs.c_lt e he
  -- a point of the other disc, and its partner on `C`
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hm hcr)
  have hxc : ‖𝔓.c e‖ / r < x := (le_max_right _ _).trans_lt hx1
  have hx0 : 0 < x := (div_pos hc0 hr).trans hxc
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
  obtain ⟨q, hq, hqx⟩ := H.discs.onto _ hσ (x : ℂ) (by rw [hxn]; exact hx2.trans_le hr1)
  have hy : ‖𝔓.c e / (x : ℂ)‖ < r := by rw [norm_div, hxn, div_lt_iff₀ hx0]; rwa [div_lt_iff₀ hr, mul_comm] at hxc
  obtain ⟨p, hp, hpy⟩ := H.discs.onto _ he (𝔓.c e / (x : ℂ)) (hy.trans_le hr1)
  have hpC : p ∈ C := hC.sub₂ hp
  have hpd : ‖𝔓.c e‖ < r * ‖𝔇.h e p‖ := by
    rw [hpy, norm_div, hxn, mul_div_assoc', lt_div_iff₀ hx0, mul_comm r]
    exact mul_lt_mul_of_pos_left hx2 hc0
  have hqd : q ∈ 𝔓.dom 𝔇 r U := ⟨H.discs.sub _ hσ hq, fun e' he' _ hq' => by
    obtain rfl := H.discs.disj _ hσ _ he' q hq hq'
    rw [hcσ, hqx, hxn]; rwa [div_lt_iff₀ hr, mul_comm] at hxc⟩
  -- the points of `C` between `g₁(0)` and `p`
  obtain ⟨t₀, rfl⟩ : ∃ t, p = g₁ t := by
    rcases hC.cover₁ p hpC with h | h
    · exfalso
      have h2 : 𝔇.h e (g₂ 0) = s * 0 := hC.val₂ 0 (by rw [mul_zero, norm_zero]; exact one_pos)
      rw [h, h2, mul_zero] at hpy
      exact div_ne_zero h0 hxC hpy.symm
    · exact h
  obtain ⟨ht₀, hv₀⟩ := hC.val_other hd hp
  have hball : ∀ t ∈ closedBall (0 : ℂ) ‖t₀‖, g₁ t ∈ 𝔓.dom 𝔇 r U := fun t ht => by
    have ht : ‖t‖ ≤ ‖t₀‖ := mem_closedBall_zero_iff.1 ht
    refine ⟨hCU (hC.mem₁ t), fun e' he' h0' ht' => ?_⟩
    by_cases c1 : e' = e₁
    · exact absurd (h₁ (c1 ▸ he')) (c1 ▸ h0')
    by_cases c2 : e' = e
    swap
    · exact absurd (hC.mem₁ t) (Set.disjoint_left.1 (hoff e' he' c1 c2) ht')
    subst c2
    obtain ⟨d0, dv⟩ := hC.val_other hd ht'
    refine hpd.trans_le (mul_le_mul_of_nonneg_left ?_ hr.le)
    rw [hv₀, dv, norm_mul, norm_mul, norm_inv, norm_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (norm_pos_iff.2 d0) ht) (norm_nonneg s)
  have hpm : t₀ ∈ closedBall (0 : ℂ) ‖t₀‖ := mem_closedBall_zero_iff.2 le_rfl
  have heq : Θ (g₁ t₀) = Θ q := (H.eq_iff _ (hball t₀ hpm) q hqd).2 (Or.inr ⟨e, he, h0, ⟨hp, by rw [hpy]; exact hy⟩, ⟨hq, by rw [hqx, hxn]; exact hx2⟩, by rw [hpy, hqx, div_mul_cancel₀ _ hxC]⟩)
  refine hsep _ hσ b1 b2 q hq (by rw [hqx, hxn]; exact (le_max_left _ _).trans_lt hx1) ?_
  rw [← heq]
  have hcon : ContinuousOn (fun t => Θ (g₁ t)) (closedBall 0 ‖t₀‖) := hΘ.comp hg.continuousOn fun t ht => hball t ht
  exact ((convex_closedBall (0 : ℂ) ‖t₀‖).isPreconnected.image _ hcon).subset_connectedComponent ⟨0, mem_closedBall_self (norm_nonneg _), rfl⟩ ⟨t₀, hpm, rfl⟩

/-- **`Θ` is a bijection of the cylinder `C` onto a component**, if nothing is glued at `C`. -/
theorem EndDiscs.IsCyl.image_eq [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S] [T2Space T] (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hC : 𝔇.IsCyl C e₁ e₂ g₁ g₂ s) (hΘ : ContinuousOn Θ (𝔓.dom 𝔇 r U)) (hCU : C ⊆ U) (hCc : IsClosed C) (hCp : IsPreconnected C)
    (ho : IsOpen (Θ '' C)) (h : ∀ e ∈ 𝔓.A, 𝔓.c e ≠ 0 → Disjoint (𝔇.D e) C) : C ⊆ 𝔓.dom 𝔇 r U ∧ InjOn Θ C ∧ Θ '' C = connectedComponent (Θ (g₁ 0)) := by
  have hd : C ⊆ 𝔓.dom 𝔇 r U := fun p hp => ⟨hCU hp, fun e he h0 hpe => absurd hp (Set.disjoint_left.1 (h e he h0) hpe)⟩
  have hcon := hΘ.mono hd
  refine ⟨hd, fun p hp q hq hpq => ?_, Subset.antisymm ?_ ?_⟩
  · rcases (H.eq_iff p (hd hp) q (hd hq)).1 hpq with h1 | ⟨e, he, h0, ⟨h1, -⟩, -⟩
    · exact h1
    · exact absurd hp (Set.disjoint_left.1 (h e he h0) h1)
  · exact (hCp.image Θ hcon).subset_connectedComponent (mem_image_of_mem Θ (hC.mem₁ 0))
  · exact IsClopen.connectedComponent_subset (s := Θ '' C) ⟨(hCc.isCompact.image_of_continuousOn hcon).isClosed, ho⟩ (mem_image_of_mem Θ (hC.mem₁ 0))

end SFT
