import GWMemoir.P1Hv5
import GWMemoir.P1Hk5
import GWMemoir.P1Hu4

/-!
# The target maps through a diffeomorphism of the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.3 and Theorem 3.13.  Let
`ψ` be a diffeomorphism of `S²`.  The maps `ψ ∘ u` of the stable maps `u` are compared with the
stable maps of the charts.

* `P1ksRel ψ α β`: there is an isomorphism `f` of the domains with `β.u ∘ f = ψ ∘ α.u`; it is the
  existence of an isomorphism for `ψ = id`, symmetric with `ψ⁻¹`, and compatible with isomorphisms;
* `p1ksG ψ c c' cf`: the target maps `M_{c'(y)}⁻¹ ∘ ψ ∘ M_{c(M_κ y)}`; `p1ksG_smooth`: smooth in all
  variables; **`p1ks_near`**, **`p1ks_ccNear`**: where the families are constant it is one smooth
  map, so the lifts of `GWMemoir.P1He6` and `GWMemoir.P1He12` apply;
* **`p1ks_cut`**: the relation of two twisted glued maps through `ψ`, at one point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The relation -/

section Rel

variable {d : ℝ} {α α' β β' : StableMap omS2 3 3 d}

/-- **The relation `β ≅ ψ ∘ α`**: an isomorphism `f` of the domains with `β.u ∘ f = ψ ∘ α.u`. -/
def P1ksRel (ψ : S2 → S2) (α β : StableMap omS2 3 3 d) : Prop :=
  ∃ f : α.dom.Iso β.dom, ∀ y, β.u (f.φ y) = ψ (α.u y)

/-- For `ψ = id` this is the existence of an isomorphism. -/
lemma p1ks_rel_id : P1ksRel id α β ↔ Nonempty (α.Iso β) :=
  ⟨fun ⟨f, h⟩ => ⟨⟨f, h⟩⟩, fun ⟨f⟩ => ⟨f.φ, f.comm⟩⟩

/-- Isomorphisms on both sides, and the composition of the maps of `S²`. -/
theorem P1ksRel.comp {ψ ψ' : S2 → S2} {γ : StableMap omS2 3 3 d} (h : P1ksRel ψ α β)
    (h' : P1ksRel ψ' β γ) : P1ksRel (ψ' ∘ ψ) α γ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.trans g, fun y => (hg _).trans (congrArg ψ' (hf y))⟩

lemma P1ksRel.iso_left {ψ : S2 → S2} (h : P1ksRel ψ α β) (f : Nonempty (α'.Iso α)) :
    P1ksRel ψ α' β := (p1ks_rel_id.2 f).comp h

lemma P1ksRel.iso_right {ψ : S2 → S2} (h : P1ksRel ψ α β) (f : Nonempty (β.Iso β')) :
    P1ksRel ψ α β' := h.comp (p1ks_rel_id.2 f)

variable (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

/-- **The relation for `ψ⁻¹`** is the inverse relation. -/
theorem P1ksRel.symm (h : P1ksRel ψ α β) : P1ksRel ψ.symm β α := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun y => ?_⟩
  have h1 := hf (f.symm.φ y)
  have h2 : f.φ (f.symm.φ y) = y := f.φ.apply_symm_apply y
  rw [h2] at h1
  rw [h1]
  exact (ψ.symm_apply_apply _).symm

/-- Two objects which are both `ψ ∘ α` are isomorphic. -/
theorem P1ksRel.iso (h : P1ksRel ψ α β) (h' : P1ksRel ψ α β') : Nonempty (β.Iso β') := by
  have h1 := (h.symm ψ).comp h'
  refine p1ks_rel_id.1 ?_
  have e : (ψ : S2 → S2) ∘ ψ.symm = id := funext fun y => ψ.apply_symm_apply y
  rwa [e] at h1

end Rel

/-! ## 2. The target maps -/

section Change

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]
  (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

/-- The target map between two twists through `ψ`: `M_{c'(y)}⁻¹ ∘ ψ ∘ M_{c(M_κ y)}`. -/
def p1ksG (c c' : S2 → p1Conf3) (cf : Pa → p1Conf3) (κ : Pa) (y w : S2) : S2 :=
  p1MobInv (c' y) (ψ (p1Mob (c (p1Mob (cf κ) y)) w))

/-- The target map for constant families: `M_{c₀'}⁻¹ ∘ ψ ∘ M_{c₀}`. -/
def p1ksg (c₀ c₀' : p1Conf3) (w : S2) : S2 := p1MobInv c₀' (ψ (p1Mob c₀ w))

lemma p1ksg_smooth (c₀ c₀' : p1Conf3) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ksg ψ c₀ c₀') :=
  (contMDiff_p1MobInv_left c₀').comp (ψ.contMDiff.comp (contMDiff_p1Mob_left c₀))

/-- **It is smooth in all variables.** -/
theorem p1ksG_smooth {c c' : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)
    (hc' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c') {Λ : Set Pa} {cf : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) :
    ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => p1ksG ψ c c' cf q.1 q.2.1 q.2.2) (κ, y, w) := by
  intro κ hκ y w
  have hy : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => q.2.1) (κ, y, w) := contMDiffAt_fst.comp (κ, y, w) contMDiffAt_snd
  have hw : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Pa × S2 × S2 => q.2.2) (κ, y, w) := contMDiffAt_snd.comp (κ, y, w) contMDiffAt_snd
  have hκ' : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pa × S2 × S2 => cf q.1) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Pa)) (κ, y, w) (hcf κ hκ) contMDiffAt_fst
  have h3 : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pa × S2 × S2 => c (p1Mob (cf q.1) q.2.1)) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (κ, y, w) (hc _) (p1hd_mob_smoothAt hκ' hy)
  have h5 : ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pa × S2 × S2 => c' q.2.1) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (κ, y, w) (hc' _) hy
  exact p1hd_mobInv_smoothAt h5
    (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (κ, y, w) (ψ.contMDiff _) (p1hd_mob_smoothAt h3 hw))

omit [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] in
/-- Where both families are constant, the target map does not depend on the point. -/
theorem p1ksG_near {c c' : S2 → p1Conf3} {cf : Pa → p1Conf3} {κ : Pa} {y : S2} {c₀ c₀' : p1Conf3}
    (h : c (p1Mob (cf κ) y) = c₀) (h' : c' y = c₀') (w : S2) :
    p1ksG ψ c c' cf κ y w = p1ksg ψ c₀ c₀' w := by
  rw [p1ksG, h, h', p1ksg]

/-- **The change of the target through `ψ` on two spheres with one node.**  `c, d` are the
families of the source on the two spheres, `c', d'` those of the target, constant with the values
`c₀`, `c₀'` near the node; the domain maps `M_{cf κ}`, `M_{cg κ}` keep the node at `κ₀`. -/
theorem p1ks_near {c d c' d' : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)
    (hd : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ d) (hc' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c')
    (hd' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ d') {c₀ c₀' : p1Conf3}
    (hcn : ∀ᶠ y in 𝓝 (pt 2 : S2), c y = c₀) (hdn : ∀ᶠ y in 𝓝 (pt 2 : S2), d y = c₀)
    (hcn' : ∀ᶠ y in 𝓝 (pt 2 : S2), c' y = c₀') (hdn' : ∀ᶠ y in 𝓝 (pt 2 : S2), d' y = c₀')
    {Λ : Set Pa} (hΛ : IsOpen Λ) {cf cg : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
    (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    (hf : p1Mob (cf κ₀) (pt 2) = pt 2) (hg : p1Mob (cg κ₀) (pt 2) = pt 2) :
    ∃ Λ' : Set Pa, Λ' ⊆ Λ ∧ κ₀ ∈ Λ' ∧
      P1heNear (p1ksg ψ c₀ c₀') (p1ksG ψ c c' cf) (p1ksG ψ d d' cg) Λ' := by
  obtain ⟨N₁, hN₁, h₁, e₁⟩ := p1he_near_mob (hcf κ₀ hκ₀) hf hcn
  obtain ⟨N₂, hN₂, h₂, e₂⟩ := p1he_near_mob (hcg κ₀ hκ₀) hg hdn
  refine ⟨Λ ∩ (N₁ ∩ N₂), inter_subset_left, ⟨hκ₀, h₁, h₂⟩, p1ksg_smooth ψ _ _,
    hΛ.inter (hN₁.inter hN₂), p1ksG_smooth ψ hc hc' fun κ hκ => hcf κ hκ.1,
    p1ksG_smooth ψ hd hd' fun κ hκ => hcg κ hκ.1, ?_⟩
  filter_upwards [e₁, e₂, hcn', hdn'] with y a₁ a₂ a₃ a₄ κ hκ w
  exact ⟨p1ksG_near ψ (a₁ κ hκ.2.1) a₃ w, p1ksG_near ψ (a₂ κ hκ.2.2) a₄ w⟩

/-- **The change of the target through `ψ` on the chain `A – B – C`**, with the values
`c₁`, `c₁'` near the node `A ∼ B` and `c₂`, `c₂'` near the node `B ∼ C`. -/
theorem p1ks_ccNear {cA cB cC cA' cB' cC' : S2 → p1Conf3}
    (hA : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cA) (hB : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cB)
    (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cC) (hA' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cA')
    (hB' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cB') (hC' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ cC')
    {c₁ c₂ c₁' c₂' : p1Conf3}
    (nA : ∀ᶠ y in 𝓝 (pt 2 : S2), cA y = c₁) (nB : ∀ᶠ y in 𝓝 (pt 2 : S2), cB y = c₁)
    (nB₂ : ∀ᶠ y in 𝓝 (-pt 2 : S2), cB y = c₂) (nC : ∀ᶠ y in 𝓝 (pt 2 : S2), cC y = c₂)
    (nA' : ∀ᶠ y in 𝓝 (pt 2 : S2), cA' y = c₁') (nB' : ∀ᶠ y in 𝓝 (pt 2 : S2), cB' y = c₁')
    (nB₂' : ∀ᶠ y in 𝓝 (-pt 2 : S2), cB' y = c₂') (nC' : ∀ᶠ y in 𝓝 (pt 2 : S2), cC' y = c₂')
    {Λ : Set Pa} (hΛ : IsOpen Λ) {dA dB dC : Pa → p1Conf3}
    (sA : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ dA κ)
    (sB : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ dB κ)
    (sC : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ dC κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    (fA : p1Mob (dA κ₀) (pt 2) = pt 2) (fB : p1Mob (dB κ₀) (pt 2) = pt 2)
    (fB₂ : p1Mob (dB κ₀) (-pt 2) = -pt 2) (fC : p1Mob (dC κ₀) (pt 2) = pt 2) :
    ∃ Λ' : Set Pa, Λ' ⊆ Λ ∧ κ₀ ∈ Λ' ∧
      P1heCcNear (p1ksg ψ c₁ c₁') (p1ksg ψ c₂ c₂')
        (p1ksG ψ cA cA' dA) (p1ksG ψ cB cB' dB) (p1ksG ψ cC cC' dC) Λ' := by
  obtain ⟨N₁, hN₁, h₁, e₁⟩ := p1he_near_mob (sA κ₀ hκ₀) fA nA
  obtain ⟨N₂, hN₂, h₂, e₂⟩ := p1he_near_mob (sB κ₀ hκ₀) fB nB
  obtain ⟨N₃, hN₃, h₃, e₃⟩ := p1he_near_mob (sB κ₀ hκ₀) fB₂ nB₂
  obtain ⟨N₄, hN₄, h₄, e₄⟩ := p1he_near_mob (sC κ₀ hκ₀) fC nC
  have hR : Tendsto gwIso_R (𝓝 (pt 2 : S2)) (𝓝 (-pt 2)) := by
    have h := (gwIso_R.continuous.tendsto (pt 2 : S2))
    rwa [gwIso_R_pt2] at h
  refine ⟨Λ ∩ ((N₁ ∩ N₂) ∩ (N₃ ∩ N₄)), inter_subset_left, ⟨hκ₀, ⟨h₁, h₂⟩, h₃, h₄⟩,
    p1ksg_smooth ψ _ _, p1ksg_smooth ψ _ _,
    hΛ.inter ((hN₁.inter hN₂).inter (hN₃.inter hN₄)), p1ksG_smooth ψ hA hA' fun κ hκ => sA κ hκ.1,
    p1ksG_smooth ψ hB hB' fun κ hκ => sB κ hκ.1, p1ksG_smooth ψ hC hC' fun κ hκ => sC κ hκ.1, ?_,
      ?_⟩
  · filter_upwards [e₁, e₂, nA', nB'] with y a₁ a₂ a₃ a₄ κ hκ w
    exact ⟨p1ksG_near ψ (a₁ κ hκ.2.1.1) a₃ w, p1ksG_near ψ (a₂ κ hκ.2.1.2) a₄ w⟩
  · filter_upwards [hR.eventually e₃, e₄, hR.eventually nB₂', nC'] with y a₁ a₂ a₃ a₄ κ hκ w
    exact ⟨p1ksG_near ψ (a₁ κ hκ.2.2.1) a₃ w, p1ksG_near ψ (a₂ κ hκ.2.2.2) a₄ w⟩

omit [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] in
/-- **The relation with the target map `p1ksG`** is the equality of the twisted map of the target
with `ψ` applied to the twisted map of the source. -/
theorem p1ksG_iff {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞} {c c' : S2 → p1Conf3}
    {cf : Pa → p1Conf3} {κ : Pa} {y v w : S2} :
    v = p1ksG ψ c c' cf κ y w ↔ p1Mob (c' y) v = ψ (p1Mob (c (p1Mob (cf κ) y)) w) := by
  rw [p1ksG]
  exact ⟨fun h => by rw [h, p1Mob_p1MobInv], fun h => by rw [← h, p1MobInv_p1Mob]⟩

end Change

/-! ## 3. One neck -/

section Cut

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

include hβ in
/-- **The cut of a twist at one point, through `ψ`.**  `w` is the image of `y`, and `z'` the image
of the partner point `c(a')/y`; the points are small in the coordinate of the sphere to which `y`
does not belong. -/
theorem p1ks_cut {A A' : P1hdTw twoSpheres} {ρ ρ' : ℝ} (hA : P1hfFlat A ρ)
    (hA' : P1hfFlat A' ρ') {a a' : ℂ} (h : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (h' : Real.exp (-Real.pi * glLength a') ≤ ρ') {y w z' : S2}
    (hc : w = p1ng1Inv (nodeSa_c a) z')
    (hd : p1heSide β a' y → z' ≠ -pt 2 ∧ ‖nodeU_chart z'‖ ≤ ρ)
    (hd' : ¬ p1heSide β a' y → w ≠ -pt 2 ∧ ‖nodeU_chart w‖ ≤ ρ) {v v' : S2}
    (h₁ : p1heSide β a' y → p1Mob (A'.c (Sum.inl y)) v' = ψ (p1Mob (A.c (Sum.inl w)) v))
    (h₂ : ¬ p1heSide β a' y → p1Mob (A'.c (Sum.inr (p1ng1Inv (nodeSa_c a') y))) v' =
      ψ (p1Mob (A.c (Sum.inr z')) v)) :
    p1Mob (p1hfC A' a' y) v' = ψ (p1Mob (p1hfC A a w) v) := by
  by_cases hs : p1heSide β a' y
  · obtain ⟨z1, z2⟩ := p1he_side_disc hβ h' hs
    obtain ⟨d1, d2⟩ := hd hs
    have e1 : p1hfC A' a' y = A'.c (Sum.inl y) := p1hfC_main hA' h' (by
      have := p1he_inv_far (a := a') z1 z2
      rwa [p1he_inv_inv] at this)
    have e2 : p1hfC A a w = A.c (Sum.inl w) := p1hfC_main hA h (by
      rw [hc]; exact p1he_inv_far d1 d2)
    rw [e1, e2]; exact h₁ hs
  · obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ h' hs
    obtain ⟨d1, d2⟩ := hd' hs
    have e1 : p1hfC A' a' y = A'.c (Sum.inr (p1ng1Inv (nodeSa_c a') y)) := by
      rw [p1hfC_ghost hA' y1 y2, p1he_theta]
    have e2 : p1hfC A a w = A.c (Sum.inr z') := by
      rw [p1hfC_ghost hA d1 d2, p1he_theta, hc, p1he_inv_inv]
    rw [e1, e2]; exact h₂ hs

end Cut

/-! ## 4. The normal form -/

/-- **The normal form of `ψ ∘ α`** from the normal form of `α`. -/
theorem p1ks_nf {ψ : S2 → S2} {F : twoSpheres.S → S2} {E : S2 → S2} {a : ℂ} {l : Fin 3 → Fin 3}
    {d : ℝ}
    {α γ : StableMap omS2 3 3 d} (h : P1hkNF F E a l α) (hr : P1ksRel ψ α γ) :
    P1hkNF (fun y => ψ (F y)) (fun y => ψ (E y)) a l γ := by
  obtain ⟨g, hg⟩ := hr
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨hz, f, hf⟩ := h.1 ha
    exact ⟨hz, f.trans g, fun y => (hg _).trans (congrArg ψ (hf y))⟩
  · obtain ⟨hQ, f, hf⟩ := h.2 ha
    exact ⟨hQ, f.trans g, fun y => (hg _).trans (congrArg ψ (hf y))⟩

/-- **Every stable map has its image under `ψ`** in the space of stable maps of weight `d`. -/
def P1ksHas (ψ : S2 → S2) (d : ℝ) : Prop :=
  ∀ α : StableMap omS2 3 3 d, ∃ γ : StableMap omS2 3 3 d, P1ksRel ψ α γ

end GWMemoir
