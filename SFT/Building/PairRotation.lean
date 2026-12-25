import SFT.Building.PairCoretraction

/-!
# The coretractions at a pair commute with rotations of the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 8.4; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28; blueprint for the
stable buildings, 8.4.

An isomorphism of the domains maps the disc at a nodal point to the disc at the image by a rotation `(s, t) ↦ (s, t + θ)`, and it may interchange the two points of a pair.

* `nodeCut β a F G`: the map `[w] + β(s - R/2 - 2) (w - [w])` for `w = ⊕_a(F, G)`; `nodeX_cut`, `nodeY_cut`: the coretraction at a nodal pair is given by `nodeCut`, with the two maps in
  either order. **`nodeCut_rotate`**: it commutes with rotations of the two discs, if the gluing parameter is changed accordingly.
* `ifX_params`: the map at one end determines the parameters `c^x` and `m`; **`ifCo_rotate`**: the coretraction at an interface pair commutes with rotations of the two discs. The two pairs
  may have different names; the weighted orbits and the base parametrizations are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {N : ℕ}

/-! ## 1. The nodal pairs -/

section Cut

/-- The map on the neck in terms of two maps in polar coordinates. -/
def nodeNeck (β : ℝ → ℝ) (a : ℂ) (F G : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) : Tgt N :=
  β (p.1 - glLength a / 2) • F p + β (-(p.1 - glLength a / 2)) • G (glLength a - p.1, glTwist a - p.2)

/-- The mean over the middle circle. -/
def nodeMean (β : ℝ → ℝ) (a : ℂ) (F G : ℝ × ℝ → Tgt N) : Tgt N := ofCrd fun i => ∫ t in (0 : ℝ)..1, crd i (nodeNeck β a F G (glLength a / 2, t))

/-- `[w] + β(s - R/2 - 2) (w - [w])`. -/
def nodeCut (β : ℝ → ℝ) (a : ℂ) (F G : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) : Tgt N :=
  nodeMean β a F G + β (p.1 - glLength a / 2 - 2) • (nodeNeck β a F G p - nodeMean β a F G)

/-- A map on the half-cylinder which depends only on `t` modulo `ℤ`. -/
def IsPerSnd (F : ℝ × ℝ → Tgt N) : Prop := ∀ (s : ℝ) (t t' : ℝ), 0 ≤ s → ((t : ℝ) : S¹) = t' → F (s, t) = F (s, t')

variable {β : ℝ → ℝ} {a a' : ℂ} {F G F' G' : ℝ × ℝ → Tgt N}

lemma nodeNeck_swap (p : ℝ × ℝ) : nodeNeck β a G F p = nodeNeck β a F G (glLength a - p.1, glTwist a - p.2) := by
  simp only [nodeNeck, sub_sub_cancel]
  rw [show -(glLength a - p.1 - glLength a / 2) = p.1 - glLength a / 2 by ring, show glLength a - p.1 - glLength a / 2 = -(p.1 - glLength a / 2) by ring, add_comm]

lemma nodeNeck_per (hF : IsPerSnd F) (hG : IsPerSnd G) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ glLength a) {t t' : ℝ} (h : ((t : ℝ) : S¹) = t') : nodeNeck β a F G (s, t) = nodeNeck β a F G (s, t') := by
  simp only [nodeNeck]
  rw [hF s t t' hs h, hG (glLength a - s) (glTwist a - t) (glTwist a - t') (by linarith) (by rw [AddCircle.coe_sub, AddCircle.coe_sub, h])]

lemma nodeMean_swap (hR : 0 ≤ glLength a) (hF : IsPerSnd F) (hG : IsPerSnd G) : nodeMean β a G F = nodeMean β a F G := by
  refine crd_ext fun i => ?_
  rw [nodeMean, nodeMean, crd_ofCrd, crd_ofCrd]
  have hper : Function.Periodic (fun t : ℝ => crd i (nodeNeck β a F G (glLength a / 2, t))) 1 := fun t =>
    congrArg (crd i) (nodeNeck_per hF hG (by linarith) (by linarith) (AddCircle.coe_add_period 1 t))
  have h1 : ∀ t : ℝ, crd i (nodeNeck β a G F (glLength a / 2, t)) = (fun t : ℝ => crd i (nodeNeck β a F G (glLength a / 2, t))) (glTwist a - t) := fun t => by
    rw [nodeNeck_swap]; simp only [show glLength a - glLength a / 2 = glLength a / 2 by ring]
  simp only [h1]
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => crd i (nodeNeck β a F G (glLength a / 2, t))) (glTwist a), sub_zero]
  have h2 := hper.intervalIntegral_add_eq (glTwist a - 1) 0
  rwa [sub_add_cancel, zero_add] at h2

/-- **`nodeCut` commutes with rotations of the two discs.** -/
theorem nodeCut_rotate (hβ : IsCutoff β) (hR : 6 < glLength a) (hl : glLength a' = glLength a) {θ θ' : ℝ} (hϑ : ((glTwist a' : ℝ) : S¹) = (glTwist a : ℝ) - θ - θ') (hF : IsPerSnd F) (hG : IsPerSnd G)
    (hF' : ∀ p : ℝ × ℝ, 0 ≤ p.1 → F' p = F (p.1, p.2 + θ)) (hG' : ∀ p : ℝ × ℝ, 0 ≤ p.1 → G' p = G (p.1, p.2 + θ')) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    nodeCut β a' F' G' p = nodeCut β a F G (p.1, p.2 + θ) := by
  have key : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength a → nodeNeck β a' F' G' p = nodeNeck β a F G (p.1, p.2 + θ) := fun p hp hp' => by
    simp only [nodeNeck]
    rw [hl, hF' p hp, hG' _ (by simp only; linarith)]
    refine congrArg₂ (· + ·) rfl (congrArg _ (hG _ _ _ (by linarith) ?_))
    simp only [AddCircle.coe_add, AddCircle.coe_sub]
    rw [hϑ]; abel
  have hm : nodeMean β a' F' G' = nodeMean β a F G := by
    refine crd_ext fun i => ?_
    rw [nodeMean, nodeMean, crd_ofCrd, crd_ofCrd, hl]
    have hper : Function.Periodic (fun t : ℝ => crd i (nodeNeck β a F G (glLength a / 2, t))) 1 := fun t =>
      congrArg (crd i) (nodeNeck_per hF hG (by linarith) (by linarith) (AddCircle.coe_add_period 1 t))
    have h1 : ∀ t : ℝ, crd i (nodeNeck β a' F' G' (glLength a / 2, t)) = (fun t : ℝ => crd i (nodeNeck β a F G (glLength a / 2, t))) (t + θ) := fun t =>
      congrArg (crd i) (key (glLength a / 2, t) (by simp only; linarith) (by simp only; linarith))
    simp only [h1]
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => crd i (nodeNeck β a F G (glLength a / 2, t))) θ, zero_add]
    have h2 := hper.intervalIntegral_add_eq θ 0
    rwa [zero_add, add_comm] at h2
  rw [nodeCut, nodeCut, hm, hl]
  rcases le_total p.1 (glLength a) with h | h
  · rw [key p hp h]
  · simp only [hβ.zero_of_ge (by linarith : 1 ≤ p.1 - glLength a / 2 - 2), zero_smul]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hβ : IsCutoff β) (h0a : a ≠ 0) (ha : ‖a‖ < 1 / 4) (b : Tgt N) (h : (orbitSc N δ h0 hmono) 0)

lemma isPerSnd_nodeX : IsPerSnd (nodeX b h) := fun s t t' _ ht => by rw [nodeX, nodeX, show upP (s, t) = upP (s, t') from Prod.ext rfl ht]
lemma isPerSnd_nodeY : IsPerSnd (nodeY b h) := fun s t t' _ ht => by
  rw [nodeY, nodeY, show dnP (s, t) = dnP (s, t') from Prod.ext rfl (by simp only [dnP]; rw [AddCircle.coe_neg, AddCircle.coe_neg, ht])]

lemma six_lt {a : ℂ} (h0a : a ≠ 0) (ha : ‖a‖ < 1 / 4) : 6 < glLength a := by linarith [three_lt_half h0a ha]

include h0a ha in
lemma midMean_nodeW (i : Option (Fin N)) : midMean (by norm_num) hβ (nodeW hβ a (b, h)) i = crd i (nodeMean β a (nodeX b h) (nodeY b h)) := by
  have hR := six_lt h0a ha
  rw [finMean_eq _ hβ h0a (ha.trans_le quarter_le_three), nodeMean, crd_ofCrd]
  exact intervalIntegral.integral_congr fun t _ => fnZ_nodeW hβ h0a ha b h (p := (glLength a / 2, t)) (by simp only; linarith) (by simp only; linarith) i

include h0a ha in
/-- **The new lower map.** -/
theorem nodeX_cut {p : ℝ × ℝ} (hp : 0 ≤ p.1) : nodeX (nodeCo hβ a (b, h)).1 (nodeCo hβ a (b, h)).2 p = nodeCut β a (nodeX b h) (nodeY b h) p := by
  have hR := six_lt h0a ha
  refine crd_ext fun i => ?_
  rw [crd_nodeX]
  change endX _ (toNod N δ h0 hmono 0 (nodeCo hβ a (b, h))) _ _ = _
  rw [nodeCo_eq hβ h0a ha, endX_nodCut _ hβ h0a (ha.trans_le quarter_le_three), midMean_nodeW hβ h0a ha b h i, nodeCut, crd_add, crd_smul]
  have e : (upP p).1.1 = p.1 := max_eq_left hp
  rw [e]
  refine congrArg₂ (· + ·) rfl ?_
  rcases le_total p.1 (glLength a) with h1 | h1
  · refine congrArg _ ?_
    rw [Neck.extZ_of_mem _ _ (show p.1 ∈ Icc 0 (glLength a) from ⟨hp, h1⟩)]
    have h2 := fnZ_nodeW hβ h0a ha b h hp h1 i
    have h3 : ∀ x y : Tgt N, crd i (x - y) = crd i x - crd i y := fun x y => by rw [sub_eq_add_neg, ← neg_one_smul ℝ y, crd_add, crd_smul]; ring
    rw [h3]
    exact congrArg (· - _) h2
  · rw [hβ.zero_of_ge (by linarith), zero_mul, zero_mul]

include h0a ha in
/-- **The new upper map.** It is given by `nodeCut` for the two maps in the other order. -/
theorem nodeY_cut {p : ℝ × ℝ} (hp : 0 ≤ p.1) : nodeY (nodeCo hβ a (b, h)).1 (nodeCo hβ a (b, h)).2 p = nodeCut β a (nodeY b h) (nodeX b h) p := by
  have hR := six_lt h0a ha
  refine crd_ext fun i => ?_
  rw [crd_nodeY]
  change endY _ (toNod N δ h0 hmono 0 (nodeCo hβ a (b, h))) _ _ = _
  rw [nodeCo_eq hβ h0a ha, endY_nodCut _ hβ h0a (ha.trans_le quarter_le_three), midMean_nodeW hβ h0a ha b h i, nodeCut, crd_add, crd_smul,
    nodeMean_swap (by linarith) (isPerSnd_nodeX b h) (isPerSnd_nodeY b h)]
  have e : (dnP p).1.1 = -p.1 := congrArg Neg.neg (max_eq_left hp)
  rw [e, neg_neg]
  refine congrArg₂ (· + ·) rfl ?_
  rcases le_total p.1 (glLength a) with h1 | h1
  · refine congrArg _ ?_
    have h2 := fnZ_nodeW hβ h0a ha b h (p := (glLength a - p.1, glTwist a - p.2)) (by simp only; linarith) (by simp only; linarith) i
    have h3 : ∀ x y : Tgt N, crd i (x - y) = crd i x - crd i y := fun x y => by rw [sub_eq_add_neg, ← neg_one_smul ℝ y, crd_add, crd_smul]; ring
    have h4 : Neck.ush (glLength a) (glTwist a) (-p.1, (dnP p).2) = (glLength a - p.1, ((glTwist a - p.2 : ℝ) : S¹)) := by
      refine Prod.ext ?_ ?_
      · simp only [Neck.ush]; ring
      · simp only [Neck.ush, dnP, ← AddCircle.coe_add]; congr 1; ring
    rw [h3, nodeNeck_swap, h4, Neck.extZ_of_mem _ _ (show glLength a - p.1 ∈ Icc 0 (glLength a) from ⟨by linarith, by linarith⟩)]
    exact congrArg (· - _) h2
  · rw [hβ.zero_of_ge (by linarith), zero_mul, zero_mul]

end Cut

/-! ## 2. The interface pairs -/

section Iface

variable {o : WOrbitRN N} {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls)

include hγ₀ in
/-- **The map at the lower end determines `c^x` and `m`**, up to the rotation of the disc. -/
theorem ifX_params {P P' : W4} {h h' : (WeightedOrbit.sc o) 0} {θ : ℝ} (hX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX o γ₀ P' h' p = ifX o γ₀ P h (p.1, p.2 + θ)) :
    P'.1 = P.1 ∧ ((P'.2.2.1 : ℝ) : S¹) = (P.2.2.1 : ℝ) + (o.k : ℤ) • (θ : S¹) := by
  have hv : ∀ (w : (WeightedOrbit.sc o) 0) (t : S¹), Tendsto (fun s : Ici (0 : ℝ) => valP w (s, t)) atTop (𝓝 0) := fun w t => tendsto_zero_of_mem o.δ_pos (valP_mem w) t tendsto_abs_Ici
  have h1 : ∀ s : Ici (0 : ℝ), ((P'.1 - P.1, γ₀ ((P'.2.2.1 : ℝ) : S¹) - γ₀ ((o.k : ℤ) • (θ : S¹) + (P.2.2.1 : ℝ))) : Tgt N) = valP h (s, (θ : S¹)) - valP h' (s, ((0 : ℝ) : S¹)) := fun s => by
    have h2 := hX (s.1, 0) s.2
    rw [ifX_eq hγ₀ P' h' (p := (s.1, 0)) s.2, ifX_eq hγ₀ P h (p := (s.1, 0 + θ)) s.2] at h2
    have e : ∀ t : ℝ, upP (s.1, t) = (s, (t : S¹)) := fun t => Prod.ext (clampP_of_nonneg s.2) rfl
    rw [e, e, zero_add] at h2
    refine Prod.ext ?_ ?_
    · have h3 := congrArg Prod.fst h2
      simp only [Prod.fst_add, stdP] at h3
      change P'.1 - P.1 = (valP h (s, (θ : S¹))).1 - (valP h' (s, ((0 : ℝ) : S¹))).1
      linarith
    · have h3 := congrArg Prod.snd h2
      simp only [Prod.snd_add, stdP, AddCircle.coe_zero, smul_zero, zero_add] at h3
      change γ₀ ((P'.2.2.1 : ℝ) : S¹) - γ₀ ((o.k : ℤ) • (θ : S¹) + (P.2.2.1 : ℝ)) = (valP h (s, (θ : S¹))).2 - (valP h' (s, ((0 : ℝ) : S¹))).2
      rw [AddCircle.coe_zero]
      exact sub_eq_sub_iff_add_eq_add.2 (h3.trans (add_comm _ _))
  have h2 : ((P'.1 - P.1, γ₀ ((P'.2.2.1 : ℝ) : S¹) - γ₀ ((o.k : ℤ) • (θ : S¹) + (P.2.2.1 : ℝ))) : Tgt N) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr h1) (by simpa only [sub_zero] using (hv h (θ : S¹)).sub (hv h' ((0 : ℝ) : S¹)))
  exact ⟨sub_eq_zero.1 (congrArg Prod.fst h2), ((o.isLoopEmbedding hγ₀).inj (sub_eq_zero.1 (congrArg Prod.snd h2))).trans (add_comm _ _)⟩

include hγ₀ in
/-- **The map at the upper end determines `c^y`**, up to the rotation of the disc. -/
theorem ifY_params {P P' : W4} {h h' : (WeightedOrbit.sc o) 0} {θ : ℝ} (hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY o γ₀ P' h' p = ifY o γ₀ P h (p.1, p.2 + θ)) : P'.2.1 = P.2.1 := by
  have hv : ∀ (w : (WeightedOrbit.sc o) 0) (t : S¹), Tendsto (fun s : Iic (0 : ℝ) => valN w (s, t)) atBot (𝓝 0) := fun w t => tendsto_zero_of_mem o.δ_pos (valN_mem w) t tendsto_abs_Iic
  have h1 : ∀ s : Iic (0 : ℝ), P'.2.1 - P.2.1 = (valN h (s, ((-θ : ℝ) : S¹))).1 - (valN h' (s, ((0 : ℝ) : S¹))).1 := fun s => by
    have hs : 0 ≤ -s.1 := neg_nonneg.2 s.2
    have h2 := congrArg Prod.fst (hY (-s.1, 0) hs)
    rw [ifY_eq hγ₀ P' h' hs, ifY_eq hγ₀ P h (p := (-s.1, 0 + θ)) hs] at h2
    have e : ∀ t : ℝ, dnP (-s.1, t) = (s, ((-t : ℝ) : S¹)) := fun t => Prod.ext ((clampN_of_nonneg hs).trans (Subtype.ext (neg_neg _))) rfl
    rw [e, e, zero_add, neg_zero] at h2
    simp only [Prod.fst_add, stdN] at h2; linarith
  have h2 : P'.2.1 - P.2.1 = 0 := by
    refine tendsto_nhds_unique (l := (atBot : Filter (Iic (0 : ℝ)))) (tendsto_const_nhds.congr h1) ?_
    have h3 := ((continuous_fst.tendsto (0 : Tgt N)).comp (hv h ((-θ : ℝ) : S¹))).sub ((continuous_fst.tendsto (0 : Tgt N)).comp (hv h' ((0 : ℝ) : S¹)))
    simpa only [Prod.fst_zero, sub_zero, comp_def] using h3
  exact sub_eq_zero.1 h2

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {A : AveragingCoordinate (orbitLoop hγ₀)} {ε : ℝ} (hε : A.GoodRadius ε)

/-- **The coretraction at an interface pair commutes with rotations of the two discs.** -/
theorem ifCo_rotate {r : ℝ} (hr : 0 ≤ r) {P P' : W4} {h h' : (WeightedOrbit.sc o) 0} {θ θ' : ℝ} (hP : (r, P) ∈ corePar o.T)
    (hX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX o γ₀ P' h' p = ifX o γ₀ P h (p.1, p.2 + θ)) (hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY o γ₀ P' h' p = ifY o γ₀ P h (p.1, p.2 + θ'))
    (hϑ : ((P'.2.2.2 : ℝ) : S¹) = (P.2.2.2 : ℝ) - θ - θ') {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ifX o γ₀ (ifCo hγ₀ hβ hε r P' h').1 (ifCo hγ₀ hβ hε r P' h').2 p = ifX o γ₀ (ifCo hγ₀ hβ hε r P h).1 (ifCo hγ₀ hβ hε r P h).2 (p.1, p.2 + θ) ∧
      ifY o γ₀ (ifCo hγ₀ hβ hε r P' h').1 (ifCo hγ₀ hβ hε r P' h').2 p = ifY o γ₀ (ifCo hγ₀ hβ hε r P h).1 (ifCo hγ₀ hβ hε r P h).2 (p.1, p.2 + θ') := by
  obtain ⟨a1, a2⟩ := ifX_params hγ₀ hX
  have hrot : RotPar (o.k : ℤ) (θ : S¹) (θ' : S¹) P P' := ⟨a1, ifY_params hγ₀ hY, a2, hϑ⟩
  have eX : ∀ (P P' : W4) (h : (WeightedOrbit.sc o) 0), RotPar (o.k : ℤ) (θ : S¹) (θ' : S¹) P P' → ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      ifX o γ₀ P' (rotSc N o.δ o.δ_pos.le o.δ_mono (θ : S¹) (-(θ' : S¹)) 0 h) p = ifX o γ₀ P h (p.1, p.2 + θ) := fun P P' h hrot p hp => by
    rw [ifX_eq hγ₀ P' _ hp, ifX_eq hγ₀ P h (p := (p.1, p.2 + θ)) hp, stdP_rot _ o.T hrot]
    exact congrArg₂ (· + ·) rfl (valP_rotSc _ _ _ _)
  have eY : ∀ (P P' : W4) (h : (WeightedOrbit.sc o) 0), RotPar (o.k : ℤ) (θ : S¹) (θ' : S¹) P P' → ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      ifY o γ₀ P' (rotSc N o.δ o.δ_pos.le o.δ_mono (θ : S¹) (-(θ' : S¹)) 0 h) p = ifY o γ₀ P h (p.1, p.2 + θ') := fun P P' h hrot p hp => by
    have e : dnP (p.1, p.2 + θ') = ((dnP p).1, (dnP p).2 + -(θ' : S¹)) := Prod.ext rfl (by simp only [dnP, neg_add, AddCircle.coe_add, AddCircle.coe_neg])
    rw [ifY_eq hγ₀ P' _ hp, ifY_eq hγ₀ P h (p := (p.1, p.2 + θ')) hp, stdN_rot _ o.T hrot, e]
    exact congrArg₂ (· + ·) rfl (valN_rotSc _ _ _ _)
  have hh : h' = rotSc N o.δ o.δ_pos.le o.δ_mono (θ : S¹) (-(θ' : S¹)) 0 h := by
    refine val_ext (funext fun y => ?_) (funext fun y => ?_)
    · obtain ⟨p, hp, rfl, -⟩ := exists_upP y
      have h1 := (hX p hp).trans (eX P P' h hrot p hp).symm
      rw [ifX, ifX] at h1
      exact add_left_cancel h1
    · obtain ⟨p, hp, rfl, -⟩ := exists_dnP y
      have h1 := (hY p hp).trans (eY P P' h hrot p hp).symm
      rw [ifY, ifY] at h1
      exact add_left_cancel h1
  subst hh
  obtain ⟨-, b1, b2⟩ := coreMap_rotate hβ (contDiff_orbitLoop hγ₀) hε o.k o.T_pos hr hrot hP h
  have c2 : (ifCo hγ₀ hβ hε r P' (rotSc N o.δ o.δ_pos.le o.δ_mono (θ : S¹) (-(θ' : S¹)) 0 h)).2 = rotSc N o.δ o.δ_pos.le o.δ_mono (θ : S¹) (-(θ' : S¹)) 0 (ifCo hγ₀ hβ hε r P h).2 := b2
  rw [c2]
  exact ⟨eX _ _ _ b1 p hp, eY _ _ _ b1 p hp⟩

end Iface

end SFT
