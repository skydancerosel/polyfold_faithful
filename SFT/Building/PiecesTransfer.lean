import SFT.Building.PiecesReplace

/-!
# Coordinates at one interface pair, transferred to another building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.2, 8 and 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.3.

The coordinates `(c^x, c^y, m, ϑ, h)` of a map at an interface pair are determined by the map up to integers in the phases. Two buildings which have the same map at an interface pair have the same limit coordinates, up to integers.

* `IsIfaceVal.shift`, `parGl_shift`: integers may be added to the phases.
* `std_unique`: the constant, the phase modulo `ℤ` and the remainder of a map on a half-cylinder are unique.
* **`iface_transfer`**: converging coordinates in terms of one description of the limit give converging coordinates in terms of the other.
* `free_transfer`: the same at a free puncture; `exists_revEnd`: the change of the direction of a half-cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General GWMemoir.Neck
open Polyfold Polyfold.CylinderSobolev SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

/-! ## 1. Integers in the phases -/

section Shift

variable {N : ℕ} {β : ℝ → ℝ} {o : WOrbitRN N} {γ₀ : S1 → RN N}

/-- The coordinates with integers added to the phases. -/
def phShift (P : W4) (a b : ℤ) : W4 := (P.1, P.2.1, P.2.2.1 + a, P.2.2.2 + b)

lemma orbitGluing_add_int (T r c ϑ : ℝ) (n : ℤ) : orbitGluing T r c (ϑ + n) = orbitGluing T r c ϑ := by
  have h := (show Function.Periodic (orbitGluing T r c) 1 from orbitGluing_add_one T r c).int_mul n ϑ
  rwa [mul_one] at h

lemma parGl_shift (T r : ℝ) (P : W4) (a b : ℤ) : parGl T (r, phShift P a b) = parGl T (r, P) := orbitGluing_add_int _ _ _ _ _

lemma ifX_shift (P : W4) (h : (WeightedOrbit.sc o) 0) (a b : ℤ) (p : ℝ × ℝ) : ifX o γ₀ (phShift P a b) h p = ifX o γ₀ P h p := by
  simp only [ifX, phShift, stdEnd_add_int]

lemma ifY_shift (P : W4) (h : (WeightedOrbit.sc o) 0) (a b : ℤ) (p : ℝ × ℝ) : ifY o γ₀ (phShift P a b) h p = ifY o γ₀ P h p := by
  have e : P.2.2.1 + a + o.k * (P.2.2.2 + b) = P.2.2.1 + o.k * P.2.2.2 + ((a + o.k * b : ℤ) : ℝ) := by push_cast; ring
  simp only [ifY, phShift]
  rw [e, stdEnd_add_int]

theorem IsIfaceVal.shift {r : ℝ} {P : W4} {h : (WeightedOrbit.sc o) 0} {vx vy : ℂ → Tgt N} (H : IsIfaceVal β o γ₀ r P h vx vy) (a b : ℤ) : IsIfaceVal β o γ₀ r (phShift P a b) h vx vy where
  zero hr p hp := by rw [ifX_shift, ifY_shift]; exact H.zero hr p hp
  neck hr p hp hp' := by
    rw [parGl_shift] at hp'
    rw [H.neck hr p hp hp']
    simp only [ifNeck, parGl_shift, ifX_shift, ifY_shift]
  rev hr p hp hp' := by
    rw [parGl_shift] at hp' ⊢
    exact H.rev hr p hp hp'

/-- The gluing constant is determined by the length of the neck and the phase modulo `ℤ`. -/
theorem parGl_eq_of {T r r' : ℝ} {P P' : W4} (h : 0 < r) (h' : 0 < r') (hd : (r, P.2.1 - P.1) ∈ rhoDomain T) (hd' : (r', P'.2.1 - P'.1) ∈ rhoDomain T) (hl : glLength (parGl T (r, P)) = glLength (parGl T (r', P')))
    (hϑ : ∃ n : ℤ, P.2.2.2 = P'.2.2.2 + n) : parGl T (r, P) = parGl T (r', P') := by
  obtain ⟨n, hn⟩ := hϑ
  obtain ⟨a, ha⟩ := glTwist_orbitGluing h hd P.2.2.2
  obtain ⟨b, hb⟩ := glTwist_orbitGluing h' hd' P'.2.2.2
  have h1 : parGl T (r, P) ≠ 0 := fun e => h.ne' ((orbitGluing_eq_zero_iff hd _).1 e)
  have h2 : parGl T (r', P') ≠ 0 := fun e => h'.ne' ((orbitGluing_eq_zero_iff hd' _).1 e)
  refine gluingConst_inj ?_
  rw [gluingConst_eq h1, gluingConst_eq h2, hl]
  have e : glTwist (parGl T (r, P)) = glTwist (parGl T (r', P')) + ((a + n - b : ℤ) : ℝ) := by
    change glTwist (parGl T (r, P)) = _ at ha
    change glTwist (parGl T (r', P')) = _ at hb
    rw [ha, hb, hn]; push_cast; ring
  rw [e, expPolar_add_int]

end Shift

/-! ## 2. Uniqueness -/

section Unique

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {γ₀ : S1 → RN N}

/-- **The constant, the phase modulo `ℤ` and the remainder are unique.** -/
theorem std_unique {X : Type} {ev : X → ℝ × ℝ → Tgt N} (ht : ∀ h, Tendsto (fun s : ℝ => ev h (s, 0)) atTop (𝓝 0)) (hinj : Injective γ₀) {τ : ℝ} {κ : ℤ} {c c' m m' : ℝ} {h h' : X}
    (e : ∀ p : ℝ × ℝ, 0 ≤ p.1 → stdEnd (loopR γ₀) τ κ c m p + ev h p = stdEnd (loopR γ₀) τ κ c' m' p + ev h' p) : c = c' ∧ (∃ n : ℤ, m' = m + n) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → ev h p = ev h' p := by
  have t1 : Tendsto (fun s : ℝ => (stdEnd (loopR γ₀) τ κ c m (s, 0) + ev h (s, 0)) - stdEnd (loopR γ₀) τ κ c m (s, 0)) atTop (𝓝 0) := (ht h).congr fun s => (add_sub_cancel_left _ _).symm
  have t2 : Tendsto (fun s : ℝ => (stdEnd (loopR γ₀) τ κ c m (s, 0) + ev h (s, 0)) - stdEnd (loopR γ₀) τ κ c' m' (s, 0)) atTop (𝓝 0) := (ht h').congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [e (s, 0) hs, add_sub_cancel_left])
  obtain ⟨n, hn⟩ := phase_eq hinj (f := fun p => stdEnd (loopR γ₀) τ κ c m p + ev h p) t2 t1
  have hc : c = c' := by
    have t3 := (continuous_fst.tendsto _).comp (t2.sub t1)
    have e3 : (Prod.fst ∘ fun s : ℝ => stdEnd (loopR γ₀) τ κ c m (s, 0) + ev h (s, 0) - stdEnd (loopR γ₀) τ κ c' m' (s, 0) - (stdEnd (loopR γ₀) τ κ c m (s, 0) + ev h (s, 0) - stdEnd (loopR γ₀) τ κ c m (s, 0))) = fun _ => c - c' := funext fun s => by
      simp only [comp_apply, stdEnd, Prod.fst_sub, Prod.fst_add]; ring
    rw [e3, sub_zero] at t3
    exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds t3)
  refine ⟨hc, ⟨n, hn⟩, fun p hp => ?_⟩
  have := e p hp
  rw [hn, stdEnd_add_int, hc] at this
  exact add_left_cancel this

lemma tendsto_evP (h : (posSc N δ h0 hmono) 0) : Tendsto (fun s : ℝ => evP h (s, 0)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨S, -, hS⟩ := tail_evP h (half_pos hε)
  filter_upwards [eventually_ge_atTop S] with s hs
  rw [dist_zero_right]; exact (hS (s, 0) hs).trans_lt (half_lt_self hε)

lemma tendsto_evN (h : (negSc N δ h0 hmono) 0) : Tendsto (fun s : ℝ => evN h (s, 0)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨S, -, hS⟩ := tail_evN h (half_pos hε)
  filter_upwards [eventually_ge_atTop S] with s hs
  rw [dist_zero_right]; exact (hS (s, 0) hs).trans_lt (half_lt_self hε)

end Unique

/-! ## 3. The transfer -/

section Transfer

variable {N : ℕ} {ι : Type*} {l : Filter ι}

/-- If the differences of two convergent families are integers, the difference of the limits is an integer, and the differences are equal to it for all large `i`. -/
theorem exists_int_limit [l.NeBot] {a b : ι → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (h : ∀ᶠ i in l, ∃ n : ℤ, a i = b i + n) : ∃ n : ℤ, a₀ = b₀ + n ∧ ∀ᶠ i in l, a i = b i + n := by
  have hd := ha.sub hb
  have h1 : a₀ - b₀ ∈ range ((↑) : ℤ → ℝ) := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hd (h.mono fun i ⟨n, hn⟩ => ⟨n, by rw [hn]; ring⟩)
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, by linarith, ?_⟩
  filter_upwards [h, (Metric.tendsto_nhds.1 hd) 1 one_pos] with i ⟨m, hm⟩ h2
  rw [Real.dist_eq, ← hn, hm, add_sub_cancel_left, ← Int.cast_sub, ← Int.cast_abs] at h2
  have h3 : |m - n| < 1 := by exact_mod_cast h2
  rw [hm, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h3)]

/-- **The transfer of the coordinates at an interface pair.** The coordinates `(P_i, h_i)` of maps converge to `(P_∞, h₀)`, and `(P₀', h₀')` are coordinates of the same limit map. The numbers `P'_i → P₀'` define necks with the same lengths, and the phases differ from those of `P_i` by integers. Then the maps have coordinates
which converge to `(P₀', h₀')`, with the gluing constants of `P'_i`. -/
theorem iface_transfer {β : ℝ → ℝ} {o o' : WOrbitRN N} (ho : o = o') {γ₀ γ₀' : S1 → RN N} (hγ : γ₀ = γ₀') (hinj : Injective γ₀) {P₁ P₀' : W4} {h₀ : (WeightedOrbit.sc o) 0} {h₀' : (WeightedOrbit.sc o') 0}
    (ex : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX o γ₀ P₁ h₀ p = ifX o' γ₀' P₀' h₀' p) (ey : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY o γ₀ P₁ h₀ p = ifY o' γ₀' P₀' h₀' p)
    {P : ι → W4} {h : ι → (WeightedOrbit.sc o) 0} (hP : Tendsto P l (𝓝 P₁)) (hh : Tendsto h l (𝓝 h₀)) {ρ : ι → ℝ} (hρ : Tendsto ρ l (𝓝 0)) {vx vy : ι → ℂ → Tgt N} (hv : ∀ᶠ i in l, IsIfaceVal β o γ₀ (ρ i) (P i) (h i) (vx i) (vy i))
    {P' : ι → W4} (hP' : Tendsto P' l (𝓝 P₀')) (hn : ∀ᶠ i in l, 0 < ρ i ∧ (∃ n : ℤ, (P i).2.2.2 = (P' i).2.2.2 + n) ∧ glLength (parGl o.T (ρ i, P i)) = glLength (parGl o'.T (ρ i, P' i))) :
    ∃ (P₂ : ι → W4) (h₂ : ι → (WeightedOrbit.sc o') 0), Tendsto P₂ l (𝓝 P₀') ∧ Tendsto h₂ l (𝓝 h₀') ∧
      ∀ᶠ i in l, IsIfaceVal β o' γ₀' (ρ i) (P₂ i) (h₂ i) (vx i) (vy i) ∧ (∃ n : ℤ, (P₂ i).2.2.2 = (P' i).2.2.2 + n) ∧ parGl o'.T (ρ i, P₂ i) = parGl o'.T (ρ i, P' i) := by
  subst ho hγ
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨P', fun _ => h₀', hP', tendsto_const_nhds, eventually_bot⟩
  obtain ⟨c1, ⟨a, m1⟩, u1⟩ := std_unique (ev := fun (h : (WeightedOrbit.sc o) 0) p => valP h (upP p)) (h := h₀) (h' := h₀') (fun h => tendsto_evP (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h c).1)) hinj ex
  obtain ⟨c2, -, u2⟩ := std_unique (ev := fun (h : (WeightedOrbit.sc o) 0) p => valN h (dnP p)) (h := h₀) (h' := h₀') (fun h => tendsto_evN (h0 := o.δ_pos.le) (hmono := o.δ_mono) (fun c => (h c).2)) hinj ey
  have e0 : h₀ = h₀' := val_ext (funext fun z => by obtain ⟨p, hp, rfl, -⟩ := exists_upP z; exact u1 p hp) (funext fun z => by obtain ⟨p, hp, rfl, -⟩ := exists_dnP z; exact u2 p hp)
  have t4 : Tendsto (fun i => (P i).2.2.2) l (𝓝 P₁.2.2.2) := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hP
  have t4' : Tendsto (fun i => (P' i).2.2.2) l (𝓝 P₀'.2.2.2) := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hP'
  obtain ⟨b, hb, hb'⟩ := exists_int_limit t4 t4' (hn.mono fun i h => h.2.1)
  have elim : phShift P₁ a (-b) = P₀' := Prod.ext c1 (Prod.ext c2 (Prod.ext m1.symm (by simp only [phShift]; push_cast; linarith)))
  have hc : Continuous fun P : W4 => phShift P a (-b) := by unfold phShift; fun_prop
  have hP₂ : Tendsto (fun i => phShift (P i) a (-b)) l (𝓝 P₀') := by rw [← elim]; exact (hc.tendsto _).comp hP
  refine ⟨fun i => phShift (P i) a (-b), h, hP₂, e0 ▸ hh, ?_⟩
  filter_upwards [hv, hn, hb', eventually_neck o hρ hP₂ 0, eventually_neck o hρ hP' 0] with i h1 h2 h3 h4 h5
  have e : (phShift (P i) a (-b)).2.2.2 = (P' i).2.2.2 := by simp only [phShift]; push_cast; linarith
  exact ⟨h1.shift a (-b), ⟨0, by rw [e]; simp⟩, parGl_eq_of h2.1 h2.1 h4.1 h5.1 (by rw [parGl_shift]; exact h2.2.2) ⟨0, by rw [e]; simp⟩⟩

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The change of the direction**: a function on `(-∞, 0] × S¹` as a function on `[0, ∞) × S¹`. -/
theorem exists_revEnd : ∃ W : (negSc N δ h0 hmono) 0 → (posSc N δ h0 hmono) 0, Continuous W ∧ ∀ h, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP (W h) (upP p) = halfN h (dnP p) := by
  let T := (resP N δ h0 hmono).comp ((flipSc N δ h0 hmono).comp (negOp (N := N) (δ := δ) (h0 := h0) (hmono := hmono)))
  let W : (negSc N δ h0 hmono) 0 → (posSc N δ h0 hmono) 0 := fun h i => if i = none then ((-1 : ℝ) • T 0 h) i else T 0 h i
  refine ⟨W, continuous_pi fun i => ?_, fun h p hp => ?_⟩
  · have h1 : Continuous fun h => T 0 h i := (continuous_apply i).comp (T 0).continuous
    by_cases hi : i = none
    · have h2 : Continuous fun h => ((-1 : ℝ) • T 0 h) i := (continuous_apply i).comp ((T 0).continuous.const_smul (-1 : ℝ))
      exact h2.congr fun h => (if_pos hi).symm
    · exact h1.congr fun h => (if_neg hi).symm
  · have e : flipNP.symm (upP p) = dnP p := Prod.ext (Subtype.ext (by change -(max p.1 0) = -(max p.1 0); rfl)) (by change -((p.2 : ℝ) : S1) = ((-p.2 : ℝ) : S1); rfl)
    have h2 : halfP (T 0 h) (upP p) = reflT (halfN h (dnP p)) := by
      change valP (flipSc N δ h0 hmono 0 (negOp 0 h)) (upP p) = _
      rw [valP_flipSc, e, valN_negOp]
    have h4 : ∀ g : (posSc N δ h0 hmono) 0, halfP ((-1 : ℝ) • g) (upP p) = (-1 : ℝ) • halfP g (upP p) := fun g => by
      have h1 : posOp 0 ((-1 : ℝ) • g) = (-1 : ℝ) • posOp 0 g := map_smul _ _ _
      have h2 := valP_smul_sc (-1) (posOp 0 g) (upP p)
      rw [← h1] at h2
      exact h2
    have h3 : halfP (W h) (upP p) = reflT (halfP (T 0 h) (upP p)) := crd_ext fun i => by
      rw [crd_reflT]
      have a1 : ∀ g : (posSc N δ h0 hmono) 0, crd i (halfP g (upP p)) = fnC (Ici 0) (modP δ h0 hmono) (two_le_three_add 0) (g i) (upP p) := fun g => crd_ofCrd _ i
      by_cases hi : i = none
      · rw [if_pos hi, a1, show W h i = ((-1 : ℝ) • T 0 h) i from if_pos hi, ← a1, h4, crd_smul]
      · rw [if_neg hi, one_mul, a1, show W h i = T 0 h i from if_neg hi, ← a1]
    rw [h3, h2, reflT_reflT]

/-- **The transfer at a free puncture**: the constants and phases converge to those of the second description of the limit, after the addition of an integer. -/
theorem free_transfer {γ₀ : S1 → RN N} (hinj : Injective γ₀) {τ : ℝ} {κ : ℤ} {c₀ m₀ : ℝ} {h₀ h₀' : (posSc N δ h0 hmono) 0} {n₀ : ℝ × ℝ}
    (e : ∀ p : ℝ × ℝ, 0 ≤ p.1 → stdEnd (loopR γ₀) τ κ c₀ m₀ p + halfP h₀ (upP p) = stdEnd (loopR γ₀) τ κ n₀.1 n₀.2 p + halfP h₀' (upP p))
    {c m : ι → ℝ} {h : ι → (posSc N δ h0 hmono) 0} (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀)) (hh : Tendsto h l (𝓝 h₀)) :
    ∃ (P₂ : ι → ℝ × ℝ), Tendsto P₂ l (𝓝 n₀) ∧ Tendsto h l (𝓝 h₀') ∧ ∀ i p, stdEnd (loopR γ₀) τ κ (P₂ i).1 (P₂ i).2 p = stdEnd (loopR γ₀) τ κ (c i) (m i) p := by
  obtain ⟨c1, ⟨a, m1⟩, u1⟩ := std_unique (ev := fun (h : (posSc N δ h0 hmono) 0) p => halfP h (upP p)) (h := h₀) (h' := h₀') (fun h => tendsto_evP h) hinj e
  have e0 : h₀ = h₀' := halfP_injective (funext fun z => by obtain ⟨p, hp, rfl, -⟩ := exists_upP z; exact u1 p hp)
  refine ⟨fun i => (c i, m i + a), ?_, e0 ▸ hh, fun i p => by rw [stdEnd_add_int]⟩
  rw [show n₀ = (c₀, m₀ + a) from Prod.ext c1.symm m1]
  exact hc.prodMk_nhds (hm.add_const _)

end Transfer

end SFT
