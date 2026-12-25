import SFT.Building.TransitionFrame
import SFT.Building.PunctureTransition
import SFT.Building.EndReading

/-!
# The transition at an interface, for functions on the two discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10; blueprint for the stable buildings, 12.1 (Steps 3, 4) and 12.2.

* `TransData.IsNewIface`: two functions `v^x`, `v^y` on the closed discs are the new map near the interface: for `r = 0` they are `(-d₋) ∗ (ũ^x ∘ φ⁻¹)`, `(-d₊) ∗ (ũ^y ∘ φ⁻¹)`
  for `s̃ ≥ T₀`, and for `r > 0` they are `(-d₋) ∗ (w ∘ φ⁻¹)` in the middle of the neck, and `v^x = ϕ(r') ∗ v^y` at identified points.
* **`exists_ifaceTransition`**: if `v^x`, `v^y` are sc-smooth near all points `z ≠ 0`, `|z| ≤ 1`, there is an sc-smooth `h'` such that on the closed discs they are the element with the
  coordinates `(r', P', h')`, `P' = (c̃^x, c̃^y, m̃, ϑ̃)`; only the points `x` of a set `K` on which `r ≥ 0` are used.
* **`exists_ifaceFinite`**: the same on a neck of positive length: if `r` and the gluing parameter `a` are sc-smooth near `x₀`, `r(x₀) > 0`, there are sc-smooth `P'` and `h'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks

local notation "S¹" => AddCircle (1 : ℝ)

variable {N : ℕ} {o : WOrbitRN N} {γ₀ : S¹ → RN N}

variable {X : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The new map near an interface**, as a pair of functions on the two closed discs. -/
structure TransData.IsNewIface (d : TransData o X W) (γ₀ : S¹ → RN N) (β : ℝ → ℝ) (T₀ : ℝ) (x : X 0) (vx vy : ℂ → Tgt N) : Prop where
  zeroX : d.r x = 0 → ∀ p : ℝ × ℝ, T₀ ≤ p.1 → vx (expPolar p) = tShift (-d.dm x) (ifX o γ₀ (d.P x) (d.h x) (d.φx x 0 p))
  zeroY : d.r x = 0 → ∀ p : ℝ × ℝ, T₀ ≤ p.1 → vy (expPolar p) = tShift (-d.dp x) (ifY o γ₀ (d.P x) (d.h x) (d.φy x 0 p))
  neck : 0 < d.r x → ∀ p : ℝ × ℝ, T₀ ≤ p.1 → p.1 ≤ glLength (d.a' x) - T₀ → vx (expPolar p) = tShift (-d.dm x) (ifNeck β o γ₀ (d.r x) (d.P x) (d.h x) (d.φx x (d.a' x) p))
  rev : 0 < d.r x → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (d.a' x) → vx (expPolar p) = tShift (expProfile (d.r' x)) (vy (expPolar (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2)))

variable [FiniteDimensional ℝ W] {O : Set (X 0)} {x₀ : X 0} (d : TransData o X W) {β β' : ℝ → ℝ}

theorem contDiff_stdEnd_par {γ : ℝ → RN N} (hγ : ContDiff ℝ ∞ γ) (τ : ℝ) (κ : ℤ) {c m : W4 → ℝ} (hc : ContDiff ℝ ∞ c) (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ fun q : W4 × (ℝ × ℝ) => stdEnd γ τ κ (c q.1) (m q.1) q.2 := by
  unfold stdEnd
  exact ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add (hc.comp contDiff_fst)).prodMk
    (hγ.comp ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).add (hm.comp contDiff_fst)))

theorem stdEnd_per_one {γ : ℝ → RN N} (hper : ∀ t, γ (t + 1) = γ t) (τ : ℝ) (κ : ℤ) (c m s t : ℝ) : stdEnd γ τ κ c m (s, t + 1) = stdEnd γ τ κ c m (s, t) := by
  refine Prod.ext rfl ?_
  have h := (show Function.Periodic γ 1 from hper).int_mul κ (κ * t + m)
  simp only [stdEnd]
  rw [← h]; congr 1; ring

/-- **Two functions on the closed discs are the element with the coordinates `(r, c^x, c^y, m, ϑ, h)`** of an interface pair. -/
structure IsIfaceVal (β : ℝ → ℝ) (o : WOrbitRN N) (γ₀ : S¹ → RN N) (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) (vx vy : ℂ → Tgt N) : Prop where
  zero : r = 0 → ∀ p : ℝ × ℝ, 0 ≤ p.1 → vx (expPolar p) = ifX o γ₀ P h p ∧ vy (expPolar p) = ifY o γ₀ P h p
  neck : 0 < r → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < glLength (parGl o.T (r, P)) → vx (expPolar p) = ifNeck β o γ₀ r P h p
  rev : 0 < r → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (parGl o.T (r, P)) →
    vx (expPolar p) = tShift (expProfile r) (vy (expPolar (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2)))

/-- The remainder at the upper end is the remainder in the coordinates of the lower end. -/
lemma low_of_up {r : ℝ} (hr : 0 < r) {P : W4} (hd : (r, P.2.1 - P.1) ∈ rhoDomain o.T) {p : ℝ × ℝ} {vx vy w : Tgt N} (h1 : vx = tShift (expProfile r) vy)
    (h2 : vy = stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) P.2.1 (P.2.2.1 + o.k * P.2.2.2) (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2) + w) :
    vx = stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p + w := by
  have e2 := stdEnd_rev (k := o.k) (loopR_per γ₀) o.T_pos hr hd 0 p
  rw [Int.cast_zero, add_zero] at e2
  rw [h1, h2, e2]
  exact Prod.ext (by simp only [tShift, Prod.fst_add, Prod.fst_sub]; ring) (by simp only [tShift, Prod.snd_add, Prod.snd_sub, sub_zero])

/-- **The transition at an interface, for the new map itself** (12.1, Steps 3, 4; the collars from the core). -/
theorem exists_ifaceTransition (hβ : IsCutoff β) (hβ' : IsCutoff β') (hγ₀ : γ₀ ∈ o.cls) (hδ : ∀ m, o.δ m < 2 * Real.pi) (hd : d.SmoothAt O x₀) {vx vy : X 0 → ℂ → Tgt N} (T₀ : ℝ)
    {K : Set (X 0)} (hK : ∀ x ∈ K, 0 ≤ d.r x) (hv : ∀ x ∈ O, x ∈ K → d.IsNewIface γ₀ β T₀ x (vx x) (vy x)) (hx : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt o.δ o.δ_pos.le o.δ_mono vx x₀ z)
    (hy : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt o.δ o.δ_pos.le o.δ_mono vy x₀ z) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ d.r' ∧ IsScSmooth (F := ScBanach.const W4) O₁ d.P' ∧
      ∃ h' : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O₁ h' ∧ ∀ x ∈ O₁, x ∈ K →
        (0 ≤ d.r' x ∧ d.r' x < 1 ∧ (d.r' x = 0 ↔ d.r x = 0) ∧ (d.r' x, d.P' x) ∈ parOpen o.T) ∧
        IsIfaceVal β' o γ₀ (d.r' x) (d.P' x) (h' x) (vx x) (vy x) := by
  have hγ := contDiff_loop hγ₀
  have hper := loopR_per γ₀
  obtain ⟨O₂, hO₂, hz₂, hs₂, hr', hP', T₁, H₁, H₂, hT₁, hH₁, hH₂, key⟩ := exists_neckFamily (N := N) (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    hδ hβ hβ' hγ hper o.T_pos o.k hd.isOpen hd.mem hd.Ax hd.Ay hd.U hd.U_zero hd.r hd.P hd.h hd.θ hd.dm hd.dp hd.r_zero
  set S : ℝ := max T₀ T₁ with hS
  have hS1 : 1 ≤ S := hT₁.trans (le_max_right _ _)
  have hST : T₀ ≤ S := le_max_left _ _
  have hST' : T₁ ≤ S := le_max_right _ _
  have hne : ∀ z : ℂ, Real.exp (-2 * Real.pi * (S + 1)) ≤ ‖z‖ → z ≠ 0 := fun z h1 h => by
    rw [h, norm_zero] at h1; exact absurd h1 (not_le.2 (Real.exp_pos _))
  -- the collars
  obtain ⟨O₃, hO₃, hz₃, hs₃, g, hg, hgv⟩ := exists_collarData (S := S + 1) (by linarith) (fun z h1 h2 => hx z (hne z h1) h2) (fun z h1 h2 => hy z (hne z h1) h2) hO₂ hz₂ hP'
    (Qx := fun q => stdEnd (loopR γ₀) o.T o.k q.1.1 q.1.2.2.1 q.2) (Qy := fun q => stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) q.1.2.1 (q.1.2.2.1 + o.k * q.1.2.2.2) q.2)
    (contDiff_stdEnd_par hγ _ _ contDiff_fst (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
    (contDiff_stdEnd_par hγ _ _ (contDiff_fst.comp contDiff_snd) ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
    (fun _ _ _ => stdEnd_per_one hper _ _ _ _ _ _) (fun _ _ _ => stdEnd_per_one hper _ _ _ _ _ _)
  -- the necks are long
  have hr0' : d.r' x₀ = 0 := by rw [TransData.r', hd.r_zero, newR, orbitRho_zero]
  have ca : ContinuousAt d.a' x₀ := by
    refine ContinuousAt.comp (g := parGl o.T) (f := fun x => (d.r' x, d.P' x)) ?_ ((continuousAt_of_isScSmooth hO₂ hz₂ hr').prodMk
      (continuousAt_of_isScSmooth hO₂ hz₂ hP'))
    exact (contDiffOn_parGl o.T).continuousOn.continuousAt ((isOpen_parOpen o.T).mem_nhds (key x₀ hz₂).2.1.2.2.2.2)
  have ha0 : d.a' x₀ = 0 := by rw [TransData.a', hr0']; exact orbitGluing_zero _ _ _
  obtain ⟨O₁, hO₁s, hO₁, hz₁⟩ := _root_.mem_nhds_iff.1 ((hO₃.eventually_mem hz₃).and
    (ca.norm.eventually (gt_mem_nhds (by beta_reduce; rw [ha0, norm_zero]; exact stepRad_pos ⌈S + 2⌉₊))))
  have hd₁ := isScDomain_open (X := X) hO₁
  have k₃ : O₁ ⊆ O₃ := fun x hx => (hO₁s hx).1
  have k₂ : O₁ ⊆ O₂ := k₃.trans hs₃
  obtain ⟨h', hh', hv'⟩ := exists_collar hd₁ (hH₁.mono hd₁ k₂ (IsScSmooth.of_subset hd₁ k₂)) (hH₂.mono hd₁ k₂ (IsScSmooth.of_subset hd₁ k₂))
    (fun x hx => (key x (k₂ hx)).1.1) (fun x hx => (key x (k₂ hx)).1.2.1) (fun x hx => (key x (k₂ hx)).1.2.2.1)
    (fun x hx => (key x (k₂ hx)).1.2.2.2) (IsScSmooth.of_subset hd₁ k₃ hg) S
  refine ⟨O₁, hO₁, hz₁, k₂.trans hs₂, IsScSmooth.of_subset hd₁ k₂ hr', IsScSmooth.of_subset hd₁ k₂ hP', h', hh', fun x hx' hxK => ?_⟩
  have h0 := hK x hxK
  obtain ⟨-, ⟨i1, i2, i3, i4, i5⟩, kp, kn⟩ := key x (k₂ hx')
  have hn := hv x (hs₂ (k₂ hx')) hxK
  have hgx := hgv x (k₃ hx')
  -- the values of `h'` for `s ≥ S + 1`, and for `s ≤ S + 1` when the two descriptions agree
  have vR : ∀ p : ℝ × ℝ, S + 1 ≤ p.1 → valP (h' x) (upP p) = H₁ x p ∧ valN (h' x) (dnP p) = H₂ x p := fun p h1 => by
    obtain ⟨u1, u2⟩ := hv' x hx' p (by linarith)
    rw [edge_one (by linarith), one_smul] at u1 u2
    rw [cylX_eq _ (by linarith)] at u1
    rw [cylY_eq _ (by linarith)] at u2
    exact ⟨u1.trans (by abel), u2.trans (by abel)⟩
  have vL : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (S ≤ p.1 → valP (g x) (upP p) = H₁ x p ∧ valN (g x) (dnP p) = H₂ x p) →
      valP (h' x) (upP p) = valP (g x) (upP p) ∧ valN (h' x) (dnP p) = valN (g x) (dnP p) := fun p h1 h2 => by
    obtain ⟨u1, u2⟩ := hv' x hx' p h1
    rcases le_total p.1 S with h3 | h3
    · rw [edge_zero (by linarith), zero_smul, add_zero] at u1 u2
      exact ⟨u1, u2⟩
    · rw [cylX_eq _ (by linarith), ← (h2 h3).1, sub_self, smul_zero, add_zero] at u1
      rw [cylY_eq _ (by linarith), ← (h2 h3).2, sub_self, smul_zero, add_zero] at u2
      exact ⟨u1, u2⟩
  rcases h0.eq_or_lt with hr | hr
  · -- `r = 0`
    have e : d.r' x = 0 := by rw [TransData.r', ← hr, newR, orbitRho_zero]
    refine ⟨⟨e.ge, i4, ⟨fun _ => hr.symm, fun _ => e⟩, i5⟩, fun _ p hp => ?_, fun h => absurd e h.ne', fun h => absurd e h.ne'⟩
    have hN : ∀ q : ℝ × ℝ, S ≤ q.1 → vx x (expPolar q) = stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 q + H₁ x q ∧
        vy x (expPolar q) = stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P' x).2.1 ((d.P' x).2.2.1 + o.k * (d.P' x).2.2.2) q + H₂ x q := fun q hq => by
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := kn hr.symm (d.P' x) rfl q (hST'.trans hq)
      refine ⟨(hn.zeroX hr.symm q (hST.trans hq)).trans (Eq.trans ?_ a2.symm), (hn.zeroY hr.symm q (hST.trans hq)).trans (Eq.trans ?_ b2.symm)⟩
      · exact congrArg (fun v => tShift (-d.dm x) (stdEnd (loopR γ₀) o.T o.k (d.P x).1 (d.P x).2.2.1 (d.φx x 0 q) + v)) (cylX_eq (d.h x) a1).symm
      · exact congrArg (fun v => tShift (-d.dp x) (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (d.P x).2.1 ((d.P x).2.2.1 + o.k * (d.P x).2.2.2) (d.φy x 0 q) + v)) (cylY_eq (d.h x) b1).symm
    rcases le_total p.1 (S + 1) with h1 | h1
    · obtain ⟨c1, c2⟩ := hgx p hp h1
      obtain ⟨d1, d2⟩ := vL p hp fun h2 => ⟨add_left_cancel (c1.symm.trans (hN p h2).1), add_left_cancel (c2.symm.trans (hN p h2).2)⟩
      rw [ifX, ifY, d1, d2]; exact ⟨c1, c2⟩
    · obtain ⟨d1, d2⟩ := vR p h1
      rw [ifX, ifY, d1, d2]; exact hN p (by linarith)
  · -- `r > 0`
    have hrp : 0 < d.r' x := orbitRho_pos hr i2
    refine ⟨⟨hrp.le, i4, ⟨fun h => absurd h hrp.ne', fun h => absurd h hr.ne'⟩, i5⟩, fun h => absurd h hrp.ne', fun _ p hp hp' => ?_, fun _ p hp hp' => hn.rev hr p hp hp'⟩
    change p.1 < glLength (d.a' x) at hp'
    have hne' : d.a' x ≠ 0 := fun h => hrp.ne' ((orbitGluing_eq_zero_iff i5.1 _).1 h)
    have hbig : S + 2 < glLength (d.a' x) / 2 := (Nat.le_ceil _).trans_lt (lt_half_glLength hne' (hO₁s hx').2)
    have i5' : (d.r' x, d.P' x) ∈ parOpen o.T := i5
    rw [ifNeck_eq hβ' o γ₀ (h' x) hrp i5'.1]
    change _ = _ + (β' (p.1 - glLength (d.a' x) / 2) • _ + β' (-(p.1 - glLength (d.a' x) / 2)) • valN (h' x) (dnP (glLength (d.a' x) - p.1, glTwist (d.a' x) - p.2)))
    set R := glLength (d.a' x) with hR
    -- the middle of the neck
    have hM : ∀ q : ℝ × ℝ, S ≤ q.1 → q.1 ≤ R - S → vx x (expPolar q) = stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 q +
        (β' (q.1 - R / 2) • H₁ x q + β' (-(q.1 - R / 2)) • H₂ x (R - q.1, glTwist (d.a' x) - q.2)) := fun q h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := kp hr (d.a x) (d.a' x) (d.P' x) rfl rfl rfl q (by linarith) (by rw [← hR]; linarith)
      refine ((hn.neck hr q (by linarith) (by rw [← hR]; linarith)).trans ?_).trans e3.symm
      refine congrArg (tShift (-d.dm x)) ?_
      rw [ifNeck_eq hβ o γ₀ (d.h x) hr i1.1, neckVal, neckRem, cylX_eq _ e1, cylY_eq _ (by simp only; linarith)]
      rfl
    -- the upper end
    have hsub : ∀ q : ℝ × ℝ, (R - (R - q.1), glTwist (d.a' x) - (glTwist (d.a' x) - q.2)) = q := fun q => Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)
    have hU : ∀ q : ℝ × ℝ, 0 < q.1 → q.1 < R → q.1 ≤ S + 1 → vx x (expPolar (R - q.1, glTwist (d.a' x) - q.2)) =
        stdEnd (loopR γ₀) o.T o.k (d.P' x).1 (d.P' x).2.2.1 (R - q.1, glTwist (d.a' x) - q.2) + valN (g x) (dnP q) := fun q h1 h2 h3 => by
      have e1 := hn.rev hr (R - q.1, glTwist (d.a' x) - q.2) (by simp only; linarith) (by simp only [← hR]; linarith)
      simp only [← hR] at e1
      rw [hsub q, (hgx q h1.le h3).2] at e1
      refine low_of_up hrp i5'.1 e1 ?_
      have e3 : (glLength (parGl o.T (d.r' x, d.P' x)) - (R - q.1), glTwist (parGl o.T (d.r' x, d.P' x)) - (glTwist (d.a' x) - q.2)) = q := hsub q
      simp only
      rw [e3]; rfl
    -- where both descriptions hold
    have hE : ∀ q : ℝ × ℝ, S ≤ q.1 → q.1 ≤ S + 1 → valP (g x) (upP q) = H₁ x q ∧ valN (g x) (dnP q) = H₂ x q := fun q h1 h2 => by
      constructor
      · have e := hM q h1 (by linarith)
        rw [hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (by linarith), one_smul, zero_smul, add_zero] at e
        exact add_left_cancel ((hgx q (by linarith) h2).1.symm.trans e)
      · have e := hM (R - q.1, glTwist (d.a' x) - q.2) (by simp only; linarith) (by simp only; linarith)
        simp only at e
        rw [hsub q, hβ'.zero_of_ge (by linarith), hβ'.one_of_le _ (by linarith), one_smul, zero_smul, zero_add] at e
        exact add_left_cancel ((hU q (by linarith) (by linarith) h2).symm.trans e)
    rcases le_total p.1 (S + 1) with h1 | h1
    · rw [hβ'.one_of_le _ (by linarith), hβ'.zero_of_ge (by linarith), one_smul, zero_smul, add_zero, (vL p hp fun h2 => hE p h2 h1).1]
      exact (hgx p hp h1).1
    · rcases le_total p.1 (R - (S + 1)) with h2 | h2
      · rw [(vR p h1).1, (vR (R - p.1, glTwist (d.a' x) - p.2) (by simp only; linarith)).2]
        exact hM p (by linarith) (by linarith)
      · have h3 : 0 < R - p.1 := by linarith
        have h4 : R - p.1 ≤ S + 1 := by linarith
        rw [hβ'.zero_of_ge (by linarith), hβ'.one_of_le _ (by linarith), one_smul, zero_smul, zero_add,
          (vL (R - p.1, glTwist (d.a' x) - p.2) h3.le fun h5 => hE _ h5 h4).2]
        have e := hU (R - p.1, glTwist (d.a' x) - p.2) h3 (by simp only; linarith) h4
        simp only at e
        rwa [hsub p] at e

/-! ## 2. Necks of positive length -/

/-- **The parameters `(c^x, c^y, m, ϑ)` of a neck as functions of `r` and `a`**: near `(r₀, a₀)`, `r₀ > 0`, there is a smooth function `F` with `F(r₀, a₀) = P₀` such that `a` is the gluing
parameter of `(r, F(r, a))`. -/
theorem exists_neckParams {T : ℝ} (hT : 0 < T) {r₀ : ℝ} (hr₀ : 0 < r₀) {P₀ : W4} (hd : (r₀, P₀.2.1 - P₀.1) ∈ rhoDomain T) : ∃ F : ℝ × ℂ → W4, (∀ᶠ q in 𝓝 (r₀, parGl T (r₀, P₀)), ContDiffAt ℝ ∞ F q) ∧
    F (r₀, parGl T (r₀, P₀)) = P₀ ∧ ∀ᶠ q : ℝ × ℂ in 𝓝 (r₀, parGl T (r₀, P₀)), parGl T (q.1, F q) = q.2 := by
  set a₀ := parGl T (r₀, P₀) with ha₀
  have hn : ‖a₀‖ = orbitRho T r₀ (P₀.2.1 - P₀.1) := norm_orbitGluing hr₀.le hd _
  have h0 : a₀ ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact orbitRho_pos hr₀ hd)
  let F : ℝ × ℂ → W4 := fun q => (P₀.1, P₀.1 + T * expProfile ‖q.2‖ - expProfile q.1, P₀.2.2.1, P₀.2.2.2 - (Complex.log (q.2 / a₀)).im / (2 * Real.pi))
  have hpi := Real.pi_pos
  have hs := orbitRho_spec hT hr₀ hd
  refine ⟨F, ?_, ?_, ?_⟩
  · have c0 : ContinuousAt (fun q : ℝ × ℂ => q.2 / a₀) (r₀, a₀) := continuousAt_snd.div_const _
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hr₀), continuousAt_snd.eventually_ne h0,
      c0.eventually (Complex.isOpen_slitPlane.mem_nhds (by beta_reduce; rw [div_self h0]; exact Complex.one_mem_slitPlane))] with q h1 h2 h3
    have hE : ∀ {t : ℝ}, 0 < t → ContDiffAt ℝ ∞ expProfile t := fun ht => contDiffOn_expProfile.contDiffAt (Ioi_mem_nhds ht)
    have c3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) q := (contDiffAt_norm ℝ h2).comp q contDiffAt_snd
    have c4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (Complex.log (q.2 / a₀)).im) q := by
      have d1 : ContDiffAt ℝ ∞ Complex.log (q.2 / a₀) := (Complex.contDiffAt_log h3).restrict_scalars ℝ
      have d2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2 / a₀) q := contDiffAt_snd.div_const _
      exact Complex.imCLM.contDiff.contDiffAt.comp q (ContDiffAt.comp q (g := Complex.log) (f := fun q : ℝ × ℂ => q.2 / a₀) d1 d2)
    exact contDiffAt_const.prodMk (((contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.comp q (g := expProfile) (f := fun q : ℝ × ℂ => ‖q.2‖) (hE (norm_pos_iff.2 h2)) c3))).sub
      (ContDiffAt.comp q (g := expProfile) (f := Prod.fst) (hE h1) contDiffAt_fst)).prodMk (contDiffAt_const.prodMk (contDiffAt_const.sub (c4.div_const _))))
  · refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · change P₀.1 + T * expProfile ‖a₀‖ - expProfile r₀ = P₀.2.1
      rw [hn, hs]; ring
    · change P₀.2.2.2 - (Complex.log (a₀ / a₀)).im / (2 * Real.pi) = P₀.2.2.2
      rw [div_self h0, Complex.log_one]; simp
  · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hr₀), continuousAt_snd.eventually_ne h0] with q h1 h2
    have h3 := eq_orbitRho hT (c := T * expProfile ‖q.2‖ - expProfile q.1) h1 (norm_pos_iff.2 h2) (by ring)
    have e1 : orbitRho T q.1 ((F q).2.1 - (F q).1) = ‖q.2‖ := by
      rw [h3.2]; congr 1; simp only [F]; ring
    have e2 : a₀ = (‖a₀‖ : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (P₀.2.2.2 : ℝ)) := by
      rw [hn]; rfl
    have e3 : q.2 / a₀ = ((‖q.2‖ / ‖a₀‖ : ℝ) : ℂ) * Complex.exp ((Complex.log (q.2 / a₀)).im * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (q.2 / a₀)
      rw [Complex.log_im]; rw [norm_div] at this; exact_mod_cast this.symm
    have na : (‖a₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    change ((orbitRho T q.1 ((F q).2.1 - (F q).1) : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((P₀.2.2.2 - (Complex.log (q.2 / a₀)).im / (2 * Real.pi) : ℝ) : ℂ)) = q.2
    have e4 : q.2 = _ := (div_mul_cancel₀ q.2 h0).symm.trans (congrArg₂ (· * ·) e3 e2)
    refine Eq.trans ?_ e4.symm
    rw [e1]
    generalize (Complex.log (q.2 / a₀)).im = u
    have e5 : Complex.exp (-2 * Real.pi * Complex.I * ((P₀.2.2.2 - u / (2 * Real.pi) : ℝ) : ℂ)) = Complex.exp (u * Complex.I) * Complex.exp (-2 * Real.pi * Complex.I * (P₀.2.2.2 : ℝ)) := by
      have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    rw [e5]
    push_cast
    generalize Complex.exp (u * Complex.I) = A
    generalize Complex.exp (-2 * Real.pi * Complex.I * P₀.2.2.2) = A'
    field_simp

/-- **The new element on a neck of positive length.** -/
theorem exists_ifaceFinite (hβ : IsCutoff β) (hγ₀ : γ₀ ∈ o.cls) (hO : IsOpen O) (hx₀ : x₀ ∈ O) {r : X 0 → ℝ} {a : X 0 → ℂ} (hr : IsScSmooth (F := ScBanach.const ℝ) O r)
    (ha : IsScSmooth (F := ScBanach.const ℂ) O a) {P₀ : W4} (h₀ : (r x₀, P₀) ∈ parOpen o.T) (hr₀ : 0 < r x₀) (ha₀ : a x₀ = parGl o.T (r x₀, P₀)) {K : Set (X 0)} {vx vy : X 0 → ℂ → Tgt N}
    (hrev : ∀ x ∈ O, x ∈ K → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (a x) → vx x (expPolar p) = tShift (expProfile (r x)) (vy x (expPolar (glLength (a x) - p.1, glTwist (a x) - p.2))))
    (hx : ∀ z : ℂ, Real.exp (-2 * Real.pi * (glLength (a x₀) / 2 + 2)) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt o.δ o.δ_pos.le o.δ_mono vx x₀ z)
    (hy : ∀ z : ℂ, Real.exp (-2 * Real.pi * (glLength (a x₀) / 2 + 2)) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt o.δ o.δ_pos.le o.δ_mono vy x₀ z) (hlen : 2 < glLength (a x₀)) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ P' : X 0 → W4, IsScSmooth (F := ScBanach.const W4) O₁ P' ∧ P' x₀ = P₀ ∧
      ∃ h' : X 0 → (WeightedOrbit.sc o) 0, IsScSmooth O₁ h' ∧ ∀ x ∈ O₁, 0 < r x ∧ (r x, P' x) ∈ parOpen o.T ∧ parGl o.T (r x, P' x) = a x ∧
        (x ∈ K → IsIfaceVal β o γ₀ (r x) (P' x) (h' x) (vx x) (vy x)) := by
  have hγ := contDiff_loop hγ₀
  have hper := loopR_per γ₀
  obtain ⟨F, hF, hF0, hFa⟩ := exists_neckParams o.T_pos hr₀ h₀.1
  rw [← ha₀] at hF hF0 hFa
  have cr := continuousAt_of_isScSmooth hO hx₀ hr
  have ca := continuousAt_of_isScSmooth hO hx₀ ha
  have cq : ContinuousAt (fun x => (r x, a x)) x₀ := cr.prodMk ca
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hF
  have a0 : a x₀ ≠ 0 := by rw [ha₀]; exact fun h => hr₀.ne' ((orbitGluing_eq_zero_iff h₀.1 _).1 h)
  have cl : ContinuousAt (fun x => glLength (a x)) x₀ := ContinuousAt.comp (g := glLength) ((contDiffOn_expProfile.contDiffAt (Ioi_mem_nhds (norm_pos_iff.2 a0))).continuousAt.comp continuous_norm.continuousAt) ca
  have cP : ContinuousAt (fun x => (r x, F (r x, a x))) x₀ := cr.prodMk (ContinuousAt.comp (g := F) (f := fun x => (r x, a x)) hF.self_of_nhds.continuousAt cq)
  obtain ⟨O₂, hO₂s, hO₂, hx₂⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hx₀).and ((cr.eventually (lt_mem_nhds hr₀)).and ((cq.eventually (hVo.mem_nhds hxV)).and ((cq.eventually hFa).and
    ((cP.eventually ((isOpen_parOpen o.T).mem_nhds (by beta_reduce; rw [hF0]; exact h₀))).and
      ((cl.eventually (gt_mem_nhds (lt_add_one _))).and (cl.eventually (lt_mem_nhds hlen))))))))
  have hd₂ := isScDomain_open (X := X) hO₂
  have hs₂ : O₂ ⊆ O := fun x hx => (hO₂s hx).1
  have hP' : IsScSmooth (F := ScBanach.const W4) O₂ fun x => F (r x, a x) := by
    have h1 : IsScSmooth (F := ScBanach.const (ℝ × ℂ)) O₂ fun x => (r x, a x) := isScSmooth_pairConst hd₂ (IsScSmooth.of_subset hd₂ hs₂ hr) (IsScSmooth.of_subset hd₂ hs₂ ha)
    exact isScSmooth_contDiffOn_comp hd₂ h1 hVo (fun q hq => (show ContDiffAt ℝ ∞ F q from hV hq).contDiffWithinAt) fun x hx => (hO₂s hx).2.2.1
  obtain ⟨O₁, hO₁, hz₁, hs₁, g, hg, hgv⟩ := exists_collarData (S := glLength (a x₀) / 2 + 2) (by linarith) hx hy hO₂ hx₂ hP'
    (Qx := fun q => stdEnd (loopR γ₀) o.T o.k q.1.1 q.1.2.2.1 q.2) (Qy := fun q => stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) q.1.2.1 (q.1.2.2.1 + o.k * q.1.2.2.2) q.2)
    (contDiff_stdEnd_par hγ _ _ contDiff_fst (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
    (contDiff_stdEnd_par hγ _ _ (contDiff_fst.comp contDiff_snd) ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
    (fun _ _ _ => stdEnd_per_one hper _ _ _ _ _ _) (fun _ _ _ => stdEnd_per_one hper _ _ _ _ _ _)
  refine ⟨O₁, hO₁, hz₁, hs₁.trans hs₂, _, IsScSmooth.of_subset (isScDomain_open hO₁) hs₁ hP', hF0, g, hg, fun x hx' => ?_⟩
  obtain ⟨-, i1, -, i2, i3, i4, i5⟩ := hO₂s (hs₁ hx')
  have hgx := hgv x hx'
  refine ⟨i1, i3, i2, fun hK => ⟨fun h => absurd h i1.ne', fun _ p hp hp' => ?_, fun _ p hp hp' => ?_⟩⟩
  · rw [i2] at hp'
    rw [ifNeck_eq hβ o γ₀ (g x) i1 i3.1, i2]
    have low : p.1 ≤ glLength (a x) / 2 + 1 → vx x (expPolar p) = stdEnd (loopR γ₀) o.T o.k (F (r x, a x)).1 (F (r x, a x)).2.2.1 p + valP (g x) (upP p) := fun h => (hgx p hp (by linarith)).1
    have up : glLength (a x) / 2 - 1 ≤ p.1 → vx x (expPolar p) = stdEnd (loopR γ₀) o.T o.k (F (r x, a x)).1 (F (r x, a x)).2.2.1 p +
        valN (g x) (dnP (glLength (a x) - p.1, glTwist (a x) - p.2)) := fun h => by
      refine low_of_up i1 i3.1 (hrev x (hs₂ (hs₁ hx')) hK p (by linarith) hp') ?_
      rw [i2]
      exact (hgx (glLength (a x) - p.1, glTwist (a x) - p.2) (by simp only; linarith) (by simp only; linarith)).2
    rcases le_total p.1 (glLength (a x) / 2 - 1) with h1 | h1
    · rw [hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]
      exact low (by linarith)
    · rcases le_total (glLength (a x) / 2 + 1) p.1 with h2 | h2
      · rw [hβ.zero_of_ge (by linarith), hβ.one_of_le _ (by linarith), one_smul, zero_smul, zero_add]
        exact up h1
      · rw [← add_left_cancel ((low h2).symm.trans (up h1)), ← add_smul, add_comm (β _), hβ.symm, one_smul]
        exact low h2
  · rw [i2] at hp' ⊢
    exact hrev x (hs₂ (hs₁ hx')) hK p hp hp'

end SFT
