import SFT.Orientation.FloorMove
import SFT.Orientation.FreePoints
import SFT.Orientation.VariationsFill

/-!
# The fields of the variations on a surface with short necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `𝒱` be a family of variations for the finite set `Z`, on a surface without holomorphic vector fields which vanish on `Z`. If `∂̄ Y = A_v + B` with `Y = 0` on `Z`, then `Y` and `v` are bounded by the uniform norm of `B`.

* **`DomainVar.exists_field_bound`**: `|Y| ≤ C b` and `‖v‖ ≤ C b`, if `|B| ≤ b` in the discs of an atlas.
* **`DomainVar.exists_neck_bound`**: let `V` be a field with `∂̄V = A_v` on the surface with necks `z w = c_e`, `|c_e| ≤ ε`, up to twists of the necks, and `τ` a holomorphic field on the closed surface with the same values on `Z`. Then `|V - τ| ≤ K ε |τ|` off the discs, and `‖v‖ ≤ K ε |τ|`. So a field which moves only the trivial cylinders is small at the points of the other components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {X : NodalSurface 0} {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The field and the variation are bounded by the rest `B`** of `∂̄ Y = A_v + B`, in the uniform norms of the atlas `𝒜`. -/
theorem DomainVar.exists_field_bound (𝒱 : DomainVar X.j Z V) (𝒜 : DiscAtlas X.j Z) (hol : holFields X.j Z = ⊥) :
    ∃ C, 0 ≤ C ∧ ∀ (Y : X.S → E2) (v : V) (B : Omega01 X.j) (b : ℝ), SmoothVectorField Y → (∀ x ∈ Z, Y x = 0) → IsDbar X.j Y (𝒱.A v + B).val → 0 ≤ b → 𝒜.BddE B.val b → 𝒜.BddV Y (C * b) ∧ ‖v‖ ≤ C * b := by
  have hker : ∀ Y ∈ Gamma0 Z, IsDbar X.j Y (0 : Omega01 X.j).val → Y = 0 := fun Y hY hd =>
    holFields_unique hol hY.1 hY.2 hd smoothVectorField_zero (fun _ _ => rfl) isDbar_zero
  obtain ⟨C, hC, h⟩ := 𝒜.exists_apriori hker (-𝒱.A).toAddMonoidHom (fun r v => (map_smul (-𝒱.A) r v).trans (Omega01.ext fun x w => by
    rw [Omega01.smul_apply, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, DomainVar.val_smul]; rfl)) fun v hv => by
      have e : General.H1.mk X.j Z ((-𝒱.A) v) = 0 := General.H1.mk_eq_zero.2 hv
      have e' : 𝒱.cls (-v) = 0 := (congrArg (General.H1.mk X.j Z) (map_neg 𝒱.A v)).trans e
      exact neg_eq_zero.1 (𝒱.cls.injective (e'.trans (map_zero 𝒱.cls).symm))
  refine ⟨C, hC, fun Y v B b h1 h2 h3 hb h4 => h Y ⟨h1, h2⟩ _ h3 v b hb ?_⟩
  have e : 𝒱.A v + B + (-𝒱.A).toAddMonoidHom v = B := by
    change 𝒱.A v + B + -𝒱.A v = B
    abel
  rw [e]; exact h4

/-- **The estimate for short necks.** The discs `χ_e` belong to the ends of the necks; the neck at `e` ends at `opp e`. `V` is the field on the surface with necks, `H_e` its reading near the disc `e`, after the field of the twist is subtracted; `ℓ` is arbitrary. The constant `K` depends on the closed surface, the discs and `𝒱` only. -/
theorem DomainVar.exists_neck_bound {D : Type} [Finite D] (𝒱 : DomainVar X.j Z V) (𝒜 : DiscAtlas X.j Z) (hol : holFields X.j Z = ⊥) {χ : D → OpenPartialHomeomorph X.S ℂ} (hχ : ∀ e, HolChart X.j (χ e)) (ht : ∀ e, closedBall 0 1 ⊆ (χ e).target) (hd : DisjointDiscs χ) :
    ∃ K, 0 ≤ K ∧ ∀ (ε : ℝ) (c : D → ℂ) (opp : D → D) (H : D → ℂ → ℂ) (W : X.S → E2) (v : V) (τ : X.S → E2) (b : ℝ), 0 ≤ ε → ε ≤ 1 / 64 → K * ε ≤ 1 / 2 → (∀ e, c e ≠ 0 ∧ ‖c e‖ ≤ ε) →
      NeckField χ (𝒱.A v) H W → (∀ e, ∀ z : ℂ, ‖c e‖ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ (H e) z) → (∀ e, c (opp e) = c e) → (∀ e, ∃ ℓ : ℂ, ∀ w : ℂ, ‖c e‖ < ‖w‖ → ‖w‖ < 1 → H (opp e) w = -(ℓ * w) - w ^ 2 / c e * H e (c e / w)) →
      SmoothVectorField τ → IsDbar X.j τ (0 : Omega01 X.j).val → 0 ≤ b → 𝒜.BddV τ b → (∀ p ∈ Z, (τ p = 0 ∧ ∃ e, p ∈ (χ e).source ∧ χ e p = 0) ∨ (W p = τ p ∧ ∀ e, p ∈ (χ e).source → 3 / 4 < ‖χ e p‖)) →
      𝒜.BddV (fun x => fillField χ H W x - τ x) (K * ε * b) ∧ ‖v‖ ≤ K * ε * b := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_fill_bound 𝒜 hχ ht hd
  obtain ⟨C₃, hC₃, h3⟩ := 𝒱.exists_field_bound 𝒜 hol
  have := Fintype.ofFinite D
  choose c₁ hc₁ hr₁ _ using fun e => 𝒜.exists_bound (hχ e).smoothChart (isCompact_closedBall (0 : ℂ) 1) (ht e)
  set C₁ := ∑ e, c₁ e with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun e _ => hc₁ e
  have hle : ∀ e, c₁ e ≤ C₁ := fun e => Finset.single_le_sum (fun e _ => hc₁ e) (Finset.mem_univ e)
  refine ⟨2 * (C₃ * (C₂ * (15 * C₁))), by positivity, fun ε c opp H W v τ b hε hε1 hK hc hW hH hopp hrel hτ hτ0 hb hbτ hZ => ?_⟩
  set K₀ := C₃ * (C₂ * (15 * C₁)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set F := fillField χ H W with hF
  -- a rough version first: the field is smooth
  have hsm : SmoothVectorField F := by
    have hbd : ∀ e, ∃ m, 0 ≤ m ∧ ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ < 7 / 8 → ‖H e z - cauchyDiff (7 / 8) (H e) z‖ ≤ m := fun e => by
      have hs : ∀ z ∈ sphere (0 : ℂ) (7 / 8), DifferentiableAt ℂ (H e) z ∧ DifferentiableAt ℂ (H (opp e)) z := fun z hz => by
        have e1 : ‖z‖ = 7 / 8 := by simpa using hz
        have e2 := (hc e).2.trans hε1
        exact ⟨hH e z (by rw [e1]; linarith) (by rw [e1]; norm_num), hH (opp e) z (by rw [hopp, e1]; linarith) (by rw [e1]; norm_num)⟩
      obtain ⟨m₁, hm₁⟩ := (isCompact_sphere (0 : ℂ) (7 / 8)).exists_bound_of_continuousOn fun z hz => (hs z hz).1.continuousAt.continuousWithinAt
      obtain ⟨m₂, hm₂⟩ := (isCompact_sphere (0 : ℂ) (7 / 8)).exists_bound_of_continuousOn fun z hz => (hs z hz).2.continuousAt.continuousWithinAt
      obtain ⟨ℓ, hℓ⟩ := hrel e
      have a := (neck_split (M := max (max m₁ m₂) 0) (hc e).1 ((hc e).2.trans hε1) (hH e) (fun z h4 h5 => hH (opp e) z (by rw [hopp]; exact h4) h5) hℓ
        (fun z hz => (hm₁ z (by simpa using hz)).trans ((le_max_left _ _).trans (le_max_left _ _))) fun z hz => (hm₂ z (by simpa using hz)).trans ((le_max_right _ _).trans (le_max_left _ _))).1
      exact ⟨15 * ‖c e‖ * max (max m₁ m₂) 0, by positivity, a⟩
    choose m hm0 hm using hbd
    exact (h2 (𝒱.A v) H W (∑ e, m e) hW (Finset.sum_nonneg fun e _ => hm0 e) fun e z h4 h5 => (hm e z h4 h5).trans (Finset.single_le_sum (fun e _ => hm0 e) (Finset.mem_univ e))).1
  have hτ' : SmoothVectorField fun x => -τ x := by
    have := hτ.smul (-1); simpa only [neg_one_smul] using this
  have hU : SmoothVectorField fun x => F x - τ x := by simpa only [← sub_eq_add_neg] using hsm.add hτ'
  -- the norm of `F - τ`
  obtain ⟨n, hn0, hn, hmin⟩ : ∃ n, 0 ≤ n ∧ 𝒜.BddV (fun x => F x - τ x) n ∧ ∀ n', 0 ≤ n' → 𝒜.BddV (fun x => F x - τ x) n' → n ≤ n' := by
    letI := 𝒜.fieldNorm
    let U : DiscAtlas.fields X := ⟨fun x => F x - τ x, hU⟩
    exact ⟨‖U‖, norm_nonneg U, (𝒜.fieldNorm_le (V := U) (norm_nonneg U)).1 le_rfl, fun n' h0 h => (𝒜.fieldNorm_le (V := U) h0).2 h⟩
  -- the bound of `H_e` on the circles
  set M := C₁ * (n + b) with hM
  have hM0 : 0 ≤ M := by positivity
  have hcirc : ∀ e, ∀ z : ℂ, ‖z‖ = 7 / 8 → ‖H e z‖ ≤ M := fun e z hz => by
    have hz1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by rw [hz]; norm_num)
    have e1 : readV (χ e) F z = H e z := (hW.readV_fill hχ hd e (ht e hz1) (by rw [hz]; norm_num)).trans (fillFn_outer _ (by rw [hz]; norm_num))
    have e2 : H e z = readV (χ e) (fun x => F x - τ x) z + readV (χ e) τ z := by
      rw [DiscAtlas.readV_sub, sub_add_cancel, e1]
    rw [e2, hM, mul_add]
    exact (norm_add_le _ _).trans (add_le_add ((hr₁ e _ n hn z hz1).trans (mul_le_mul_of_nonneg_right (hle e) hn0)) ((hr₁ e _ b hbτ z hz1).trans (mul_le_mul_of_nonneg_right (hle e) hb)))
  have hsplit : ∀ e, ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ < 7 / 8 → ‖H e z - cauchyDiff (7 / 8) (H e) z‖ ≤ 15 * ε * M := fun e z h4 h5 => by
    obtain ⟨ℓ, hℓ⟩ := hrel e
    refine ((neck_split (hc e).1 ((hc e).2.trans hε1) (hH e) (fun z h4 h5 => hH (opp e) z (by rw [hopp]; exact h4) h5) hℓ (hcirc e) (hcirc (opp e))).1 z h4 h5).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc e).2 (by norm_num)) hM0
  obtain ⟨-, B, hB, hBb⟩ := h2 (𝒱.A v) H W (15 * ε * M) hW (by positivity) hsplit
  have hUd : IsDbar X.j (fun x => F x - τ x) (𝒱.A v + B).val := by
    have := isDbar_sub hsm hτ hB hτ0
    simpa only [Omega01.val_zero, sub_zero] using this
  have hUZ : ∀ x ∈ Z, F x - τ x = 0 := fun x hx => by
    rcases hZ x hx with ⟨h4, e, h5, h6⟩ | ⟨h4, h5⟩
    · rw [h4, sub_zero, hF, fillField_on hd h5 (by rw [h6, norm_zero]; norm_num), h6, fillFn_zero, map_zero]
    · rw [hF, fillField_off h5, h4, sub_self]
  obtain ⟨r1, r2⟩ := h3 _ v B (C₂ * (15 * ε * M)) hU hUZ hUd (by positivity) hBb
  have e1 : C₃ * (C₂ * (15 * ε * M)) = K₀ * ε * (n + b) := by rw [hK₀, hM]; ring
  rw [e1] at r1 r2
  have h4 : n ≤ K₀ * ε * (n + b) := hmin _ (by positivity) r1
  have h5 : K₀ * ε ≤ 1 / 4 := by linarith
  have h6 : K₀ * ε * n ≤ 1 / 4 * n := mul_le_mul_of_nonneg_right h5 hn0
  have h7 : K₀ * ε * b ≤ 1 / 4 * b := mul_le_mul_of_nonneg_right h5 hb
  have h8 : n ≤ b := by nlinarith
  have h9 : K₀ * ε * (n + b) ≤ 2 * K₀ * ε * b := by
    have := mul_le_mul_of_nonneg_left h8 (show 0 ≤ K₀ * ε by positivity)
    linarith
  exact ⟨fun i z hz => (r1 i z hz).trans h9, r2.trans h9⟩

end SFT
