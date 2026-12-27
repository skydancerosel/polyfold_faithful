import SFT.Orientation.VariationsShort
import SFT.Orientation.FloorDense

/-!
# The estimate for short necks with any values at the points of the cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

A trivial cylinder can carry several points of `Z`, for instance if an automorphism turns it. A vector field with any given values at these points is then not holomorphic in general; but there is one for which `∂̄τ` is a variation of the domain.

* **`DomainVar.exists_variation_fields`**: let `S` be an open and closed part of the closed surface which the variations split off. For any values at points of `Z` in `S` there are a variation `v` and a field `τ` with `∂̄τ = A_v`, both with support in `S`, such that `τ` has these values and is `0` at the other points of `Z`.
* **`DomainVar.exists_neck_bound_var`**, **`exists_family_bound_var`**: the estimates for the vector fields on the glued surfaces, compared with such a field `τ`.
* **`exists_anchor_bound`**: a field `U` on a glued surface with `∂̄U` in the variations, which is `0` at the points of `Z` off `S`, is bounded by `C ε |U|_Z|` at given points off `S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily SFT.Orientation

noncomputable section

namespace SFT

/-! ## 1. The fields with given values -/

section Fields

variable {X : NodalSurface 0} {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The value of a difference of forms. -/
theorem form_sub_val {k : AlmostComplexStructure E2 X.S} (A B : Omega01 k) (p : X.S) : (A - B).val p = A.val p - B.val p := ContinuousLinearMap.ext fun w => by
  have h := Omega01.add_apply (A - B) B p w
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The family multiplied by a number splits off the same parts. -/
theorem DomainVar.SplitsOff.cmul {𝒱 : DomainVar X.j Z V} {S : Set X.S} (h : 𝒱.SplitsOff S) {κ : ℂ} (hκ : κ ≠ 0) : (𝒱.cmul hκ).SplitsOff S := fun v => by
  obtain ⟨v', h1, h2⟩ := h v
  refine ⟨v', fun y hy => ContinuousLinearMap.ext fun w => ?_, fun y hy => ContinuousLinearMap.ext fun w => ?_⟩
  · change (κ • 𝒱.A v').val y w = _
    rw [Omega01.smul_apply, h1 y hy]; simp
  · change (κ • 𝒱.A v').val y w = (κ • 𝒱.A v).val y w
    rw [Omega01.smul_apply, Omega01.smul_apply, h2 y hy]

/-- **A field with one given value and `∂̄` in the variations**, with support in `S`. -/
theorem DomainVar.exists_variation_field (𝒱 : DomainVar X.j Z V) (hZ : Z.Finite) {S : Set X.S} (hS : IsClopen S) (hs : 𝒱.SplitsOff S) {q : X.S} (hqZ : q ∈ Z) (hq : q ∈ S) (x : E2) :
    ∃ (v : V) (τ : X.S → E2), SmoothVectorField τ ∧ IsDbar X.j τ (𝒱.A v).val ∧ τ q = x ∧ (∀ p ∈ Z, p ≠ q → τ p = 0) ∧ (∀ p ∉ S, τ p = 0) ∧ ∀ p ∉ S, (𝒱.A v).val p = 0 := by
  classical
  obtain ⟨L, hL⟩ := exists_field_value (X := X) (hZ.insert q) q
  obtain ⟨A₀, hA₀⟩ := exists_isDbar X.j (L x).2
  obtain ⟨v₀, hv₀⟩ := 𝒱.bij.2 (General.H1.mk X.j Z A₀)
  have h1 : General.H1.mk X.j Z (A₀ - 𝒱.A v₀) = 0 := by
    rw [show General.H1.mk X.j Z (A₀ - 𝒱.A v₀) = General.H1.mk X.j Z A₀ - General.H1.mk X.j Z (𝒱.A v₀) from map_sub (imDbar X.j Z).mkQ _ _]
    exact sub_eq_zero.2 hv₀.symm
  obtain ⟨η, ⟨e1, e2⟩, e3⟩ := General.H1.mk_eq_zero.1 h1
  -- before the restriction to `S`
  let ξ : X.S → E2 := fun p => (L x).1 p - η p
  have hη : SmoothVectorField fun p => -η p := by have := e1.smul (-1); simpa only [neg_one_smul] using this
  have k1 : SmoothVectorField ξ := by
    have := (L x).2.add hη
    simpa only [← sub_eq_add_neg] using this
  have k2 : IsDbar X.j ξ (𝒱.A v₀).val := by
    have e : (𝒱.A v₀).val = fun p => A₀.val p - (A₀ - 𝒱.A v₀).val p := funext fun p => by rw [form_sub_val, sub_sub_cancel]
    rw [e]; exact isDbar_sub (L x).2 e1 hA₀ e3
  have k3 : ∀ p ∈ Z, p ≠ q → ξ p = 0 := fun p hp hne => by
    change (L x).1 p - η p = 0
    rw [(hL x).2 p (mem_insert_of_mem _ hp) hne, e2 p hp, sub_zero]
  obtain ⟨v', s1, s2⟩ := hs v₀
  have hv : ∀ p, (𝒱.A (v₀ - v')).val p = (𝒱.A v₀).val p - (𝒱.A v').val p := fun p => by rw [map_sub, form_sub_val]
  have r1 : ∀ {p}, p ∈ S → (fun p => if p ∈ S then ξ p else 0) =ᶠ[𝓝 p] ξ := fun hp => Filter.mem_of_superset (hS.isOpen.mem_nhds hp) fun y hy => if_pos hy
  have r2 : ∀ {p}, p ∉ S → (fun p => if p ∈ S then ξ p else 0) =ᶠ[𝓝 p] fun _ => 0 := fun hp => Filter.mem_of_superset (hS.isClosed.isOpen_compl.mem_nhds hp) fun y hy => if_neg hy
  refine ⟨v₀ - v', fun p => if p ∈ S then ξ p else 0, fun p => ?_, fun φ hφ p hp w => ?_, ?_, fun p hp hne => ?_, fun p hp => if_neg hp, fun p hp => by rw [hv, s2 p hp, sub_self]⟩
  · by_cases h : p ∈ S
    · exact (k1 p).congr_of_eventuallyEq ((r1 h).mono fun y hy => by simp only [hy])
    · exact (smoothVectorField_zero p).congr_of_eventuallyEq ((r2 h).mono fun y hy => by simp only [hy])
  · by_cases h : p ∈ S
    · have h3 : readVF φ (fun p => if p ∈ S then ξ p else 0) =ᶠ[𝓝 p] readVF φ ξ := (r1 h).mono fun y hy => congrArg (dC φ y) hy
      rw [dC_congr h3, hv, s1 p h, sub_zero]
      exact k2 φ hφ p hp w
    · have h3 : readVF φ (fun p => if p ∈ S then ξ p else 0) =ᶠ[𝓝 p] readVF φ fun _ => 0 := (r2 h).mono fun y hy => congrArg (dC φ y) hy
      rw [dC_congr h3, hv, s2 p h, sub_self]
      exact isDbar_zero φ hφ p hp w
  · change (if q ∈ S then (L x).1 q - η q else 0) = x
    rw [if_pos hq, (hL x).1, e2 q hqZ, sub_zero]
  · change (if p ∈ S then ξ p else 0) = 0
    rw [k3 p hp hne, ite_self]

/-- **Fields with given values at the points `z_e` and `∂̄` in the variations**, with support in `S`. They are bounded by `M |t|`. -/
theorem DomainVar.exists_variation_fields (𝒱 : DomainVar X.j Z V) (𝒜 : DiscAtlas X.j Z) (hZ : Z.Finite) {S : Set X.S} (hS : IsClopen S) (hs : 𝒱.SplitsOff S) {C : Type} [Finite C] {z : C → X.S} (hz : Injective z) (hzZ : ∀ e, z e ∈ Z) (hzS : ∀ e, z e ∈ S) :
    ∃ M, 0 ≤ M ∧ ∀ t : C → E2, ∃ (v : V) (τ : X.S → E2), SmoothVectorField τ ∧ IsDbar X.j τ (𝒱.A v).val ∧ (∀ e, τ (z e) = t e) ∧ (∀ p ∈ Z, p ∉ range z → τ p = 0) ∧ (∀ p ∉ S, τ p = 0) ∧ (∀ p ∉ S, (𝒱.A v).val p = 0) ∧ ∀ T, 0 ≤ T → (∀ e, ‖t e‖ ≤ T) → 𝒜.BddV τ (M * T) := by
  classical
  have := Fintype.ofFinite C
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  choose v Y k1 k2 k3 k4 k5 k6 using fun (e : C) (i : Fin 2) => 𝒱.exists_variation_field hZ hS hs (hzZ e) (hzS e) (b i)
  choose B hB0 hB using fun e i => 𝒜.exists_bddV (k1 e i)
  refine ⟨∑ c : C × Fin 2, B c.1 c.2, Finset.sum_nonneg fun c _ => hB0 _ _, fun t => ?_⟩
  let g : V × (X.S → E2) := ∑ c : C × Fin 2, t c.1 c.2 • (v c.1 c.2, Y c.1 c.2)
  have hg : g ∈ velSub (∅ : Set X.S) 𝒱.A := Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ⟨k1 c.1 c.2, fun _ h => absurd h (notMem_empty _), k2 c.1 c.2⟩
  have g1 : g.1 = ∑ c : C × Fin 2, t c.1 c.2 • v c.1 c.2 := map_sum (LinearMap.fst ℝ V (X.S → E2)) _ _
  have g2 : ∀ p, g.2 p = ∑ c : C × Fin 2, t c.1 c.2 • Y c.1 c.2 p := fun p => map_sum (LinearMap.proj p ∘ₗ LinearMap.snd ℝ V (X.S → E2)) _ _
  refine ⟨g.1, g.2, hg.1, hg.2.2, fun e => ?_, fun p hp hr => ?_, fun p hp => ?_, fun p hp => ?_, fun T hT ht i w hw => ?_⟩
  · rw [g2, Fintype.sum_prod_type, Finset.sum_eq_single e (fun e' _ he => Finset.sum_eq_zero fun i _ => by
      change t e' i • Y e' i (z e) = 0
      rw [k4 e' i (z e) (hzZ e) fun h => he (hz h).symm, smul_zero]) fun h => absurd (Finset.mem_univ _) h]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr (t e))
    change t e i • Y e i (z e) = _
    rw [k3]; rfl
  · rw [g2]; exact Finset.sum_eq_zero fun c _ => by rw [k4 c.1 c.2 p hp fun h => hr ⟨_, h.symm⟩, smul_zero]
  · rw [g2]; exact Finset.sum_eq_zero fun c _ => by rw [k5 c.1 c.2 p hp, smul_zero]
  · rw [g1]
    refine Finset.sum_induction _ (fun v => (𝒱.A v).val p = 0) (fun v v' h h' => ContinuousLinearMap.ext fun x => ?_) (by rw [map_zero]; rfl) fun c _ => ?_
    · rw [map_add, Omega01.add_apply, h, h']; exact add_zero _
    · rw [map_smul, DomainVar.val_smul, Pi.smul_apply, k6 c.1 c.2 p hp, smul_zero]
  · change ‖dc (𝒜.ψ i) ((𝒜.ψ i).symm w) (g.2 ((𝒜.ψ i).symm w))‖ ≤ _
    rw [g2, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul (hB c.1 c.2 i w hw) ((PiLp.norm_apply_le (t c.1) c.2).trans (ht c.1)) (norm_nonneg _) (hB0 _ _)

end Fields

/-! ## 2. The estimate for short necks -/

section Necks

variable {X : NodalSurface 0} {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The estimate for short necks, with a field `τ` such that `∂̄τ` is a variation `A_{v₀}`.** The case `v₀ = 0` is `DomainVar.exists_neck_bound`. -/
theorem DomainVar.exists_neck_bound_var {D : Type} [Finite D] (𝒱 : DomainVar X.j Z V) (𝒜 : DiscAtlas X.j Z) (hol : holFields X.j Z = ⊥) {χ : D → OpenPartialHomeomorph X.S ℂ} (hχ : ∀ e, HolChart X.j (χ e)) (ht : ∀ e, closedBall 0 1 ⊆ (χ e).target) (hd : DisjointDiscs χ) :
    ∃ K, 0 ≤ K ∧ ∀ (ε : ℝ) (c : D → ℂ) (opp : D → D) (H : D → ℂ → ℂ) (W : X.S → E2) (v v₀ : V) (τ : X.S → E2) (b : ℝ), 0 ≤ ε → ε ≤ 1 / 64 → K * ε ≤ 1 / 2 → (∀ e, c e ≠ 0 ∧ ‖c e‖ ≤ ε) →
      NeckField χ (𝒱.A v) H W → (∀ e, ∀ z : ℂ, ‖c e‖ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ (H e) z) → (∀ e, c (opp e) = c e) → (∀ e, ∃ ℓ : ℂ, ∀ w : ℂ, ‖c e‖ < ‖w‖ → ‖w‖ < 1 → H (opp e) w = -(ℓ * w) - w ^ 2 / c e * H e (c e / w)) →
      SmoothVectorField τ → IsDbar X.j τ (𝒱.A v₀).val → 0 ≤ b → 𝒜.BddV τ b → (∀ p ∈ Z, (τ p = 0 ∧ ∃ e, p ∈ (χ e).source ∧ χ e p = 0) ∨ (W p = τ p ∧ ∀ e, p ∈ (χ e).source → 3 / 4 < ‖χ e p‖)) →
      𝒜.BddV (fun x => fillField χ H W x - τ x) (K * ε * b) ∧ ‖v - v₀‖ ≤ K * ε * b := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_fill_bound 𝒜 hχ ht hd
  obtain ⟨C₃, hC₃, h3⟩ := 𝒱.exists_field_bound 𝒜 hol
  have := Fintype.ofFinite D
  choose c₁ hc₁ hr₁ _ using fun e => 𝒜.exists_bound (hχ e).smoothChart (isCompact_closedBall (0 : ℂ) 1) (ht e)
  set C₁ := ∑ e, c₁ e with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun e _ => hc₁ e
  have hle : ∀ e, c₁ e ≤ C₁ := fun e => Finset.single_le_sum (fun e _ => hc₁ e) (Finset.mem_univ e)
  refine ⟨2 * (C₃ * (C₂ * (15 * C₁))), by positivity, fun ε c opp H W v v₀ τ b hε hε1 hK hc hW hH hopp hrel hτ hτ0 hb hbτ hZ => ?_⟩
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
    let := 𝒜.fieldNorm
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
  have hUd : IsDbar X.j (fun x => F x - τ x) (𝒱.A (v - v₀) + B).val := by
    have e : (𝒱.A (v - v₀) + B).val = fun x => (𝒱.A v + B).val x - (𝒱.A v₀).val x := funext fun x => by rw [map_sub, sub_add_eq_add_sub, form_sub_val]
    rw [e]; exact isDbar_sub hsm hτ hB hτ0
  have hUZ : ∀ x ∈ Z, F x - τ x = 0 := fun x hx => by
    rcases hZ x hx with ⟨h4, e, h5, h6⟩ | ⟨h4, h5⟩
    · rw [h4, sub_zero, hF, fillField_on hd h5 (by rw [h6, norm_zero]; norm_num), h6, fillFn_zero, map_zero]
    · rw [hF, fillField_off h5, h4, sub_self]
  obtain ⟨r1, r2⟩ := h3 _ (v - v₀) B (C₂ * (15 * ε * M)) hU hUZ hUd (by positivity) hBb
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

end Necks

/-! ## 3. The estimate for the glued surfaces of a family -/

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α}

/-- **The estimate for the glued surfaces of a family, with a field `τ` such that `∂̄τ` is a variation of the closed surface.** The case `v₀ = 0` is `exists_family_bound`. -/
theorem exists_family_bound_var (hF : IsUniformizing .exponential F) {Z : Set α.X.S} (𝒱 : DomainVar α.X.j Z F.𝔡.E) (h𝒱 : ∀ v p, (𝒱.A v).val p = fderiv ℝ (fun w => (F.𝔡.j w).J p) 0 v) (𝒜 : DiscAtlas α.X.j Z) (hol : holFields α.X.j Z = ⊥) {κ : ℂ} (hκ : κ ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (o₀ : F.O), 0 ≤ ε → ε ≤ 1 / 64 → C * ε ≤ 1 / 2 → o₀.1.2 = 0 → (∀ x, (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0 ∧ ‖(frozenBase (short_exponential F) o₀).c₀.at' x‖ ≤ ε) →
      ∀ (w : F.Npar o₀ × F.𝔡.E) (v₀ : F.𝔡.E) (U : (F.surf .exponential o₀).X.S → E2) (τ : α.X.S → E2) (b : ℝ), SmoothVectorField U → IsDbar (F.surf .exponential o₀).X.j U (κ • (neckVar o₀ hF).A w).val →
      SmoothVectorField τ → IsDbar α.X.j τ (κ • 𝒱.A v₀).val → 0 ≤ b → 𝒜.BddV τ b →
      (∀ p ∈ Z, (τ p = 0 ∧ p ∈ nodalPts α.X) ∨ (pullF (frozenBase (short_exponential F) o₀) U p = τ p ∧ ∀ x, p ∉ F.𝒟.cdisk x 1)) →
      (∃ W : α.X.S → E2, (∀ p, (∀ x, p ∉ F.𝒟.cdisk x 1) → W p = pullF (frozenBase (short_exponential F) o₀) U p) ∧ 𝒜.BddV (fun x => W x - τ x) (C * ε * b)) ∧ ‖w.2 - v₀‖ ≤ C * ε * b := by
  have hs := short_exponential F
  let χ : nodalPts α.X → OpenPartialHomeomorph α.X.S ℂ := (inner F.𝒟 twoScale).chart
  have hχ : ∀ x, HolChart α.X.j (χ x) := fun x => ⟨((inner F.𝒟 twoScale).hol x).smooth, ((inner F.𝒟 twoScale).hol x).smooth_symm, ((inner F.𝒟 twoScale).hol x).holo⟩
  obtain ⟨C, hC, h⟩ := (𝒱.cmul hκ).exists_neck_bound_var 𝒜 hol hχ (fun x => (inner F.𝒟 twoScale).target x) fun x x' p a1 a2 a3 a4 => eq_of_mem (𝒟 := inner F.𝒟 twoScale) ⟨a1, a2⟩ ⟨a3, a4⟩
  refine ⟨C, hC, fun ε o₀ hε hε1 hCε ho hc w v₀ U τ b hU hd hτ hτ0 hb hbτ hZ => ?_⟩
  have hsub : ∀ {p : α.X.S}, (∀ x, p ∉ F.𝒟.cdisk x 1) → ∀ x, p ∉ (inner F.𝒟 twoScale).cdisk x 1 := fun hp x hx => hp x (disk_subset_cdisk _ _ (inner_cdisk_subset (l := twoScale) x hx))
  have ek : α.X.j = (frozenBase hs o₀).k₀ := by
    change α.X.j = F.𝔡.j o₀.1.2
    rw [ho, F.𝔡.j_zero]
  -- the form of the deformation, for the structure of the base
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Omega01 (frozenBase hs o₀).k₀, ∀ p, A₀.val p = (𝒱.A w.2).val p := by
    generalize 𝒱.A w.2 = A
    revert A; rw [ek]; exact fun A => ⟨A, fun _ => rfl⟩
  have hG := isGluedForm_neckVar o₀ hF (fun x => (hc x).1) κ w (A₀ := A₀) fun p => by rw [hA₀, h𝒱, ho]
  have hhalf : ∀ x, ‖(frozenBase hs o₀).c₀.at' x‖ ≤ 1 / 2 := fun x => ((hc x).2.trans hε1).trans (by norm_num)
  have hN := NeckField.cast ek.symm (A' := (𝒱.cmul hκ).A w.2) (fun p => ContinuousLinearMap.ext fun v => by
    change (κ • A₀).val p v = (κ • 𝒱.A w.2).val p v
    rw [Omega01.smul_apply, Omega01.smul_apply, hA₀, ← ek]) (neckField_isNeckField hG (fun x => (hc x).1) hhalf hU hd)
  set ℓ : nodalPts α.X → ℂ := fun x => 2 * Complex.I * κ * (-2 * Real.pi * w.1.1 (nodeOf x)) with hℓ
  have hℓp : ∀ x, ℓ (partner x) = ℓ x := fun x => by rw [hℓ]; simp only [nodeOf_partner]
  have res := h ε (fun x => (frozenBase hs o₀).c₀.at' x) partner (neckRead (frozenBase hs o₀) U ℓ) (neckField (frozenBase hs o₀) U ℓ) w.2 v₀ τ b hε hε1 hCε hc hN
    (fun x z a1 a2 => differentiableAt_neckRead hG (fun x => (hc x).1) hU hd x a1 a2.le) (fun x => (frozenBase hs o₀).c₀.at_partner x)
    (fun x => ⟨ℓ x, fun z a1 a2 => neckRead_partner (fun x => (hc x).1) hℓp x a1 a2⟩) hτ hτ0 hb hbτ fun p hp => ?_
  · refine ⟨⟨_, fun p hp => ?_, res.1⟩, res.2⟩
    rw [fillField_off fun x hx => ?_, neckField_off (hsub hp)]
    by_contra h'
    exact hsub hp x ⟨hx, (not_lt.1 h').trans (by norm_num)⟩
  · rcases hZ p hp with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨a1, ⟨p, a2⟩, (inner F.𝒟 twoScale).mem ⟨p, a2⟩, (inner F.𝒟 twoScale).zero ⟨p, a2⟩⟩
    · refine Or.inr ⟨(neckField_off (hsub a2)).trans a1, fun x hx => ?_⟩
      by_contra h'
      exact hsub a2 x ⟨hx, (not_lt.1 h').trans (by norm_num)⟩

/-! ## 4. The bound off the cylinders -/

/-- **The bound for short necks, for any number of points on the cylinders.** `S` is an open and closed part of the closed surface which the variations split off. `U` is a field on the glued surface `α_{o₀}` with `∂̄U = κ A'`, `A'` the variation in the direction `w`; it is `0` at the points of `Z` off `S`, and at most `T` at the points of `Z` in `S`. Then `U` is bounded by `K ε T` at the points of `Υ` off `S`, and `w` differs by at most `K ε T` from a variation with support in `S`. -/
theorem exists_anchor_bound (hF : IsUniformizing .exponential F) {Z : Set α.X.S} (hZ : Z.Finite) (𝒱 : DomainVar α.X.j Z F.𝔡.E) (h𝒱 : ∀ v p, (𝒱.A v).val p = fderiv ℝ (fun w => (F.𝔡.j w).J p) 0 v) (𝒜 : DiscAtlas α.X.j Z) (hol : holFields α.X.j Z = ⊥) {κ : ℂ} (hκ : κ ≠ 0)
    (hZd : ∀ p ∈ Z, p ∈ nodalPts α.X ∨ ∀ x, p ∉ F.𝒟.cdisk x 1) {S : Set α.X.S} (hS : IsClopen S) (hs : 𝒱.SplitsOff S) (Υ : Finset α.X.S) :
    ∃ K, 0 ≤ K ∧ ∀ (ε : ℝ) (o₀ : F.O), 0 ≤ ε → ε ≤ 1 / 64 → K * ε ≤ 1 / 2 → o₀.1.2 = 0 → (∀ x, (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0 ∧ ‖(frozenBase (short_exponential F) o₀).c₀.at' x‖ ≤ ε) →
      ∀ (w : F.Npar o₀ × F.𝔡.E) (U : (F.surf .exponential o₀).X.S → E2) (T : ℝ), SmoothVectorField U → IsDbar (F.surf .exponential o₀).X.j U (κ • (neckVar o₀ hF).A w).val →
      (∀ p ∈ Z, p ∉ nodalPts α.X → p ∉ S → pullF (frozenBase (short_exponential F) o₀) U p = 0) → 0 ≤ T → (∀ p ∈ Z, p ∉ nodalPts α.X → p ∈ S → ‖pullF (frozenBase (short_exponential F) o₀) U p‖ ≤ T) →
      (∀ p ∈ Υ, (∀ x, p ∉ F.𝒟.cdisk x 1) → p ∉ S → ‖pullF (frozenBase (short_exponential F) o₀) U p‖ ≤ K * ε * T) ∧ ∃ v₀ : F.𝔡.E, (∀ p ∉ S, (𝒱.A v₀).val p = 0) ∧ ‖w.2 - v₀‖ ≤ K * ε * T := by
  classical
  obtain ⟨K₀, hK₀, h0⟩ := exists_family_bound_var hF 𝒱 h𝒱 𝒜 hol hκ
  let C : Type := {p : α.X.S // p ∈ Z ∧ p ∉ nodalPts α.X ∧ p ∈ S}
  have : Finite C := (hZ.subset fun p (hp : p ∈ {p | p ∈ Z ∧ p ∉ nodalPts α.X ∧ p ∈ S}) => hp.1).to_subtype
  obtain ⟨M, hM, h1⟩ := (𝒱.cmul hκ).exists_variation_fields 𝒜 hZ hS (hs.cmul hκ) (C := C) (z := Subtype.val) Subtype.val_injective (fun e => e.2.1) fun e => e.2.2.2
  choose c hc hcb using exists_point_bound 𝒜
  have hS0 : 0 ≤ ∑ p ∈ Υ, c p := Finset.sum_nonneg fun p _ => hc p
  have a0 : 0 ≤ K₀ * M := mul_nonneg hK₀ hM
  refine ⟨K₀ + K₀ * M + (∑ p ∈ Υ, c p) * (K₀ * M), by positivity, fun ε o₀ hε hε1 hK ho hcs w U T hU hd hU0 hT hUT => ?_⟩
  obtain ⟨v₀, τ, t1, t2, t3, t4, t5, t5', t6⟩ := h1 fun e => pullF (frozenBase (short_exponential F) o₀) U e.1
  have a1 : 0 ≤ K₀ * M * ε := mul_nonneg a0 hε
  have a2 : 0 ≤ (∑ p ∈ Υ, c p) * (K₀ * M) * ε := mul_nonneg (mul_nonneg hS0 a0) hε
  have a3 : 0 ≤ K₀ * ε := mul_nonneg hK₀ hε
  obtain ⟨⟨V, hV, hVb⟩, hw⟩ := h0 ε o₀ hε hε1 (by nlinarith) ho hcs w v₀ U τ (M * T) hU hd t1 t2 (mul_nonneg hM hT) (t6 T hT fun e => hUT e.1 e.2.1 e.2.2.1 e.2.2.2) fun p hp => by
    by_cases hn : p ∈ nodalPts α.X
    · exact Or.inl ⟨t4 p hp fun ⟨e, he⟩ => e.2.2.1 (he ▸ hn), hn⟩
    · refine Or.inr ⟨?_, (hZd p hp).resolve_left hn⟩
      by_cases hr : p ∈ S
      · exact (t3 ⟨p, hp, hn, hr⟩).symm
      · rw [hU0 p hp hn hr, t5 p hr]
  refine ⟨fun p hp hpd hpS => ?_, v₀, fun p hp => ContinuousLinearMap.ext fun x => ?_, hw.trans ?_⟩
  · have b1 := hcb p _ _ hVb
    rw [hV p hpd, t5 p hpS, sub_zero] at b1
    have b2 : c p ≤ ∑ p ∈ Υ, c p := Finset.single_le_sum (fun p _ => hc p) hp
    refine b1.trans ?_
    have b3 : 0 ≤ K₀ * ε * (M * T) := by positivity
    have b4 := mul_le_mul_of_nonneg_right b2 b3
    have b5 := mul_nonneg a1 hT
    have b6 := mul_nonneg a3 hT
    nlinarith
  · have h2 := congrArg (fun R : E2 →L[ℝ] E2 => κ⁻¹.re • R x + κ⁻¹.im • α.X.j.J p (R x)) (t5' p hp)
    change κ⁻¹.re • (κ • 𝒱.A v₀).val p x + κ⁻¹.im • α.X.j.J p ((κ • 𝒱.A v₀).val p x) = κ⁻¹.re • (0 : E2 →L[ℝ] E2) x + κ⁻¹.im • α.X.j.J p ((0 : E2 →L[ℝ] E2) x) at h2
    rw [← Omega01.smul_apply, smul_smul, inv_mul_cancel₀ hκ, one_smul] at h2
    rw [h2]; simp
  · have b5 := mul_nonneg a2 hT
    have b6 := mul_nonneg a3 hT
    nlinarith

end SFT
