import SFT.Building.IndexGlobalMap

/-!
# Regular points as punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The index formula over a punctured surface uses a puncture on every component. For a component without punctures one regular point `z` is made a puncture. This file has the objects: the
system of weights with the additional punctures `Z`, the bundle and the terms of order zero over it. At a point of `Z` everything is smooth, so in polar coordinates the
bundle has constant limits, and the asymptotic operator is `-J₀ ∂_t`.

* `SmNear`: smooth near a point; `SmNear.endClass`, `SmNear.bddEnd`, `end_ds`: the behaviour in polar coordinates.
* `EndSystem.addP`: the system with the additional punctures; `EndBundle.addP`: the bundle over it.
* `isMatched_addP`, `isZeroOrder_addP`, `values_addP`, **`isAsymptotic_addP`**: the hypotheses of the index formula are preserved.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

noncomputable section

namespace SFT

/-! ## 1. Functions which are smooth near a point -/

section Near

variable {X : NodedSurface} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {z : X.S} {f g : X.S → V}

/-- The function is smooth near `z`. -/
def SmNear (f : X.S → V) (z : X.S) : Prop := ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ f y

lemma SmNear.congr (h : SmNear f z) (e : ∀ᶠ y in 𝓝 z, g y = f y) : SmNear g z := by
  filter_upwards [h, e.eventually_nhds] with y h1 h2 using h1.congr_of_eventuallyEq h2

lemma SmNear.add (h : SmNear f z) (h' : SmNear g z) : SmNear (fun y => f y + g y) z := by
  filter_upwards [h, h'] with y h1 h2 using h1.add h2

lemma SmNear.clm (h : SmNear f z) (L : V →L[ℝ] V') : SmNear (fun y => L (f y)) z := h.mono fun _ h1 => L.contDiff.contMDiff.contMDiffAt.comp _ h1

lemma SmNear.smul {c : X.S → ℝ} (hc : SmNear c z) (h : SmNear f z) : SmNear (fun y => c y • f y) z := by
  filter_upwards [hc, h] with y h1 h2 using h1.smul h2

lemma SmNear.apply {T : X.S → V →L[ℝ] V'} (hT : SmNear T z) (h : SmNear f z) : SmNear (fun y => T y (f y)) z := by
  filter_upwards [hT, h] with y h1 h2 using h1.clm_apply h2

/-- A smooth function with values in `[0, 1]` which is `1` near `z` and has its support in `U`. -/
theorem exists_cut_one (z : X.S) {U : Set X.S} (hU : U ∈ 𝓝 z) : ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ᶠ y in 𝓝 z, χ y = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨V, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V', h1', h2', h3'⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 h1)
  obtain ⟨χ, a1, a2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E2) (n := ⊤) (isOpen_interior (s := V)).isClosed_compl h2'
    (disjoint_left.2 fun x hx hx' => hx (h3' hx'))
  refine ⟨χ, χ.contMDiff, mem_of_superset h1' fun y hy => a2 hy, (closure_minimal (fun y hy => ?_) h2).trans h3⟩
  by_contra h4
  exact hy (a1 fun h5 => h4 (interior_subset h5))

theorem SmNear.exists_global (h : SmNear f z) : ∃ g : X.S → V, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ g ∧ ∀ᶠ y in 𝓝 z, g y = f y := by
  obtain ⟨χ, h1, h2, h3⟩ := exists_cut_one z h
  exact ⟨fun y => χ y • f y, contMDiff_of_tsupport fun y hy => (h1 y).smul (h3 (tsupport_smul_subset_left _ _ hy)), h2.mono fun y hy => by beta_reduce; rw [hy, one_smul]⟩

variable {φ : OpenPartialHomeomorph X.S ℂ}

/-- **In polar coordinates a function which is smooth near `z` tends to its value**, with all weights below `2π`. -/
theorem SmNear.endClass [FiniteDimensional ℝ V] (h : SmNear f z) (hφ : X.IsHolChart φ z) (k : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 2 * Real.pi) : EndClass k δ (fun p => f (X.polar φ p)) (f z) := by
  obtain ⟨g, hg, e⟩ := h.exists_global
  have h2 : EndClass (k + 2) δ (fun p => g (X.polar φ p)) (g z) := EndSystem.EndBundle.endClass_smooth hg hφ (by omega) h0 h1
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds e
  rw [EndClass] at h2 ⊢
  refine (P1WiEnd.mono (Nat.le_add_right k 2) h2).congr (s₁ := s) fun p hp => ?_
  have h3 : g (X.polar φ p) = f (X.polar φ p) := (hs p hp).2
  rw [h3, e.self_of_nhds]

theorem SmNear.end_sub [FiniteDimensional ℝ V] (h : SmNear f z) (hφ : X.IsHolChart φ z) (k : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 2 * Real.pi) : P1WiEnd k δ fun p => f (X.polar φ p) - f z := by
  have h2 := h.endClass hφ k h0 h1
  rwa [EndClass] at h2

theorem SmNear.bddEnd (h : SmNear f z) (hφ : X.IsHolChart φ z) : BddEnd fun p => f (X.polar φ p) := by
  obtain ⟨g, hg, e⟩ := h.exists_global
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds e
  have h1 : BddEnd fun p => g (X.polar φ p) := bddEnd_polar (a := fun z => g (φ.symm z)) (by
    have h0 : φ.target ∈ 𝓝 (0 : ℂ) := φ.open_target.mem_nhds (hφ.2.1 ▸ φ.map_source hφ.1)
    filter_upwards [h0] with w hw
    exact contMDiffAt_iff_contDiffAt.1 ((hg _).comp w (hφ.smooth_symm w hw)))
  exact h1.congr (s₁ := s) fun p hp => (hs p hp).2

/-- The value on `∂_s` of a smooth form is a smooth function which vanishes at `z`. -/
theorem exists_ds_coeff {a : X.S → E2 →L[ℝ] V} (hφ : X.IsHolChart φ z) (h : ∀ c : ℂ, SmNear (fun y => a y (X.vec φ y c)) z) :
    SmNear (fun y => a y (X.ds φ y)) z ∧ a z (X.ds φ z) = 0 := by
  refine ⟨?_, by rw [NodedSurface.ds, hφ.2.1]; simp⟩
  have h1 : SmNear (fun y => -2 * Real.pi * φ y) z := EndSystem.EndBundle.smooth_ds hφ hφ.1
  refine (((h1.clm Complex.reCLM).smul (h 1)).add ((h1.clm Complex.imCLM).smul (h Complex.I))).congr (Eventually.of_forall fun y => ?_)
  have h2 : ∀ c : ℂ, X.vec φ y c = c.re • X.vec φ y 1 + c.im • X.vec φ y Complex.I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [NodedSurface.ds, h2, map_add, map_smul, map_smul]; rfl

/-- **The value on `∂_s` of a smooth form decays.** -/
theorem end_ds [FiniteDimensional ℝ V] {a : X.S → E2 →L[ℝ] V} (hφ : X.IsHolChart φ z) (h : ∀ c : ℂ, SmNear (fun y => a y (X.vec φ y c)) z) (k : ℕ) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 2 * Real.pi) : P1WiEnd k δ fun p => a (X.polar φ p) (X.ds φ (X.polar φ p)) := by
  obtain ⟨h2, h3⟩ := exists_ds_coeff hφ h
  have h4 := h2.endClass hφ k h0 h1
  rw [EndClass, h3] at h4
  exact h4.congr (s₁ := 0) fun p _ => sub_zero _

end Near

/-! ## 2. The system and the bundle with the additional punctures -/

variable {X : NodedSurface} (W : EndSystem X) {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts)

/-- **The points of `Z` are additional punctures.** The weights are those of `W`. -/
def EndSystem.addP : EndSystem X where
  Γ := W.Γ ∪ Z
  D := W.D
  finite := W.finite.union hZ
  sub := W.sub
  disj := fun p hp x hx h => h.elim (W.disj p hp x hx) fun h => disjoint_left.1 hd h (Or.inr ⟨p, hp, hx⟩)
  w := W.w
  pos := W.pos
  mono := W.mono
  lt := W.lt

variable {W}

lemma mem_addP {x : X.S} : x ∈ (W.addP hZ hd).pts ↔ x ∈ W.pts ∨ x ∈ Z := by
  constructor
  · rintro ((h | h) | h)
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  · rintro ((h | h) | h)
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]

lemma notMem_addP {x : X.S} (h : x ∉ (W.addP hZ hd).pts) : x ∉ W.pts := fun h' => h ((mem_addP hZ hd).2 (Or.inl h'))

lemma node_addP {x : X.S} (h : x ∈ (W.addP hZ hd).pts) (h' : x ∉ (W.addP hZ hd).Γ) : x ∈ W.pts ∧ x ∉ W.Γ :=
  ⟨((mem_addP hZ hd).1 h).resolve_right fun h1 => h' (Or.inr h1), fun h1 => h' (Or.inl h1)⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma smNear_coeff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : X.S → V} (h : W.IsCoeff C) {z : X.S} (hz : z ∉ W.pts) : SmNear C z :=
  (EndSystem.eventually_notMem hz).mono fun y hy => h.smooth y hy

lemma isCoeff_addP {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : X.S → V} (h : W.IsCoeff C) : (W.addP hZ hd).IsCoeff C where
  smooth y hy := h.smooth y (notMem_addP hZ hd hy)
  bdd x hx φ hφ := by
    by_cases h1 : x ∈ W.pts
    · exact h.bdd x h1 φ hφ
    · exact (smNear_coeff h h1).bddEnd hφ

variable [FiniteDimensional ℝ F] (B : W.EndBundle F) {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- **The bundle over the system with the additional punctures.** -/
def EndSystem.EndBundle.addP : (W.addP hZ hd).EndBundle F :=
  ⟨B.P, B.K, fun y hy => B.P_P y (notMem_addP hZ hd hy), fun y hy => B.K_K y (notMem_addP hZ hd hy), fun y hy => B.P_K y (notMem_addP hZ hd hy),
    fun y hy => B.K_P y (notMem_addP hZ hd hy), isCoeff_addP hZ hd B.P_coeff, isCoeff_addP hZ hd B.K_coeff⟩

variable {B}

theorem isMatched_addP (hB : B.IsMatched) : (B.addP hZ hd).IsMatched where
  lim x hx hΓ := hB.lim x (node_addP hZ hd hx hΓ).1 (node_addP hZ hd hx hΓ).2
  pair := hB.pair

/-- The values of a term of order zero on coordinate vector fields are smooth. -/
theorem smNear_term (hA : B.IsZeroOrder A) {z : X.S} (hz : z ∉ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) (c : ℂ) :
    SmNear (fun y => ContinuousLinearMap.apply ℝ F (X.vec φ y c) ∘L A y) z := by
  obtain ⟨φ', hφ', h1⟩ := hA.smooth z hz
  have h2 : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y => X.dφ φ' y (X.vec φ y c)) y := by
    filter_upwards [φ.open_source.mem_nhds hφ.1, φ'.open_source.mem_nhds hφ'.1] with y a1 a2
    exact hφ'.smooth_factor hφ a2 a1 contMDiffAt_const
  have hq : SmNear (fun y => X.dφ φ' y (X.vec φ y c)) z := h2
  have hN : SmNear (fun y => ContinuousLinearMap.apply ℝ F (X.vec φ' y 1) ∘L A y) z := h1
  have hK : SmNear (fun y => B.K y ∘L (ContinuousLinearMap.apply ℝ F (X.vec φ' y 1) ∘L A y)) z := by
    filter_upwards [smNear_coeff B.K_coeff hz, hN] with y a1 a2 using a1.clm_comp a2
  refine (((hq.clm Complex.reCLM).smul hN).add ((hq.clm (-Complex.imCLM)).smul hK)).congr ?_
  filter_upwards [EndSystem.eventually_notMem hz, φ'.open_source.mem_nhds hφ'.1] with y a1 a2
  ext u
  have h3 : X.vec φ y c = (X.dφ φ' y (X.vec φ y c)).re • X.vec φ' y 1 + (X.dφ φ' y (X.vec φ y c)).im • X.j.J y (X.vec φ' y 1) := by
    rw [hφ'.J_vec a2, mul_one, ← map_smul, ← map_smul, ← map_add]
    conv_lhs => rw [← hφ'.vec_dφ a2 (X.vec φ y c)]
    congr 1
    apply Complex.ext <;> simp
  change A y u (X.vec φ y c) = (X.dφ φ' y (X.vec φ y c)).re • A y u (X.vec φ' y 1) + (-(X.dφ φ' y (X.vec φ y c)).im) • B.K y (A y u (X.vec φ' y 1))
  conv_lhs => rw [h3]
  rw [map_add, map_smul, map_smul, hA.anti y a1, smul_neg, neg_smul]

/-- The term, read as a function of the vector with values in the endomorphisms. -/
lemma term_flip (y : X.S) (v : E2) : (A y).flip v = ContinuousLinearMap.apply ℝ F v ∘L A y := rfl

theorem isZeroOrder_addP (hA : B.IsZeroOrder A) : (B.addP hZ hd).IsZeroOrder A where
  anti y hy := hA.anti y (notMem_addP hZ hd hy)
  smooth y hy := hA.smooth y (notMem_addP hZ hd hy)
  bdd x hx := by
    by_cases h1 : x ∈ W.pts
    · obtain ⟨φ, a1, a2, a3⟩ := hA.bdd x h1
      exact ⟨φ, a1, a2, fun h => a3 (node_addP hZ hd hx h).2⟩
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      exact ⟨φ, hφ, (exists_ds_coeff (a := fun y => (A y).flip) hφ fun c => smNear_term hA h1 hφ c).1.bddEnd hφ,
        fun h => absurd (node_addP hZ hd hx h).1 h1⟩

/-- Terms of order zero decay at the regular points. -/
theorem decaysAt_add {z : X.S} (hz : z ∉ W.pts) {A' : X.S → F →L[ℝ] E2 →L[ℝ] F} (hA : B.IsZeroOrder A) (hA' : B.IsZeroOrder A') :
    EndSystem.EndBundle.DecaysAt (W.addP hZ hd) (A - A') z := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart z
  refine ⟨φ, hφ, fun k m => ?_⟩
  have h1 := end_ds (a := fun y => (A y).flip) hφ (fun c => smNear_term hA hz hφ c) k (W.w_pos m z).le (W.lt m z)
  have h2 := end_ds (a := fun y => (A' y).flip) hφ (fun c => smNear_term hA' hz hφ c) k (W.w_pos m z).le (W.lt m z)
  exact (h1.add (h2.clm (-ContinuousLinearMap.id ℝ (F →L[ℝ] F)))).congr (s₁ := 0) fun p _ => (sub_eq_add_neg _ _).symm

theorem hasNodeLim_addP (h : B.HasNodeLim) : (B.addP hZ hd).HasNodeLim := fun x hx hΓ => h x (node_addP hZ hd hx hΓ).1 (node_addP hZ hd hx hΓ).2

theorem values_addP {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀] (h : Global.Values F₀ B) :
    Global.Values F₀ (B.addP hZ hd) where
  cx x hx := h.cx x fun h' => hx (Or.inl h')
  lim x hx hΓ := h.lim x (node_addP hZ hd hx hΓ).1 (node_addP hZ hd hx hΓ).2
  pair := h.pair

/-- **At a regular point the bundle has an asymptotic form with `S = 0`**, for a complex frame `g` of the fibre with the inverse `l`. -/
theorem exists_asymForm_of {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {z : X.S} (hz : z ∉ W.pts) (hA : B.IsZeroOrder A) (J₀ : ComplexStr V) {g : V →L[ℝ] F} {l : F →L[ℝ] V}
    (hKg : ∀ v, B.K z (g v) = g (J₀.J v)) (hgl : ∀ v, g (l v) = B.P z v) (hlg : ∀ v, l (g v) = v) : ∃ Ψ : (B.addP hZ hd).AsymForm V A z, Ψ.J₀ = J₀ ∧ Ψ.S = 0 := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart z
  have hP := smNear_coeff B.P_coeff hz
  have hK := smNear_coeff B.K_coeff hz
  exact ⟨{
    φ := φ
    hφ := hφ
    J₀ := J₀
    S := 0
    symm := isSymm_zero
    smooth_S := isLoopSmooth_zero
    gap := fun m μ hμ h => h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m z, show (W.addP hZ hd).w m z = W.w m z from rfl]))
    G := fun _ => g
    L := fun _ => l
    a := fun _ => 0
    smooth_G := contDiff_const
    smooth_L := contDiff_const
    smooth_a := contDiff_const
    per_G := fun _ => rfl
    per_L := fun _ => rfl
    per_a := fun _ => rfl
    inv := fun _ => hlg
    lim_P := fun n m => (hP.end_sub hφ n (W.w_pos m z).le (W.lt m z)).congr (s₁ := 0) fun p _ =>
      congrArg (B.P (X.polar φ p) - ·) (ContinuousLinearMap.ext fun v => (hgl v).symm)
    lim_K := fun n m => (hK.end_sub hφ n (W.w_pos m z).le (W.lt m z)).congr (s₁ := 0) fun p _ =>
      congrArg (B.K (X.polar φ p) - ·) (ContinuousLinearMap.ext fun v => by
        change B.K z v = g (J₀.J (l v)); rw [← hKg, hgl, B.K_P z hz])
    lim_A := fun n m => (end_ds (a := fun y => (A y).flip) hφ (fun c => smNear_term hA hz hφ c) n (W.w_pos m z).le (W.lt m z)).congr (s₁ := 0) fun p _ => (sub_zero _).symm
    eq_S := fun t v => by simp }, rfl, rfl⟩

/-- The frame of the fibre from a complex isomorphism `V → F₀`. -/
theorem exists_asymForm_add {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {z : X.S} (hz : z ∉ W.pts)
    (hA : B.IsZeroOrder A) (hV : Global.IsCxMap F₀ (B.K z)) (J₀ : ComplexStr V) (hd₀ : J₀.cdim = finrank ℂ F₀) : ∃ Ψ : (B.addP hZ hd).AsymForm V A z, Ψ.J₀ = J₀ ∧ Ψ.S = 0 := by
  obtain ⟨g₀, h1, h2⟩ := Global.exists_fib hV
  obtain ⟨e, he⟩ := Global.exists_cx_equiv F₀ (J₀.J : V →L[ℝ] V) J₀.sq (by rw [J₀.finrank_eq, hd₀])
  refine exists_asymForm_of hZ hd hz hA J₀ (g := g₀ ∘L (e : V →L[ℝ] F₀)) (l := (e.symm : F₀ →L[ℝ] V) ∘L Global.lInv g₀ (B.K z)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · change B.K z (g₀ (e v)) = g₀ (e (J₀.J v))
    rw [h2, he]
  · change g₀ (e (e.symm _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (Global.lInv_right hV h1 h2 v).trans (by rw [B.K_K z hz, neg_neg])
  · change e.symm (Global.lInv g₀ (B.K z) (g₀ (e v))) = v
    exact (congrArg e.symm (Global.lInv_left h1 h2 (e v))).trans (e.symm_apply_apply v)

/-- At a regular point there is always an asymptotic form. -/
theorem exists_asymForm_reg {z : X.S} (hz : z ∉ W.pts) (hA : B.IsZeroOrder A) : ∃ k, Nonempty ((B.addP hZ hd).AsymForm (CxE k) A z) := by
  let R : Submodule ℝ F := LinearMap.range (B.P z : F →ₗ[ℝ] F)
  have hR : ∀ v : R, B.P z v = v := fun ⟨v, w, hw⟩ => by
    have hw' : B.P z w = v := hw
    change B.P z v = v; rw [← hw', B.P_P z hz]
  let K₁ : R →L[ℝ] R := ((B.K z).comp R.subtypeL).codRestrict R fun v => ⟨B.K z v, B.P_K z hz v⟩
  obtain ⟨k, T, hT⟩ := exists_cxE K₁ fun v => Subtype.ext (by
    change B.K z (B.K z v) = -(v : F)
    rw [B.K_K z hz, hR])
  obtain ⟨Ψ, -⟩ := exists_asymForm_of hZ hd hz hA (cxE k) (g := R.subtypeL.comp (T : CxE k →L[ℝ] R)) (l := (T.symm : R →L[ℝ] CxE k).comp ((B.P z).codRestrict R fun v => ⟨v, rfl⟩))
    (fun v => congrArg Subtype.val (hT v)) (fun v => by
      change ((T (T.symm _) : R) : F) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]; rfl) fun v => by
      change T.symm _ = v
      rw [ContinuousLinearEquiv.symm_apply_eq]; exact Subtype.ext (hR (T v))
  exact ⟨k, ⟨Ψ⟩⟩

/-- The asymptotic form at a puncture of `W`, over `W⁺`. -/
def _root_.SFT.EndSystem.EndBundle.AsymForm.addP {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {x : X.S} (Ψ : B.AsymForm V A x) : (B.addP hZ hd).AsymForm V A x :=
  ⟨Ψ.φ, Ψ.hφ, Ψ.J₀, Ψ.S, Ψ.symm, Ψ.smooth_S, Ψ.gap, Ψ.G, Ψ.L, Ψ.a, Ψ.smooth_G, Ψ.smooth_L, Ψ.smooth_a, Ψ.per_G, Ψ.per_L, Ψ.per_a, Ψ.inv, Ψ.lim_P, Ψ.lim_K, Ψ.lim_A, Ψ.eq_S⟩

/-- **The bundle over the system with the additional punctures is asymptotic** to translation invariant bundles at all punctures. -/
theorem isAsymptotic_addP (h : B.IsAsymptotic A) (hA : B.IsZeroOrder A) : (B.addP hZ hd).IsAsymptotic A where
  punct x hx := by
    rcases hx with hx | hx
    · obtain ⟨V, i1, i2, i3, ⟨Ψ⟩⟩ := h.punct x hx
      exact ⟨V, i1, i2, i3, ⟨Ψ.addP hZ hd⟩⟩
    · obtain ⟨k, ⟨Ψ⟩⟩ := exists_asymForm_reg hZ hd (fun h' => disjoint_left.1 hd hx h') hA
      exact ⟨CxE k, _, _, _, ⟨Ψ⟩⟩
  node := hasNodeLim_addP hZ hd h.node

end SFT
