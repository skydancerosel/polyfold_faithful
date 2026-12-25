import SFT.Building.FormWriting

/-!
# Patching of families of forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof
of Proposition 3.39.

A family of forms on a noded surface is given near every point by a local formula. The formulas need to agree only for some of the parameters. With a partition of unity they define a family for all
parameters near `x₀`, and it has the prescribed values for the parameters for which the formulas agree.

* `IsLocalFamilyOn`: the local conditions on an open set `U` of the surface.
* **`exists_patch`**: a finite partition of unity for a covering, which near the points of `W` consists of one function.
* **`IsLocalFamilyOn.sum`**: the sum `∑ χ_i Λ_i` satisfies the local conditions on the whole surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} {W : EndSystem X}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Z : ScBanach} {Ξ Ξ' : Z 0 → X.S → E2 →L[ℝ] F} {x₀ : Z 0} {ℓ : ℕ} {y : X.S}

/-! ## 1. Operations -/

section Operations

variable (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3)

include hℓ in
lemma isScCyl_zero {O : Set (Z 0)} (hO : IsScDomain Z O) : IsScCyl (X := Z) δ h0 hmono ℓ O fun _ _ => (0 : F) := fun L => ⟨fun _ => 0, isScSmooth_zeroMap hO _, fun x _ => by
  filter_upwards [evC_ae (k := ℓ + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) hℓ 0] with p hp
  exact hp.trans ((map_zero (evL (k := ℓ + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) hℓ p)).trans (map_zero L).symm)⟩

include hℓ in
lemma scFormAt_zero {z₀ : ℂ} : ScFormAt ℓ δ h0 hmono (fun (_ : Z 0) (_ : ℂ) => (0 : F)) x₀ z₀ := by
  have hU := isOpen_univ (X := Z 0)
  exact ⟨univ, 1, mem_univ _, hU, one_pos, (isScCyl_zero hℓ (isScDomain_open (X := Z) hU)).congr fun x _ => funext fun p => (smul_zero _).symm⟩

include hℓ hℓ3 in
/-- The family in every coordinate at the point. -/
theorem FormAt.chart (h : FormAt ℓ δ h0 hmono Ξ x₀ y) (ha : ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), ∀ v, Ξ q.1 q.2 (X.j.J q.2 v) = -J₀ (Ξ q.1 q.2 v)) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S}
    (hφ : X.IsHolChart φ c) (hy : y ∈ φ.source) : ScFormAt ℓ δ h0 hmono (fun x => read X φ (Ξ x)) x₀ (φ y) := by
  obtain ⟨φ₀, c₀, hφ₀, hy₀, h1⟩ := h
  have e := φ.left_inv hy
  exact scFormAt_change (J₀ := J₀) hℓ hℓ3 hφ₀ hφ (φ.map_source hy) (by rwa [e]) (by rwa [e]) (by rwa [e])

lemma tendsto_symm {φ : OpenPartialHomeomorph X.S ℂ} (hy : y ∈ φ.source) : Tendsto (fun q : Z 0 × ℂ => (q.1, φ.symm q.2)) (𝓝 (x₀, φ y)) (𝓝 (x₀, y)) := by
  have t : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by have := φ.continuousAt_symm (φ.map_source hy); rwa [ContinuousAt, φ.left_inv hy] at this
  exact continuousAt_fst.prodMk_nhds (t.comp continuousAt_snd)

theorem FormAt.congr (h : FormAt ℓ δ h0 hmono Ξ x₀ y) (e : ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), Ξ q.1 q.2 = Ξ' q.1 q.2) : FormAt ℓ δ h0 hmono Ξ' x₀ y := by
  obtain ⟨φ, c, hφ, hy, h1⟩ := h
  refine ⟨φ, c, hφ, hy, h1.congr ?_⟩
  filter_upwards [(tendsto_symm hy).eventually e] with q hq
  simp only [read]; rw [hq]

include hℓ in
/-- The zero family. -/
theorem FormAt.zero : FormAt ℓ δ h0 hmono (fun (_ : Z 0) (_ : X.S) => (0 : E2 →L[ℝ] F)) x₀ y := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  exact ⟨φ, y, hφ, hφ.1, scFormAt_zero hℓ⟩

include hℓ hℓ3 in
/-- Multiplication by a smooth function. -/
theorem FormAt.smul (h : FormAt ℓ δ h0 hmono Ξ x₀ y) {κ : X.S → ℝ} (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ) : FormAt ℓ δ h0 hmono (fun x z => κ z • Ξ x z) x₀ y := by
  obtain ⟨φ, c, hφ, hy, h1⟩ := h
  have hU := isOpen_univ (X := Z 0)
  have hθ : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (Z 0)) fun _ => (0 : ℝ) := isScSmooth_const_val (isScDomain_open hU) _
  exact ⟨φ, c, hφ, hy, scFormAt_mulP h1 hℓ hℓ3 hU (mem_univ x₀) hθ (Φ := fun w => κ (φ.symm w.2) • ContinuousLinearMap.id ℝ F)
    (((continuousAt_snd (p := ((0 : ℝ), φ y))).eventually (φ.open_target.mem_nhds (φ.map_source hy))).mono fun w hw => by
      have h4 := (hκ _).comp w.2 (hφ.smooth_symm w.2 hw)
      exact (ContDiffAt.comp (g := fun z => κ (φ.symm z)) (f := Prod.snd) w (contMDiffAt_iff_contDiffAt.1 h4) contDiffAt_snd).smul contDiffAt_const)⟩

include hℓ hℓ3 in
theorem FormAt.add (h : FormAt ℓ δ h0 hmono Ξ x₀ y) (h' : FormAt ℓ δ h0 hmono Ξ' x₀ y) (ha : ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), ∀ v, Ξ q.1 q.2 (X.j.J q.2 v) = -J₀ (Ξ q.1 q.2 v)) :
    FormAt ℓ δ h0 hmono (fun x z => Ξ x z + Ξ' x z) x₀ y := by
  obtain ⟨φ, c, hφ, hy, h1⟩ := h'
  exact ⟨φ, c, hφ, hy, ScFormAt.add (h.chart hℓ hℓ3 ha hφ hy) h1⟩

theorem FormCont.zero : FormCont (fun _ : X.S => (0 : E2 →L[ℝ] F)) y := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  exact ⟨φ, y, hφ, hφ.1, continuousAt_const⟩

theorem FormCont.congr {η η' : X.S → E2 →L[ℝ] F} (h : FormCont η y) (e : η =ᶠ[𝓝 y] η') : FormCont η' y := by
  obtain ⟨φ, c, hφ, hy, h1⟩ := h
  exact ⟨φ, c, hφ, hy, h1.congr (e.mono fun z hz => congrArg (fun T : E2 →L[ℝ] F => T (X.vec φ z 1)) hz)⟩

theorem FormCont.smul {η : X.S → E2 →L[ℝ] F} (h : FormCont η y) {κ : X.S → ℝ} (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ) : FormCont (fun z => κ z • η z) y := by
  obtain ⟨φ, c, hφ, hy, h1⟩ := h
  exact ⟨φ, c, hφ, hy, hκ.continuous.continuousAt.smul h1⟩

/-- The values are continuous in every coordinate. -/
theorem FormCont.chart {η : X.S → E2 →L[ℝ] F} (h : FormCont η y) (ha : ∀ᶠ z in 𝓝 y, ∀ v, η z (X.j.J z v) = -J₀ (η z v)) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S}
    (hφ : X.IsHolChart φ c) (hy : y ∈ φ.source) : ContinuousAt (fun z => η z (X.vec φ z 1)) y := by
  obtain ⟨φ₀, c₀, hφ₀, hy₀, h1⟩ := h
  have h2 : ContinuousAt (fun z => X.dφ φ₀ z (X.vec φ z 1)) y := (hφ₀.smooth_factor hφ hy₀ hy (c' := fun _ => 1) contMDiffAt_const).continuousAt
  refine (((conjMul J₀).continuous.continuousAt.comp h2).clm_apply h1).congr ?_
  filter_upwards [ha, φ₀.open_source.mem_nhds hy₀] with z h3 h4
  exact (form_apply h3 hφ₀ h4 _).symm

theorem FormCont.add {η η' : X.S → E2 →L[ℝ] F} (h : FormCont η y) (h' : FormCont η' y) (ha : ∀ᶠ z in 𝓝 y, ∀ v, η z (X.j.J z v) = -J₀ (η z v)) : FormCont (fun z => η z + η' z) y := by
  obtain ⟨φ, c, hφ, hy, h1⟩ := h'
  exact ⟨φ, c, hφ, hy, (h.chart ha hφ hy).add h1⟩

end Operations

/-! ## 2. Local families and their sums -/

/-- **The local conditions** on a family of forms `Λ_x`, `x ∈ O`, at the points of the open set `U`. -/
structure IsLocalFamilyOn (W : EndSystem X) (J₀ : F →L[ℝ] F) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (Λ : Z 0 → X.S → E2 →L[ℝ] F) (x₀ : Z 0) (O : Set (Z 0)) (U : Set X.S) : Prop where
  isOpen : IsOpen O
  mem : x₀ ∈ O
  anti : ∀ x ∈ O, ∀ y ∈ U, y ∉ W.pts → ∀ v, Λ x y (X.j.J y v) = -J₀ (Λ x y v)
  zero : ∀ x ∈ O, ∀ y ∈ U, y ∈ W.pts → Λ x y = 0
  off : ∀ y ∈ U, y ∉ W.pts → FormAt ℓ δ h0 hmono Λ x₀ y
  cont : ∀ y ∈ U, y ∉ W.pts → ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), FormCont (Λ q.1) q.2
  ends : ∀ z ∈ U, z ∈ W.pts → ∃ (φ : OpenPartialHomeomorph X.S ℂ) (s₀ : ℝ) (G : Z 0 → ℝ × ℝ → F), W.IsDisk φ z ∧ 0 ≤ s₀ ∧
    IsScCyl (fun m => W.w m z) (W.w_nonneg 0 z) (W.mono z) ℓ O G ∧
    ∀ x ∈ O, (Continuous (G x) ∧ ∀ s t, G x (s, t + 1) = G x (s, t)) ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → G x p = Λ x (X.polar φ p) (X.ds φ (X.polar φ p))

/-- **A finite partition of unity for a covering of the surface**; near a point of `W` one function is `1`, and the others vanish. -/
structure IsPatch (W : EndSystem X) {ι : Type} [Fintype ι] (U : ι → Set X.S) (χ : ι → X.S → ℝ) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  smooth : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (χ i)
  sub : ∀ i, tsupport (χ i) ⊆ U i
  sum : ∀ y, ∑ i, χ i y = 1
  near : ∀ z ∈ W.pts, ∃ i, z ∈ U i ∧ ∀ᶠ y in 𝓝 z, χ i y = 1 ∧ ∀ j, j ≠ i → χ j y = 0

/-- **Every covering by open sets `U y ∋ y` has a finite partition of unity** of this kind. -/
theorem exists_patch (W : EndSystem X) {U : X.S → Set X.S} (hU : ∀ y, IsOpen (U y)) (hy : ∀ y, y ∈ U y) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → X.S) (χ : ι → X.S → ℝ), IsPatch W (fun i => U (a i)) χ := by
  classical
  let V : X.S → Set X.S := fun y => U y ∩ (W.pts \ {y})ᶜ
  have hV : ∀ y, IsOpen (V y) := fun y => (hU y).inter (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV fun y _ => mem_iUnion.2 ⟨y, hy y, fun h => h.2 rfl⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ (fun i : t => V i.1) (fun i => hV _) fun y hy' => by
    obtain ⟨i, hi, h1⟩ := mem_iUnion₂.1 (ht hy')
    exact mem_iUnion.2 ⟨⟨i, hi⟩, h1⟩
  have hsum : ∀ y, ∑ i, ρ i y = 1 := fun y => by rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ y)
  refine ⟨t, inferInstance, Subtype.val, fun i => ρ i, ⟨fun i => hU _, fun i => (ρ i).contMDiff, fun i => (hρ i).trans inter_subset_left, hsum, fun z hz => ?_⟩⟩
  have h0 : ∀ i : t, i.1 ≠ z → ∀ᶠ y in 𝓝 z, ρ i y = 0 := fun i hi => by
    filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds fun h => (hρ i h).2 ⟨hz, fun h' => hi h'.symm⟩] with y hy using image_eq_zero_of_notMem_tsupport hy
  obtain ⟨i, hi, h1⟩ := mem_iUnion₂.1 (ht (mem_univ z))
  have h2 : i = z := by
    by_contra h3
    exact h1.2 ⟨hz, fun h' => h3 h'.symm⟩
  subst h2
  have h3 : ∀ᶠ y in 𝓝 i, ∀ j : t, j ≠ ⟨i, hi⟩ → ρ j y = 0 := eventually_all.2 fun j => by
    by_cases e : j = ⟨i, hi⟩
    · exact Eventually.of_forall fun _ h => absurd e h
    · exact (h0 j fun h => e (Subtype.ext h)).mono fun _ h _ => h
  refine ⟨⟨i, hi⟩, h1.1, h3.mono fun y h4 => ⟨?_, h4⟩⟩
  have h5 := hsum y
  rwa [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => h4 j hj) (fun h => absurd (Finset.mem_univ _) h)] at h5

section Sum

variable {ι : Type} [Fintype ι] {U : ι → Set X.S} {χ : ι → X.S → ℝ} {Λ : ι → Z 0 → X.S → E2 →L[ℝ] F} {O : ι → Set (Z 0)} (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3)

include hℓ hℓ3 in
/-- **The sum of the local families** satisfies the local conditions on the whole surface. -/
theorem IsPatch.isLocalFamily (hχ : IsPatch W U χ) (h : ∀ i, IsLocalFamilyOn W J₀ ℓ δ h0 hmono (Λ i) x₀ (O i) (U i)) :
    IsLocalFamily W J₀ ℓ δ h0 hmono (fun x y => ∑ i, χ i y • Λ i x y) x₀ (⋂ i, O i) := by
  classical
  have hO : IsOpen (⋂ i, O i) := isOpen_iInter_of_finite fun i => (h i).isOpen
  have hx : x₀ ∈ ⋂ i, O i := mem_iInter.2 fun i => (h i).mem
  -- every term is anti-linear
  have ha : ∀ i, ∀ x ∈ ⋂ i, O i, ∀ y ∉ W.pts, ∀ v, χ i y • Λ i x y (X.j.J y v) = -J₀ (χ i y • Λ i x y v) := fun i x hx y hy v => by
    by_cases h1 : y ∈ U i
    · rw [(h i).anti x (mem_iInter.1 hx i) y h1 hy, map_smul, smul_neg]
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => h1 (hχ.sub i h2)]; simp
  have hap : ∀ y ∉ W.pts, ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), q.1 ∈ (⋂ i, O i) ∧ q.2 ∉ W.pts := fun y hy => prod_mem_nhds (hO.mem_nhds hx) (EndSystem.eventually_notMem hy)
  have hcase : ∀ i y, y ∈ U i ∨ ∀ᶠ z in 𝓝 y, χ i z = 0 := fun i y => by
    by_cases h1 : y ∈ tsupport (χ i)
    · exact Or.inl (hχ.sub i h1)
    · refine Or.inr ?_
      filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds h1] with z hz using image_eq_zero_of_notMem_tsupport hz
  have hoff : ∀ y ∉ W.pts, ∀ s : Finset ι, FormAt ℓ δ h0 hmono (fun x z => ∑ i ∈ s, χ i z • Λ i x z) x₀ y := fun y hy s => by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using FormAt.zero hℓ
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine FormAt.add (J₀ := J₀) hℓ hℓ3 ?_ ih ((hap y hy).mono fun q hq v => ha i q.1 hq.1 q.2 hq.2 v)
      rcases hcase i y with h1 | h1
      · exact ((h i).off y h1 hy).smul hℓ hℓ3 (hχ.smooth i)
      · refine (FormAt.zero hℓ).congr ?_
        filter_upwards [(continuousAt_snd (p := (x₀, y))).eventually h1] with q hq
        rw [hq, zero_smul]
  have hcont : ∀ y ∉ W.pts, ∀ s : Finset ι, ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), FormCont (fun z => ∑ i ∈ s, χ i z • Λ i q.1 z) q.2 := fun y hy s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Eventually.of_forall fun _ => FormCont.zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have h2 : ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), FormCont (fun z => χ i z • Λ i q.1 z) q.2 := by
        rcases hcase i y with h1 | h1
        · exact ((h i).cont y h1 hy).mono fun q hq => hq.smul (hχ.smooth i)
        · filter_upwards [(continuousAt_snd (p := (x₀, y))).eventually h1.eventually_nhds] with q hq
          exact FormCont.zero.congr (hq.mono fun z hz => by change (0 : E2 →L[ℝ] F) = χ i z • Λ i q.1 z; rw [hz, zero_smul])
      filter_upwards [ih, h2, hap y hy] with q h3 h4 h5
      exact h4.add (J₀ := J₀) h3 ((EndSystem.eventually_notMem h5.2).mono fun z hz v => ha i q.1 h5.1 z hz v)
  refine ⟨hO, hx, fun x hx y hy v => ?_, fun x hx y hy => ?_, fun y hy => hoff y hy _, fun y hy => hcont y hy _, fun z hz => ?_⟩
  · simp only [_root_.sum_apply, _root_.smul_apply, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => ha i x hx y hy v
  · refine Finset.sum_eq_zero fun i _ => ?_
    rcases hcase i y with h1 | h1
    · rw [(h i).zero x (mem_iInter.1 hx i) y h1 hy, smul_zero]
    · rw [h1.self_of_nhds, zero_smul]
  · obtain ⟨i, hi, h1⟩ := hχ.near z hz
    obtain ⟨φ, s₀, G, hφ, hs, hG, hGv⟩ := (h i).ends z hi hz
    obtain ⟨s, hs'⟩ := hφ.hol.exists_polar_nhds h1
    refine ⟨φ, max s s₀, G, hφ, hs.trans (le_max_right _ _), hG.restrict (isScDomain_open (X := Z) hO) (iInter_subset _ i), fun x hx => ⟨(hGv x (mem_iInter.1 hx i)).1, fun p hp => ?_⟩⟩
    have h2 : χ i (X.polar φ p) = 1 ∧ ∀ j, j ≠ i → χ j (X.polar φ p) = 0 := (hs' p ((le_max_left _ _).trans hp)).2
    rw [(hGv x (mem_iInter.1 hx i)).2 p ((le_max_right _ _).trans hp), Finset.sum_eq_single i (fun j _ hj => by rw [h2.2 j hj, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), h2.1, one_smul]

end Sum

end SFT
