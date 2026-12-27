import SFT.Building.IndexGlobalModel

/-!
# The existence of a frame over a punctured surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. A complex vector bundle over a surface with at least one puncture in every component is trivial.

* `Values.exists_equiv`: identifications `e_x` of the fibres of the frames at the punctures with `F₀`.
* `Values.exists_finite_frame`: a frame off a finite set. The generic frame is changed in finitely many discs.
* `Values.exists_normal_frame`: a frame off a finite set, equal to the local frames near all points of the set which are not punctures, and to `Λ_x β_x` near the punctures.
* **`Values.exists_globalFrame`**: `GlobalFrame F₀ 𝓕` is not empty, if every component of the surface contains a puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Global

local notation "S¹" => AddCircle (1 : ℝ)

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
  {W : EndSystem X} {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

namespace Values

variable (hB : Values F₀ B) (𝓕 : B.PunctureFrames A)

/-! ## 1. The frames at the punctures -/

lemma chart_at (x : W.Γ) : X.IsHolChart (𝓕.Φ x).φ x.1 := 𝓕.at_x x ▸ (𝓕.Φ x).hφ

lemma mem_U (x : W.Γ) : x.1 ∈ (𝓕.Φ x).U := 𝓕.at_x x ▸ 𝓕.mem x

lemma notMem_pts (x : W.Γ) {y : X.S} (hy : y ∈ (𝓕.Φ x).U) (hyx : y ≠ x.1) : y ∉ W.pts := fun h => hyx (((𝓕.Φ x).pt y hy h).trans (𝓕.at_x x))

include hB in
/-- **The identifications of the fibres with `F₀`.** -/
theorem exists_equiv (x : W.Γ) : ∃ e : 𝓕.V x ≃L[ℝ] F₀, ∀ v, e ((𝓕.Φ x).J₀.J v) = Complex.I • e v := by
  obtain ⟨s, hs⟩ := (chart_at 𝓕 x).exists_polar_mem (inter_mem (nhdsWithin_le_nhds ((𝓕.Φ x).isOpen.mem_nhds (mem_U 𝓕 x))) self_mem_nhdsWithin)
  obtain ⟨-, hy, hyx⟩ := hs (s, 0) le_rfl
  set y := X.polar (𝓕.Φ x).φ (s, 0)
  have hyp := notMem_pts 𝓕 x hy hyx
  have hi : Injective ((𝓕.Φ x).Λ y : 𝓕.V x →ₗ[ℝ] F) := fun v w h => by
    rw [← (𝓕.Φ x).inv y hy hyp v, ← (𝓕.Φ x).inv y hy hyp w]; exact congrArg _ h
  have h1 : LinearMap.range ((𝓕.Φ x).Λ y : 𝓕.V x →ₗ[ℝ] F) = LinearMap.range (B.K y : F →ₗ[ℝ] F) := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨-(𝓕.Φ x).Λ y ((𝓕.Φ x).J₀.J w), ?_⟩
      change B.K y (-(𝓕.Φ x).Λ y ((𝓕.Φ x).J₀.J w)) = (𝓕.Φ x).Λ y w
      rw [map_neg, (𝓕.Φ x).cplx y hy hyp, (𝓕.Φ x).J₀.sq, map_neg, neg_neg]
    · rintro ⟨w, rfl⟩
      exact ⟨(𝓕.Φ x).Λ' y (B.K y w), ((𝓕.Φ x).proj y hy hyp _).trans (B.P_K y hyp w)⟩
  refine exists_cx_equiv F₀ (𝓕.Φ x).J₀.J (𝓕.Φ x).J₀.sq ?_
  rw [← LinearMap.finrank_range_of_inj hi, h1]
  exact (hB.cx' hyp).2

variable {𝓕} in
/-- The frame at the puncture `x`, with fibre `F₀`. -/
def pmdl {x : W.Γ} (e : 𝓕.V x ≃L[ℝ] F₀) (y : X.S) : F₀ →L[ℝ] F := (𝓕.Φ x).Λ y ∘L (e.symm : F₀ →L[ℝ] 𝓕.V x)

variable {𝓕} in
theorem isFr_pmdl {x : W.Γ} {e : 𝓕.V x ≃L[ℝ] F₀} (he : ∀ v, e ((𝓕.Φ x).J₀.J v) = Complex.I • e v) : IsFr B.K ((𝓕.Φ x).U \ {x.1}) (pmdl e) := by
  have hp : ∀ y ∈ (𝓕.Φ x).U \ {x.1}, y ∉ W.pts := fun y hy => notMem_pts 𝓕 x hy.1 hy.2
  refine ⟨(𝓕.Φ x).isOpen.sdiff isClosed_singleton, fun y hy => ((𝓕.Φ x).smooth y hy.1 (hp y hy)).clm_comp contMDiffAt_const, fun y hy v => ?_, fun y hy v w h => ?_⟩
  · change B.K y ((𝓕.Φ x).Λ y (e.symm v)) = (𝓕.Φ x).Λ y (e.symm (Complex.I • v))
    rw [(𝓕.Φ x).cplx y hy.1 (hp y hy)]
    exact congrArg _ (e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply]))
  · exact e.symm.injective (by rw [← (𝓕.Φ x).inv y hy.1 (hp y hy) (e.symm v), ← (𝓕.Φ x).inv y hy.1 (hp y hy) (e.symm w)]; exact congrArg _ h)

/-! ## 2. A frame off a finite set -/

include hB 𝓕

/-- **Every point has a disc in which every frame off a countable set can be changed.** -/
theorem exists_disc (z : X.S) : ∃ D : Set X.S, IsOpen D ∧ z ∈ D ∧ ∀ (Ω₁ : Set X.S) (G : X.S → F₀ →L[ℝ] F), Ω₁ᶜ.Countable → IsFr B.K Ω₁ G →
    ∃ G' : X.S → F₀ →L[ℝ] F, IsFr B.K ((Ω₁ ∪ D) \ {z}) G' := by
  by_cases hz : z ∈ W.Γ
  · obtain ⟨e, he⟩ := hB.exists_equiv 𝓕 ⟨z, hz⟩
    obtain ⟨D, h1, h2, h3⟩ := exists_surgery (chart_at 𝓕 ⟨z, hz⟩) (𝓕.Φ ⟨z, hz⟩).isOpen (mem_U 𝓕 ⟨z, hz⟩) (isFr_pmdl he)
      (hB.mem_range (fun y hy => notMem_pts 𝓕 ⟨z, hz⟩ hy.1 hy.2) (isFr_pmdl he)) e he
    refine ⟨D, h1, h2, fun Ω₁ G hc hG => ?_⟩
    obtain ⟨G', -, -, h4, -⟩ := h3 Ω₁ G hc hG
    exact ⟨G', h4⟩
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart z
    obtain ⟨O, hO, hzO, hΛ, -⟩ := hB.exists_mdl hz
    obtain ⟨O', hO', hOo', hzO'⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (EndSystem.eventually_ne_notMem (W := W) z))
    have hs : (O ∩ O') \ {z} ⊆ O \ {z} := fun y hy => ⟨hy.1.1, hy.2⟩
    have hΛ' := hΛ.mono ((hO.inter hOo').sdiff isClosed_singleton) hs
    obtain ⟨e, he⟩ := exists_cx_equiv F₀ (cxE (finrank ℂ F₀)).J (cxE _).sq (by rw [finrank_real_of_complex]; exact congrArg _ finrank_euclideanSpace_fin)
    obtain ⟨D, h1, h2, h3⟩ := exists_surgery hφ (hO.inter hOo') ⟨hzO, hzO'⟩ hΛ' (hB.mem_range (fun y hy => hO' y hy.1.2 hy.2) hΛ') e he
    refine ⟨D, h1, h2, fun Ω₁ G hc hG => ?_⟩
    obtain ⟨G', -, -, h4, -⟩ := h3 Ω₁ G hc hG
    exact ⟨G', h4⟩

/-- **A frame off a finite set.** -/
theorem exists_finite_frame : ∃ (E : Set X.S) (G : X.S → F₀ →L[ℝ] F), E.Finite ∧ W.pts ⊆ E ∧ IsFr B.K Eᶜ G := by
  classical
  have : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  obtain ⟨Z, hZ, G₀, hG₀⟩ := exists_generic_frame (F₀ := F₀) hB.isCx fun y hy => (hB.cx' hy).2
  choose D h1 h2 h3 using hB.exists_disc 𝓕
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover D h1 fun y _ => mem_iUnion.2 ⟨y, h2 y⟩
  have key : ∀ t : Finset X.S, ∃ (Ω₁ : Set X.S) (G : X.S → F₀ →L[ℝ] F), Ω₁ᶜ.Countable ∧ IsFr B.K Ω₁ G ∧ ∀ y ∉ t, y ∈ ⋃ i ∈ t, D i → y ∈ Ω₁ := fun t => by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨_, G₀, (W.finite_pts.countable.union hZ).mono fun y hy => ?_, hG₀, fun y _ hy => by simp at hy⟩
      by_contra h
      rw [mem_union, not_or] at h
      exact hy h
    | insert z t _ ih =>
      obtain ⟨Ω₁, G, a1, a2, a3⟩ := ih
      obtain ⟨G', b⟩ := h3 z Ω₁ G a1 a2
      refine ⟨_, G', (a1.insert z).mono fun y hy => ?_, b, fun y hy hy' => ⟨?_, fun h => hy (by rw [show y = z from h]; exact Finset.mem_insert_self _ _)⟩⟩
      · by_contra h
        rw [mem_insert_iff, not_or] at h
        exact hy ⟨Or.inl (not_not.1 h.2), h.1⟩
      · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy'
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inr hyi
        · exact Or.inl (a3 y (fun h => hy (Finset.mem_insert_of_mem h)) (mem_iUnion₂.2 ⟨i, hi, hyi⟩))
  obtain ⟨Ω₁, G, -, a2, a3⟩ := key t
  have hf : ((t : Set X.S) ∪ W.pts).Finite := t.finite_toSet.union W.finite_pts
  exact ⟨t ∪ W.pts, G, hf, subset_union_right, a2.mono hf.isClosed.isOpen_compl fun y hy => a3 y (fun h => hy (Or.inl h)) (ht (mem_univ y))⟩

/-- **A frame off a finite set, in normal form near the points of the set.** -/
theorem exists_normal_frame (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) (e : ∀ x, 𝓕.V x ≃L[ℝ] F₀) (he : ∀ x v, e x ((𝓕.Φ x).J₀.J v) = Complex.I • e x v) :
    ∃ (E : Set X.S) (G : X.S → F₀ →L[ℝ] F) (β : ∀ x, UnitaryLoop (𝓕.Φ x).J₀), E.Finite ∧ W.pts ⊆ E ∧ IsFr B.K Eᶜ G ∧ (∀ z ∈ E, z ∉ W.Γ → ∀ᶠ y in 𝓝[≠] z, G y = mdl F₀ B z y) ∧
      (∀ x, (β x).IsSmooth) ∧ ∀ x : W.Γ, ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → G (X.polar (𝓕.Φ x).φ p) = pmdl (e x) (X.polar (𝓕.Φ x).φ p) ∘L cj (e x) ((β x).U (p.2 : S¹)) := by
  classical
  obtain ⟨E, G₀, hE, hp, hG₀⟩ := hB.exists_finite_frame 𝓕
  have k1 : ∀ T : Finset X.S, (∀ z ∈ T, z ∈ E ∧ z ∉ W.Γ) → ∃ G : X.S → F₀ →L[ℝ] F, IsFr B.K Eᶜ G ∧ ∀ z ∈ T, ∀ᶠ y in 𝓝[≠] z, G y = mdl F₀ B z y := fun T => by
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨G₀, hG₀, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    | insert z T hzT ih =>
      intro hT
      obtain ⟨G, a1, a2⟩ := ih fun w hw => hT w (Finset.mem_insert_of_mem hw)
      obtain ⟨hzE, hzΓ⟩ := hT z (Finset.mem_insert_self _ _)
      obtain ⟨x, hx, hzx⟩ := hc z
      obtain ⟨O, hO, hzO, hΛ, -⟩ := hB.exists_mdl hzΓ
      obtain ⟨O', hO', hOo', hzO'⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (EndSystem.eventually_ne_notMem (W := W) z))
      have hΛ' := hΛ.mono ((hO.inter hOo').sdiff isClosed_singleton) fun y hy => ⟨hy.1.1, hy.2⟩
      obtain ⟨G', b1, b2, b3⟩ := exists_step hE hzE (hp (mem_pts_of_Γ hx)) (fun h => hzΓ (by rw [h]; exact hx)) hzx (hO.inter hOo') ⟨hzO, hzO'⟩ hΛ' (hB.mem_range (fun y hy => hO' y hy.1.2 hy.2) hΛ') a1
      refine ⟨G', b1, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact b2
      · have h1 := hT w hw
        filter_upwards [a2 w hw', nhdsWithin_le_nhds (b3 w h1.1 (fun h => hzT (h ▸ hw')) fun h => h1.2 (h ▸ hx))] with y c1 c2
        rw [c2, c1]
  obtain ⟨G₁, hG₁, hn⟩ := k1 (hE.subset (sdiff_subset (t := W.Γ))).toFinset fun z hz => by rw [Set.Finite.mem_toFinset] at hz; exact hz
  let Q : W.Γ → (X.S → F₀ →L[ℝ] F) → Prop := fun x G => ∃ β : UnitaryLoop (𝓕.Φ x).J₀, β.IsSmooth ∧ ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
    G (X.polar (𝓕.Φ x).φ p) = pmdl (e x) (X.polar (𝓕.Φ x).φ p) ∘L cj (e x) (β.U (p.2 : S¹))
  have k2 : ∀ T : Finset W.Γ, ∃ G : X.S → F₀ →L[ℝ] F, IsFr B.K Eᶜ G ∧ (∀ z ∈ E, z ∉ W.Γ → ∀ᶠ y in 𝓝[≠] z, G y = mdl F₀ B z y) ∧ ∀ x ∈ T, Q x G := fun T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨G₁, hG₁, fun z h1 h2 => hn z (by rw [Set.Finite.mem_toFinset]; exact ⟨h1, h2⟩), fun z hz => absurd hz (Finset.notMem_empty z)⟩
    | insert x T hxT ih =>
      obtain ⟨G, a1, a2, a3⟩ := ih
      have hOo : IsOpen ((𝓕.Φ x).U ∩ (E \ {x.1})ᶜ) := (𝓕.Φ x).isOpen.inter (hE.subset sdiff_subset).isClosed.isOpen_compl
      have hΛ' := (isFr_pmdl (he x)).mono (hOo.sdiff isClosed_singleton) fun y hy => ⟨hy.1.1, hy.2⟩
      obtain ⟨D, -, -, h3⟩ := exists_surgery (chart_at 𝓕 x) hOo ⟨mem_U 𝓕 x, fun h => h.2 rfl⟩ hΛ'
        (hB.mem_range (fun y hy => notMem_pts 𝓕 x hy.1.1 hy.2) hΛ') (e x) (he x)
      obtain ⟨G', β, b1, b2, b3, b4⟩ := h3 Eᶜ G (by rw [compl_compl]; exact hE.countable) a1
      have b5 : ∀ t ∈ E, t ≠ x.1 → G' =ᶠ[𝓝 t] G := fun t h1 h2 => b3 t fun h => h.2 ⟨h1, h2⟩
      refine ⟨G', b2.mono a1.isOpen fun y hy => ⟨Or.inl hy, fun h => hy (by rw [show y = x.1 from h]; exact hp (mem_pts_of_Γ x.2))⟩, fun z h1 h2 => ?_, fun y hy => ?_⟩
      · filter_upwards [a2 z h1 h2, nhdsWithin_le_nhds (b5 z h1 fun h => h2 (by rw [h]; exact x.2))] with y c1 c2
        rw [c2, c1]
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · exact ⟨β, b1, b4⟩
        · obtain ⟨β', c1, s₁, c2⟩ := a3 y hy
          obtain ⟨s₂, c3⟩ := (chart_at 𝓕 y).exists_polar_nhds (b5 y.1 (hp (mem_pts_of_Γ y.2)) fun h => hxT (by rw [← Subtype.ext h]; exact hy))
          exact ⟨β', c1, max s₁ s₂, fun p hp => by
            rw [(c3 p ((le_max_right _ _).trans hp)).2]; exact c2 p ((le_max_left _ _).trans hp)⟩
  have : Finite W.Γ := W.finite
  have : Fintype W.Γ := Fintype.ofFinite _
  obtain ⟨G, a1, a2, a3⟩ := k2 Finset.univ
  choose β hβ hs using fun x => a3 x (Finset.mem_univ x)
  exact ⟨E, G, β, hE, hp, a1, a2, hβ, hs⟩

/-! ## 3. The global frame -/

omit hB 𝓕 in
/-- A function of `K` near a point of a nodal pair. -/
lemma node_class {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {x : X.S} (hx : x ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x)
    (h : ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => B.K (X.polar φ p)) (B.K x)) {q : (F →L[ℝ] F) → V} (hq : ∀ᶠ T in 𝓝 (B.K x), ContDiffAt ℝ ∞ q T)
    {C : X.S → V} (hC : ∀ᶠ y in 𝓝 x, C y = q (B.K y)) : BddEnd (fun p => C (X.polar φ p)) ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => C (X.polar φ p)) (C x) := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds hC
  refine ⟨?_, fun k m _ => ?_⟩
  · obtain ⟨q', h1, h2⟩ := exists_smooth_ext hq
    obtain ⟨s', hs'⟩ := (h 3 0 (by norm_num)).eventually le_rfl h2
    exact ((B.K_coeff.bdd x hx φ hφ).comp_smooth h1).congr (s₁ := max s s') fun p hp => (hs' p ((le_max_right _ _).trans hp)).trans (hs p ((le_max_left _ _).trans hp)).2.symm
  · rw [hC.self_of_nhds]
    exact ((endClass_comp (le_max_right k 3) (h (max k 3) m (by omega)) hq).mono (le_max_left k 3)).congr (s₁ := s) fun p hp => (hs p hp).2.symm

/-- **The existence of a frame over the punctured surface.** Every component of the surface contains a puncture. -/
theorem exists_globalFrame (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) : Nonempty (EndSystem.EndBundle.GlobalFrame F₀ 𝓕) := by
  classical
  choose e he using hB.exists_equiv 𝓕
  obtain ⟨E, G₀, β, hE, hpE, hG₀, hn, hβ, hs⟩ := hB.exists_normal_frame 𝓕 hc e he
  let G : X.S → F₀ →L[ℝ] F := fun y => if y ∈ E ∧ y ∉ W.Γ then mdl F₀ B y y else G₀ y
  let L : X.S → F →L[ℝ] F₀ := fun y => lInv (G y) (B.K y)
  have hEz : ∀ z : X.S, ∀ᶠ y in 𝓝[≠] z, y ∉ E := fun z => by
    have h : (E \ {z})ᶜ ∈ 𝓝 z := (hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h] with y hy hyz hyE using hy ⟨hyE, hyz⟩
  have d1 : ∀ z ∈ E, z ∉ W.Γ → ∀ᶠ y in 𝓝 z, G y = mdl F₀ B z y := fun z h1 h2 => by
    filter_upwards [eventually_nhdsWithin_iff.1 (hn z h1 h2), eventually_nhdsWithin_iff.1 (hEz z)] with y a1 a2
    by_cases h : y = z
    · rw [h]; exact if_pos ⟨h1, h2⟩
    · exact (if_neg fun h' => a2 h h'.1).trans (a1 h)
  have d2 : ∀ y ∉ E, G =ᶠ[𝓝 y] G₀ := fun y hy => by
    filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hy] with w hw using if_neg fun h => hw h.1
  have d3 : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) ∞ G y ∧ Injective (G y) ∧ ∀ v, B.K y (G y v) = G y (Complex.I • v) := fun y hy => by
    by_cases h : y ∈ E
    · have hΓ : y ∉ W.Γ := fun h => hy (mem_pts_of_Γ h)
      obtain ⟨O, -, hyO, -, hΛ⟩ := hB.exists_mdl hΓ
      rw [(d1 y h hΓ).self_of_nhds]
      exact ⟨((hΛ hy).smooth y hyO).congr_of_eventuallyEq (d1 y h hΓ), (hΛ hy).inj y hyO, (hΛ hy).cplx y hyO⟩
    · rw [(d2 y h).self_of_nhds]
      exact ⟨(hG₀.smooth y h).congr_of_eventuallyEq (d2 y h), hG₀.inj y h, hG₀.cplx y h⟩
  have inv : ∀ y ∉ W.pts, ∀ v, L y (G y v) = v := fun y hy v => lInv_left (d3 y hy).2.1 (d3 y hy).2.2 v
  have proj : ∀ y ∉ W.pts, ∀ v, G y (L y v) = B.P y v := fun y hy v => by
    rw [show G y (L y v) = -B.K y (B.K y v) from lInv_right (hB.cx' hy) (d3 y hy).2.1 (d3 y hy).2.2 v, B.K_K y hy, neg_neg]
  -- the punctures
  have dΓ : ∀ x : W.Γ, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → X.polar (𝓕.Φ x).φ p ∈ (𝓕.Φ x).U ∧ X.polar (𝓕.Φ x).φ p ∉ W.pts ∧
      G (X.polar (𝓕.Φ x).φ p) = (𝓕.Φ x).Λ (X.polar (𝓕.Φ x).φ p) ∘L ((β x).U (p.2 : S¹) ∘L ((e x).symm : F₀ →L[ℝ] 𝓕.V x)) := fun x => by
    obtain ⟨s₁, h1⟩ := hs x
    obtain ⟨s₂, h2⟩ := (chart_at 𝓕 x).exists_polar_mem (inter_mem (nhdsWithin_le_nhds ((𝓕.Φ x).isOpen.mem_nhds (mem_U 𝓕 x))) (inter_mem self_mem_nhdsWithin (hEz x.1)))
    refine ⟨max s₁ s₂, fun p hp => ?_⟩
    obtain ⟨-, a1, a2, a3⟩ := h2 p ((le_max_right _ _).trans hp)
    refine ⟨a1, notMem_pts 𝓕 x a1 a2, ((d2 _ a3).self_of_nhds.trans (h1 p ((le_max_left _ _).trans hp))).trans (ContinuousLinearMap.ext fun v => ?_)⟩
    change (𝓕.Φ x).Λ _ ((e x).symm (e x ((β x).U _ ((e x).symm v)))) = _
    rw [(e x).symm_apply_apply]; rfl
  have dL : ∀ x : W.Γ, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → L (X.polar (𝓕.Φ x).φ p) = (e x : 𝓕.V x →L[ℝ] F₀) ∘L ((β x).inv.U (p.2 : S¹) ∘L (𝓕.Φ x).Λ' (X.polar (𝓕.Φ x).φ p)) := fun x => by
    obtain ⟨s, h1⟩ := dΓ x
    refine ⟨s, fun p hp => ContinuousLinearMap.ext fun v => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    refine (d3 _ a2).2.1 ?_
    rw [proj _ a2, a3]
    change _ = (𝓕.Φ x).Λ _ ((β x).U _ ((e x).symm (e x ((β x).inv.U _ ((𝓕.Φ x).Λ' _ v)))))
    rw [(e x).symm_apply_apply, (β x).apply_inv, (𝓕.Φ x).proj _ a1 a2]
  have hxp : ∀ x : W.Γ, (𝓕.Φ x).x ∈ W.pts := fun x => by rw [𝓕.at_x x]; exact mem_pts_of_Γ x.2
  have mulB : ∀ {V₁ V₂ V₃ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
      {f : ℝ × ℝ → V₂ →L[ℝ] V₃} {g : ℝ × ℝ → V₁ →L[ℝ] V₂}, BddEnd f → BddEnd g → BddEnd fun p => f p ∘L g p := fun hf hg => hf.bilin (ContinuousLinearMap.compL ℝ _ _ _) hg
  -- the nodal points
  have nG : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ BddEnd (fun p => G (X.polar φ p)) ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => G (X.polar φ p)) (G x) := fun x hx hΓ => by
    obtain ⟨φ, hφ, h1⟩ := hB.lim x hx hΓ
    exact ⟨φ, hφ, node_class hx hφ h1 (Eventually.of_forall fun _ => (contDiff_lam (fibF F₀ (B.K x))).contDiffAt) (d1 x (hpE hx) hΓ)⟩
  have nL : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ BddEnd (fun p => L (X.polar φ p)) ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => L (X.polar φ p)) (L x) := fun x hx hΓ => by
    obtain ⟨φ, hφ, h1⟩ := hB.lim x hx hΓ
    refine ⟨φ, hφ, node_class hx hφ h1 ((lam_near (hB.cx x hΓ)).mono fun T h => h.2) ?_⟩
    filter_upwards [d1 x (hpE hx) hΓ] with y hy
    change lInv (G y) (B.K y) = lInv (lam _ (B.K y)) (B.K y)
    rw [hy]; rfl
  have pairs : ∀ x y, s(x, y) ∈ W.D → (x ∈ W.pts ∧ x ∉ W.Γ) ∧ (y ∈ W.pts ∧ y ∉ W.Γ) := fun x y h =>
    ⟨⟨Or.inr ⟨_, h, Sym2.mem_mk_left _ _⟩, W.disj _ h x (Sym2.mem_mk_left _ _)⟩, Or.inr ⟨_, h, Sym2.mem_mk_right _ _⟩, W.disj _ h y (Sym2.mem_mk_right _ _)⟩
  have pG : ∀ x y, s(x, y) ∈ W.D → G x = G y := fun x y h => by
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := pairs x y h
    rw [(d1 x (hpE a1) a2).self_of_nhds, (d1 y (hpE b1) b2).self_of_nhds, mdl, mdl, hB.pair x y h]
  exact ⟨{
    G := G
    L := L
    G_coeff := EndSystem.isCoeff_iff_exists.2 ⟨fun y hy => (d3 y hy).1, fun x hx => by
      by_cases hΓ : x ∈ W.Γ
      · obtain ⟨s, h1⟩ := dΓ ⟨x, hΓ⟩
        exact ⟨_, chart_at 𝓕 ⟨x, hΓ⟩, (mulB ((𝓕.Φ ⟨x, hΓ⟩).bdd (hxp _)) (mulB (bddEnd_loop (hβ ⟨x, hΓ⟩) fun t => by rw [AddCircle.coe_add_period]) (.const ((e ⟨x, hΓ⟩).symm : F₀ →L[ℝ] _)))).congr
          (s₁ := s) fun p hp => (h1 p hp).2.2.symm⟩
      · obtain ⟨φ, h1, h2, -⟩ := nG x hx hΓ
        exact ⟨φ, h1, h2⟩⟩
    L_coeff := EndSystem.isCoeff_iff_exists.2 ⟨fun y hy => ((contDiffAt_lft (d3 y hy).2.1).1.contMDiffAt.comp y (d3 y hy).1).clm_comp ((B.K_coeff.smooth y hy).clm_comp (B.K_coeff.smooth y hy)).neg, fun x hx => by
      by_cases hΓ : x ∈ W.Γ
      · obtain ⟨s, h1⟩ := dL ⟨x, hΓ⟩
        exact ⟨_, chart_at 𝓕 ⟨x, hΓ⟩, (mulB (.const (e ⟨x, hΓ⟩ : _ →L[ℝ] F₀)) (mulB (bddEnd_loop (hβ ⟨x, hΓ⟩).inv fun t => by rw [AddCircle.coe_add_period]) ((𝓕.Φ ⟨x, hΓ⟩).bdd' (hxp _)))).congr
          (s₁ := s) fun p hp => (h1 p hp).symm⟩
      · obtain ⟨φ, h1, h2, -⟩ := nL x hx hΓ
        exact ⟨φ, h1, h2⟩⟩
    inv := inv
    proj := proj
    cplx := fun y hy => (d3 y hy).2.2
    lim_G := fun x hx hΓ => by
      obtain ⟨φ, h1, -, h2⟩ := nG x hx hΓ
      exact ⟨φ, h1, h2⟩
    lim_L := fun x hx hΓ => by
      obtain ⟨φ, h1, -, h2⟩ := nL x hx hΓ
      exact ⟨φ, h1, h2⟩
    pair_G := pG
    pair_L := fun x y h => by
      change lInv (G x) (B.K x) = lInv (G y) (B.K y)
      rw [pG x y h, hB.pair x y h]
    e := e
    e_cplx := he
    β := β
    smooth_β := hβ
    lim := fun x k m => by
      obtain ⟨s, h1⟩ := dΓ x
      refine (EndSystem.EndBundle.end_zero (W.w_pos m x.1).le).congr (s₁ := s) fun p hp => (sub_eq_zero.2 (ContinuousLinearMap.ext fun v => ?_)).symm
      obtain ⟨a1, a2, a3⟩ := h1 p hp
      rw [a3]
      change (𝓕.Φ x).Λ' _ ((𝓕.Φ x).Λ _ ((β x).U _ ((e x).symm (e x v)))) = _
      rw [(e x).symm_apply_apply, (𝓕.Φ x).inv _ a1 a2] }⟩

end Values

end SFT.Global
