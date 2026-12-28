import SFT.Marked.SheetImage
import Polyfold.Chapter8.ZhouTangent

/-!
# Points at which an automorphism moves the tangent space of a sheet

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 7.1.13, Definition 7.1.6, §§9.3–9.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 15.4.

Let `N_i` be finitely many submanifolds of dimension `n` of the objects of an ep-groupoid, and let `f_b` be finitely many sc-smooth maps to the objects. At a point `a ∈ N_i` an automorphism `φ` of `f_b(a)` can move the vectors of `Tf_b(T_aN_i)`: this occurs for example at the fixed points of a
reflection. Such points form a null set in each `N_i`, since at almost all points of `{a ∈ N_i | g f_b(a) = f_b(a)}` this set has a tangent in each direction of `T_aN_i`.

* `HasDirections s u`: a linear form which is the derivative of the function `0` on `s` at `u` is zero; **`volume_not_hasDirections`**: almost all points of a set `s ⊆ ℝⁿ` have this property, also if `s` is not measurable;
* `tangent_eq_of_hasDirections`, `submanifoldTangent_eq_of_hasDirections`: at such points two maps which agree on `s` have the same tangent map on `T_aN`, and two submanifolds which both contain `s` have the same tangent space;
* `movedSet`: the points `a` at which an automorphism of an `f_b(a)` moves a vector of `Tf_b(T_aN_i)` for an `i` with `a ∈ N_i`;
* **`exists_movedSet_null`**: near each point this set is null in the parameters of every graph chart of each `N_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold
open scoped NNReal NNRat

noncomputable section

universe u

namespace SFT

/-! ## 1. Almost all points of a set have all directions -/

section Directions

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The set `s` has all directions at `u`**: a linear form which is a derivative of the function `0` on `s` at `u` is zero. -/
def HasDirections (s : Set (Par n)) (u : Par n) : Prop := ∀ ℓ : Par n →L[ℝ] ℝ, HasFDerivWithinAt (fun _ => (0 : ℝ)) ℓ s u → ℓ = 0

theorem hasFDerivWithinAt_zero_closure {s : Set (Par n)} {u : Par n} {ℓ : Par n →L[ℝ] ℝ} (h : HasFDerivWithinAt (fun _ => (0 : ℝ)) ℓ s u) : HasFDerivWithinAt (fun _ => (0 : ℝ)) ℓ (closure s) u := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h ⊢
  intro ε hε
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 (h hε)
  refine Metric.mem_nhdsWithin_iff.2 ⟨r, hr, fun y hy => ?_⟩
  have h2 : y ∈ closure (Metric.ball u r ∩ s) := Metric.isOpen_ball.inter_closure ⟨hy.1, hy.2⟩
  have h3 : IsClosed {y : Par n | ‖(0 : ℝ) - 0 - ℓ (y - u)‖ ≤ ε * ‖y - u‖} := isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal h1 h3 h2

/-- **Almost all points of a set have all directions.** -/
theorem volume_not_hasDirections (s : Set (Par n)) : volume {u | u ∈ s ∧ ¬ HasDirections s u} = 0 := by
  classical
  rcases subsingleton_or_nontrivial (Par n) with hn | hn
  · refine measure_mono_null (fun u hu => ?_) measure_empty
    exact hu.2 fun ℓ _ => ContinuousLinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]
  obtain ⟨v, hv⟩ := exists_ne (0 : Par n)
  let f' : Par n → Par n →L[ℝ] Par n := fun u => if h : ∃ ℓ : Par n →L[ℝ] ℝ, ℓ ≠ 0 ∧ HasFDerivWithinAt (fun _ => (0 : ℝ)) ℓ (closure s) u then h.choose.smulRight v else 0
  have h1 : ApproximatesLinearOn (fun _ : Par n => (0 : Par n)) (0 : Par n →L[ℝ] Par n) (closure s) 0 := fun x _ y _ => by simp
  have h2 : ∀ u ∈ closure s, HasFDerivWithinAt (fun _ : Par n => (0 : Par n)) (f' u) (closure s) u := fun u _ => by
    by_cases h : ∃ ℓ : Par n →L[ℝ] ℝ, ℓ ≠ 0 ∧ HasFDerivWithinAt (fun _ => (0 : ℝ)) ℓ (closure s) u
    · have h3 := h.choose_spec.2.smul_const v
      simp only [f', dif_pos h]
      simpa using h3
    · simp only [f', dif_neg h]
      exact hasFDerivWithinAt_const _ _ _
  have h3 := h1.norm_fderiv_sub_le volume isClosed_closure.measurableSet f' h2
  rw [ae_restrict_iff' isClosed_closure.measurableSet] at h3
  refine measure_mono_null (fun u hu => ?_) h3
  intro h4
  have h5 := h4 (subset_closure hu.1)
  rw [sub_zero, nonpos_iff_eq_zero, nnnorm_eq_zero] at h5
  refine hu.2 fun ℓ hℓ => ?_
  by_contra hne
  have h : ∃ ℓ : Par n →L[ℝ] ℝ, ℓ ≠ 0 ∧ HasFDerivWithinAt (fun _ => (0 : ℝ)) ℓ (closure s) u := ⟨ℓ, hne, hasFDerivWithinAt_zero_closure hℓ⟩
  simp only [f', dif_pos h] at h5
  refine h.choose_spec.1 (ContinuousLinearMap.ext fun w => ?_)
  have h6 := DFunLike.congr_fun h5 w
  rw [ContinuousLinearMap.smulRight_apply] at h6
  exact (smul_eq_zero.1 h6).resolve_right hv

/-- **Maps which agree on `s` have there the same derivative.** -/
theorem HasDirections.fderiv_eq {s : Set (Par n)} {u : Par n} (h : HasDirections s u) {f₁ f₂ : Par n → G} {D₁ D₂ : Par n →L[ℝ] G} (h₁ : HasFDerivWithinAt f₁ D₁ s u) (h₂ : HasFDerivWithinAt f₂ D₂ s u) (he : EqOn f₁ f₂ s) (hu : u ∈ s) : D₁ = D₂ := by
  have h3 : HasFDerivWithinAt (fun _ : Par n => (0 : G)) (D₁ - D₂) s u := (h₁.sub h₂).congr (fun y hy => (sub_eq_zero.2 (he hy)).symm) (sub_eq_zero.2 (he hu)).symm
  refine sub_eq_zero.1 (ContinuousLinearMap.ext fun w => ?_)
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun g => ?_
  have h4 := g.hasFDerivAt.comp_hasFDerivWithinAt u h3
  have h5 := h (g.comp (D₁ - D₂)) (h4.congr (fun y _ => (map_zero g).symm) (map_zero g).symm)
  exact DFunLike.congr_fun h5 w

end Directions

/-! ## 2. Submanifolds -/

section Sub

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {N N' : Set X} {n : ℕ}

/-- The derivative of a map along a submanifold in the parameters of a graph chart. -/
theorem StrictAlong.exists_hasFDerivWithinAt {F : X → G} {T : P.TangentSpace → G} {a : X} (h : StrictAlong P N F T a) (c : P.GraphChart n N) (ha : a ∈ N) :
    ∃ D : c.φ.model.E 0 →L[ℝ] G, (∀ α, P.levelVal 1 (P.tangentProj α) = a → T α = D (chartVec c.isChart α)) ∧ HasFDerivWithinAt (fun u => F (c.q u)) (D.comp (c.L a)) c.dom (c.coord a) := by
  obtain ⟨D, hD, hs⟩ := h c.φ c.isChart (c.subset_source ha)
  refine ⟨D, hD, ?_⟩
  have h1 := c.hasFDerivWithinAt a ha
  have h2 : (fun u => F (c.q u) - F (c.q (c.coord a)) - D (c.φ (c.q u) - c.φ (c.q (c.coord a)))) =o[𝓝[c.dom] (c.coord a)] fun u => u - c.coord a := by
    refine Asymptotics.IsLittleO.trans_isBigO (g := fun u => c.φ (c.q u) - c.φ (c.q (c.coord a))) ?_ h1.isBigO_sub
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨V, hV, haV, h3⟩ := hs ε hε
    have h4 := c.continuousOn_q _ (c.coord_mem_dom ha)
    rw [ContinuousWithinAt, c.q_coord' ha] at h4
    filter_upwards [h4 (hV.mem_nhds haV), self_mem_nhdsWithin] with u hu hud
    rw [c.q_coord' ha]
    exact h3 _ ⟨c.q_mem hud, hu⟩ _ ⟨ha, haV⟩
  rw [hasFDerivWithinAt_iff_isLittleO]
  have h5 := (D.isBigO_comp (fun u => c.φ (c.q u) - c.φ (c.q (c.coord a)) - c.L a (u - c.coord a)) (𝓝[c.dom] (c.coord a))).trans_isLittleO h1.isLittleO
  refine (h2.add h5).congr_left fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- **Two maps which agree on `s` have the same tangent map on `T_aN`**, if `s` has all directions at `a`. -/
theorem tangent_eq_of_hasDirections (c : P.GraphChart n N) {a : X} (ha : a ∈ N) {s : Set (Par n)} (hs : s ⊆ c.dom) (hd : HasDirections s (c.coord a)) (has : c.coord a ∈ s) {F₁ F₂ : X → G} {T₁ T₂ : P.TangentSpace → G} (h₁ : StrictAlong P N F₁ T₁ a) (h₂ : StrictAlong P N F₂ T₂ a)
    (he : ∀ u ∈ s, F₁ (c.q u) = F₂ (c.q u)) {α : P.TangentSpace} (hα : α ∈ P.submanifoldTangent N a) : T₁ α = T₂ α := by
  obtain ⟨D₁, e₁, f₁⟩ := h₁.exists_hasFDerivWithinAt c ha
  obtain ⟨D₂, e₂, f₂⟩ := h₂.exists_hasFDerivWithinAt c ha
  have h3 := hd.fderiv_eq (f₁.mono hs) (f₂.mono hs) he has
  obtain ⟨w, hw⟩ : chartVec c.isChart α ∈ range (c.L a) := (c.range_L a ha).symm ▸ mem_image_of_mem _ hα
  rw [e₁ α hα.1, e₂ α hα.1, ← hw]
  exact DFunLike.congr_fun h3 w

/-- **Two submanifolds of the same dimension which both contain `s` have the same tangent space at `a`**, if `s` has all directions at `a`. -/
theorem submanifoldTangent_eq_of_hasDirections (c : P.GraphChart n N) (hN : P.IsSubmanifoldOfDim N n) (hN' : P.IsSubmanifoldOfDim N' n) {a : X} (ha : a ∈ N) (ha' : a ∈ N') {s : Set (Par n)} (hs : s ⊆ c.dom) (hd : HasDirections s (c.coord a)) (has : c.coord a ∈ s) (hsN : ∀ u ∈ s, c.q u ∈ N') :
    P.submanifoldTangent N a = P.submanifoldTangent N' a := by
  have haφ := c.subset_source ha
  obtain ⟨W, hW, hfW⟩ := exists_submodule_chartTangent c.isChart hN.1 ha haφ
  obtain ⟨W', hW', hfW'⟩ := exists_submodule_chartTangent c.isChart hN'.1 ha' haφ
  have hcl : IsClosed (W' : Set (c.φ.model.E 0)) := W'.closed_of_finiteDimensional
  let π : c.φ.model.E 0 →L[ℝ] (c.φ.model.E 0 ⧸ W') := W'.mkQL
  have h1 : HasFDerivWithinAt (fun u => π (c.φ (c.q u))) (π.comp (c.L a)) s (c.coord a) := π.hasFDerivAt.comp_hasFDerivWithinAt _ ((c.hasFDerivWithinAt a ha).mono hs)
  have hq := (c.continuousOn_q _ (c.coord_mem_dom ha)).mono hs
  rw [ContinuousWithinAt, c.q_coord' ha] at hq
  have h2 : HasFDerivWithinAt (fun u => π (c.φ (c.q u))) (0 : Par n →L[ℝ] (c.φ.model.E 0 ⧸ W')) s (c.coord a) := by
    rw [hasFDerivWithinAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.trans_isBigO (g := fun u => c.φ (c.q u) - c.φ (c.q (c.coord a))) ?_ ((c.hasFDerivWithinAt a ha).mono hs).isBigO_sub
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨V, hV, haV, h3⟩ := exists_chord hN'.1 ha' c.isChart haφ hε
    filter_upwards [hq (hV.mem_nhds haV), self_mem_nhdsWithin] with u hu hus
    obtain ⟨w, hw, h4⟩ := h3 _ ⟨hsN u hus, hu⟩ _ ⟨ha', haV⟩
    rw [c.q_coord' ha]
    have h5 : π w = 0 := (Submodule.Quotient.mk_eq_zero W').2 (hW'.symm.subset hw)
    have h6 : π (c.φ (c.q u)) - π (c.φ a) - (0 : Par n →L[ℝ] (c.φ.model.E 0 ⧸ W')) (u - c.coord a) = π (c.φ (c.q u) - c.φ a - w) := by
      rw [map_sub, map_sub, h5, sub_zero]; simp
    rw [h6]
    exact (Submodule.Quotient.norm_mk_le W' _).trans h4
  have h3 := hd.fderiv_eq h1 h2 (fun _ _ => rfl) has
  have hle : W ≤ W' := fun z hz => by
    obtain ⟨w, rfl⟩ : z ∈ range (c.L a) := (c.range_L a ha).symm ▸ hW.subset hz
    exact (Submodule.Quotient.mk_eq_zero W').1 (DFunLike.congr_fun h3 w)
  have h4 : W = W' := Submodule.eq_of_le_of_finrank_eq hle ((finrank_chartTangent c.isChart (hN.2 a ha) hN.1 haφ hW).trans (finrank_chartTangent c.isChart (hN'.2 a ha') hN'.1 haφ hW').symm)
  exact (chartTangent_eq_iff c.isChart haφ).1 (hW.symm.trans ((congrArg SetLike.coe h4).trans hW'))

end Sub

/-! ## 3. The points at which an automorphism moves a tangent space -/

section Moved

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] (X : EpGroupoid Obj Mor) {ι B : Type*} {n : ℕ}

/-- **The points at which an automorphism moves a tangent space.** The points `a` for which there are an automorphism `φ` of a point `f_b(a)`, a submanifold `N_i` through `a` and a vector `α ∈ T_aN_i` with `Tφ(Tf_b(α)) ≠ Tf_b(α)`. -/
def movedSet {O : B → Set Obj} {f : B → Obj → Obj} (hf : ∀ b, X.PObj.IsScSmoothOn X.PObj (f b) (O b)) (N : ι → Set Obj) : Set Obj :=
  {a | ∃ (b : B) (φ : Mor) (i : ι), X.src φ = f b a ∧ X.tgt φ = f b a ∧ a ∈ N i ∧ ∃ α ∈ X.PObj.submanifoldTangent (N i) a, X.tangentMor φ (tangentMapOn (hf b) α) ≠ tangentMapOn (hf b) α}

variable {X}

/-- **The set `movedSet` is null in each `N_i`**: there is a neighbourhood `V₀` of `x` such that for each open `V ⊆ V₀` and each graph chart of `N_i ∩ V` the parameters of the points of `movedSet` form a null set. -/
theorem exists_movedSet_null [Finite ι] [Finite B] {O : B → Set Obj} {f : B → Obj → Obj} (hf : ∀ b, X.PObj.IsScSmoothOn X.PObj (f b) (O b)) {N : ι → Set Obj} (hN : ∀ i, X.PObj.IsSubmanifoldOfDim (N i) n) {x : Obj} (hx : ∀ b, x ∈ O b) :
    ∃ V₀, IsOpen V₀ ∧ x ∈ V₀ ∧ ∀ (i : ι) (V : Set Obj), IsOpen V → V ⊆ V₀ → ∀ c : X.PObj.GraphChart n (N i ∩ V), volume {t ∈ c.dom | c.q t ∈ movedSet X hf N} = 0 := by
  classical
  have hR : ∀ b, Nonempty (X.NaturalRep (f b x)) := fun b => (EpGroupoid.NatRepConstruction.exists_naturalRep_sheets X (f b x) isOpen_univ (mem_univ _)).elim fun _ ⟨R, _⟩ => ⟨R⟩
  let R := fun b => (hR b).some
  let V₀ : Set Obj := ⋂ b, O b ∩ f b ⁻¹' (R b).U
  have hV₀ : IsOpen V₀ := isOpen_iInter_of_finite fun b => (hf b).continuousOn.isOpen_inter_preimage (hf b).isOpen (R b).isOpen_U
  refine ⟨V₀, hV₀, mem_iInter.2 fun b => ⟨hx b, (R b).mem_U⟩, fun i V hV hVV c => ?_⟩
  -- the parameters which are left out
  let s₁ : ι → Set (Par n) := fun j => {t | t ∈ c.dom ∧ c.q t ∈ N j}
  let s₂ : (Σ b, X.Isotropy (f b x)) → Set (Par n) := fun g => {t | t ∈ c.dom ∧ (R g.1).Φ g.2 (f g.1 (c.q t)) = f g.1 (c.q t)}
  have hnull : volume ((⋃ j, {u | u ∈ s₁ j ∧ ¬ HasDirections (s₁ j) u}) ∪ ⋃ g, {u | u ∈ s₂ g ∧ ¬ HasDirections (s₂ g) u}) = 0 :=
    measure_union_null (measure_iUnion_null fun j => volume_not_hasDirections _) (measure_iUnion_null fun g => volume_not_hasDirections _)
  refine measure_mono_null ?_ hnull
  rintro t ⟨ht, b, φ, j, h1, h2, h3, α, hα, hne⟩
  by_contra hbad
  rw [mem_union, not_or, mem_iUnion, mem_iUnion, not_exists, not_exists] at hbad
  have haN : c.q t ∈ N i ∩ V := c.q_mem ht
  have ht' : c.coord (c.q t) = t := c.coord_q ht
  have hd₁ : HasDirections (s₁ j) t := not_not.1 fun h => hbad.1 j ⟨⟨ht, h3⟩, h⟩
  have hNV : X.PObj.IsSubmanifoldOfDim (N i ∩ V) n := (hN i).inter_isOpen hV
  have h4 := submanifoldTangent_eq_of_hasDirections c hNV (hN j) haN h3 (s := s₁ j) (fun _ h => h.1) (by rwa [ht']) (by rw [ht']; exact ⟨ht, h3⟩) fun _ h => h.2
  rw [← h4] at hα
  have haV := mem_iInter.1 (hVV haN.2) b
  -- the automorphism belongs to an element of the group
  obtain ⟨g, hg⟩ := (R b).exists_Γ_eq (φ := φ) ⟨show X.src φ ∈ (R b).U by rw [h1]; exact haV.2, show X.tgt φ ∈ (R b).U by rw [h2]; exact haV.2⟩
  have hfix : (R b).Φ g (f b (c.q t)) = f b (c.q t) := by rw [← (R b).tgt_Γ g _ haV.2, ← h1, hg, h2, h1]
  have hd₂ : HasDirections (s₂ ⟨b, g⟩) t := not_not.1 fun h => hbad.2 ⟨b, g⟩ ⟨⟨ht, hfix⟩, h⟩
  have hαO : X.PObj.levelVal 1 (X.PObj.tangentProj α) ∈ O b := by rw [hα.1]; exact haV.1
  have hmem : X.PObj.levelVal 1 (X.PObj.tangentProj (tangentMapOn (hf b) α)) = f b (c.q t) := by
    rw [levelVal_tangentProj_tangentMapOn (hf b) hαO, hα.1]
  have hvU : tangentMapOn (hf b) α ∈ (R b).tangentU := by change X.PObj.levelVal 1 (X.PObj.tangentProj _) ∈ (R b).U; rw [hmem]; exact haV.2
  have h5 : X.tangentMor φ (tangentMapOn (hf b) α) = (R b).tΦ g (tangentMapOn (hf b) α) := by
    have h6 := (R b).tangentMor_Γ g hvU
    rw [hmem, ← h1, hg] at h6
    exact h6
  refine hne (h5.trans ?_)
  -- the two maps agree on `s₂`
  obtain ⟨ψ, hψ, hψa⟩ := X.PObj.exists_isChart_mem_source (f b (c.q t))
  have hU : X.PObj.IsScSmoothOn X.PObj (f b) (O b ∩ f b ⁻¹' (R b).U) := (hf b).mono ((hf b).continuousOn.isOpen_inter_preimage (hf b).isOpen (R b).isOpen_U) inter_subset_left
  have hΦ := ((R b).isScDiffeoOn_Φ g).isScSmoothOn.comp hU fun y hy => hy.2
  have k1 := strictAlong_of_isScSmoothOn hNV.1 hΦ haN haV hψ (by change (R b).Φ g (f b (c.q t)) ∈ ψ.source; rw [hfix]; exact hψa)
  have k2 := strictAlong_of_isScSmoothOn hNV.1 (hf b) haN haV.1 hψ hψa
  have k3 := tangent_eq_of_hasDirections c haN (s := s₂ ⟨b, g⟩) (fun _ h => h.1) (by rwa [ht']) (by rw [ht']; exact ⟨ht, hfix⟩) k1 k2 (fun u hu => congrArg ψ hu.2) hα
  have hαU : α ∈ X.PObj.tangentPreimage (O b ∩ f b ⁻¹' (R b).U) := by change X.PObj.levelVal 1 (X.PObj.tangentProj α) ∈ O b ∩ f b ⁻¹' (R b).U; rw [hα.1]; exact haV
  have k4 : tangentMapOn hΦ α = (R b).tΦ g (tangentMapOn (hf b) α) :=
    (tangentMapOn_comp ((R b).isScDiffeoOn_Φ g).isScSmoothOn hU (fun y (hy : y ∈ O b ∩ f b ⁻¹' (R b).U) => hy.2) hαU).trans (congrArg ((R b).tΦ g) (tangentMapOn_mono (hf b) hU.isOpen inter_subset_left hαU))
  change chartVec hψ (tangentMapOn hΦ α) = chartVec hψ (tangentMapOn (hf b) α) at k3
  refine chartVec_injOn hψ hψa ?_ hmem (k4 ▸ k3)
  change X.PObj.levelVal 1 (X.PObj.tangentProj ((R b).tΦ g (tangentMapOn (hf b) α))) = _
  rw [← k4, levelVal_tangentProj_tangentMapOn hΦ hαU, hα.1]
  exact hfix

end Moved

end SFT
