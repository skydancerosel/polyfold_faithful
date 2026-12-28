import SFT.MarkedInvariance.UnionGermFrames

/-!
# The frames of a fibre product over the value of the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3.

* **`exists_union_frame`**: let `V` be the kernel at a union, `V₁`, `V₀` the kernels at its two parts and `V₂` the one at the common sphere, read in coordinates (value of the sphere, rest). If `V₁`, `V₀` and `V₂` contain all changes of the value, there is a frame `(a, b, c)` of `V`, where `a` are the changes of the value, `b` are the vectors of the first part and `c` those of the second.
* `swapE`: the map `((t, u₁, u₀), t') ↦ ((t, u₁), (t', u₀))`.
* **`Sheet.isFrame_union`**, **`Sheet.isFrame_parts`**: the frame of `N × ℝᵏ` and of `M₁ × M₀` which are compared.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module

namespace SFT

noncomputable section

section Linear

variable {T G₁ G₀ G₂ V V₁ V₀ V₂ : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup G₁] [Module ℝ G₁] [AddCommGroup G₀] [Module ℝ G₀] [AddCommGroup G₂] [Module ℝ G₂]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ V₂] {k p p' : ℕ}

/-- The vectors of `V₁` with the value `0` have a basis which completes a basis of values. -/
theorem exists_value_frame (P : V₁ →ₗ[ℝ] T × G₁) (hP : Function.Injective P) (e : Basis (Fin k) ℝ T) (hE : ∀ t, ∃ u, P u = (t, 0)) (hd : finrank ℝ V₁ = k + p') :
    ∃ (a : Fin k → V₁) (b : Fin p' → V₁), (∀ i, P (a i) = (e i, 0)) ∧ (∀ j, (P (b j)).1 = 0) ∧ LinearIndependent ℝ (Fin.append a b) := by
  choose a ha using fun i => hE (e i)
  let f : V₁ →ₗ[ℝ] T := LinearMap.fst ℝ T G₁ ∘ₗ P
  have : FiniteDimensional ℝ T := Module.Finite.of_basis e
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun t => let ⟨u, hu⟩ := hE t; ⟨u, congrArg Prod.fst hu⟩
  have hk : finrank ℝ (LinearMap.ker f) = p' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, finrank_top, finrank_eq_card_basis e, Fintype.card_fin, hd] at h1
    omega
  obtain ⟨b⟩ : Nonempty (Basis (Fin p') ℝ (LinearMap.ker f)) := ⟨finBasisOfFinrankEq ℝ (LinearMap.ker f) hk⟩
  have hb : ∀ j, (P (b j).1).1 = 0 := fun j => LinearMap.mem_ker.1 (b j).2
  refine ⟨a, fun j => (b j).1, ha, hb, ?_⟩
  have h1 : LinearIndependent ℝ (Sum.elim a fun j => (b j).1) := by
    refine LinearIndependent.sum_type (LinearIndependent.of_comp f ?_) (b.linearIndependent.map' _ (Submodule.ker_subtype _)) ?_
    · rw [show f ∘ a = e from funext fun i => congrArg Prod.fst (ha i)]; exact e.linearIndependent
    · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
      have h2 : x ∈ LinearMap.ker f := (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hb j) : Submodule.span ℝ (range fun j => (b j).1) ≤ LinearMap.ker f) hx'
      have h3 : (P x).2 = 0 := by
        have h4 : Submodule.span ℝ (range a) ≤ LinearMap.ker (LinearMap.snd ℝ T G₁ ∘ₗ P) := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact congrArg Prod.snd (ha i))
        exact h4 hx
      exact hP ((Prod.ext h2 h3 : P x = 0).trans (map_zero P).symm)
  have h2 := h1.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  convert h2 using 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **The frame `(a, b, c)` of a union.** -/
theorem exists_union_frame [FiniteDimensional ℝ V] (D₁ : V →ₗ[ℝ] V₁) (D₀ : V →ₗ[ℝ] V₀) (D₂ : V →ₗ[ℝ] V₂) (P₁ : V₁ →ₗ[ℝ] T × G₁) (P₀ : V₀ →ₗ[ℝ] T × G₀) (P₂ : V₂ →ₗ[ℝ] T × G₂) (hP₁ : Function.Injective P₁) (hP₀ : Function.Injective P₀) (hP₂ : Function.Injective P₂)
    (hinj : ∀ v, D₁ v = 0 → D₀ v = 0 → v = 0) (hv₀ : ∀ v, (P₀ (D₀ v)).1 = (P₁ (D₁ v)).1) (hv₂ : ∀ v, (P₂ (D₂ v)).1 = (P₁ (D₁ v)).1) (e : Basis (Fin k) ℝ T)
    (hE₁ : ∀ t, ∃ u, P₁ u = (t, 0)) (hE₀ : ∀ t, ∃ u, P₀ u = (t, 0)) (hE₂ : ∀ t, ∃ u, P₂ u = (t, 0)) (hd : finrank ℝ V = k + p' + p) (hd₁ : finrank ℝ V₁ = k + p') (hd₀ : finrank ℝ V₀ = k + p) (hd₂ : finrank ℝ V₂ = k) :
    ∃ (a : Fin k → V) (b : Fin p' → V) (c : Fin p → V), (∀ i, P₁ (D₁ (a i)) = (e i, 0) ∧ P₀ (D₀ (a i)) = (e i, 0) ∧ P₂ (D₂ (a i)) = (e i, 0)) ∧ (∀ j, D₀ (b j) = 0 ∧ D₂ (b j) = 0 ∧ (P₁ (D₁ (b j))).1 = 0) ∧ (∀ j, D₁ (c j) = 0 ∧ D₂ (c j) = 0 ∧ (P₀ (D₀ (c j))).1 = 0) ∧
      LinearIndependent ℝ (Fin.append (fun i => D₀ (a i)) fun i => D₀ (c i)) ∧ LinearIndependent ℝ (Fin.append (fun i => D₁ (a i)) fun i => D₁ (b i)) ∧ LinearIndependent ℝ fun i => D₂ (a i) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hl₁⟩ := exists_value_frame P₁ hP₁ e hE₁ hd₁
  obtain ⟨a₀, c₀, ha₀, hc₀, hl₀⟩ := exists_value_frame P₀ hP₀ e hE₀ hd₀
  have : FiniteDimensional ℝ T := Module.Finite.of_basis e
  -- the fibre product
  let g : V₁ × V₀ →ₗ[ℝ] T := (LinearMap.fst ℝ T G₁ ∘ₗ P₁) ∘ₗ LinearMap.fst ℝ V₁ V₀ - (LinearMap.fst ℝ T G₀ ∘ₗ P₀) ∘ₗ LinearMap.snd ℝ V₁ V₀
  have hg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 fun t => by
    obtain ⟨u, hu⟩ := hE₁ t
    refine ⟨(u, 0), ?_⟩
    change (P₁ u).1 - (P₀ 0).1 = t
    rw [hu, map_zero]; exact sub_zero t
  have hgk : finrank ℝ (LinearMap.ker g) = k + p' + p := by
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    rw [hg, finrank_top, finrank_eq_card_basis e, Fintype.card_fin, finrank_prod, hd₁, hd₀] at h1
    omega
  let D : V →ₗ[ℝ] V₁ × V₀ := D₁.prod D₀
  have hDi : Function.Injective D := (injective_iff_map_eq_zero _).2 fun v hv => hinj v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hDr : LinearMap.range D = LinearMap.ker g := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((LinearMap.finrank_range_of_inj hDi).trans (hd.trans hgk.symm))
    rintro _ ⟨v, rfl⟩
    exact sub_eq_zero.2 (hv₀ v).symm
  have hlift : ∀ u₁ u₀, (P₁ u₁).1 = (P₀ u₀).1 → ∃ v, D₁ v = u₁ ∧ D₀ v = u₀ := fun u₁ u₀ h => by
    obtain ⟨v, hv⟩ : (u₁, u₀) ∈ LinearMap.range D := hDr ▸ (sub_eq_zero.2 h : (P₁ u₁).1 - (P₀ u₀).1 = 0)
    exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  -- the values determine the vectors of `V₂`
  have hval : ∀ u : V₂, (P₂ u).2 = 0 := by
    let f : V₂ →ₗ[ℝ] T := LinearMap.fst ℝ T G₂ ∘ₗ P₂
    have hf : Function.Surjective f := fun t => let ⟨u, hu⟩ := hE₂ t; ⟨u, congrArg Prod.fst hu⟩
    have hfi : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hd₂, finrank_eq_card_basis e, Fintype.card_fin])).2 hf
    intro u
    obtain ⟨u', hu'⟩ := hE₂ (P₂ u).1
    have h1 : u' = u := hfi (by change (P₂ u').1 = (P₂ u).1; rw [hu'])
    rw [← h1, hu']
  have hz : ∀ v, (P₁ (D₁ v)).1 = 0 → D₂ v = 0 := fun v hv => hP₂ ((Prod.ext ((hv₂ v).trans hv) (hval _) : P₂ (D₂ v) = 0).trans (map_zero P₂).symm)
  choose a hA hA' using fun i => hlift (a₁ i) (a₀ i) (by rw [ha₁, ha₀])
  choose b hB hB' using fun j => hlift (b₁ j) 0 (by rw [hb₁, map_zero]; rfl)
  choose c hC hC' using fun j => hlift 0 (c₀ j) (by rw [hc₀, map_zero]; rfl)
  have ha₂ : ∀ i, P₂ (D₂ (a i)) = (e i, 0) := fun i => Prod.ext ((hv₂ _).trans (by rw [hA, ha₁])) (hval _)
  refine ⟨a, b, c, fun i => ⟨by rw [hA, ha₁], by rw [hA', ha₀], ha₂ i⟩, fun j => ⟨hB' j, hz _ (by rw [hB, hb₁]), by rw [hB, hb₁]⟩, fun j => ⟨hC j, hz _ (by rw [hC, map_zero]; rfl), by rw [hC', hc₀]⟩, ?_, ?_, ?_⟩
  · simp only [hA', hC']; exact hl₀
  · simp only [hA, hB]; exact hl₁
  · refine LinearIndependent.of_comp (LinearMap.fst ℝ T G₂ ∘ₗ P₂) ?_
    rw [show (LinearMap.fst ℝ T G₂ ∘ₗ P₂) ∘ (fun i => D₂ (a i)) = e from funext fun i => congrArg Prod.fst (ha₂ i)]
    exact e.linearIndependent

end Linear

variable {G₁ G₀ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] {k p p' m a b : ℕ}

/-- The map `((t, u₁, u₀), t') ↦ ((t, u₁), (t', u₀))`. -/
def swapE (k : ℕ) (G₁ G₀ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] : (((Par k × G₁) × G₀) × Par k) ≃L[ℝ] (Par k × G₁) × (Par k × G₀) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Par k × G₁) G₀ (Par k)).trans ((ContinuousLinearEquiv.refl ℝ (Par k × G₁)).prodCongr (ContinuousLinearEquiv.prodComm ℝ G₀ (Par k)))

theorem swapE_apply (x : Par k × G₁) (g : G₀) (t : Par k) : swapE k G₁ G₀ ((x, g), t) = (x, (t, g)) := rfl

namespace Sheet

/-- The frame `(e, b)` of a part. -/
def partFrame (v : Fin p → G₁) : Fin (k + p) → Par k × G₁ := Fin.append (fun i => (parBasis k i, 0)) fun j => (0, v j)

/-- The frame `(e, b, c)` of a union. -/
def unionFrame (v : Fin p' → G₁) (w : Fin p → G₀) : Fin (k + p' + p) → (Par k × G₁) × G₀ := Fin.append (fun i => (partFrame v i, 0)) fun j => (0, w j)

theorem isFrame_parts {M₁ : Sheet (Par k × G₁) a} {M₀ : Sheet (Par k × G₀) b} {v : Fin p' → G₁} {w : Fin p → G₀} {x : Par k × G₁} {x' : Par k × G₀} {s₁ s₀ : ℝ} (h₁ : M₁.IsFrame x (partFrame v) s₁) (h₀ : M₀.IsFrame x' (partFrame w) s₀) :
    (M₁.prod M₀).IsFrame (x, x') (appendFrame (partFrame v : Fin (k + p') → Par k × G₁) (partFrame w : Fin (k + p) → Par k × G₀)) (s₁ * s₀) := by
  obtain rfl := h₁.choose
  obtain rfl := h₀.choose
  exact h₁.prod h₀

theorem isFrame_union {N : Sheet ((Par k × G₁) × G₀) m} {v : Fin p' → G₁} {w : Fin p → G₀} {x : Par k × G₁} {g : G₀} {s : ℝ} (h : N.IsFrame (x, g) (unionFrame v w) s) (t' : Par k) (hm : m + k = a + b) :
    (((N.prod (full k)).map (swapE k G₁ G₀)).cast hm).IsFrame (x, (t', g)) (appendFrame (partFrame v : Fin (k + p') → Par k × G₁) (partFrame w : Fin (k + p) → Par k × G₀)) ((-1 : ℝ) ^ (p * k) * s) := by
  obtain rfl := h.choose
  have h1 := ((h.prod (isFrame_full t')).map (swapE k G₁ G₀)).cast hm
  rw [mul_one] at h1
  let A : Fin (k + p') → (Par k × G₁) × (Par k × G₀) := fun i => (partFrame v i, 0)
  let B : Fin p → (Par k × G₁) × (Par k × G₀) := fun j => (0, (0, w j))
  let C : Fin k → (Par k × G₁) × (Par k × G₀) := fun j => (0, (parBasis k j, 0))
  have h2 := h1.reindex (l' := k + p' + (p + k)) (by omega)
  have h3 : (fun i => (fun i => swapE k G₁ G₀ (appendFrame (unionFrame v w) (parBasis k) i)) (Fin.cast (by omega : k + p' + (p + k) = k + p' + p + k) i)) = Fin.append A (Fin.append B C) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      have h4 : Fin.cast (by omega : k + p' + (p + k) = k + p' + p + k) (Fin.castAdd (p + k) i) = Fin.castAdd k (Fin.castAdd p i) := Fin.ext rfl
      simp only [h4, appendFrame, unionFrame, Fin.append_left]
      rfl
    · rw [Fin.append_right]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have h4 : Fin.cast (by omega : k + p' + (p + k) = k + p' + p + k) (Fin.natAdd (k + p') (Fin.castAdd k j)) = Fin.castAdd k (Fin.natAdd (k + p') j) := Fin.ext rfl
        simp only [h4, appendFrame, unionFrame, Fin.append_left, Fin.append_right]
        rfl
      · have h4 : Fin.cast (by omega : k + p' + (p + k) = k + p' + p + k) (Fin.natAdd (k + p') (Fin.natAdd p j)) = Fin.natAdd (k + p' + p) j := Fin.ext (by simp; omega)
        simp only [h4, appendFrame, Fin.append_right]
        rfl
  rw [h3] at h2
  have h5 : appendFrame (partFrame v : Fin (k + p') → Par k × G₁) (partFrame w : Fin (k + p) → Par k × G₀) = Fin.append A (Fin.append C B) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [appendFrame, Fin.append_left]; rfl
    · simp only [appendFrame, Fin.append_right]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [partFrame, Fin.append_left]; rfl
      · simp only [partFrame, Fin.append_right]; rfl
  rw [h5]
  exact h2.swap

/-- **The positive frames of `N × ℝᵏ` and of `M₁ × M₀` agree up to the sign `ε`.** -/
theorem posFrames_union {N : Sheet ((Par k × G₁) × G₀) m} {M₁ : Sheet (Par k × G₁) a} {M₀ : Sheet (Par k × G₀) b} {v : Fin p' → G₁} {w : Fin p → G₀} {x : Par k × G₁} {g : G₀} {t' : Par k} {s s₁ s₀ ε : ℝ} (h : N.IsFrame (x, g) (unionFrame v w) s)
    (h₁ : M₁.IsFrame x (partFrame v) s₁) (h₀ : M₀.IsFrame (t', g) (partFrame w) s₀) (hm : m + k = a + b) (hε : ε = 1 ∨ ε = -1) (hs : (-1 : ℝ) ^ (p * k) * s = ε * (s₁ * s₀)) :
    (((N.prod (full k)).map (swapE k G₁ G₀)).cast hm).posFrames (x, (t', g)) = ((M₁.prod M₀).signed hε).posFrames (x, (t', g)) := by
  have h2 := isFrame_union h t' hm
  rw [hs] at h2
  exact posFrames_eq_of_isFrame h2 ((isFrame_parts h₁ h₀).signed hε)

end Sheet

end

end SFT
