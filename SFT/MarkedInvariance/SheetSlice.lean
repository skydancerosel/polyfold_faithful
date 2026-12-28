import SFT.MarkedInvariance.SheetValueSwap
import SFT.Marked.SheetIntegrable

/-!
# Sheets of the dimension of the translations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §9.5.

Let `S` be an oriented sheet of dimension `k` in `ℝᵏ × G`, which is near `(t₀, g₀)` invariant under small translations in `ℝᵏ`, with its oriented tangent spaces.

* **`Sheet.exists_slice`**: near `(t₀, g₀)` the sheet is `ℝᵏ × {g₀}`, with one sign `s = ±1` of the frame `(e₁, 0), …, (e_k, 0)`.
* **`Sheet.exists_integ_slice`**: `∫_{S ∩ (V × K)} ϑ ∧ β = s ∫_V ϑ` for small Borel sets, if `β(g₀) = 1`; and `ϑ` is integrable over `V`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold

namespace SFT

noncomputable section

namespace Sheet

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

/-- The point `g₀` as a sheet of dimension `0`. -/
def pt (g₀ : G) : Sheet G 0 where
  dom := univ
  φ _ := g₀
  dφ _ := 0
  inv _ := 0
  sgn _ := 1
  measurableSet_dom := MeasurableSet.univ
  hasFDerivWithinAt _ _ := hasFDerivWithinAt_const _ _ _
  inv_φ _ _ := Subsingleton.elim _ _
  differentiable_inv _ _ := differentiableWithinAt_const _
  sgn_eq _ _ := Or.inl rfl

theorem carrier_pt (g₀ : G) : (pt g₀).carrier = {g₀} := univ_nonempty.image_const g₀

theorem isFrame_pt (g₀ : G) (w : Fin 0 → G) : (pt g₀).IsFrame g₀ w 1 := ⟨rfl, 0, mem_univ _, rfl, ContinuousLinearMap.id ℝ _, by
  have h : (ContinuousLinearMap.id ℝ (Par 0)).det = 1 := LinearMap.det_id
  rw [h]; change (0 : ℝ) < 1 * 1 * 1; norm_num, fun i => i.elim0⟩

theorem RegularAt.cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {S : Sheet E m} {A : Set (Par m)} (hA : MeasurableSet A) {u : Par m} (hu : u ∈ S.dom) (hd : S.dom ∈ 𝓝 u) (hc : ContinuousAt S.dφ u) (hAu : A ∈ 𝓝 u) : (S.cut hA).RegularAt (S.φ u) :=
  ⟨u, ⟨hu, mem_of_mem_nhds hAu⟩, rfl, inter_mem hd hAu, hc⟩

variable [MeasurableSpace (Par k × G)] [BorelSpace (Par k × G)]

/-- **A sheet of the dimension of the translations is a slice**, near a point. -/
theorem exists_slice (S : Sheet (Par k × G) (k + 0)) {t₀ : Par k} {g₀ : G} {W₁ : Set (Par k)} {W₂ : Set G} (hW₁ : W₁ ∈ 𝓝 t₀) (hW₂ : W₂ ∈ 𝓝 g₀)
    (hsh : ∀ t ∈ W₁, ∀ t' ∈ W₁, ∀ g ∈ W₂, ((t, g) ∈ S.carrier ↔ (t', g) ∈ S.carrier) ∧ S.posFrames (t, g) = S.posFrames (t', g)) (hinj : ∀ u ∈ S.dom, Function.Injective (S.dφ u)) (hr : S.RegularAt (t₀, g₀)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ A, IsOpen A ∧ t₀ ∈ A ∧ ∃ B, IsOpen B ∧ g₀ ∈ B ∧ (∀ t ∈ A, ∀ g ∈ B, (t, g) ∈ S.carrier ↔ g = g₀) ∧ ∀ t ∈ A, ∀ w : Fin 0 → G, S.IsFrame (t, g₀) (partFrame w) s := by
  have h₀ := hr.mem
  have hsh' : ∀ a ∈ interior W₁, ∀ b ∈ interior W₁, ∀ c ∈ interior W₂, (a, c) ∈ S.carrier → (b, c) ∈ S.carrier := fun a ha b hb c hc => (hsh a (interior_subset ha) b (interior_subset hb) c (interior_subset hc)).1.1
  have hz : (t₀, g₀) ∈ interior W₁ ×ˢ interior W₂ := ⟨mem_interior_iff_mem_nhds.2 hW₁, mem_interior_iff_mem_nhds.2 hW₂⟩
  obtain ⟨w, s, hs, hw⟩ := S.exists_shift_frame isOpen_interior isOpen_interior hsh' hinj hz hr
  obtain ⟨u, hu, h0, hd, hc⟩ := hr
  have hE := S.exists_shift_preimage isOpen_interior isOpen_interior hsh' (h0 ▸ hz) hu hd hc
  have hsurj : Function.Surjective ((ContinuousLinearMap.fst ℝ (Par k) G).comp (S.dφ u)) := fun t => let ⟨x, hx⟩ := hE t; ⟨x, congrArg Prod.fst hx⟩
  have hbij : Function.Bijective ((ContinuousLinearMap.fst ℝ (Par k) G).comp (S.dφ u)) :=
    ⟨(LinearMap.injective_iff_surjective (f := (((ContinuousLinearMap.fst ℝ (Par k) G).comp (S.dφ u) : Par k →L[ℝ] Par k) : Par k →ₗ[ℝ] Par k))).2 hsurj, hsurj⟩
  obtain ⟨⟨W, hW, hWi⟩, -⟩ := graph hu h0 hd hc (p := ContinuousLinearMap.fst ℝ (Par k) G) hbij
  obtain ⟨A₁, hA₁, B₁, hB₁, hAB⟩ := mem_nhds_prod_iff.1 hW
  refine ⟨s, hs, interior (A₁ ∩ W₁), isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem hA₁ hW₁), interior (B₁ ∩ W₂), isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem hB₁ hW₂), fun t ht g hg => ⟨fun h => ?_, ?_⟩, fun t ht w' => ?_⟩
  · have h1 := (hsh t₀ (mem_of_mem_nhds hW₁) t (interior_subset ht).2 g₀ (mem_of_mem_nhds hW₂)).1.1 h₀
    exact congrArg Prod.snd (hWi (t, g) ⟨h, hAB ⟨(interior_subset ht).1, (interior_subset hg).1⟩⟩ (t, g₀) ⟨h1, hAB ⟨(interior_subset ht).1, mem_of_mem_nhds hB₁⟩⟩ rfl)
  · rintro rfl
    exact (hsh t₀ (mem_of_mem_nhds hW₁) t (interior_subset ht).2 g (mem_of_mem_nhds hW₂)).1.1 h₀
  · obtain rfl : w' = w := Subsingleton.elim _ _
    have h1 := hsh t₀ (mem_of_mem_nhds hW₁) t (interior_subset ht).2 g₀ (mem_of_mem_nhds hW₂)
    exact hw.of_posFrames_eq hs (h1.1.1 h₀) h1.2

/-- Integrability over `S × {g₀}` gives integrability over `S`. -/
theorem integrableOn_of_prod_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ} {S : Sheet E p} {g₀ : G} {α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ} {β : G → G [⋀^Fin 0]→ₗ[ℝ] ℝ} {V : Set E} {K : Set G} (hK : g₀ ∈ K) (hβ : ∀ v, β g₀ v = 1)
    (h : IntegrableOn ((S.prod (pt g₀)).dens (extProd rfl α β)) ((S.prod (pt g₀)).par (V ×ˢ K))) : IntegrableOn (S.dens α) (S.par V) := by
  have hd : ∀ x, (pt g₀).dens β x = 1 := fun x => by
    change (1 : ℝ) * β g₀ _ = 1; rw [hβ, one_mul]
  have hp : (pt g₀).par K = univ := eq_univ_of_forall fun u => ⟨mem_univ _, hK⟩
  rw [par_prod, hp] at h
  have h1 : IntegrableOn (fun z : Par p × Par 0 => S.dens α z.1 * (pt g₀).dens β z.2) (S.par V ×ˢ univ) := (measurePreserving_splitP.integrableOn_comp_preimage measurableEmbedding_splitP).1 (h.congr (.of_forall fun x => dens_prod α β x))
  have hv : (volume : Measure (Par 0)) = Measure.dirac 0 := volume_euclideanSpace_eq_dirac _
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  have h2 := h1.integral_prod_left
  refine h2.congr (.of_forall fun x => ?_)
  change ∫ y : Par 0, S.dens α x * (pt g₀).dens β y = S.dens α x
  rw [hv, integral_dirac, hd, mul_one]

open Classical in
/-- **The integral over a sheet of the dimension of the translations.** -/
theorem exists_integ_slice (S : Sheet (Par k × G) (k + 0)) (hS : S.MeasSgn) {t₀ : Par k} {g₀ : G} {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set (Par k)} (hA : IsOpen A) (hA₀ : t₀ ∈ A) {B : Set G} (hB : IsOpen B) (hB₀ : g₀ ∈ B)
    (hc : ∀ t ∈ A, ∀ g ∈ B, (t, g) ∈ S.carrier ↔ g = g₀) (hf : ∀ t ∈ A, ∀ w : Fin 0 → G, S.IsFrame (t, g₀) (partFrame w) s) (hr : S.RegularAt (t₀, g₀)) :
    ∃ A' ∈ 𝓝 t₀, ∃ B' ∈ 𝓝 g₀, ∀ {ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ} {β : G → G [⋀^Fin 0]→ₗ[ℝ] ℝ} {V : Set (Par k)} {K : Set G}, V ⊆ A' → K ⊆ B' → g₀ ∈ K → MeasurableSet V → @MeasurableSet G (borel G) K → (∀ v, β g₀ v = 1) →
      IntegrableOn (S.dens (extProd rfl ϑ β)) (S.par (V ×ˢ K)) → IntegrableOn ((full k).dens ϑ) ((full k).par V) ∧ S.integ (extProd rfl ϑ β) (V ×ˢ K) = s * (full k).integ ϑ V := by
  let F : Sheet (Par k) k := (full k).cut hA.measurableSet
  let M : Sheet (Par k × G) (k + 0) := (F.prod (pt g₀)).signed hs
  have cF : F.carrier = A := by change id '' (univ ∩ A) = A; rw [image_id, univ_inter]
  have cM : M.carrier = A ×ˢ {g₀} := by change (F.prod (pt g₀)).carrier = _; rw [carrier_prod, cF, carrier_pt]
  have rF : F.RegularAt t₀ := RegularAt.cut (S := full k) hA.measurableSet (mem_univ t₀) univ_mem continuousAt_const (hA.mem_nhds hA₀)
  have rM : M.RegularAt (t₀, g₀) := (rF.prod ⟨0, mem_univ _, rfl, univ_mem, continuousAt_const⟩).signed hs
  have fM : ∀ t ∈ A, ∀ w : Fin 0 → G, M.IsFrame (t, g₀) (partFrame w) s := fun t ht w => by
    have h1 : F.IsFrame t (parBasis k) 1 := by
      obtain ⟨h1, u, -, h2, h3⟩ := isFrame_full t
      exact ⟨h1, u, ⟨mem_univ _, (show u = t from h2).symm ▸ ht⟩, h2, h3⟩
    have h2 := (h1.prod (isFrame_pt g₀ w)).signed hs
    rw [mul_one, mul_one] at h2
    exact h2
  have hw : ∀ t ∈ A, ∀ g ∈ B, tangentWeight (fun _ : Unit => S) (fun _ => 1) (t, g) = tangentWeight (fun _ : Unit => M) (fun _ => 1) (t, g) := fun t ht g hg => by
    funext T
    unfold tangentWeight
    rw [Fintype.sum_unique, Fintype.sum_unique]
    refine if_congr ?_ rfl rfl
    by_cases h : g = g₀
    · subst h
      rw [posFrames_eq_of_isFrame (hf t ht Fin.elim0) (fM t ht Fin.elim0)]
      exact and_congr_left fun _ => iff_of_true ((hc t ht g hg).2 rfl) (cM.superset ⟨ht, rfl⟩)
    · exact iff_of_false (fun h1 => h ((hc t ht g hg).1 h1.1)) fun h1 => h (cM.subset h1.1).2
  obtain ⟨W, hW, hzW, main⟩ := exists_sum_integ_eq (A := fun _ : Unit => S) (σ := fun _ => 1) (B := fun _ : Unit => M) (τ := fun _ => 1) (fun _ => hr) (fun _ => rM) (fun _ => one_pos) (hw t₀ hA₀ g₀ hB₀)
    (by filter_upwards [(hA.prod hB).mem_nhds ⟨hA₀, hB₀⟩] with y hy _ using hw y.1 hy.1 y.2 hy.2)
  obtain ⟨A₁, hA₁, B₁, hB₁, hAB⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hzW)
  refine ⟨A ∩ A₁, inter_mem (hA.mem_nhds hA₀) hA₁, B₁, hB₁, fun {ϑ β V K} hV hK hgK mV mK hβ hi => ?_⟩
  have mVK := measurableSet_prod_borel mV mK
  have gM : M.MeasSgn := ⟨fun _ => s * (1 * 1), measurable_const, fun _ _ => rfl⟩
  have iM : IntegrableOn (M.dens (extProd rfl ϑ β)) (M.par (V ×ˢ K)) := integrableOn_of_subset M (fun _ : Unit => S) gM (fun _ => hS) _ mVK (fun y hy => mem_iUnion.2 ⟨(), by
    obtain ⟨h1, h2⟩ := cM.subset hy
    have h3 : y.2 = g₀ := h2
    rw [← Prod.mk.eta (p := y), h3]
    exact (hc _ h1 _ hB₀).2 rfl⟩) fun _ => hi
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have iP : IntegrableOn ((F.prod (pt g₀)).dens (extProd rfl ϑ β)) ((F.prod (pt g₀)).par (V ×ˢ K)) := by
    refine (iM.const_mul s⁻¹).congr (.of_forall fun u => ?_)
    change s⁻¹ * M.dens _ u = _
    rw [dens_signed, inv_mul_cancel_left₀ hs0]
  have iF := integrableOn_of_prod_pt hgK hβ iP
  have pF : F.par V = (full k).par V := ext fun u => ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨⟨mem_univ _, (hV h.2).1⟩, h.2⟩⟩
  have dF : F.integ ϑ V = (full k).integ ϑ V := by unfold integ; rw [pF]; rfl
  refine ⟨pF ▸ iF, ?_⟩
  have h1 := main (extProd rfl ϑ β) ((prod_mono (hV.trans inter_subset_right) hK).trans hAB) mVK (fun _ => hi) fun _ => iM
  rw [Fintype.sum_unique, Fintype.sum_unique, one_mul, one_mul] at h1
  rw [h1, integ_signed, integ_prod, dF, integ_dim_zero, if_pos ⟨mem_univ _, hgK⟩]
  change s * (_ * (1 * β g₀ _)) = _
  rw [hβ, one_mul, mul_one]

end Sheet

end

end SFT
