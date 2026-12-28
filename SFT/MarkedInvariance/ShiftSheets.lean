import SFT.Marked.SheetGerm

/-!
# Weighted sheets whose union is invariant under translations

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §9.1 (local branching structures); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.

Finitely many sheets of the dimension `m` in a normed space are given. If their union is invariant under small translations by the vectors `j v`, then each single sheet is.

* **`Sheet.mem_range_of_shift`**: if the points `φ(u) + t e`, for `u` near `u₁` and small `t`, lie in the union of the sheets, then `e` is tangent to the sheet `S` at `φ(u₁)`. Else these points would contain a piece of the dimension `m + 1`.
* **`Sheet.exists_shift_of_mem_range`**: if the vectors `j v` are tangent to the sheet at all points near `z₀`, then the sheet is invariant under small translations by them.
* `Sheet.exists_shift_posFrames`: the positive frames are then invariant too.
* **`Sheet.exists_shift`**: both together, for a family of sheets.
* **`Sheet.exists_product_nhds`**: in `V × G` the sheets are near `(q₀, g₀)` of the form `V₁ × Sᵢ⁰`, with their orientations.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT

open Set Filter Topology MeasureTheory Module

namespace Sheet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

section Tangent

variable [MeasurableSpace E] [BorelSpace E] {κ : Type*} [Countable κ]

/-- **A direction in which the union of the sheets is invariant is tangent.** -/
theorem mem_range_of_shift (S : Sheet E m) (B : κ → Sheet E m) {u₁ : Par m} (hd : S.dom ∈ 𝓝 u₁) (hc : ContinuousAt S.dφ u₁) {e : E} (h : ∀ᶠ z : Par m × ℝ in 𝓝 (u₁, 0), S.φ z.1 + z.2 • e ∈ ⋃ j, (B j).carrier) : ∃ x, S.dφ u₁ x = e := by
  by_contra hne
  push Not at hne
  let l : Par (m + 1) →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1) : Par 1 →L[ℝ] ℝ).comp (sndP m 1)
  let Ψ : Par (m + 1) → E := fun w => S.φ (fstP m 1 w) + l w • e
  let D : Par (m + 1) → Par (m + 1) →L[ℝ] E := fun w => (S.dφ (fstP m 1 w)).comp (fstP m 1) + l.smulRight e
  let w₁ : Par (m + 1) := joinP m 1 (u₁, 0)
  have e1 : fstP m 1 w₁ = u₁ := by ext i; exact Fin.append_left _ _ i
  have e2 : l w₁ = 0 := by
    have h1 : sndP m 1 w₁ = 0 := by ext i; exact Fin.append_right _ _ i
    change (EuclideanSpace.proj (0 : Fin 1) : Par 1 →L[ℝ] ℝ) (sndP m 1 w₁) = 0
    rw [h1, map_zero]
  have hf : Tendsto (fstP m 1) (𝓝 w₁) (𝓝 u₁) := by have := (fstP m 1).continuous.tendsto w₁; rwa [e1] at this
  have hinj : Function.Injective (D w₁) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h1 : S.dφ u₁ (fstP m 1 x) + l x • e = 0 := by rw [← e1]; exact hx
    have h2 : l x = 0 := by
      by_contra h3
      refine hne (-(l x)⁻¹ • fstP m 1 x) ?_
      rw [map_smul, eq_neg_of_add_eq_zero_left h1, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h3, one_smul]
    rw [h2, zero_smul, add_zero] at h1
    have h3 : fstP m 1 x = 0 := S.injective_dφ hd (h1.trans (map_zero _).symm)
    have h4 : sndP m 1 x = 0 := by ext i; rw [Subsingleton.elim i 0]; exact h2
    rw [← joinP_split x, h3, h4]
    exact map_zero _
  have hDc : ContinuousAt D w₁ := by
    have h1 : ContinuousAt (fun w => S.dφ (fstP m 1 w)) w₁ := ContinuousAt.comp (g := S.dφ) (by rw [e1]; exact hc) (fstP m 1).continuous.continuousAt
    exact (h1.clm_comp continuousAt_const).add continuousAt_const
  have hz : Tendsto (fun w => (fstP m 1 w, l w)) (𝓝 w₁) (𝓝 (u₁, 0)) := by have := l.continuous.tendsto w₁; rw [e2] at this; exact hf.prodMk_nhds this
  obtain ⟨O, hO, hOo, hwO⟩ := _root_.mem_nhds_iff.1 (((hf.eventually (eventually_mem_nhds_iff.2 hd)).and (hDc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj))).and (hz.eventually h))
  have hder : ∀ w ∈ O, HasFDerivAt Ψ (D w) w := fun w hw =>
    (((S.hasFDerivWithinAt _ (mem_of_mem_nhds (hO hw).1.1)).hasFDerivAt (hO hw).1.1).comp w (fstP m 1).hasFDerivAt).add (l.hasFDerivAt.smul_const e)
  have hcont : ContinuousOn Ψ O := fun w hw => (hder w hw).continuousAt.continuousWithinAt
  have hnull : ∀ j, volume (O ∩ Ψ ⁻¹' (B j).carrier) = 0 := fun j => by
    have hm : MeasurableSet (O ∩ Ψ ⁻¹' (B j).carrier) := by
      have h1 := hOo.measurableSet.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hcont).measurable (B j).measurableSet_carrier)
      convert h1 using 1
      ext w
      exact ⟨fun hw => ⟨⟨w, hw.1⟩, hw.2, rfl⟩, fun ⟨z, hz, hzw⟩ => hzw ▸ ⟨z.2, hz⟩⟩
    let A : Par (m + 1) → Par m →L[ℝ] E := fun w => (B j).dφ ((B j).inv (Ψ w))
    let F : Par (m + 1) → Par (m + 1) →L[ℝ] Par m := fun w => (fderivWithin ℝ (B j).inv (B j).carrier (Ψ w)).comp (D w)
    have hA : ∀ w ∈ O ∩ Ψ ⁻¹' (B j).carrier, HasFDerivWithinAt (fun _ => (0 : E)) ((A w).comp (F w) - D w) (O ∩ Ψ ⁻¹' (B j).carrier) w := fun w hw => by
      have h1 : HasFDerivWithinAt Ψ (D w) (O ∩ Ψ ⁻¹' (B j).carrier) w := (hder w hw.1).hasFDerivWithinAt
      have hiφ : ∀ y ∈ (B j).carrier, (B j).inv y ∈ (B j).dom ∧ (B j).φ ((B j).inv y) = y := by rintro _ ⟨v, hv, rfl⟩; rw [(B j).inv_φ v hv]; exact ⟨hv, rfl⟩
      have h2 : DifferentiableWithinAt ℝ (B j).inv (B j).carrier (Ψ w) := by
        have h3 := (B j).differentiable_inv _ (hiφ _ hw.2).1
        rwa [(hiφ _ hw.2).2] at h3
      have h3 : HasFDerivWithinAt ((B j).inv ∘ Ψ) (F w) (O ∩ Ψ ⁻¹' (B j).carrier) w := h2.hasFDerivWithinAt.comp w h1 fun v hv => hv.2
      have h4 : HasFDerivWithinAt ((B j).φ ∘ ((B j).inv ∘ Ψ)) ((A w).comp (F w)) (O ∩ Ψ ⁻¹' (B j).carrier) w := ((B j).hasFDerivWithinAt _ (hiφ _ hw.2).1).comp w h3 fun v hv => (hiφ _ hv.2).1
      exact (h4.sub h1).congr (fun v hv => (sub_eq_zero.2 (hiφ _ hv.2).2).symm) (sub_eq_zero.2 (hiφ _ hw.2).2).symm
    have h5 := ae_eq_zero_of_hasFDerivWithinAt hm hA
    refine (ae_restrict_iff' hm).1 h5 |> fun h6 => measure_eq_zero_iff_ae_notMem.2 (h6.mono fun w hw hwm => ?_)
    have h7 : D w = (A w).comp (F w) := (sub_eq_zero.1 (hw hwm)).symm
    have h8 : Function.Injective (F w) := fun a b hab => (hO hwm.1).1.2 (by rw [h7]; exact congrArg (A w) hab)
    have h9 := LinearMap.finrank_le_finrank_of_injective (f := (F w : Par (m + 1) →ₗ[ℝ] Par m)) h8
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at h9
    omega
  refine (hOo.measure_pos volume ⟨w₁, hwO⟩).ne' (measure_mono_null (fun w hw => ?_) (measure_iUnion_null hnull))
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hO hw).2
  exact mem_iUnion.2 ⟨j, hw, hj⟩

end Tangent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : V →L[ℝ] E)

/-- **A sheet to which the vectors `j v` are tangent is invariant under small translations by them.** -/
theorem exists_shift_of_mem_range {S : Sheet E m} {u₀ : Par m} (hd : S.dom ∈ 𝓝 u₀) (hc : ContinuousAt S.dφ u₀) (h : ∀ᶠ u in 𝓝 u₀, ∀ v, ∃ x, S.dφ u x = j v) :
    ∃ W ∈ 𝓝 (S.φ u₀), ∀ u ∈ S.dom, S.φ u ∈ W → ∀ v, S.φ u + j v ∈ W → ∃ u' ∈ S.dom, S.φ u' = S.φ u + j v ∧ ∃ L : Par m →L[ℝ] Par m, 0 < L.det ∧ S.dφ u' = (S.dφ u).comp L := by
  have hu₀ := mem_of_mem_nhds hd
  obtain ⟨p, hp⟩ := exists_clm_leftInverse _ (S.injective_dφ hd)
  have h1 : HasStrictFDerivAt (p ∘ S.φ) ((ContinuousLinearEquiv.refl ℝ (Par m) : Par m ≃L[ℝ] Par m) : Par m →L[ℝ] Par m) u₀ := by
    have h2 := p.hasStrictFDerivAt.comp u₀ (S.hasStrictFDerivAt hd hc)
    rw [hp] at h2; exact h2
  let H := h1.toOpenPartialHomeomorph
  have hHs : u₀ ∈ H.source := h1.mem_toOpenPartialHomeomorph_source
  -- near `u₀` the derivative of `p ∘ φ` is invertible
  have h3 : ∀ᶠ u in 𝓝 u₀, S.dom ∈ 𝓝 u ∧ (Function.Injective (p.comp (S.dφ u)) ∧ 0 < (p.comp (S.dφ u)).det) ∧ ∀ v, ∃ x, S.dφ u x = j v := by
    refine (eventually_mem_nhds_iff.2 hd).and (Filter.Eventually.and ?_ h)
    have h4 : ContinuousAt (fun u => p.comp (S.dφ u)) u₀ := continuousAt_const.clm_comp hc
    refine (h4.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (show Function.Injective (p.comp (S.dφ u₀)) by rw [hp]; exact Function.injective_id))).and ?_
    refine (ContinuousLinearMap.continuous_det.continuousAt.comp h4).eventually (lt_mem_nhds (show 0 < (p.comp (S.dφ u₀)).det from ?_))
    rw [hp]
    exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := Par m)).symm
  have h5 : H.symm ⁻¹' {u | S.dom ∈ 𝓝 u ∧ (Function.Injective (p.comp (S.dφ u)) ∧ 0 < (p.comp (S.dφ u)).det) ∧ ∀ v, ∃ x, S.dφ u x = j v} ∩ H.target ∈ 𝓝 (H u₀) := by
    refine inter_mem ?_ (H.open_target.mem_nhds (H.map_source hHs))
    refine (H.continuousAt_symm (H.map_source hHs)).preimage_mem_nhds ?_
    rw [H.left_inv hHs]; exact h3
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 h5
  let F : Par m → E := fun e => S.φ (H.symm e)
  have hF : ∀ e ∈ Metric.ball (H u₀) r, ∃ D : Par m →L[ℝ] E, HasFDerivAt F D e ∧ D.comp (p.comp (S.dφ (H.symm e))) = S.dφ (H.symm e) ∧ ∀ v, D (p (j v)) = j v := fun e he => by
    obtain ⟨⟨k1, ⟨k2, -⟩, k3⟩, k4⟩ := hB he
    let L : Par m ≃L[ℝ] Par m := (LinearEquiv.ofBijective (p.comp (S.dφ (H.symm e)) : Par m →ₗ[ℝ] Par m) ⟨k2, LinearMap.injective_iff_surjective.1 k2⟩).toContinuousLinearEquiv
    have k5 := (S.hasFDerivWithinAt _ (mem_of_mem_nhds k1)).hasFDerivAt k1
    have k6 : HasFDerivAt H (L : Par m →L[ℝ] Par m) (H.symm e) := p.hasFDerivAt.comp _ k5
    have k7 := H.hasFDerivAt_symm k4 k6
    refine ⟨_, k5.comp e k7, ContinuousLinearMap.ext fun x => congrArg (S.dφ (H.symm e)) (L.symm_apply_apply x), fun v => ?_⟩
    obtain ⟨x, hx⟩ := k3 v
    have k8 : L.symm (p (j v)) = x := L.symm_apply_eq.2 (by rw [← hx]; rfl)
    change S.dφ (H.symm e) (L.symm (p (j v))) = j v
    rw [k8, hx]
  have hshift : ∀ e ∈ Metric.ball (H u₀) r, ∀ v, e + p (j v) ∈ Metric.ball (H u₀) r → F (e + p (j v)) = F e + j v := fun e he v hev => by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, e + t • p (j v) ∈ Metric.ball (H u₀) r := fun t ht => by
      have k1 := (convex_ball (H u₀) r) he hev (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      convert k1 using 1
      module
    have k2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (e + t • p (j v)) - t • j v) 0 t := fun t ht => by
      obtain ⟨D, k3, -, k4⟩ := hF _ (hseg t ht)
      have k5 : HasDerivAt (fun t : ℝ => e + t • p (j v)) (p (j v)) t := by simpa using ((hasDerivAt_id t).smul_const (p (j v))).const_add e
      have k6 := k3.comp_hasDerivAt t k5
      have k7 : HasDerivAt (fun t : ℝ => t • j v) (j v) t := by simpa using (hasDerivAt_id t).smul_const (j v)
      have k8 := k6.sub k7
      rw [k4 v, sub_self] at k8
      exact k8
    have k3 := constant_of_derivWithin_zero (f := fun t : ℝ => F (e + t • p (j v)) - t • j v) (a := 0) (b := 1) (fun t ht => (k2 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (k2 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1, ht.2.le⟩)) 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, zero_smul, add_zero, sub_zero] at k3
    exact sub_eq_iff_eq_add.1 k3
  obtain ⟨W₀, hW₀, h6⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (S.tendsto_inv hu₀ (H.open_source.mem_nhds hHs))
  refine ⟨W₀ ∩ p ⁻¹' Metric.ball (H u₀) r, inter_mem hW₀ (p.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), ?_⟩
  rintro u hu ⟨hy, hyB⟩ v ⟨-, hvB⟩
  have h7 : u ∈ H.source := by have := h6 ⟨hy, mem_image_of_mem _ hu⟩; rwa [mem_preimage, S.inv_φ u hu] at this
  have h8 : H.symm (p (S.φ u)) = u := H.left_inv h7
  have h9 : p (S.φ u) + p (j v) ∈ Metric.ball (H u₀) r := by rw [← map_add]; exact hvB
  have h10 : F (p (S.φ u) + p (j v)) = S.φ u + j v := (hshift _ hyB v h9).trans (congrArg (· + j v) (congrArg S.φ h8))
  refine ⟨H.symm (p (S.φ u) + p (j v)), mem_of_mem_nhds (hB h9).1.1, h10, ?_⟩
  -- the derivatives of `F` at the two points agree
  obtain ⟨D, d1, d2, -⟩ := hF _ hyB
  obtain ⟨D', d1', d2', -⟩ := hF _ h9
  have h11 : D' = D := by
    have e1 : HasFDerivAt (fun e => F (e + p (j v))) D' (p (S.φ u)) := (hasFDerivAt_comp_add_right (p (j v))).2 d1'
    have e2 : HasFDerivAt (fun e => F e + j v) D (p (S.φ u)) := d1.add_const (j v)
    have e3 : (fun e => F (e + p (j v))) =ᶠ[𝓝 (p (S.φ u))] fun e => F e + j v := by
      have e4 : ∀ᶠ e in 𝓝 (p (S.φ u)), e + p (j v) ∈ Metric.ball (H u₀) r := (continuousAt_id.add continuousAt_const).eventually_mem (Metric.isOpen_ball.mem_nhds h9)
      filter_upwards [Metric.isOpen_ball.mem_nhds hyB, e4] with e k1 k2 using hshift e k1 v k2
    exact e1.unique (e2.congr_of_eventuallyEq e3)
  rw [h8] at d2
  have hdet := (hB hyB).1.2.1
  have hdet' := (hB h9).1.2.1
  have hdu : Function.Injective (p.comp (S.dφ u)) ∧ 0 < (p.comp (S.dφ u)).det := by have := hdet; rwa [show H.symm (p (S.φ u)) = u from h8] at this
  let M : Par m ≃L[ℝ] Par m := (LinearEquiv.ofBijective (p.comp (S.dφ u) : Par m →ₗ[ℝ] Par m) ⟨hdu.1, LinearMap.injective_iff_surjective.1 hdu.1⟩).toContinuousLinearEquiv
  let A := p.comp (S.dφ (H.symm (p (S.φ u) + p (j v))))
  have hMA : (p.comp (S.dφ u)).comp ((M.symm : Par m →L[ℝ] Par m).comp A) = A := ContinuousLinearMap.ext fun x => M.apply_symm_apply (A x)
  refine ⟨(M.symm : Par m →L[ℝ] Par m).comp A, ?_, ?_⟩
  · have e1 : (p.comp (S.dφ u)).det * ((M.symm : Par m →L[ℝ] Par m).comp A).det = A.det := by
      exact (LinearMap.det_comp (p.comp (S.dφ u) : Par m →ₗ[ℝ] Par m) ((M.symm : Par m →L[ℝ] Par m).comp A : Par m →ₗ[ℝ] Par m)).symm.trans (congrArg ContinuousLinearMap.det hMA)
    exact pos_of_mul_pos_right (e1 ▸ hdet'.2) hdu.2.le
  · calc S.dφ (H.symm (p (S.φ u) + p (j v))) = D.comp A := by rw [← h11]; exact d2'.symm
      _ = (D.comp (p.comp (S.dφ u))).comp ((M.symm : Par m →L[ℝ] Par m).comp A) := by rw [ContinuousLinearMap.comp_assoc, hMA]
      _ = _ := by rw [d2]

/-- **The positive frames are invariant too**, if the sign of the sheet is constant near `u₀`. -/
theorem exists_shift_posFrames {S : Sheet E m} {u₀ : Par m} (hd : S.dom ∈ 𝓝 u₀) (hc : ContinuousAt S.dφ u₀) (h : ∀ᶠ u in 𝓝 u₀, ∀ v, ∃ x, S.dφ u x = j v) (hs : ∀ᶠ u in 𝓝 u₀, S.sgn u = S.sgn u₀) :
    ∃ W ∈ 𝓝 (S.φ u₀), ∀ y ∈ W, ∀ v, y + j v ∈ W → (y ∈ S.carrier → y + j v ∈ S.carrier) ∧ S.posFrames y ⊆ S.posFrames (y + j v) := by
  obtain ⟨W, hW, h1⟩ := exists_shift_of_mem_range j hd hc h
  obtain ⟨W', hW', h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (S.tendsto_inv (mem_of_mem_nhds hd) hs)
  have h3 : ∀ u ∈ S.dom, S.φ u ∈ W' → S.sgn u = S.sgn u₀ := fun u hu hy => by have := h2 ⟨hy, mem_image_of_mem _ hu⟩; rwa [mem_preimage, mem_setOf_eq, S.inv_φ u hu] at this
  refine ⟨W ∩ W', inter_mem hW hW', fun y hy v hv => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨u', hu', h4, -⟩ := h1 u hu hy.1 v hv.1
    exact ⟨u', hu', h4⟩
  · rintro w ⟨u, hu, rfl, L, hL, rfl⟩
    obtain ⟨u', hu', h4, A, hA, h5⟩ := h1 u hu hy.1 v hv.1
    have hA' : A.det ≠ 0 := hA.ne'
    let B : Par m ≃L[ℝ] Par m := A.toContinuousLinearEquivOfDetNeZero hA'
    have h6 : A.comp ((B.symm : Par m →L[ℝ] Par m).comp L) = L := ContinuousLinearMap.ext fun x => B.apply_symm_apply (L x)
    refine ⟨u', hu', h4, (B.symm : Par m →L[ℝ] Par m).comp L, ?_, funext fun i => ?_⟩
    · have h7 : A.det * ((B.symm : Par m →L[ℝ] Par m).comp L).det = L.det := (LinearMap.det_comp (A : Par m →ₗ[ℝ] Par m) ((B.symm : Par m →L[ℝ] Par m).comp L : Par m →ₗ[ℝ] Par m)).symm.trans (congrArg ContinuousLinearMap.det h6)
      rw [h3 u' hu' (h4 ▸ hv.2), ← h3 u hu hy.2]
      rw [← h7, mul_left_comm] at hL
      exact pos_of_mul_pos_right hL hA.le
    · rw [h5]
      exact congrArg (S.dφ u) (DFunLike.congr_fun h6 (parBasis m i)).symm

variable [MeasurableSpace E] [BorelSpace E]

/-- **Each sheet is invariant under small translations by the vectors `j v`**, if the union of the sheets is. The derivatives of the parametrizations are continuous near `z₀`. -/
theorem exists_shift {ι : Type*} [Finite ι] {S : ι → Sheet E m} {z₀ : E} (hS : ∀ i, ∃ u₀, (S i).φ u₀ = z₀ ∧ (S i).dom ∈ 𝓝 u₀ ∧ (∀ᶠ u in 𝓝 u₀, ContinuousAt (S i).dφ u) ∧ ∀ᶠ u in 𝓝 u₀, (S i).sgn u = (S i).sgn u₀) {N : Set E} (hN : N ∈ 𝓝 z₀)
    (h : ∀ y ∈ N, y ∈ (⋃ i, (S i).carrier) → ∀ v, y + j v ∈ N → y + j v ∈ ⋃ i, (S i).carrier) : ∃ W ∈ 𝓝 z₀, ∀ i, ∀ y ∈ W, ∀ v, y + j v ∈ W → (y ∈ (S i).carrier → y + j v ∈ (S i).carrier) ∧ (S i).posFrames y ⊆ (S i).posFrames (y + j v) := by
  have key : ∀ i, ∃ W ∈ 𝓝 z₀, ∀ y ∈ W, ∀ v, y + j v ∈ W → (y ∈ (S i).carrier → y + j v ∈ (S i).carrier) ∧ (S i).posFrames y ⊆ (S i).posFrames (y + j v) := fun i => by
    obtain ⟨u₀, rfl, hd, hc, hs⟩ := hS i
    refine exists_shift_posFrames j hd hc.self_of_nhds ?_ hs
    have h1 : ∀ᶠ u in 𝓝 u₀, (S i).φ u ∈ interior N := (hasStrictFDerivAt hd hc.self_of_nhds).continuousAt (interior_mem_nhds.2 hN)
    filter_upwards [hc, eventually_mem_nhds_iff.2 hd, h1] with u h2 h3 h4 v
    refine (S i).mem_range_of_shift S h3 h2 ?_
    have h5 : ContinuousAt (fun z : Par m × ℝ => (S i).φ z.1 + z.2 • j v) (u, 0) :=
      (ContinuousAt.comp (g := (S i).φ) (f := Prod.fst) (x := (u, (0 : ℝ))) (hasStrictFDerivAt h3 h2).continuousAt continuousAt_fst).add (continuousAt_snd.smul continuousAt_const)
    have h6 : ∀ᶠ z : Par m × ℝ in 𝓝 (u, 0), z.1 ∈ (S i).dom ∧ (S i).φ z.1 ∈ interior N :=
      (show Tendsto Prod.fst (𝓝 (u, (0 : ℝ))) (𝓝 u) from continuousAt_fst).eventually (Filter.Eventually.and h3 ((hasStrictFDerivAt h3 h2).continuousAt.eventually_mem (isOpen_interior.mem_nhds h4)))
    filter_upwards [h5.eventually_mem (isOpen_interior.mem_nhds (by simpa using h4)), h6] with z h7 h8
    rw [← map_smul] at h7 ⊢
    exact h _ (interior_subset h8.2) (mem_iUnion.2 ⟨i, mem_image_of_mem _ h8.1⟩) _ (interior_subset h7)
  choose W hW h1 using key
  exact ⟨⋂ i, W i, iInter_mem.2 hW, fun i y hy v hv => h1 i y (mem_iInter.1 hy i) v (mem_iInter.1 hv i)⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- **In `V × G` the sheets are near `(q₀, g₀)` of the form `V₁ × Sᵢ⁰`**, if their union does not depend on the first coordinate. -/
theorem exists_product_nhds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace (V × G)] [BorelSpace (V × G)] {ι : Type*} [Finite ι] {S : ι → Sheet (V × G) m} {q₀ : V} {g₀ : G}
    (hS : ∀ i, ∃ u₀, (S i).φ u₀ = (q₀, g₀) ∧ (S i).dom ∈ 𝓝 u₀ ∧ (∀ᶠ u in 𝓝 u₀, ContinuousAt (S i).dφ u) ∧ ∀ᶠ u in 𝓝 u₀, (S i).sgn u = (S i).sgn u₀) {A : Set V} (hA : A ∈ 𝓝 q₀) {B : Set G} (hB : B ∈ 𝓝 g₀)
    (h : ∀ q ∈ A, ∀ q' ∈ A, ∀ g ∈ B, (q, g) ∈ (⋃ i, (S i).carrier) → (q', g) ∈ ⋃ i, (S i).carrier) :
    ∃ A' ∈ 𝓝 q₀, ∃ B' ∈ 𝓝 g₀, ∀ i, ∀ q ∈ A', ∀ q' ∈ A', ∀ g ∈ B', ((q, g) ∈ (S i).carrier ↔ (q', g) ∈ (S i).carrier) ∧ (S i).posFrames (q, g) = (S i).posFrames (q', g) := by
  obtain ⟨W, hW, h1⟩ := exists_shift (ContinuousLinearMap.inl ℝ V G) hS (prod_mem_nhds hA hB) fun y hy hyS v hv => by
    have h2 : y + ContinuousLinearMap.inl ℝ V G v = (y.1 + v, y.2) := Prod.ext rfl (add_zero _)
    rw [h2] at hv ⊢
    exact h _ hy.1 _ hv.1 _ hy.2 hyS
  obtain ⟨A', hA', B', hB', h3⟩ := mem_nhds_prod_iff.1 hW
  have key : ∀ i, ∀ q ∈ A', ∀ q' ∈ A', ∀ g ∈ B', ((q, g) ∈ (S i).carrier → (q', g) ∈ (S i).carrier) ∧ (S i).posFrames (q, g) ⊆ (S i).posFrames (q', g) := fun i q hq q' hq' g hg => by
    have h2 : (q, g) + ContinuousLinearMap.inl ℝ V G (q' - q) = (q', g) := Prod.ext (add_sub_cancel _ _) (add_zero _)
    rw [← h2]
    exact h1 i _ (h3 ⟨hq, hg⟩) _ (by rw [h2]; exact h3 ⟨hq', hg⟩)
  exact ⟨A', hA', B', hB', fun i q hq q' hq' g hg => 
    ⟨⟨(key i q hq q' hq' g hg).1, (key i q' hq' q hq g hg).1⟩, (key i q hq q' hq' g hg).2.antisymm (key i q' hq' q hq g hg).2⟩⟩

end Sheet

end SFT
