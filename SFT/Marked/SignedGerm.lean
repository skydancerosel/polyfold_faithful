import SFT.Marked.SheetIntegrable

/-!
# The local product formula when the sign is constant only outside a null set (Fish–Hofer, arXiv 1808.07147, §8)

Near a boundary solution with a bad end, or with an odd orbit which occurs twice, the orientations of the sheets of the face are at each point those of the products of the
sheets of the two floors, or their opposites, and one of the two cases holds at all points outside a null set. This is sufficient for the integrals.

* `Sheet.oppFrames`: the positive frames of the opposite orientation, also in the dimension `0`.
* **`Sheet.eventually_mem_iUnion_signed`**: if the weighted oriented tangents of the sheets `Aᵢ` through `z₀` agree at each point `y` of the `Aᵢ` near `z₀` with those of
  sheets `Bⱼ` with positive weights, up to a common sign which may depend on `y`, then the `Bⱼ` lie near `z₀` in the union of the `Aᵢ`.
* **`Sheet.exists_sum_integ_eq_of_null`**: if the sign is constant outside a set `Z` which is null in each `Aᵢ`, then the sums of the integrals near `z₀` agree up to this sign.
* **`exists_local_product_of_null`**: the local product formula `exists_local_product_of_pos` with this weaker condition.
-/

set_option autoImplicit false

noncomputable section

namespace SFT

open Polyfold Set Filter Topology MeasureTheory Module

universe u

namespace Sheet

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m : ℕ}

/-! ## 1. The opposite orientation -/

/-- The frame with the first vector replaced by its negative. -/
def flipFrame (v : Fin m → E) : Fin m → E := fun i => if i.1 = 0 then -v i else v i

theorem flipFrame_flipFrame (v : Fin m → E) : flipFrame (flipFrame v) = v := by
  funext i; unfold flipFrame; split_ifs <;> simp

/-- **The positive frames of the opposite orientation.** In the dimension `0` the empty frame changes its sign. -/
def oppFrames (T : Set (Fin m → E)) : Set (Fin m → E) := {v | if m = 0 then v ∉ T else flipFrame v ∈ T}

theorem oppFrames_oppFrames (T : Set (Fin m → E)) : oppFrames (oppFrames T) = T := by
  ext v
  by_cases h : m = 0
  · simp only [oppFrames, h, if_true, mem_setOf_eq, not_not]
  · simp only [oppFrames, h, if_false, mem_setOf_eq, flipFrame_flipFrame]

/-- The reflection at the first coordinate. -/
theorem exists_flip (hm : 0 < m) (L : Par m →L[ℝ] Par m) : ∃ L' : Par m →L[ℝ] Par m, L'.det = -L.det ∧ ∀ D : Par m →L[ℝ] E, (fun i => D (L' (parBasis m i))) = flipFrame fun i => D (L (parBasis m i)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let R : Par m →ₗ[ℝ] Par m := Matrix.toLin (parBasis m) (parBasis m) (Matrix.diagonal (Function.update 1 i₀ (-1)))
  have hR : R.det = -1 := by rw [LinearMap.det_toLin, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
  have hRe : ∀ i, R (parBasis m i) = if i.1 = 0 then -parBasis m i else parBasis m i := fun i => by
    rw [Matrix.toLin_self, Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj, zero_smul]) (by simp), Matrix.diagonal_apply_eq]
    by_cases hi : i = i₀
    · subst hi; simp [i₀]
    · rw [Function.update_of_ne hi, if_neg fun h => hi (Fin.ext h), Pi.one_apply, one_smul]
  refine ⟨L.comp (LinearMap.toContinuousLinearMap R), ?_, fun D => funext fun i => ?_⟩
  · have h1 : (L.comp (LinearMap.toContinuousLinearMap R)).det = L.det * R.det := LinearMap.det_comp _ _
    rw [h1, hR, mul_neg_one]
  · change D (L (R (parBasis m i))) = _
    rw [hRe, flipFrame]
    split_ifs <;> simp

theorem posFrames_signed_neg {S : Sheet E m} {y : E} (hy : y ∈ S.carrier) : (S.signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).posFrames y = oppFrames (S.posFrames y) := by
  obtain ⟨u, hu, rfl⟩ := hy
  ext v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hd : ∀ L : Par 0 →L[ℝ] Par 0, L.det = 1 := fun L => LinearMap.det_eq_one_of_finrank_eq_zero (by simp) _
    have h1 : ∀ S' : Sheet E 0, u ∈ S'.dom → (v ∈ S'.posFrames (S'.φ u) ↔ 0 < S'.sgn u) := fun S' hu' =>
      ⟨fun ⟨w, hw, hwu, L, hL, _⟩ => by rw [S'.injOn_φ hw hu' hwu, hd, mul_one] at hL; exact hL, fun h => ⟨u, hu', rfl, ContinuousLinearMap.id ℝ _, by rw [hd, mul_one]; exact h, Subsingleton.elim _ _⟩⟩
    have h2 := h1 (S.signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) hu
    refine h2.trans ?_
    change (0 : ℝ) < -1 * S.sgn u ↔ (if (0 : ℕ) = 0 then v ∉ S.posFrames (S.φ u) else flipFrame v ∈ S.posFrames (S.φ u))
    rw [if_pos rfl, h1 S hu]
    rcases S.sgn_eq u hu with h | h <;> rw [h] <;> norm_num
  · change _ ↔ (if m = 0 then v ∉ S.posFrames (S.φ u) else flipFrame v ∈ S.posFrames (S.φ u))
    rw [if_neg hm.ne']
    constructor
    · rintro ⟨w, hw, hwu, L, hL, rfl⟩
      obtain ⟨L', h1, h2⟩ := exists_flip (E := E) hm L
      refine ⟨w, hw, hwu, L', ?_, (h2 _).symm⟩
      have h3 : (0 : ℝ) < -1 * S.sgn w * L.det := hL
      rw [h1]; linarith
    · rintro ⟨w, hw, hwu, L, hL, hv⟩
      obtain ⟨L', h1, h2⟩ := exists_flip (E := E) hm L
      refine ⟨w, hw, hwu, L', ?_, ?_⟩
      · change (0 : ℝ) < -1 * S.sgn w * L'.det
        rw [h1]; linarith
      · rw [← flipFrame_flipFrame v, hv]; exact (h2 _).symm

section Germ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : ι → Sheet E m} {σ : ι → ℝ} {B : κ → Sheet E m} {τ : κ → ℝ} {z₀ : E}

theorem tangentWeight_signed_neg (B : κ → Sheet E m) (τ : κ → ℝ) (y : E) (T : Set (Fin m → E)) :
    tangentWeight (fun j => (B j).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) τ y T = tangentWeight B τ y (oppFrames T) := by
  classical
  unfold tangentWeight
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (y ∈ ((B j).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).carrier ∧ ((B j).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).posFrames y = T) ↔ (y ∈ (B j).carrier ∧ (B j).posFrames y = oppFrames T) := by
    refine and_congr_right fun hy => ?_
    rw [posFrames_signed_neg (S := B j) hy]
    exact ⟨fun h => by rw [← h, oppFrames_oppFrames], fun h => by rw [h, oppFrames_oppFrames]⟩
  by_cases hc : y ∈ (B j).carrier ∧ (B j).posFrames y = oppFrames T
  · exact (if_pos (h.2 hc)).trans (if_pos hc).symm
  · exact (if_neg fun h' => hc (h.1 h')).trans (if_neg hc).symm

theorem tangentWeight_signed_one (B : κ → Sheet E m) (τ : κ → ℝ) (y : E) : tangentWeight (fun j => (B j).signed (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)) τ y = tangentWeight B τ y := by
  have h : ∀ S : Sheet E m, S.signed (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) = S := fun S => by
    cases S; simp [signed]
  simp only [h]

theorem tangentWeight_sumElim (y : E) : tangentWeight (Sum.elim A B) (Sum.elim σ τ) y = tangentWeight A σ y + tangentWeight B τ y := by
  funext T
  unfold tangentWeight
  rw [Fintype.sum_sum_type]
  rfl

/-- The sum of the weighted tangents with both orientations depends only on the tangents up to a common sign. -/
theorem tangentWeight_both {y : E} (h : ∃ (ε : ℝ) (hε : ε = 1 ∨ ε = -1), tangentWeight A σ y = tangentWeight (fun j => (B j).signed hε) τ y) :
    tangentWeight (Sum.elim A fun i => (A i).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) (Sum.elim σ σ) y =
      tangentWeight (Sum.elim B fun i => (B i).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) (Sum.elim τ τ) y := by
  rw [tangentWeight_sumElim, tangentWeight_sumElim]
  funext T
  simp only [Pi.add_apply, tangentWeight_signed_neg]
  obtain ⟨ε, hε, h⟩ := h
  rcases hε with rfl | rfl
  · rw [h, tangentWeight_signed_one]
  · rw [h, tangentWeight_signed_neg, tangentWeight_signed_neg, oppFrames_oppFrames, add_comm]

/-- **Near `z₀` the sheets `Bⱼ` lie in the union of the `Aᵢ`**, if the weights `τⱼ` are positive and the weighted oriented tangents agree at `z₀` and at the points of the `Aᵢ` near `z₀`
up to a sign which may depend on the point. -/
theorem eventually_mem_iUnion_signed (hA : ∀ i, (A i).RegularAt z₀) (hB : ∀ j, (B j).RegularAt z₀) (hτ : ∀ j, 0 < τ j) (h0 : ∃ (ε : ℝ) (hε : ε = 1 ∨ ε = -1), tangentWeight A σ z₀ = tangentWeight (fun j => (B j).signed hε) τ z₀)
    (h : ∀ᶠ y in 𝓝 z₀, y ∈ ⋃ i, (A i).carrier → ∃ (ε : ℝ) (hε : ε = 1 ∨ ε = -1), tangentWeight A σ y = tangentWeight (fun j => (B j).signed hε) τ y) (j₀ : κ) :
    ∀ᶠ y in 𝓝 z₀, y ∈ (B j₀).carrier → y ∈ ⋃ i, (A i).carrier := by
  have hU : ∀ y, y ∈ (⋃ s, (Sum.elim A (fun i => (A i).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) s).carrier) → y ∈ ⋃ i, (A i).carrier := fun y hy => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hy
    cases s with
    | inl i => exact mem_iUnion.2 ⟨i, hs⟩
    | inr i => exact mem_iUnion.2 ⟨i, hs⟩
  have h1 := eventually_mem_iUnion (A := Sum.elim A fun i => (A i).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) (σ := Sum.elim σ σ) (B := Sum.elim B fun i => (B i).signed (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) (τ := Sum.elim τ τ)
    (Sum.rec hA fun i => (hA i).signed (Or.inr rfl)) (Sum.rec hB fun i => (hB i).signed (Or.inr rfl)) (Sum.rec hτ hτ) (tangentWeight_both h0) (h.mono fun y hy hyA => tangentWeight_both (hy (hU y hyA))) (.inl j₀)
  exact h1.mono fun y hy hyB => hU y (hy hyB)

variable [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] [Fintype κ] in
/-- **A null set of a sheet is null in each other sheet**, on the common part. -/
theorem IsNull.of_inter {S S' : Sheet E m} {Z : Set E} (h : S.IsNull Z) : S'.IsNull (Z ∩ S.carrier) := by
  have h1 : S'.par (Z ∩ S.carrier) = S.trans S' '' S.par (Z ∩ S.carrier ∩ S'.carrier) := by
    rw [trans_image (fun y hy => hy.1.2) fun y hy => hy.2]
    ext u; exact ⟨fun hu => ⟨hu.1, hu.2, mem_image_of_mem _ hu.1⟩, fun hu => ⟨hu.1, hu.2.1⟩⟩
  unfold IsNull
  rw [h1]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun u hu => (hasFDerivWithinAt_trans (S := S) (S' := S') (fun v hv => ⟨hv.1, hv.2.2⟩) hu).differentiableWithinAt) ?_
  exact measure_mono_null (show S.par (Z ∩ S.carrier ∩ S'.carrier) ⊆ S.par Z from fun u hu => ⟨hu.1, hu.2.1.1⟩) h

/-- **The sums of the integrals agree near `z₀`**, if the tangents agree up to a sign at all points and with the sign `ε` outside a null set `Z`. -/
theorem exists_sum_integ_eq_of_null (hA : ∀ i, (A i).RegularAt z₀) (hB : ∀ j, (B j).RegularAt z₀) (hτ : ∀ j, 0 < τ j) (h0 : ∃ (ε : ℝ) (hε : ε = 1 ∨ ε = -1), tangentWeight A σ z₀ = tangentWeight (fun j => (B j).signed hε) τ z₀)
    (h : ∀ᶠ y in 𝓝 z₀, y ∈ ⋃ i, (A i).carrier → ∃ (ε : ℝ) (hε : ε = 1 ∨ ε = -1), tangentWeight A σ y = tangentWeight (fun j => (B j).signed hε) τ y)
    {Z : Set E} (hZ : ∀ i, (A i).IsNull Z) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h1 : ∀ᶠ y in 𝓝 z₀, y ∈ ⋃ i, (A i).carrier → y ∉ Z → tangentWeight A σ y = tangentWeight (fun j => (B j).signed hε) τ y) :
    ∃ W, IsOpen W ∧ z₀ ∈ W ∧ ∀ (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E}, K ⊆ W → MeasurableSet K → (∀ i, IntegrableOn ((A i).dens η) ((A i).par K)) →
      (∀ j, IntegrableOn ((B j).dens η) ((B j).par K)) → ∑ i, σ i * (A i).integ η K = ε * ∑ j, τ j * (B j).integ η K := by
  classical
  obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.1 (h1.and (eventually_all.2 fun j => eventually_mem_iUnion_signed hA hB hτ h0 h j))
  refine ⟨W, hWo, hzW, fun η K hK hKm hi hj => ?_⟩
  have hm : ∀ S : Sheet E m, MeasurableSet (S.par W) := fun S => S.measurableSet_par hWo.measurableSet
  have hpar : ∀ S : Sheet E m, (S.cut (hm S)).par K = S.par K := fun S => ext fun u => ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, hu.1, hK hu.2⟩, hu.2⟩⟩
  have hint : ∀ S : Sheet E m, (S.cut (hm S)).integ η K = S.integ η K := fun S => by unfold integ; rw [hpar]; rfl
  have hnull : ∀ j, ((B j).cut (hm (B j))).IsNull Z := fun j => by
    refine measure_mono_null (t := ⋃ i, (B j).par (Z ∩ (A i).carrier)) (fun u hu => ?_) (measure_iUnion_null fun i => (hZ i).of_inter)
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((hW hu.1.2.2).2 j (mem_image_of_mem _ hu.1.1))
    exact mem_iUnion.2 ⟨i, hu.1.1, hu.2, hi⟩
  have h2 := sum_integ_eq (fun i => (A i).cut (hm (A i))) σ (fun j => ((B j).signed hε).cut (hm ((B j).signed hε))) τ (Z := Z) (fun i => measure_mono_null (show ((A i).cut (hm (A i))).par Z ⊆ (A i).par Z from fun u hu => ⟨hu.1.1, hu.2⟩) (hZ i)) hnull (fun y hyZ => by
    rw [tangentWeight_cut_par hm, tangentWeight_cut_par hm]
    split_ifs with hy
    · by_cases hyA : y ∈ ⋃ i, (A i).carrier
      · exact (hW hy).1 hyA hyZ
      · funext T
        unfold tangentWeight
        rw [Finset.sum_eq_zero fun i _ => if_neg fun hc => hyA (mem_iUnion.2 ⟨i, hc.1⟩), Finset.sum_eq_zero fun j _ => if_neg fun hc => hyA ((hW hy).2 j hc.1)]
    · rfl) η hKm (fun i => by rw [hpar]; exact hi i) fun j => by
      rw [hpar]
      exact IntegrableOn.congr_fun_ae ((hj j).const_mul ε) (.of_forall fun u => (dens_signed _ hε η u).symm)
  simp only [hint, integ_signed] at h2
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Germ

/-- **The comparison with products**, with a sign which is constant outside a null set. -/
theorem exists_sum_integ_eq_prod_of_null {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] {p q : ℕ}
    {A : ι → Sheet (E × E') (p + q)} {σ : ι → ℝ} {S : κ → Sheet E p} {τ : κ → ℝ} {S' : κ' → Sheet E' q} {ρ : κ' → ℝ} {z : E} {z' : E'} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hA : ∀ i, (A i).RegularAt (z, z')) (hS : ∀ j, (S j).RegularAt z) (hS' : ∀ k, (S' k).RegularAt z') (hτ : ∀ j, 0 < τ j) (hρ : ∀ k, 0 < ρ k) (hz : (z, z') ∈ ⋃ i, (A i).carrier)
    {Z : Set (E × E')} (hZ : ∀ i, (A i).IsNull Z)
    (h : ∀ y ∈ ⋃ i, (A i).carrier, ∃ (ε' : ℝ) (hε' : ε' = 1 ∨ ε' = -1), (y ∉ Z → ε' = ε) ∧ tangentWeight A σ y = tangentWeight (fun x : κ × κ' => ((S x.1).prod (S' x.2)).signed hε') (fun x => τ x.1 * ρ x.2) y) :
    ∃ W ∈ 𝓝 z, ∃ W' ∈ 𝓝 z', ∀ (α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) {K : Set E} {L : Set E'}, K ⊆ W → L ⊆ W' → MeasurableSet K → MeasurableSet L →
      (∀ i, IntegrableOn ((A i).dens (extProd rfl α β)) ((A i).par (K ×ˢ L))) → (∀ j, IntegrableOn ((S j).dens α) ((S j).par K)) → (∀ k, IntegrableOn ((S' k).dens β) ((S' k).par L)) →
        ∑ i, σ i * (A i).integ (extProd rfl α β) (K ×ˢ L) = ε * ((∑ j, τ j * (S j).integ α K) * ∑ k, ρ k * (S' k).integ β L) := by
  let 𝔅 : MeasurableSpace (E × E') := borel (E × E')
  have h𝔅 : @BorelSpace (E × E') _ 𝔅 := @BorelSpace.mk _ _ 𝔅 rfl
  obtain ⟨W, hWo, hzW, h1⟩ := @exists_sum_integ_eq_of_null (E × E') _ _ _ _ _ _ _ _ σ _ (fun x : κ × κ' => τ x.1 * ρ x.2) _ 𝔅 h𝔅 hA (fun x : κ × κ' => (hS x.1).prod (hS' x.2)) (fun x => mul_pos (hτ x.1) (hρ x.2))
    (by obtain ⟨ε', hε', -, h2⟩ := h _ hz; exact ⟨ε', hε', h2⟩) (.of_forall fun y hy => by obtain ⟨ε', hε', -, h2⟩ := h y hy; exact ⟨ε', hε', h2⟩) Z hZ ε hε
    (.of_forall fun y hy hyZ => by obtain ⟨ε', hε', h3, h2⟩ := h y hy; obtain rfl := h3 hyZ; exact h2)
  obtain ⟨V, hV, V', hV', hVW⟩ := mem_nhds_prod_iff.1 (hWo.mem_nhds hzW)
  refine ⟨V, hV, V', hV', fun α β K L hK hL hKm hLm hi hj hk => ?_⟩
  have hf : @Measurable (E × E') E 𝔅 _ Prod.fst := @Continuous.measurable _ _ _ 𝔅 h𝔅.opensMeasurable _ _ _ _ continuous_fst
  have hs : @Measurable (E × E') E' 𝔅 _ Prod.snd := @Continuous.measurable _ _ _ 𝔅 h𝔅.opensMeasurable _ _ _ _ continuous_snd
  have hKL : @MeasurableSet (E × E') 𝔅 (K ×ˢ L) := @MeasurableSet.inter _ 𝔅 _ _ (hf hKm) (hs hLm)
  rw [h1 _ ((prod_mono hK hL).trans hVW) hKL hi fun x => integrableOn_prod (hj x.1) (hk x.2), ← sum_integ_prod]

end Sheet

section Local

variable {X Y Y' : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {Q' : MPolyfold Y'} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {p q : ℕ}
  {ι κ κ' : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype κ'] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

omit [Fintype ι] [Nonempty ι] [MeasurableSpace G] [BorelSpace G] in
/-- A set which is null in the parameters of a sheet has a null image. -/
theorem IsSheetMap.isNull_image {n : ℕ} {N : ι → Set X} {c : ∀ i, P.GraphChart n (N i)} {F : X → G} {T : P.TangentSpace → G} (h : ∀ i, IsSheetMap (c i) F T) (hF : InjOn F (⋃ i, N i)) (g : X → P.OrTangent)
    {Z : Set X} (i : ι) (hZ : volume {t ∈ (c i).dom | (c i).q t ∈ Z} = 0) : ((h i).imageSheet g).IsNull (F '' (Z ∩ ⋃ i, N i)) := by
  refine measure_mono_null (fun t ht => ?_) hZ
  obtain ⟨a, ha, hat⟩ := ht.2
  have h1 : (c i).q t ∈ ⋃ i, N i := mem_iUnion.2 ⟨i, (c i).q_mem ht.1⟩
  exact ⟨ht.1, by change (c i).q t ∈ Z; rw [← hF ha.2 h1 hat]; exact ha.1⟩

set_option maxHeartbeats 800000 in
-- the statement has many families of sheets
open Classical in
/-- **The local product formula for sheets with positive weights**, if the weighted oriented tangents of the `N i` are at each point `a` those of the products with a sign `±1`, and the sign is `ε` outside a set `Z` which is null in each `N i`. -/
theorem exists_local_product_of_null {f : X → Y} {f' : X → Y'} {ψ : Y → G} {ψ' : Y' → G'} {N : ι → Set X} {c : ∀ i, P.GraphChart (p + q) (N i)} {T : P.TangentSpace → G × G'}
    (h : ∀ i, IsSheetMap (c i) (fun a => (ψ (f a), ψ' (f' a))) T) (o : ∀ i, P.SubmanifoldOrientation (N i) (p + q)) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    {M : κ → Set Y} {cM : ∀ j, Q.GraphChart p (M j)} {Tψ : Q.TangentSpace → G} (hM : ∀ j, IsSheetMap (cM j) ψ Tψ) (oM : ∀ j, Q.SubmanifoldOrientation (M j) p) {τ : κ → ℝ} (hτ : ∀ j, 0 < τ j)
    {M' : κ' → Set Y'} {cM' : ∀ k, Q'.GraphChart q (M' k)} {Tψ' : Q'.TangentSpace → G'} (hM' : ∀ k, IsSheetMap (cM' k) ψ' Tψ') (oM' : ∀ k, Q'.SubmanifoldOrientation (M' k) q) {ρ : κ' → ℝ} (hρ : ∀ k, 0 < ρ k)
    {x : X} (hx : ∀ i, x ∈ N i) (hxM : ∀ j, f x ∈ M j) (hxM' : ∀ k, f' x ∈ M' k) (hT : ∀ i, ContAlong P (N i) T x) (hTψ : ∀ j, ContAlong Q (M j) Tψ (f x)) (hTψ' : ∀ k, ContAlong Q' (M' k) Tψ' (f' x))
    (hred : ∀ i, ∀ α ∈ P.submanifoldTangent (N i) x, P.IsReducedVec x α) (hredM : ∀ j, ∀ α ∈ Q.submanifoldTangent (M j) (f x), Q.IsReducedVec (f x) α) (hredM' : ∀ k, ∀ α ∈ Q'.submanifoldTangent (M' k) (f' x), Q'.IsReducedVec (f' x) α)
    {U : Set Y} (hψ : InjOn ψ U) (hMU : ∀ j, M j ⊆ U) (hfU : ∀ i, ∀ a ∈ N i, f a ∈ U) {U' : Set Y'} (hψ' : InjOn ψ' U') (hMU' : ∀ k, M' k ⊆ U') (hfU' : ∀ i, ∀ a ∈ N i, f' a ∈ U')
    (hinj : InjOn (fun a => (ψ (f a), ψ' (f' a))) (⋃ i, N i)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {Z : Set X} (hZ : ∀ i, volume {t ∈ (c i).dom | (c i).q t ∈ Z} = 0)
    (hpt : ∀ a ∈ ⋃ i, N i, ∃ ε' : ℝ, (ε' = 1 ∨ ε' = -1) ∧ (a ∉ Z → ε' = ε) ∧ ∀ S : Set (Fin (p + q) → G × G'), (∑ i, if a ∈ N i ∧ (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' (o i).frames a = S then σ i else 0) =
      ∑ z : κ × κ', if (f a ∈ M z.1 ∧ f' a ∈ M' z.2) ∧ prodFrames ε' ((fun (v : Fin p → Q.TangentSpace) l => Tψ (v l)) '' (oM z.1).frames (f a)) ((fun (v : Fin q → Q'.TangentSpace) l => Tψ' (v l)) '' (oM' z.2).frames (f' a)) = S
        then τ z.1 * ρ z.2 else 0) :
    ∃ W ∈ 𝓝 (ψ (f x)), ∃ W' ∈ 𝓝 (ψ' (f' x)), ∀ (α : G → G [⋀^Fin p]→ₗ[ℝ] ℝ) (β : G' → G' [⋀^Fin q]→ₗ[ℝ] ℝ) {K : Set G} {L : Set G'}, K ⊆ W → L ⊆ W' → MeasurableSet K → MeasurableSet L →
      (∀ j, IntegrableOn (((hM j).imageSheet (oM j).tangent).dens α) (((hM j).imageSheet (oM j).tangent).par K)) →
      (∀ k, IntegrableOn (((hM' k).imageSheet (oM' k).tangent).dens β) (((hM' k).imageSheet (oM' k).tangent).par L)) →
        (∀ i, IntegrableOn (((h i).imageSheet (o i).tangent).dens (extProd rfl α β)) (((h i).imageSheet (o i).tangent).par (K ×ˢ L))) ∧
        ∑ i, σ i * ((h i).imageSheet (o i).tangent).integ (extProd rfl α β) (K ×ˢ L) =
          ε * ((∑ j, τ j * ((hM j).imageSheet (oM j).tangent).integ α K) * ∑ k, ρ k * ((hM' k).imageSheet (oM' k).tangent).integ β L) := by
  let F : X → G × G' := fun a => (ψ (f a), ψ' (f' a))
  have key : ∀ a ∈ ⋃ i, N i, ∃ (ε' : ℝ) (hε' : ε' = 1 ∨ ε' = -1), (a ∉ Z → ε' = ε) ∧ Sheet.tangentWeight (fun i => (h i).imageSheet (o i).tangent) σ (ψ (f a), ψ' (f' a)) =
      Sheet.tangentWeight (fun z : κ × κ' => (((hM z.1).imageSheet (oM z.1).tangent).prod ((hM' z.2).imageSheet (oM' z.2).tangent)).signed hε') (fun z => τ z.1 * ρ z.2) (ψ (f a), ψ' (f' a)) := by
    intro a ha
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 ha
    obtain ⟨ε', hε', hZa, hpt⟩ := hpt a ha
    refine ⟨ε', hε', hZa, ?_⟩
    funext S
    refine (tangentWeight_imageSheet h o σ hinj ha S).trans ((hpt S).trans ?_)
    unfold Sheet.tangentWeight
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : ψ (f a) ∈ ((hM z.1).imageSheet (oM z.1).tangent).carrier ↔ f a ∈ M z.1 := by
      rw [(hM z.1).carrier_imageSheet]
      exact ⟨fun ⟨b, hb, hba⟩ => hψ (hMU _ hb) (hfU i₀ a hi₀) hba ▸ hb, mem_image_of_mem ψ⟩
    have h2 : ψ' (f' a) ∈ ((hM' z.2).imageSheet (oM' z.2).tangent).carrier ↔ f' a ∈ M' z.2 := by
      rw [(hM' z.2).carrier_imageSheet]
      exact ⟨fun ⟨b, hb, hba⟩ => hψ' (hMU' _ hb) (hfU' i₀ a hi₀) hba ▸ hb, mem_image_of_mem ψ'⟩
    have h3 : (ψ (f a), ψ' (f' a)) ∈ ((((hM z.1).imageSheet (oM z.1).tangent).prod ((hM' z.2).imageSheet (oM' z.2).tangent)).signed hε').carrier ↔ f a ∈ M z.1 ∧ f' a ∈ M' z.2 := by
      change _ ∈ (((hM z.1).imageSheet (oM z.1).tangent).prod ((hM' z.2).imageSheet (oM' z.2).tangent)).carrier ↔ _
      rw [Sheet.carrier_prod]
      exact and_congr h1 h2
    refine if_congr (Iff.trans (and_congr_right fun hz => ?_) (and_congr_left' h3.symm)) rfl rfl
    rw [Sheet.posFrames_signed_prod _ _ hε' (h1.2 hz.1) (h2.2 hz.2), (hM z.1).posFrames_imageSheet (oM z.1) hz.1, (hM' z.2).posFrames_imageSheet (oM' z.2) hz.2]
  have hcar : ∀ y, y ∈ (⋃ i, ((h i).imageSheet (o i).tangent).carrier) ↔ ∃ a ∈ ⋃ i, N i, F a = y := fun y => by
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      rw [(h i).carrier_imageSheet] at hi
      obtain ⟨a, ha, hay⟩ := hi
      exact ⟨a, mem_iUnion.2 ⟨i, ha⟩, hay⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      exact mem_iUnion.2 ⟨i, by rw [(h i).carrier_imageSheet]; exact mem_image_of_mem _ hi⟩
  have hsg : ∀ y ∈ ⋃ i, ((h i).imageSheet (o i).tangent).carrier, ∃ (ε' : ℝ) (hε' : ε' = 1 ∨ ε' = -1), (y ∉ F '' (Z ∩ ⋃ i, N i) → ε' = ε) ∧ Sheet.tangentWeight (fun i => (h i).imageSheet (o i).tangent) σ y =
      Sheet.tangentWeight (fun z : κ × κ' => (((hM z.1).imageSheet (oM z.1).tangent).prod ((hM' z.2).imageSheet (oM' z.2).tangent)).signed hε') (fun z => τ z.1 * ρ z.2) y := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := (hcar y).1 hy
    obtain ⟨ε', hε', h1, h2⟩ := key a ha
    exact ⟨ε', hε', fun h3 => h1 fun h4 => h3 (mem_image_of_mem _ ⟨h4, ha⟩), h2⟩
  have hnull : ∀ i, ((h i).imageSheet (o i).tangent).IsNull (F '' (Z ∩ ⋃ i, N i)) := fun i => IsSheetMap.isNull_image h hinj _ i (hZ i)
  have hxF : (ψ (f x), ψ' (f' x)) ∈ ⋃ i, ((h i).imageSheet (o i).tangent).carrier := (hcar _).2 ⟨x, mem_iUnion.2 ⟨Classical.arbitrary ι, hx _⟩, rfl⟩
  have r1 : ∀ i, ((h i).imageSheet (o i).tangent).RegularAt (ψ (f x), ψ' (f' x)) := fun i => (h i).regularAt_imageSheet _ (hx i) (hred i) (hT i)
  have r2 : ∀ j, ((hM j).imageSheet (oM j).tangent).RegularAt (ψ (f x)) := fun j => (hM j).regularAt_imageSheet _ (hxM j) (hredM j) (hTψ j)
  have r3 : ∀ k, ((hM' k).imageSheet (oM' k).tangent).RegularAt (ψ' (f' x)) := fun k => (hM' k).regularAt_imageSheet _ (hxM' k) (hredM' k) (hTψ' k)
  obtain ⟨W, hW, W', hW', key'⟩ := Sheet.exists_sum_integ_eq_prod_of_null (A := fun i => (h i).imageSheet (o i).tangent) (σ := σ) (S := fun j => (hM j).imageSheet (oM j).tangent) (τ := τ) (S' := fun k => (hM' k).imageSheet (oM' k).tangent) (ρ := ρ)
    hε r1 r2 r3 hτ hρ hxF hnull hsg
  refine ⟨W, hW, W', hW', fun α β K L hK hL mK mL hj hk => ?_⟩
  have hsub : ∀ i, ((h i).imageSheet (o i).tangent).carrier ⊆ ⋃ z : κ × κ', ((hM z.1).imageSheet (oM z.1).tangent).carrier ×ˢ ((hM' z.2).imageSheet (oM' z.2).tangent).carrier := fun i => by
    rw [(h i).carrier_imageSheet]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨ε', -, -, hpt⟩ := hpt a (mem_iUnion.2 ⟨i, ha⟩)
    have h1 := hpt ((fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' (o i).frames a)
    have h2 : 0 < ∑ i', if a ∈ N i' ∧ (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' (o i').frames a = (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' (o i).frames a then σ i' else 0 :=
      Finset.sum_pos' (fun i' _ => by split_ifs; exacts [(hσ i').le, le_rfl]) ⟨i, Finset.mem_univ _, by rw [if_pos ⟨ha, rfl⟩]; exact hσ i⟩
    rw [h1] at h2
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2.ne'
    have h3 := (ite_ne_right_iff.1 hz).1.1
    refine mem_iUnion.2 ⟨z, ?_⟩
    rw [(hM z.1).carrier_imageSheet, (hM' z.2).carrier_imageSheet]
    exact ⟨mem_image_of_mem _ h3.1, mem_image_of_mem _ h3.2⟩
  have hi : ∀ i, IntegrableOn (((h i).imageSheet (o i).tangent).dens (extProd rfl α β)) (((h i).imageSheet (o i).tangent).par (K ×ˢ L)) := fun i =>
    Sheet.integrableOn_of_subset_prod _ (fun z : κ × κ' => (hM z.1).imageSheet (oM z.1).tangent) (fun z => (hM' z.2).imageSheet (oM' z.2).tangent) ((h i).measSgn_imageSheet (o i)) (fun z => (hM z.1).measSgn_imageSheet (oM z.1))
      (fun z => (hM' z.2).measSgn_imageSheet (oM' z.2)) α β mK mL (hsub i) (fun z => hj z.1) fun z => hk z.2
  exact ⟨hi, key' α β hK hL mK mL hi hj hk⟩

end Local

end SFT
