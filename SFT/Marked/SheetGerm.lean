import SFT.Marked.SheetImage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Two families of sheets which have the same weighted tangent spaces along one of them

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.1 and 9.5 (branched ep-subgroupoids and integrals over their sheets).

Let `Aᵢ` with weights `σᵢ` and `Bⱼ` with weights `τⱼ > 0` be finitely many sheets of dimension `m` through a point `z₀`, and suppose that the weighted
oriented tangents of the two families agree at the points `y ∈ ⋃ᵢ Aᵢ` near `z₀`. Then they agree at all points near `z₀`.

* `Sheet.RegularAt`: `z₀` is an interior point of the sheet, with continuous derivative of the parametrization.
* `Sheet.range_eq_of_posFrames_eq`: the oriented frames determine the tangent space.
* `Sheet.eventually_range_ne`: different tangent spaces at `z₀` remain different near `z₀`.
* **`Sheet.eventually_mem_iUnion`**: near `z₀` the sheets `Bⱼ` lie in `⋃ᵢ Aᵢ`. The sheets with a given tangent space `T` at `z₀` are graphs over
  `T`, and over each point of `T` the sum of the weights of the `Bⱼ` which meet `⋃ᵢ Aᵢ` is the whole weight.
* **`Sheet.exists_sum_integ_eq`**: so the sums of the integrals over the two families agree on the measurable subsets of a neighbourhood of `z₀`.
* `Sheet.signed`: a sheet with the orientation multiplied by a sign; **`Sheet.exists_sum_integ_eq_prod`**: the case that the `Bⱼ` are the products of two
  families, with a sign: `∑ᵢ σᵢ ∫_{Aᵢ ∩ (K × L)} pr₁^*α ∧ pr₂^*β = ε (∑ⱼ τⱼ ∫_{Sⱼ ∩ K} α)(∑ₖ ρₖ ∫_{S'ₖ ∩ L} β)`.
-/

open Set Filter Topology MeasureTheory Module

namespace SFT

namespace Sheet

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m : ℕ}

/-! ## 1. Regular points -/

/-- **The sheet passes through `z₀`, and `z₀` is an interior point** at which the derivative of the parametrization is continuous. -/
def RegularAt (S : Sheet E m) (z₀ : E) : Prop := ∃ u₀ ∈ S.dom, S.φ u₀ = z₀ ∧ S.dom ∈ 𝓝 u₀ ∧ ContinuousAt S.dφ u₀

theorem RegularAt.mem {S : Sheet E m} {z₀ : E} (h : S.RegularAt z₀) : z₀ ∈ S.carrier := by
  obtain ⟨u, hu, rfl, -⟩ := h; exact mem_image_of_mem _ hu

theorem injective_dφ (S : Sheet E m) {u : Par m} (hu : S.dom ∈ 𝓝 u) : Function.Injective (S.dφ u) := by
  have h0 := mem_of_mem_nhds hu
  have h1 := (S.differentiable_inv u h0).hasFDerivWithinAt.comp u (S.hasFDerivWithinAt u h0) fun v hv => mem_image_of_mem _ hv
  have h2 : HasFDerivWithinAt (S.inv ∘ S.φ) (ContinuousLinearMap.id ℝ (Par m)) S.dom u := (hasFDerivWithinAt_id u S.dom).congr (fun v hv => S.inv_φ v hv) (S.inv_φ u h0)
  have h3 := (h1.hasFDerivAt hu).unique (h2.hasFDerivAt hu)
  exact Function.LeftInverse.injective (g := fderivWithin ℝ S.inv S.carrier (S.φ u)) fun x => congrArg (fun L : Par m →L[ℝ] Par m => L x) h3

theorem hasStrictFDerivAt {S : Sheet E m} {u : Par m} (hu : S.dom ∈ 𝓝 u) (hc : ContinuousAt S.dφ u) : HasStrictFDerivAt S.φ (S.dφ u) u :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt ((eventually_mem_nhds_iff.2 hu).mono fun v hv => (S.hasFDerivWithinAt v (mem_of_mem_nhds hv)).hasFDerivAt hv) hc

/-- The parameters of the points of the sheet near `φ u` are near `u`. -/
theorem tendsto_inv (S : Sheet E m) {u : Par m} (hu : u ∈ S.dom) : Tendsto S.inv (𝓝[S.carrier] (S.φ u)) (𝓝 u) := by
  have h := (S.differentiable_inv u hu).continuousWithinAt
  rw [ContinuousWithinAt, S.inv_φ u hu] at h
  exact h

/-- **Near an interior point the sheet is a graph** over its tangent space: `p` is a linear map which is bijective on the tangent space. -/
theorem graph {S : Sheet E m} {z₀ : E} {u₀ : Par m} (hu₀ : u₀ ∈ S.dom) (h0 : S.φ u₀ = z₀) (hd : S.dom ∈ 𝓝 u₀) (hc : ContinuousAt S.dφ u₀) {p : E →L[ℝ] Par m}
    (hp : Function.Bijective (p.comp (S.dφ u₀))) :
    (∃ W ∈ 𝓝 z₀, ∀ y ∈ S.carrier ∩ W, ∀ y' ∈ S.carrier ∩ W, p y = p y' → y = y') ∧ ∀ W ∈ 𝓝 z₀, ∀ᶠ e in 𝓝 (p z₀), ∃ y ∈ S.carrier ∩ W, p y = e := by
  subst h0
  let L : Par m ≃L[ℝ] Par m := (LinearEquiv.ofBijective (p.comp (S.dφ u₀) : Par m →ₗ[ℝ] Par m) hp).toContinuousLinearEquiv
  have h1 : HasStrictFDerivAt (p ∘ S.φ) (L : Par m →L[ℝ] Par m) u₀ := p.hasStrictFDerivAt.comp u₀ (hasStrictFDerivAt hd hc)
  constructor
  · let H := h1.toOpenPartialHomeomorph
    have h2 : H.source ∈ 𝓝 u₀ := H.open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source
    obtain ⟨W, hW, h3⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (S.tendsto_inv hu₀ h2)
    refine ⟨W, hW, ?_⟩
    rintro _ ⟨⟨u, hu, rfl⟩, hy⟩ _ ⟨⟨v, hv, rfl⟩, hy'⟩ h
    have h4 : u ∈ H.source := by have := h3 ⟨hy, mem_image_of_mem _ hu⟩; rwa [mem_preimage, S.inv_φ u hu] at this
    have h5 : v ∈ H.source := by have := h3 ⟨hy', mem_image_of_mem _ hv⟩; rwa [mem_preimage, S.inv_φ v hv] at this
    exact congrArg S.φ (H.injOn h4 h5 h)
  · intro W hW
    have h2 : S.dom ∩ S.φ ⁻¹' W ∈ 𝓝 u₀ := inter_mem hd ((hasStrictFDerivAt hd hc).continuousAt hW)
    have h3 := h1.map_nhds_eq_of_equiv ▸ image_mem_map (m := p ∘ S.φ) h2
    filter_upwards [h3]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨S.φ u, ⟨mem_image_of_mem _ hu.1, hu.2⟩, rfl⟩

/-! ## 2. Tangent spaces -/

theorem span_of_frame {D : Par m →L[ℝ] E} {L : Par m →L[ℝ] Par m} (hL : L.det ≠ 0) : Submodule.span ℝ (range fun i => D (L (parBasis m i))) = LinearMap.range (D : Par m →ₗ[ℝ] E) := by
  have h1 : (range fun i => D (L (parBasis m i))) = (D.comp L : Par m →ₗ[ℝ] E) '' range (parBasis m) := by rw [← range_comp]; rfl
  rw [h1, Submodule.span_image, (parBasis m).span_eq, Submodule.map_top]
  have h2 : Function.Surjective L := (LinearEquiv.ofIsUnitDet (f := (L : Par m →ₗ[ℝ] Par m)) (v := parBasis m) (v' := parBasis m) (by
    rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hL)).surjective
  exact LinearMap.range_comp_of_range_eq_top (f := (L : Par m →ₗ[ℝ] Par m)) (D : Par m →ₗ[ℝ] E) (LinearMap.range_eq_top.2 h2)

/-- A sheet has a positive frame at each of its points, if `0 < m`. -/
theorem exists_mem_posFrames (S : Sheet E m) (hm : 0 < m) {u : Par m} (hu : u ∈ S.dom) : (S.posFrames (S.φ u)).Nonempty := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases S.sgn_eq u hu with h | h
  · exact ⟨_, u, hu, rfl, ContinuousLinearMap.id ℝ _, by rw [h]; simp [ContinuousLinearMap.det], rfl⟩
  · let i₀ : Fin m := ⟨0, hm⟩
    let L : Par m →ₗ[ℝ] Par m := Matrix.toLin (parBasis m) (parBasis m) (Matrix.diagonal (Function.update 1 i₀ (-1)))
    have hL : L.det = -1 := by rw [LinearMap.det_toLin, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
    refine ⟨_, u, hu, rfl, LinearMap.toContinuousLinearMap L, ?_, rfl⟩
    rw [h]
    change 0 < -1 * L.det
    rw [hL]; norm_num

/-- **The positive frames determine the tangent space.** -/
theorem range_eq_of_posFrames_eq {S S' : Sheet E m} {u u' : Par m} (hu : u ∈ S.dom) (hu' : u' ∈ S'.dom) (h : S.posFrames (S.φ u) = S'.posFrames (S'.φ u')) :
    LinearMap.range (S.dφ u : Par m →ₗ[ℝ] E) = LinearMap.range (S'.dφ u' : Par m →ₗ[ℝ] E) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ D : Par 0 →L[ℝ] E, LinearMap.range (D : Par 0 →ₗ[ℝ] E) = ⊥ := fun D => LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])
    rw [h0, h0]
  · have key : ∀ {S : Sheet E m} {u : Par m}, u ∈ S.dom → ∀ v ∈ S.posFrames (S.φ u), Submodule.span ℝ (range v) = LinearMap.range (S.dφ u : Par m →ₗ[ℝ] E) := by
      rintro S u hu v ⟨w, hw, hwu, L, hL, rfl⟩
      rw [S.injOn_φ hw hu hwu]
      exact span_of_frame fun h0 => by rw [h0, mul_zero] at hL; exact lt_irrefl _ hL
    obtain ⟨v, hv⟩ := S.exists_mem_posFrames hm hu
    rw [← key hu v hv, key hu' v (h ▸ hv)]

/-- **Different tangent spaces remain different.** -/
theorem eventually_range_ne {D D' : Par m → Par m →L[ℝ] E} {u₀ u₀' : Par m} (hD : ContinuousAt D u₀) (hD' : ContinuousAt D' u₀') (hi : Function.Injective (D u₀)) (hi' : Function.Injective (D' u₀'))
    (h : LinearMap.range (D u₀ : Par m →ₗ[ℝ] E) ≠ LinearMap.range (D' u₀' : Par m →ₗ[ℝ] E)) :
    ∀ᶠ q : Par m × Par m in 𝓝 (u₀, u₀'), LinearMap.range (D q.1 : Par m →ₗ[ℝ] E) ≠ LinearMap.range (D' q.2 : Par m →ₗ[ℝ] E) := by
  obtain ⟨w, hw⟩ : ∃ w, D u₀ w ∉ LinearMap.range (D' u₀' : Par m →ₗ[ℝ] E) := by
    by_contra hc
    push Not at hc
    refine h (Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨w, rfl⟩; exact hc w) ?_)
    rw [LinearMap.finrank_range_of_inj hi, LinearMap.finrank_range_of_inj hi']
  have hli : LinearIndependent ℝ (Fin.cons (D u₀ w) fun i => D' u₀' (parBasis m i) : Fin (m + 1) → E) := by
    refine LinearIndependent.finCons ((parBasis m).linearIndependent.map' (D' u₀' : Par m →ₗ[ℝ] E) (LinearMap.ker_eq_bot.2 hi')) fun hm => hw ?_
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  have hc : ContinuousAt (fun q : Par m × Par m => (Fin.cons (D q.1 w) fun i => D' q.2 (parBasis m i) : Fin (m + 1) → E)) (u₀, u₀') := by
    refine continuousAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (hD.comp (f := Prod.fst) (x := (u₀, u₀')) continuousAt_fst).clm_apply continuousAt_const
    · exact (hD'.comp (f := Prod.snd) (x := (u₀, u₀')) continuousAt_snd).clm_apply continuousAt_const
  filter_upwards [hc.eventually hli.eventually] with q hq he
  have h1 : D q.1 w ∈ LinearMap.range (D' q.2 : Par m →ₗ[ℝ] E) := he ▸ ⟨w, rfl⟩
  have h2 : D q.1 w ∈ Submodule.span ℝ (range fun i => D' q.2 (parBasis m i)) := by
    have h3 := span_of_frame (D := D' q.2) (L := ContinuousLinearMap.id ℝ (Par m)) (by simp [ContinuousLinearMap.det])
    exact (show Submodule.span ℝ (range fun i => D' q.2 (parBasis m i)) = _ from h3) ▸ h1
  exact (linearIndependent_finCons.1 hq).2 h2

/-! ## 3. The comparison near a point -/

section Germ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : ι → Sheet E m} {σ : ι → ℝ} {B : κ → Sheet E m} {τ : κ → ℝ} {z₀ : E}

open Classical in
/-- The sum of the weights of the sheets of a class `I` through `y`, if no sheet outside of the class has the same oriented tangents at `y`. -/
theorem sum_tangentWeight {y : E} (I : Finset ι) (𝒯 : Finset (Set (Fin m → E))) (h : ∀ i, y ∈ (A i).carrier → ((A i).posFrames y ∈ 𝒯 ↔ i ∈ I)) :
    ∑ T ∈ 𝒯, tangentWeight A σ y T = ∑ i ∈ I, if y ∈ (A i).carrier then σ i else 0 := by
  unfold tangentWeight
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I), Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h1 : ∀ i, ∑ T ∈ 𝒯, (if y ∈ (A i).carrier ∧ (A i).posFrames y = T then σ i else 0) = if y ∈ (A i).carrier ∧ (A i).posFrames y ∈ 𝒯 then σ i else 0 := fun i => by
    by_cases hy : y ∈ (A i).carrier
    · simp only [hy, true_and]; exact Finset.sum_ite_eq 𝒯 _ _
    · simp only [hy, false_and, if_false, Finset.sum_const_zero]
  simp only [h1]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ I)) fun i hi => if_neg fun hc => (Finset.mem_filter.1 hi).2 ((h i hc.1).1 hc.2), add_zero]
  exact Finset.sum_congr rfl fun i hi => if_congr ⟨fun hc => hc.1, fun hc => ⟨hc, (h i hc).2 hi⟩⟩ rfl rfl

/-- **Near `z₀` the sheets `Bⱼ` lie in the union of the `Aᵢ`**, if the weights `τⱼ` are positive and the weighted oriented tangents agree at `z₀` and at the points of
the `Aᵢ` near `z₀`. -/
theorem eventually_mem_iUnion (hA : ∀ i, (A i).RegularAt z₀) (hB : ∀ j, (B j).RegularAt z₀) (hτ : ∀ j, 0 < τ j) (h0 : tangentWeight A σ z₀ = tangentWeight B τ z₀)
    (h : ∀ᶠ y in 𝓝 z₀, y ∈ ⋃ i, (A i).carrier → tangentWeight A σ y = tangentWeight B τ y) (j₀ : κ) : ∀ᶠ y in 𝓝 z₀, y ∈ (B j₀).carrier → y ∈ ⋃ i, (A i).carrier := by
  classical
  let D : ι ⊕ κ → Sheet E m := Sum.elim A B
  have hD : ∀ s, (D s).RegularAt z₀ := Sum.rec hA hB
  choose w hw hwz hwd hwc using hD
  have hinj : ∀ s, Function.Injective ((D s).dφ (w s)) := fun s => (D s).injective_dφ (hwd s)
  let T₀ := LinearMap.range ((D (.inr j₀)).dφ (w (.inr j₀)) : Par m →ₗ[ℝ] E)
  let C : ι ⊕ κ → Prop := fun s => LinearMap.range ((D s).dφ (w s) : Par m →ₗ[ℝ] E) = T₀
  obtain ⟨p, hp⟩ := exists_clm_leftInverse _ (hinj (.inr j₀))
  have hpT : ∀ s, C s → Function.Bijective (p.comp ((D s).dφ (w s))) := fun s hs => by
    have h1 : Function.Injective (p.comp ((D s).dφ (w s)) : Par m →ₗ[ℝ] Par m) := (injective_iff_map_eq_zero _).2 fun x hx => by
      have h2 : (D s).dφ (w s) x ∈ T₀ := hs ▸ ⟨x, rfl⟩
      obtain ⟨x', hx'⟩ := h2
      have h3 : p ((D (.inr j₀)).dφ (w (.inr j₀)) x') = x' := congrArg (fun L : Par m →L[ℝ] Par m => L x') hp
      have h4 : x' = 0 := h3.symm.trans ((congrArg p hx').trans hx)
      refine hinj s ?_
      rw [map_zero, ← hx', h4, map_zero]
    exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩
  -- the classes have different tangents near `z₀`
  have hsep : ∀ᶠ y in 𝓝 z₀, ∀ s s', C s → ¬ C s' → y ∈ (D s).carrier → y ∈ (D s').carrier → (D s).posFrames y ≠ (D s').posFrames y := by
    refine eventually_all.2 fun s => eventually_all.2 fun s' => ?_
    by_cases hs : C s ∧ ¬ C s'
    · have h1 := eventually_range_ne (hwc s) (hwc s') (hinj s) (hinj s') fun he => hs.2 (he.symm.trans hs.1)
      have h2 : ∀ t, Tendsto (D t).inv (𝓝[(D t).carrier] z₀) (𝓝 (w t)) := fun t => by have := (D t).tendsto_inv (hw t); rwa [hwz t] at this
      have h3 := ((h2 s).mono_left (nhdsWithin_mono _ inter_subset_left)).prodMk_nhds ((h2 s').mono_left (nhdsWithin_mono _ (inter_subset_right (s := (D s).carrier))))
      filter_upwards [eventually_nhdsWithin_iff.1 (h3.eventually h1)] with y hy _ _ hys hys' he
      have h4 := hy ⟨hys, hys'⟩
      obtain ⟨a, ha, rfl⟩ := hys
      obtain ⟨b, hb, hab⟩ := hys'
      rw [(D s).inv_φ a ha, ← hab, (D s').inv_φ b hb] at h4
      exact h4 (range_eq_of_posFrames_eq ha hb (by rw [he, hab]))
    · exact .of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ hs
  let I : Finset ι := Finset.univ.filter fun i => C (.inl i)
  let K : Finset κ := Finset.univ.filter fun j => C (.inr j)
  have hcount : ∀ y, (∀ s s', C s → ¬ C s' → y ∈ (D s).carrier → y ∈ (D s').carrier → (D s).posFrames y ≠ (D s').posFrames y) → tangentWeight A σ y = tangentWeight B τ y →
      (∑ i ∈ I, if y ∈ (A i).carrier then σ i else 0) = ∑ j ∈ K, if y ∈ (B j).carrier then τ j else 0 := fun y hy he => by
    let 𝒯 : Finset (Set (Fin m → E)) := (Finset.univ.filter fun s => C s ∧ y ∈ (D s).carrier).image fun s => (D s).posFrames y
    have h1 : ∀ s, y ∈ (D s).carrier → ((D s).posFrames y ∈ 𝒯 ↔ C s) := fun s hs => by
      refine ⟨fun h2 => ?_, fun h2 => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, hs⟩)⟩
      obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 h2
      by_contra hc
      exact hy t s (Finset.mem_filter.1 ht).2.1 hc (Finset.mem_filter.1 ht).2.2 hs hts
    rw [← sum_tangentWeight (A := A) (σ := σ) I 𝒯 fun i hi => (h1 (.inl i) hi).trans (by simp [I]), ← sum_tangentWeight (A := B) (σ := τ) K 𝒯 fun j hj => (h1 (.inr j) hj).trans (by simp [K]), he]
  have hg := fun s (hs : C s) => graph (hw s) (hwz s) (hwd s) (hwc s) (hpT s hs)
  obtain ⟨W, hWz, hWi⟩ : ∃ W ∈ 𝓝 z₀, ∀ s, C s → ∀ y ∈ (D s).carrier ∩ W, ∀ y' ∈ (D s).carrier ∩ W, p y = p y' → y = y' := by
    choose! V hV hVi using fun s (hs : C s) => (hg s hs).1
    refine ⟨⋂ s, if C s then V s else univ, iInter_mem.2 fun s => ?_, fun s hs y hy y' hy' => hVi s hs y ⟨hy.1, ?_⟩ y' ⟨hy'.1, ?_⟩⟩
    · split_ifs with hs
      exacts [hV s hs, univ_mem]
    · have := mem_iInter.1 hy.2 s; rwa [if_pos hs] at this
    · have := mem_iInter.1 hy'.2 s; rwa [if_pos hs] at this
  have hG := inter_mem hWz (hsep.and h)
  have hex : ∀ᶠ e in 𝓝 (p z₀), ∀ i ∈ I, ∃ y ∈ (A i).carrier ∩ (W ∩ {y | _}), p y = e := (Finset.eventually_all I).2 fun i hi => (hg (.inl i) (Finset.mem_filter.1 hi).2).2 _ hG
  filter_upwards [hWz, p.continuous.continuousAt.eventually hex] with y₀ hy₀ hy₀e hy₀B
  choose! a ha hae using hy₀e
  let Y : Finset E := I.image a
  have hY : ∀ y ∈ Y, ∃ i ∈ I, a i = y := fun y hy => Finset.mem_image.1 hy
  have h1 : ∑ y ∈ Y, ∑ i ∈ I, (if y ∈ (A i).carrier then σ i else 0) = ∑ i ∈ I, σ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem (a i) (Finset.mem_image_of_mem a hi), if_pos (ha i hi).1]
    intro y hy hne
    refine if_neg fun hyi => hne ?_
    obtain ⟨i', hi', rfl⟩ := hY y hy
    exact hWi (.inl i) (Finset.mem_filter.1 hi).2 _ ⟨hyi, (ha i' hi').2.1⟩ _ ⟨(ha i hi).1, (ha i hi).2.1⟩ ((hae i' hi').trans (hae i hi).symm)
  have h2 : ∑ i ∈ I, σ i = ∑ j ∈ K, τ j := by
    have h3 := hcount z₀ (hsep.self_of_nhds) h0
    rwa [Finset.sum_congr rfl fun i _ => if_pos (hA i).mem, Finset.sum_congr rfl fun j _ => if_pos (hB j).mem] at h3
  have h3 : ∑ j ∈ K, (τ j - ∑ y ∈ Y, if y ∈ (B j).carrier then τ j else 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm, ← h2, ← h1, sub_eq_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := hY y hy
    exact hcount _ (ha i hi).2.2.1 ((ha i hi).2.2.2 (mem_iUnion.2 ⟨i, (ha i hi).1⟩))
  have h4 : ∀ j ∈ K, ∀ y ∈ Y, ∀ y' ∈ Y, y ∈ (B j).carrier → y' ∈ (B j).carrier → y = y' := fun j hj y hy y' hy' hyj hyj' => by
    obtain ⟨i, hi, rfl⟩ := hY y hy
    obtain ⟨i', hi', rfl⟩ := hY y' hy'
    exact hWi (.inr j) (Finset.mem_filter.1 hj).2 _ ⟨hyj, (ha i hi).2.1⟩ _ ⟨hyj', (ha i' hi').2.1⟩ ((hae i hi).trans (hae i' hi').symm)
  have h5 : ∀ j ∈ K, 0 ≤ τ j - ∑ y ∈ Y, if y ∈ (B j).carrier then τ j else 0 := fun j hj => by
    by_cases hc : ∃ y ∈ Y, y ∈ (B j).carrier
    · obtain ⟨y, hy, hyj⟩ := hc
      rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => if_neg fun hc => hne (h4 j hj _ hy' _ hy hc hyj), if_pos hyj, sub_self]
    · push Not at hc
      rw [Finset.sum_eq_zero fun y hy => if_neg (hc y hy), sub_zero]; exact (hτ j).le
  have hj₀ : j₀ ∈ K := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 h3 j₀ hj₀
  by_contra hc
  rw [Finset.sum_eq_zero, sub_zero] at h6
  · exact (hτ j₀).ne' h6
  · intro y hy
    refine if_neg fun hyB => hc ?_
    obtain ⟨i, hi, rfl⟩ := hY y hy
    have h7 := hWi (.inr j₀) rfl _ ⟨hyB, (ha i hi).2.1⟩ _ ⟨hy₀B, hy₀⟩ (hae i hi)
    exact mem_iUnion.2 ⟨i, h7 ▸ (ha i hi).1⟩

/-- So the weighted oriented tangents agree at all points near `z₀`. -/
theorem eventually_tangentWeight_eq (hA : ∀ i, (A i).RegularAt z₀) (hB : ∀ j, (B j).RegularAt z₀) (hτ : ∀ j, 0 < τ j) (h0 : tangentWeight A σ z₀ = tangentWeight B τ z₀)
    (h : ∀ᶠ y in 𝓝 z₀, y ∈ ⋃ i, (A i).carrier → tangentWeight A σ y = tangentWeight B τ y) : ∀ᶠ y in 𝓝 z₀, tangentWeight A σ y = tangentWeight B τ y := by
  classical
  filter_upwards [h, eventually_all.2 fun j => eventually_mem_iUnion hA hB hτ h0 h j] with y h1 h2
  by_cases hy : y ∈ ⋃ i, (A i).carrier
  · exact h1 hy
  · funext T
    unfold tangentWeight
    rw [Finset.sum_eq_zero fun i _ => if_neg fun hc => hy (mem_iUnion.2 ⟨i, hc.1⟩), Finset.sum_eq_zero fun j _ => if_neg fun hc => hy (h2 j hc.1)]

variable [MeasurableSpace E] [BorelSpace E]

omit [Fintype κ] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- The weighted oriented tangents of the parts of the sheets in `W`. -/
theorem tangentWeight_cut_par {W : Set E} (hm : ∀ S : Sheet E m, MeasurableSet (S.par W)) (A : ι → Sheet E m) (σ : ι → ℝ) (y : E) :
    tangentWeight (fun i => (A i).cut (hm (A i))) σ y = if y ∈ W then tangentWeight A σ y else 0 := by
  have hcar : ∀ (S : Sheet E m) y, y ∈ (S.cut (hm S)).carrier ↔ y ∈ S.carrier ∧ y ∈ W := fun S y =>
    ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu.1, rfl⟩, hu.2.2⟩, by rintro ⟨⟨u, hu, rfl⟩, hy⟩; exact ⟨u, ⟨hu, hu, hy⟩, rfl⟩⟩
  have hpos : ∀ (S : Sheet E m) y, y ∈ W → (S.cut (hm S)).posFrames y = S.posFrames y := fun S y hy =>
    ext fun v => ⟨fun ⟨u, hu, h⟩ => ⟨u, hu.1, h⟩, fun ⟨u, hu, h⟩ => ⟨u, ⟨hu, hu, by change S.φ u ∈ W; rw [h.1]; exact hy⟩, h⟩⟩
  funext T
  split_ifs with hy
  · exact Finset.sum_congr rfl fun i _ => if_congr (by rw [hcar, hpos _ _ hy]; tauto) rfl rfl
  · exact Finset.sum_eq_zero fun i _ => if_neg fun hc => hy ((hcar _ _).1 hc.1).2

/-- **The sums of the integrals agree near `z₀`.** -/
theorem exists_sum_integ_eq (hA : ∀ i, (A i).RegularAt z₀) (hB : ∀ j, (B j).RegularAt z₀) (hτ : ∀ j, 0 < τ j) (h0 : tangentWeight A σ z₀ = tangentWeight B τ z₀)
    (h : ∀ᶠ y in 𝓝 z₀, y ∈ ⋃ i, (A i).carrier → tangentWeight A σ y = tangentWeight B τ y) :
    ∃ W, IsOpen W ∧ z₀ ∈ W ∧ ∀ (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E}, K ⊆ W → MeasurableSet K → (∀ i, IntegrableOn ((A i).dens η) ((A i).par K)) →
      (∀ j, IntegrableOn ((B j).dens η) ((B j).par K)) → ∑ i, σ i * (A i).integ η K = ∑ j, τ j * (B j).integ η K := by
  classical
  obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.1 (eventually_tangentWeight_eq hA hB hτ h0 h)
  refine ⟨W, hWo, hzW, fun η K hK hKm hi hj => ?_⟩
  have hm : ∀ S : Sheet E m, MeasurableSet (S.par W) := fun S => S.measurableSet_par hWo.measurableSet
  have hpar : ∀ S : Sheet E m, (S.cut (hm S)).par K = S.par K := fun S => ext fun u => ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, hu.1, hK hu.2⟩, hu.2⟩⟩
  have hint : ∀ S : Sheet E m, (S.cut (hm S)).integ η K = S.integ η K := fun S => by unfold integ; rw [hpar]; rfl
  have h1 := sum_integ_eq (fun i => (A i).cut (hm (A i))) σ (fun j => (B j).cut (hm (B j))) τ (Z := ∅) (fun i => by simp [IsNull, par]) (fun j => by simp [IsNull, par]) (fun y _ => by
    rw [tangentWeight_cut_par hm, tangentWeight_cut_par hm]
    split_ifs with hy
    · exact hW hy
    · rfl) η hKm (fun i => by rw [hpar]; exact hi i) fun j => by rw [hpar]; exact hj j
  simpa only [hint] using h1

end Germ

/-! ## 4. Products -/

/-- The sheet with the orientation multiplied by the sign `ε`. -/
def signed (S : Sheet E m) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Sheet E m where
  __ := S
  sgn u := ε * S.sgn u
  sgn_eq u hu := by rcases hε with rfl | rfl <;> rcases S.sgn_eq u hu with h | h <;> simp [h]

theorem dens_signed (S : Sheet E m) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) (u : Par m) : (S.signed hε).dens η u = ε * S.dens η u := mul_assoc _ _ _

theorem integ_signed (S : Sheet E m) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) (K : Set E) : (S.signed hε).integ η K = ε * S.integ η K := by
  unfold integ
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u => S.dens_signed hε η u)

theorem RegularAt.signed {S : Sheet E m} {z₀ : E} (h : S.RegularAt z₀) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (S.signed hε).RegularAt z₀ := h

variable {p q : ℕ}

theorem RegularAt.prod {S : Sheet E p} {S' : Sheet E' q} {z : E} {z' : E'} (h : S.RegularAt z) (h' : S'.RegularAt z') : (S.prod S').RegularAt (z, z') := by
  obtain ⟨u, hu, rfl, hd, hc⟩ := h
  obtain ⟨u', hu', rfl, hd', hc'⟩ := h'
  have h1 : fstP p q (joinP p q (u, u')) = u := by ext i; exact Fin.append_left _ _ i
  have h2 : sndP p q (joinP p q (u, u')) = u' := by ext i; exact Fin.append_right _ _ i
  have hf : ContinuousAt (fstP p q) (joinP p q (u, u')) := (fstP p q).continuous.continuousAt
  have hs : ContinuousAt (sndP p q) (joinP p q (u, u')) := (sndP p q).continuous.continuousAt
  refine ⟨joinP p q (u, u'), ⟨by change fstP p q _ ∈ _; rwa [h1], by change sndP p q _ ∈ _; rwa [h2]⟩, Prod.ext (congrArg S.φ h1) (congrArg S'.φ h2), ?_, ?_⟩
  · exact inter_mem (hf (by rw [h1]; exact hd)) (hs (by rw [h2]; exact hd'))
  · have k1 : ContinuousAt (fun x => S.dφ (fstP p q x)) (joinP p q (u, u')) := ContinuousAt.comp (g := S.dφ) (by rw [h1]; exact hc) hf
    have k2 : ContinuousAt (fun x => S'.dφ (sndP p q x)) (joinP p q (u, u')) := ContinuousAt.comp (g := S'.dφ) (by rw [h2]; exact hc') hs
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp ((k1.clm_comp continuousAt_const).prodMk (k2.clm_comp continuousAt_const))

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The integrals over a family of sheets which has near `(z, z')` the weighted oriented tangents of a product of two families**, up to a sign `ε`. The equality of the weighted
tangents is needed at the point `(z, z')` and at the points of the `Aᵢ`. -/
theorem exists_sum_integ_eq_prod {A : ι → Sheet (E × E') (p + q)} {σ : ι → ℝ} {S : κ → Sheet E p} {τ : κ → ℝ} {S' : κ' → Sheet E' q} {ρ : κ' → ℝ} {z : E} {z' : E'} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hA : ∀ i, (A i).RegularAt (z, z')) (hS : ∀ j, (S j).RegularAt z) (hS' : ∀ k, (S' k).RegularAt z') (hτ : ∀ j, 0 < τ j) (hρ : ∀ k, 0 < ρ k)
    (h0 : tangentWeight A σ (z, z') = tangentWeight (fun x : κ × κ' => ((S x.1).prod (S' x.2)).signed hε) (fun x => τ x.1 * ρ x.2) (z, z'))
    (h : ∀ᶠ y in 𝓝 (z, z'), y ∈ ⋃ i, (A i).carrier → tangentWeight A σ y = tangentWeight (fun x : κ × κ' => ((S x.1).prod (S' x.2)).signed hε) (fun x => τ x.1 * ρ x.2) y) :
    ∃ W ∈ 𝓝 z, ∃ W' ∈ 𝓝 z', ∀ (α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) {K : Set E} {L : Set E'}, K ⊆ W → L ⊆ W' → MeasurableSet K → MeasurableSet L →
      (∀ i, IntegrableOn ((A i).dens (extProd rfl α β)) ((A i).par (K ×ˢ L))) → (∀ j, IntegrableOn ((S j).dens α) ((S j).par K)) → (∀ k, IntegrableOn ((S' k).dens β) ((S' k).par L)) →
        ∑ i, σ i * (A i).integ (extProd rfl α β) (K ×ˢ L) = ε * ((∑ j, τ j * (S j).integ α K) * ∑ k, ρ k * (S' k).integ β L) := by
  let 𝔅 : MeasurableSpace (E × E') := borel (E × E')
  have h𝔅 : @BorelSpace (E × E') _ 𝔅 := @BorelSpace.mk _ _ 𝔅 rfl
  obtain ⟨W, hWo, hzW, h1⟩ := @exists_sum_integ_eq (E × E') _ _ _ _ _ _ _ _ _ _ _ _ 𝔅 h𝔅 hA (fun x : κ × κ' => ((hS x.1).prod (hS' x.2)).signed hε) (fun x => mul_pos (hτ x.1) (hρ x.2)) h0 h
  obtain ⟨V, hV, V', hV', hVW⟩ := mem_nhds_prod_iff.1 (hWo.mem_nhds hzW)
  refine ⟨V, hV, V', hV', fun α β K L hK hL hKm hLm hi hj hk => ?_⟩
  have hf : @Measurable (E × E') E 𝔅 _ Prod.fst := @Continuous.measurable _ _ _ 𝔅 h𝔅.opensMeasurable _ _ _ _ continuous_fst
  have hs : @Measurable (E × E') E' 𝔅 _ Prod.snd := @Continuous.measurable _ _ _ 𝔅 h𝔅.opensMeasurable _ _ _ _ continuous_snd
  have hKL : @MeasurableSet (E × E') 𝔅 (K ×ˢ L) := @MeasurableSet.inter _ 𝔅 _ _ (hf hKm) (hs hLm)
  rw [h1 _ ((prod_mono hK hL).trans hVW) hKL hi fun x => ?_, ← sum_integ_prod, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun x _ => by rw [integ_signed]; ring
  · have h2 : IntegrableOn (fun u => ε * ((S x.1).prod (S' x.2)).dens (extProd rfl α β) u) (((S x.1).prod (S' x.2)).par (K ×ˢ L)) := (integrableOn_prod (hj x.1) (hk x.2)).const_mul ε
    exact h2.congr (.of_forall fun u => (dens_signed _ hε _ u).symm)

end Sheet

end SFT
