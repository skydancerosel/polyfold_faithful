import SFT.Marked.LocalSheetProduct

/-!
# Integrability over the sheets of a face

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §9.5.

* `Sheet.integrableOn_of_subset`: if a sheet is covered by finitely many sheets on which a form is integrable, then the form is integrable over the sheet.
* **`exists_local_product_of_pos`**: the local product formula `exists_local_product` for sheets `Nᵢ` with positive weights. The integrability of `f^*α ∧ f'^*β` over the `Nᵢ` follows from that of `α` and `β` over the `Mⱼ`, `M'ₖ`.
* `exists_restrict_integrable`: near a point, the densities of all forms in a given graph chart are integrable.
* `msInteg_eq_integ_chart`: the integral over a sheet, for sets in a chart of the image sheet, is the integral over the image sheet.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology MeasureTheory Module Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid

noncomputable section

universe u

namespace SFT

namespace Sheet

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m p q : ℕ}

/-- The sign of the sheet is measurable. -/
def MeasSgn (S : Sheet E m) : Prop := ∃ g : Par m → ℝ, Measurable g ∧ ∀ u ∈ S.dom, S.sgn u = g u

theorem MeasSgn.signed {S : Sheet E m} (h : S.MeasSgn) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (S.signed hε).MeasSgn := by
  obtain ⟨g, hg, h1⟩ := h
  exact ⟨fun u => ε * g u, hg.const_mul ε, fun u hu => congrArg (ε * ·) (h1 u hu)⟩

theorem MeasSgn.prod {S : Sheet E p} {S' : Sheet E' q} (h : S.MeasSgn) (h' : S'.MeasSgn) : (S.prod S').MeasSgn := by
  obtain ⟨g, hg, h1⟩ := h
  obtain ⟨g', hg', h1'⟩ := h'
  exact ⟨fun u => g (fstP p q u) * g' (sndP p q u), (hg.comp (fstP p q).continuous.measurable).mul (hg'.comp (sndP p q).continuous.measurable), fun u hu => congrArg₂ (· * ·) (h1 _ hu.1) (h1' _ hu.2)⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem aemeasurable_rel (S S' : Sheet E m) (h : S'.MeasSgn) : AEMeasurable (S.rel S') (volume.restrict (S.par S'.carrier)) := by
  obtain ⟨g, hg, h1⟩ := h
  have hs := S.measurableSet_par S'.measurableSet_carrier
  have h2 : AEMeasurable (S.dtrans S') (volume.restrict (S.par S'.carrier)) := aemeasurable_fderivWithin volume hs fun u hu => hasFDerivWithinAt_trans subset_rfl hu
  have h3 : AEMeasurable (S.trans S') (volume.restrict (S.par S'.carrier)) := ContinuousOn.aemeasurable (fun u hu => (hasFDerivWithinAt_trans subset_rfl hu).continuousWithinAt) hs
  have h4 : AEMeasurable (fun u => g (S.trans S' u) * ((SignType.sign (S.dtrans S' u).det : SignType) : ℝ)) (volume.restrict (S.par S'.carrier)) := by
    have h5 : Measurable fun r : ℝ => ((SignType.sign r : SignType) : ℝ) := by
      have h6 : (fun r : ℝ => ((SignType.sign r : SignType) : ℝ)) = fun r => if 0 < r then 1 else if r < 0 then -1 else 0 := by
        funext r
        rw [sign_apply]; split_ifs <;> simp
      rw [h6]
      exact Measurable.ite measurableSet_Ioi measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    exact (hg.comp_aemeasurable h3).mul (h5.comp_aemeasurable (ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable h2))
  refine h4.congr ?_
  filter_upwards [ae_restrict_mem hs] with u hu
  rw [rel, h1 _ (trans_mem hu.2).1]

/-- **The integrability passes to a sheet which is covered by other sheets.** -/
theorem integrableOn_of_subset {κ : Type*} [Finite κ] (S : Sheet E m) (B : κ → Sheet E m) (hS : S.MeasSgn) (hB : ∀ j, (B j).MeasSgn) (η : E → E [⋀^Fin m]→ₗ[ℝ] ℝ) {K : Set E} (hK : MeasurableSet K)
    (h : S.carrier ⊆ ⋃ j, (B j).carrier) (hj : ∀ j, IntegrableOn ((B j).dens η) ((B j).par K)) : IntegrableOn (S.dens η) (S.par K) := by
  obtain ⟨g, hg, h1⟩ := hS
  have key : ∀ j, IntegrableOn (S.dens η) (S.par (K ∩ S.carrier ∩ (B j).carrier)) := fun j => by
    have mB : MeasurableSet (K ∩ S.carrier ∩ (B j).carrier) := (hK.inter S.measurableSet_carrier).inter (B j).measurableSet_carrier
    have hs : S.par (K ∩ S.carrier ∩ (B j).carrier) ⊆ S.par (B j).carrier := fun u hu => ⟨hu.1, hu.2.2⟩
    have h2 := integrableOn_rel (S := S) (S' := B j) η mB (fun y hy => hy.1.2) (fun y hy => hy.2) ((hj j).mono_set fun u hu => ⟨hu.1, hu.2.1.1⟩)
    have h3 : AEStronglyMeasurable (fun u => g u * S.rel (B j) u) (volume.restrict (S.par (K ∩ S.carrier ∩ (B j).carrier))) :=
      (hg.aemeasurable.mul ((aemeasurable_rel S (B j) (hB j)).mono_measure (Measure.restrict_mono hs le_rfl))).aestronglyMeasurable
    refine (Integrable.bdd_mul (c := 1) h2 h3 ?_).congr ?_
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (ae_dtrans S (B j)), ae_restrict_mem (S.measurableSet_par mB)] with u h4 hu
      rw [← h1 u hu.1]
      rcases S.sgn_eq u hu.1 with h5 | h5 <;> rcases rel_eq (S := S) (S' := B j) hu.2.2 h4.2 with h6 | h6 <;> rw [h5, h6] <;> norm_num
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (ae_dtrans S (B j)), ae_restrict_mem (S.measurableSet_par mB)] with u h4 hu
      rw [← h1 u hu.1]
      unfold dens
      rcases rel_eq (S := S) (S' := B j) hu.2.2 h4.2 with h6 | h6 <;> rw [h6] <;> ring
  refine ((integrableOn_finite_iUnion (t := fun j => S.par (K ∩ S.carrier ∩ (B j).carrier))).2 key).mono_set fun u hu => ?_
  obtain ⟨j, hj'⟩ := mem_iUnion.1 (h (mem_image_of_mem _ hu.1))
  exact mem_iUnion.2 ⟨j, hu.1, ⟨hu.2, mem_image_of_mem _ hu.1⟩, hj'⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The same for a sheet in a product which is covered by products of sheets. -/
theorem integrableOn_of_subset_prod [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] {κ : Type*} [Finite κ] (S : Sheet (E × E') (p + q)) (B : κ → Sheet E p) (B' : κ → Sheet E' q) (hS : S.MeasSgn) (hB : ∀ j, (B j).MeasSgn) (hB' : ∀ j, (B' j).MeasSgn)
    (α : E → E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E' → E' [⋀^Fin q]→ₗ[ℝ] ℝ) {K : Set E} {L : Set E'} (mK : MeasurableSet K) (mL : MeasurableSet L) (h : S.carrier ⊆ ⋃ j, (B j).carrier ×ˢ (B' j).carrier)
    (hj : ∀ j, IntegrableOn ((B j).dens α) ((B j).par K)) (hk : ∀ j, IntegrableOn ((B' j).dens β) ((B' j).par L)) : IntegrableOn (S.dens (extProd rfl α β)) (S.par (K ×ˢ L)) := by
  let 𝔅 : MeasurableSpace (E × E') := borel (E × E')
  have h𝔅 : @BorelSpace (E × E') _ 𝔅 := @BorelSpace.mk _ _ 𝔅 rfl
  have hf : @Measurable (E × E') E 𝔅 _ Prod.fst := @Continuous.measurable _ _ _ 𝔅 h𝔅.opensMeasurable _ _ _ _ continuous_fst
  have hs : @Measurable (E × E') E' 𝔅 _ Prod.snd := @Continuous.measurable _ _ _ 𝔅 h𝔅.opensMeasurable _ _ _ _ continuous_snd
  have hKL : @MeasurableSet (E × E') 𝔅 (K ×ˢ L) := @MeasurableSet.inter _ 𝔅 _ _ (hf mK) (hs mL)
  exact @integrableOn_of_subset (E × E') _ _ _ 𝔅 h𝔅 κ _ S (fun j => (B j).prod (B' j)) hS (fun j => (hB j).prod (hB' j)) (extProd rfl α β) _ hKL (by simpa only [carrier_prod] using h) fun j => integrableOn_prod (hj j) (hk j)

end Sheet

section Image

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {N : Set X} {F : X → G} {T : P.TangentSpace → G}

theorem IsSheetMap.measSgn_imageSheet {c : P.GraphChart n N} (h : IsSheetMap c F T) (o : P.SubmanifoldOrientation N n) : (h.imageSheet o.tangent).MeasSgn := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, measurable_of_finite _, fun _ _ => rfl⟩
  obtain ⟨W, hW, hWe⟩ := c.exists_isOpen_isPos h.dim.1 hn o
  have hTm : MeasurableSet (c.coord '' (W ∩ N)) := c.measurableSet_coord_image_borel (MeasurableSpace.measurableSet_generateFrom hW)
  refine ⟨fun u => if u ∈ c.coord '' (W ∩ N) then 1 else -1, Measurable.ite hTm measurable_const measurable_const, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  change c.frameSgn o.tangent (c.q (c.coord a)) = _
  rw [c.q_coord' ha, c.frameSgn_tangent]
  refine if_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ rfl rfl
  · exact mem_image_of_mem _ ⟨(hWe.subset ⟨ha, h1⟩).2, ha⟩
  · obtain ⟨b, hb, hba⟩ := h1
    have h2 : b = a := by rw [← c.q_coord' hb.2, hba, c.q_coord' ha]
    exact (hWe.superset ⟨ha, h2 ▸ hb.1⟩).2

end Image

section Local

variable {X Y Y' : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {Q' : MPolyfold Y'} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {p q : ℕ}
  {ι κ κ' : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype κ'] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

open Classical in
theorem carrier_subset_prod {f : X → Y} {f' : X → Y'} {ψ : Y → G} {ψ' : Y' → G'} {N : ι → Set X} {c : ∀ i, P.GraphChart (p + q) (N i)} {T : P.TangentSpace → G × G'}
    (h : ∀ i, IsSheetMap (c i) (fun a => (ψ (f a), ψ' (f' a))) T) {o : ι → X → OrTangent P} {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    {M : κ → Set Y} {cM : ∀ j, Q.GraphChart p (M j)} {Tψ : Q.TangentSpace → G} (hM : ∀ j, IsSheetMap (cM j) ψ Tψ) {oM : κ → Y → OrTangent Q}
    {M' : κ' → Set Y'} {cM' : ∀ k, Q'.GraphChart q (M' k)} {Tψ' : Q'.TangentSpace → G'} (hM' : ∀ k, IsSheetMap (cM' k) ψ' Tψ') {oM' : κ' → Y' → OrTangent Q'}
    {A : Type*} {F : ι → X → A} {B : κ × κ' → X → A} {w : κ × κ' → ℝ}
    (hpt : ∀ a ∈ ⋃ i, N i, ∀ S : A, (∑ i, if a ∈ N i ∧ F i a = S then σ i else 0) = ∑ z : κ × κ', if (f a ∈ M z.1 ∧ f' a ∈ M' z.2) ∧ B z a = S then w z else 0) (i : ι) :
    ((h i).imageSheet (o i)).carrier ⊆ ⋃ z : κ × κ', ((hM z.1).imageSheet (oM z.1)).carrier ×ˢ ((hM' z.2).imageSheet (oM' z.2)).carrier := by
  rw [(h i).carrier_imageSheet]
  rintro _ ⟨a, ha, rfl⟩
  have h1 := hpt a (mem_iUnion.2 ⟨i, ha⟩) (F i a)
  have h2 : 0 < ∑ i', if a ∈ N i' ∧ F i' a = F i a then σ i' else 0 :=
    Finset.sum_pos' (fun i' _ => by split_ifs; exacts [(hσ i').le, le_rfl]) ⟨i, Finset.mem_univ _, by rw [if_pos ⟨ha, rfl⟩]; exact hσ i⟩
  rw [h1] at h2
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2.ne'
  have h3 := (ite_ne_right_iff.1 hz).1.1
  refine mem_iUnion.2 ⟨z, ?_⟩
  rw [(hM z.1).carrier_imageSheet, (hM' z.2).carrier_imageSheet]
  exact ⟨mem_image_of_mem _ h3.1, mem_image_of_mem _ h3.2⟩

open Classical in
/-- **The local product formula for sheets with positive weights** (`exists_local_product`). The integrability over the sheets `N i` is a consequence. -/
theorem exists_local_product_of_pos {f : X → Y} {f' : X → Y'} {ψ : Y → G} {ψ' : Y' → G'} {N : ι → Set X} {c : ∀ i, P.GraphChart (p + q) (N i)} {T : P.TangentSpace → G × G'}
    (h : ∀ i, IsSheetMap (c i) (fun a => (ψ (f a), ψ' (f' a))) T) (o : ∀ i, P.SubmanifoldOrientation (N i) (p + q)) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    {M : κ → Set Y} {cM : ∀ j, Q.GraphChart p (M j)} {Tψ : Q.TangentSpace → G} (hM : ∀ j, IsSheetMap (cM j) ψ Tψ) (oM : ∀ j, Q.SubmanifoldOrientation (M j) p) {τ : κ → ℝ} (hτ : ∀ j, 0 < τ j)
    {M' : κ' → Set Y'} {cM' : ∀ k, Q'.GraphChart q (M' k)} {Tψ' : Q'.TangentSpace → G'} (hM' : ∀ k, IsSheetMap (cM' k) ψ' Tψ') (oM' : ∀ k, Q'.SubmanifoldOrientation (M' k) q) {ρ : κ' → ℝ} (hρ : ∀ k, 0 < ρ k)
    {x : X} (hx : ∀ i, x ∈ N i) (hxM : ∀ j, f x ∈ M j) (hxM' : ∀ k, f' x ∈ M' k) (hT : ∀ i, ContAlong P (N i) T x) (hTψ : ∀ j, ContAlong Q (M j) Tψ (f x)) (hTψ' : ∀ k, ContAlong Q' (M' k) Tψ' (f' x))
    (hred : ∀ i, ∀ α ∈ P.submanifoldTangent (N i) x, P.IsReducedVec x α) (hredM : ∀ j, ∀ α ∈ Q.submanifoldTangent (M j) (f x), Q.IsReducedVec (f x) α) (hredM' : ∀ k, ∀ α ∈ Q'.submanifoldTangent (M' k) (f' x), Q'.IsReducedVec (f' x) α)
    {U : Set Y} (hψ : InjOn ψ U) (hMU : ∀ j, M j ⊆ U) (hfU : ∀ i, ∀ a ∈ N i, f a ∈ U) {U' : Set Y'} (hψ' : InjOn ψ' U') (hMU' : ∀ k, M' k ⊆ U') (hfU' : ∀ i, ∀ a ∈ N i, f' a ∈ U')
    (hinj : InjOn (fun a => (ψ (f a), ψ' (f' a))) (⋃ i, N i)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hpt : ∀ a ∈ ⋃ i, N i, ∀ S : Set (Fin (p + q) → G × G'), (∑ i, if a ∈ N i ∧ (fun (v : Fin (p + q) → P.TangentSpace) l => T (v l)) '' (o i).frames a = S then σ i else 0) =
      ∑ z : κ × κ', if (f a ∈ M z.1 ∧ f' a ∈ M' z.2) ∧ prodFrames ε ((fun (v : Fin p → Q.TangentSpace) l => Tψ (v l)) '' (oM z.1).frames (f a)) ((fun (v : Fin q → Q'.TangentSpace) l => Tψ' (v l)) '' (oM' z.2).frames (f' a)) = S
        then τ z.1 * ρ z.2 else 0) :
    ∃ W ∈ 𝓝 (ψ (f x)), ∃ W' ∈ 𝓝 (ψ' (f' x)), ∀ (α : G → G [⋀^Fin p]→ₗ[ℝ] ℝ) (β : G' → G' [⋀^Fin q]→ₗ[ℝ] ℝ) {K : Set G} {L : Set G'}, K ⊆ W → L ⊆ W' → MeasurableSet K → MeasurableSet L →
      (∀ j, IntegrableOn (((hM j).imageSheet (oM j).tangent).dens α) (((hM j).imageSheet (oM j).tangent).par K)) →
      (∀ k, IntegrableOn (((hM' k).imageSheet (oM' k).tangent).dens β) (((hM' k).imageSheet (oM' k).tangent).par L)) →
        (∀ i, IntegrableOn (((h i).imageSheet (o i).tangent).dens (extProd rfl α β)) (((h i).imageSheet (o i).tangent).par (K ×ˢ L))) ∧
        ∑ i, σ i * ((h i).imageSheet (o i).tangent).integ (extProd rfl α β) (K ×ˢ L) =
          ε * ((∑ j, τ j * ((hM j).imageSheet (oM j).tangent).integ α K) * ∑ k, ρ k * ((hM' k).imageSheet (oM' k).tangent).integ β L) := by
  obtain ⟨W, hW, W', hW', key⟩ := exists_local_product h o σ hM oM hτ hM' oM' hρ hx hxM hxM' hT hTψ hTψ' hred hredM hredM' hψ hMU hfU hψ' hMU' hfU' hinj hε hpt
  refine ⟨W, hW, W', hW', fun α β K L hK hL mK mL hj hk => ?_⟩
  have hi : ∀ i, IntegrableOn (((h i).imageSheet (o i).tangent).dens (extProd rfl α β)) (((h i).imageSheet (o i).tangent).par (K ×ˢ L)) := fun i =>
    Sheet.integrableOn_of_subset_prod _ (fun z : κ × κ' => (hM z.1).imageSheet (oM z.1).tangent) (fun z => (hM' z.2).imageSheet (oM' z.2).tangent) ((h i).measSgn_imageSheet (o i)) (fun z => (hM z.1).measSgn_imageSheet (oM z.1))
      (fun z => (hM' z.2).measSgn_imageSheet (oM' z.2)) α β mK mL (carrier_subset_prod (o := fun i => (o i).tangent) (oM := fun j => (oM j).tangent) (oM' := fun k => (oM' k).tangent) h hσ hM hM' hpt i) (fun z => hj z.1) fun z => hk z.2
  exact ⟨hi, key α β hK hL mK mL hi hj hk⟩

end Local

/-! ## The integrals in the charts of the sheets -/

section Charts

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (W : X.FormEval n Ω) {N : Set Obj}

/-- **Near a point the densities of all forms in a given graph chart are integrable.** -/
theorem exists_restrict_integrable (hN : X.PObj.IsSubmanifoldOfDim N n) (c : X.PObj.GraphChart n N) {x : Obj} (hx : x ∈ N) :
    ∃ (V : Set Obj) (hV : IsOpen V), x ∈ V ∧ ∀ ω, IntegrableOn (fun u => W.ev ω ((c.restrict hV).tvec ((c.restrict hV).q u))) (c.restrict hV).dom volume := by
  obtain ⟨V, hV, hxV, K, hK, hNV, hKN⟩ := MPolyfold.exists_compact_nhds_submanifold hN hx
  refine ⟨V, hV, hxV, fun ω => ?_⟩
  have hcont := W.continuousOn_ev_tvec hN.1 c ω
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKN)
  have hfin : volume (c.restrict hV).dom ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (image_mono hNV : c.coord '' (N ∩ V) ⊆ c.coord '' K)) (hK.image_of_continuousOn (c.continuousOn_coord.mono hKN)).measure_lt_top).ne
  have hq : ∀ u ∈ (c.restrict hV).dom, c.q u ∈ N ∩ V := fun u hu => (c.restrict hV).q_mem hu
  have hco : ContinuousOn (fun u => W.ev ω (c.tvec (c.q u))) (c.restrict hV).dom := hcont.comp (c.restrict hV).continuousOn_q fun u hu => (hq u hu).1
  have : IsFiniteMeasure (volume.restrict (c.restrict hV).dom) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfin⟩
  exact Integrable.of_bound (hco.aestronglyMeasurable (c.restrict hV).measurableSet_dom') C ((ae_restrict_iff' (c.restrict hV).measurableSet_dom').2 (.of_forall fun u hu => hC _ (hNV (hq u hu))))

variable {W} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : Obj → G} {T : X.PObj.TangentSpace → G}

/-- **The integral over a sheet, for a set in the domain of an image sheet**, is the integral over the image sheet. -/
theorem msInteg_eq_integ_chart (hn : 0 < n) (hN : N ∈ W.msheets) (o : X.PObj.SubmanifoldOrientation N n) {V : Set Obj} (hV : IsOpen V) {c : X.PObj.GraphChart n (N ∩ V)} (h : IsSheetMap c F T)
    (hNV : N ∩ V ∈ W.sheets) {ω : Ω} {η : G → G [⋀^Fin n]→ₗ[ℝ] ℝ} (hη : ∀ a ∈ N ∩ V, W.ev ω (c.tvec a) = η (F a) fun i => T (c.tvec a i))
    {A : Set Obj} (hA : A ⊆ N ∩ V) (hAm : W.sheetNull.IsMeasIn N A) : W.msInteg ω N o.tangent A = (h.imageSheet (o.restrict hV).tangent).integ η (F '' A) := by
  have hAN : A ⊆ N ∩ (N ∩ V) := fun z hz => ⟨(hA hz).1, hA hz⟩
  have hAm' := FormEval.isMeasIn_transfer hN.1.1.measurableSet_borel hAN hAm
  have h1 := (W.msheetIntegration hn).integ_congr ω N hN (N ∩ V) (FormEval.sheets_subset_msheets hNV) o (o.restrict hV) A hAN hAm fun z hz =>
    (MPolyfold.SubmanifoldOrientation.restrict_tangent o hV (hA hz).2).symm
  have he : A ∩ (N ∩ V) = A := inter_eq_left.2 hA
  have h2 : NullMeasurableSet ((FormEval.chart hNV).coord '' A) volume := he ▸ FormEval.nullMeasurableSet_coord_image (FormEval.chart hNV) hAm'
  refine h1.trans ((FormEval.msInteg_eq_integ hn hNV _ ω hAm').trans ((FormEval.integ_eq hNV _ ω A).trans ?_))
  rw [W.chartInteg_congr hNV.1 hNV.1 (FormEval.chart hNV) c (o.restrict hV) (o.restrict hV) ω (fun z hz => ⟨hA hz, hA hz⟩) h2 fun _ _ => rfl,
    chartInteg_eq_integ h _ hη, he]

/-- The density of the image sheet is integrable. -/
theorem integrableOn_dens_imageSheet {V : Set Obj} {c : X.PObj.GraphChart n (N ∩ V)} (h : IsSheetMap c F T) (o : X.PObj.SubmanifoldOrientation (N ∩ V) n) (hn : 0 < n)
    (hi : ∀ ω, IntegrableOn (fun u => W.ev ω (c.tvec (c.q u))) c.dom volume) {ω : Ω} {η : G → G [⋀^Fin n]→ₗ[ℝ] ℝ} (hη : ∀ a ∈ N ∩ V, W.ev ω (c.tvec a) = η (F a) fun i => T (c.tvec a i))
    (K : Set G) : IntegrableOn ((h.imageSheet o.tangent).dens η) ((h.imageSheet o.tangent).par K) := by
  refine IntegrableOn.mono_set (t := c.dom) ?_ fun u hu => hu.1
  refine (W.integrableOn_density hn h.dim.1 c o ω (hi ω)).congr_fun (fun u hu => ?_) c.measurableSet_dom'
  obtain ⟨a, ha, rfl⟩ := hu
  change c.frameSgn o.tangent (c.q (c.coord a)) * W.ev ω (c.tvec (c.q (c.coord a))) = c.frameSgn o.tangent (c.q (c.coord a)) * η ((h.imageSheet o.tangent).φ (c.coord a)) ((h.imageSheet o.tangent).frame (c.coord a))
  rw [h.frame_imageSheet _ ha, h.φ_imageSheet _ ha, c.q_coord' ha, hη a ha]

end Charts

end SFT
