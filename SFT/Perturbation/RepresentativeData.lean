import SFT.Perturbation.RepresentativeChange
import SFT.Perturbation.InductionAssembly

/-!
# The data of the induction for another representative

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 16.3.18.

Let `R`, `R'` be two representatives of `∂̄_J̃` and `𝒟` the data of the induction (`PerturbationData R 𝒟`).

* `ChartTriv.transport`: a trivialization of the bundle of `R'` from one of the bundle of `R`, along a local isomorphism, with the same chart of buildings;
* `ebClass_isOver_of_rep`: the class of the end-blind sc⁺-multisections does not depend on the representative;
* `HasNeckRep.rep`: nor does the neck condition at a building;
* **`PerturbationData.exists_rep`**: there are data for `R'` with the same `Λ_a`, `U⁺_a`, discs and solutions. Only the open sets `U_a` become smaller;
* `isSolutionFor_union_congr`: the consistent perturbations given by the two families of data have the same functor and the same solutions.

*Why the sets `U_a` change.* In the condition (EB) each of the finitely many sets which cover `U_a` lies in one trivialization. The objects of `R'` may be a union of small pieces, so that no trivialization of `R'` is as large as one of `R`. The solutions of the class are compact, so near them finitely many trivializations of `R'` suffice.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization Polyfold.StrongBundle

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R R' : CRRep δ}

/-! ## 1. Transport of a trivialization -/

section Transport

variable {f : R'.S.A.Obj → R.S.A.Obj} {g : R.S.A.Obj → R'.S.A.Obj} {Φ : R'.S.A.W → R.S.A.W} {Ψ : R.S.A.W → R'.S.A.W} {U : Set R'.S.A.Obj} {U' : Set R.S.A.Obj}
  (h : R'.S.A.B.IsLocalIso₂ R.S.A.B f g Φ Ψ U U') (hΓ : ∀ w, R'.S.A.P w ∈ U → R.S.Γ (R.S.A.E.toEpGroupoid.π (Φ w)) = R'.S.Γ (R'.S.A.E.toEpGroupoid.π w))
  {x' : R'.S.A.Obj} {x : R.S.A.Obj} (hU : x' ∈ U) (hx : f x' = x)

include h in
theorem isOpen_transport (T : ChartTriv R x) : IsOpen (T.V ∩ U') := T.iso.base.isOpen_source.inter h.base.isOpen_target

/-- **The trivialization of the bundle of `R'`** along a local isomorphism, with the same chart. -/
def ChartTriv.transport (T : ChartTriv R x) : ChartTriv R' x' where
  i := T.i
  ψ := T.ψ ∘ f
  ψinv := g ∘ T.ψinv
  Φ := T.Φ ∘ Φ
  Φinv := Ψ ∘ T.Φinv
  V := U ∩ f ⁻¹' (T.V ∩ U')
  V' := T.V' ∩ T.ψinv ⁻¹' (T.V ∩ U')
  iso := (T.iso.restrict (isOpen_transport h T) inter_subset_left).comp (h.restrict_target (isOpen_transport h T) inter_subset_right)
  mem := ⟨hU, by rw [mem_preimage, hx]; exact ⟨T.mem, hx ▸ h.base.mapsTo hU⟩⟩
  orbit := fun w hw => (hΓ w hw.1).symm.trans (T.orbit (Φ w) (by rw [h.covers hw.1]; exact hw.2.1))

variable (T : ChartTriv R x)

theorem ChartTriv.transport_form {y : R'.S.A.Obj} (hy : y ∈ (T.transport h hΓ hU hx).V) (w : R'.S.A.P ⁻¹' {y}) (w₁ : R.S.A.P ⁻¹' {f y}) (hw : Φ w.1 = w₁.1) : (T.transport h hΓ hU hx).form y w = T.form (f y) w₁ := by
  obtain ⟨w₁, hw₁⟩ := w₁
  subst hw
  exact ((T.transport h hΓ hU hx).form_apply hy w (ChartTriv.proj_Φ hy w)).trans (T.form_apply hy.2.1 ⟨Φ w.1, hw₁⟩ (ChartTriv.proj_Φ hy.2.1 ⟨Φ w.1, hw₁⟩)).symm

include h in
/-- The value of a section which is carried along the local isomorphism. -/
theorem exists_value {O : Set R.S.A.Obj} (hO : O ⊆ U') {s : R.S.A.Obj → R.S.A.W} (hs : ∀ y ∈ O, R.S.A.P (s y) = y) {y : R'.S.A.Obj} (hyO : f y ∈ O) {w : R'.S.A.P ⁻¹' {y}} (hw : w.1 = Ψ (s (f y))) :
    ∃ w₁ : R.S.A.P ⁻¹' {f y}, w₁.1 = s (f y) ∧ Φ w.1 = w₁.1 :=
  ⟨⟨s (f y), hs _ hyO⟩, rfl, by rw [hw]; exact h.right_inv (by rw [hs _ hyO]; exact hO hyO)⟩

theorem IsNeckBlind.transport {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {O : Set R.S.A.Obj} (hOT : O ⊆ T.V) (hO : O ⊆ U') {s : R.S.A.Obj → R.S.A.W} (hs : ∀ y ∈ O, R.S.A.P (s y) = y) (hb : IsNeckBlind T d L O s) :
    IsNeckBlind (T.transport h hΓ hU hx) d L (U ∩ f ⁻¹' O) (fun y => Ψ (s (f y))) := by
  refine ⟨fun y hy w hw => ?_, fun y hy y' hy' ha w w' hw hw' => ?_⟩
  · obtain ⟨w₁, e1, e2⟩ := exists_value h hO hs hy.2 hw
    rw [T.transport_form h hΓ hU hx ⟨hy.1, hOT hy.2, hO hy.2⟩ w w₁ e2]
    exact hb.vanish _ hy.2 w₁ e1
  · obtain ⟨w₁, e1, e2⟩ := exists_value h hO hs hy.2 hw
    obtain ⟨w₂, e3, e4⟩ := exists_value h hO hs hy'.2 hw'
    rw [T.transport_form h hΓ hU hx ⟨hy.1, hOT hy.2, hO hy.2⟩ w w₁ e2, T.transport_form h hΓ hU hx ⟨hy'.1, hOT hy'.2, hO hy'.2⟩ w' w₂ e4]
    exact hb.same _ hy.2 _ hy'.2 ha w₁ w₂ e1 e3

theorem ChartTriv.IsBlind.transport {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {O : Set R.S.A.Obj} (hOT : O ⊆ T.V) (hO : O ⊆ U') {s : R.S.A.Obj → R.S.A.W} (hs : ∀ y ∈ O, R.S.A.P (s y) = y) (hb : T.IsBlind d L O s) :
    (T.transport h hΓ hU hx).IsBlind d L (U ∩ f ⁻¹' O) (fun y => Ψ (s (f y))) := by
  refine ⟨fun y hy w hw => ?_, fun y hy y' hy' ha w w' hw hw' => ?_, ?_⟩
  · obtain ⟨w₁, e1, e2⟩ := exists_value h hO hs hy.2 hw
    rw [T.transport_form h hΓ hU hx ⟨hy.1, hOT hy.2, hO hy.2⟩ w w₁ e2]
    exact hb.vanish _ hy.2 w₁ e1
  · obtain ⟨w₁, e1, e2⟩ := exists_value h hO hs hy.2 hw
    obtain ⟨w₂, e3, e4⟩ := exists_value h hO hs hy'.2 hw'
    rw [T.transport_form h hΓ hU hx ⟨hy.1, hOT hy.2, hO hy.2⟩ w w₁ e2, T.transport_form h hΓ hU hx ⟨hy'.1, hOT hy'.2, hO hy'.2⟩ w' w₂ e4]
    exact hb.same _ hy.2 _ hy'.2 ha w₁ w₂ e1 e3
  · obtain ⟨W, W1, W2, W3⟩ := hb.nodes
    refine ⟨W, W1, by subst hx; exact W2, fun y hy w hw => ?_⟩
    obtain ⟨w₁, e1, e2⟩ := exists_value h hO hs hy.2 hw
    rw [T.transport_form h hΓ hU hx ⟨hy.1, hOT hy.2, hO hy.2⟩ w w₁ e2]
    exact W3 _ hy.2 w₁ e1

include h hΓ in
/-- A local section structure is carried along the local isomorphism. -/
theorem isLocalRepOn_transport {Λ : FormSpace δ → ℚ≥0} {O : Set R.S.A.Obj} (hOo : IsOpen O) (hO : O ⊆ U') {k : ℕ} {s : Fin k → R.S.A.Obj → R.S.A.W} {σ : Fin k → ℚ≥0} (hr : IsLocalRepOn R.S.A (pullΛ R Λ) O s σ) :
    IsOpen (U ∩ f ⁻¹' O) ∧ IsLocalRepOn R'.S.A (pullΛ R' Λ) (U ∩ f ⁻¹' O) (fun j y => Ψ (s j (f y))) σ :=
  ⟨isOpen_isoSet h.toLocalIso hOo, isLocalRepOn_isoSec h.toLocalIso (fun w hw => (congrArg Λ (hΓ w hw)).symm) hOo hO hr⟩

end Transport

/-! ## 2. End-blind multisections and the neck condition -/

/-- **The class of the end-blind sc⁺-multisections does not depend on the representative.** -/
theorem ebClass_isOver_of_rep (h : (⟦R⟧ : ScSection (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions)) = ⟦R'⟧) {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hr : (ebClass R).IsOver (R.over 𝒰) (pullΛ R Λ)) : (ebClass R').IsOver (R'.over 𝒰) (pullΛ R' Λ) := by
  refine ⟨isWFunctorOn_pullΛ R' Λ _, fun x' hx' => ?_⟩
  obtain ⟨f, g, Φ, Ψ, U, U', h1, hU, h2, -, h4⟩ := SectionRep.exists_localIso_rep h.symm x'
  obtain ⟨T⟩ := ChartTriv.nonempty R (f x')
  obtain ⟨L, V, k, s, σ, a1, a2, a3, a4, a5⟩ := (ebClass_mem_iff T T.i.X.isDiscs_chart).1 (hr.2 (f x') (show R.g (f x') ∈ 𝒰 from (h4 x' hU).symm ▸ hx'))
  have hV := a1.inter h1.base.isOpen_target
  have a4' := a4.mono hV inter_subset_left
  have hs : ∀ j, ∀ y ∈ V ∩ U', R.S.A.P (s j y) = y := fun j => (a4'.2.1 j).1
  obtain ⟨b1, b2⟩ := isLocalRepOn_transport h1 h2 hV inter_subset_right a4'
  exact (ebClass_mem_iff (T.transport h1 h2 hU rfl) T.i.X.isDiscs_chart).2 ⟨L, _, k, _, σ, b1, ⟨hU, a2, h1.base.mapsTo hU⟩, fun y hy => ⟨hy.1, a3 hy.2.1, hy.2.2⟩, b2,
    fun j => ChartTriv.IsBlind.transport h1 h2 hU rfl T (inter_subset_left.trans a3) inter_subset_right (hs j) ((a5 j).mono le_rfl inter_subset_left)⟩

/-- **The neck condition at a building does not depend on the representative.** -/
theorem HasNeckRep.rep (h : (⟦R⟧ : ScSection (crBundle (buildingsData δ) holdsForSmall_true fibreTransitions)) = ⟦R'⟧) {Λ : FormSpace δ → ℚ≥0} {z : BldSpace δ} (hz : HasNeckRep R Λ z) : HasNeckRep R' Λ z := by
  obtain ⟨x, T, d, L, O, hxz, a1, a2, a3, a4, a5, k, s, σ, a6, a7⟩ := hz
  obtain ⟨f, g, Φ, Ψ, U, U', h1, hU, h2, -, h4⟩ := SectionRep.exists_localIso_rep h x
  have hU' : f x ∈ U' := h1.base.mapsTo hU
  have hgf : g (f x) = x := h1.base.left_inv x hU
  have h2' : ∀ w, R'.S.A.P w ∈ U' → R.S.Γ (R.S.A.E.toEpGroupoid.π (Ψ w)) = R'.S.Γ (R'.S.A.E.toEpGroupoid.π w) := fun w hw => by
    rw [← h2 (Ψ w) (h1.mapsTo_inv hw), h1.right_inv hw]
  have hV := a3.inter h1.base.isOpen_source
  have a6' := a6.mono hV inter_subset_left
  have hs : ∀ j, ∀ y ∈ O ∩ U, R.S.A.P (s j y) = y := fun j => (a6'.2.1 j).1
  obtain ⟨b1, b2⟩ := isLocalRepOn_transport h1.symm h2' hV inter_subset_right a6'
  exact ⟨f x, T.transport h1.symm h2' hU' hgf, d, L, _, (h4 x hU).trans hxz, (congrArg T.ψ hgf).trans a1, a2, b1, ⟨hU', by rw [mem_preimage, hgf]; exact ⟨a4, hU⟩⟩, fun y hy => ⟨hy.1, a5 hy.2.1, hy.2.2⟩, k, _, σ, b2,
    fun j => IsNeckBlind.transport h1.symm h2' hU' hgf T (inter_subset_left.trans a5) inter_subset_right (hs j) ((a7 j).mono inter_subset_left)⟩

/-! ## 3. The data -/

variable {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ}

/-- **Holomorphic buildings of the class are solutions** with `t = 0`. -/
theorem IsGood.mem_sols_zero {ρ : EndStraightening H} {a : K} (h : IsGood R ρ 𝒟 a) {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) (ha : DataKeys.Mem a α) : (buildingClass δ α, (0 : ℝ)) ∈ (𝒟 a).sols := by
  have h1 := h.hol α hα ha
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨e, he⟩ := ((ebClass R).hasRepNear (h.multi.2 x (h.sub (by rw [hx]; exact h1)))).exists_pos
  obtain ⟨β, e', h4⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π (e : R.S.A.W)))
  have h5 : buildingClass δ β = buildingClass δ α := by
    rw [← hx, ← formBase_formClass β e', h4, formBase_Γ, show R.S.A.P (e : R.S.A.W) = x from e.2]
  obtain ⟨f⟩ := buildingClass_eq.1 h5
  refine ClassData.mem_sols.2 ⟨h1, ⟨le_rfl, zero_le_one⟩, f.actCLE e', by rw [formClass_iso, h4]; exact he, ?_⟩
  rw [zero_smul]
  exact Building.cr_eq_zero_iff.2 hα

/-- **The neck condition holds at all solutions of a connected class.** -/
theorem PerturbationData.hasNeckRep (h : PerturbationData R 𝒟) (hc : ModuliCompact δ) {a : K} (ha : ¬ DataKeys.IsEmpty (δ := δ) a) (hca : DataKeys.free (δ := δ) a) {z : BldSpace δ} (hz : z ∈ Prod.fst '' (𝒟 a).sols) : HasNeckRep R (𝒟 a).Λ z := by
  obtain ⟨⟨z, t⟩, hq, rfl⟩ := hz
  have hg := h.good a ha
  have hU : z ∈ (𝒟 a).Up := hg.sub hq.1
  by_cases h0 : floors δ z = 0
  · exact hasNeckRep_of_interior hg.multi hU (hg.sub_class hU) hca h0
  · obtain ⟨p, rfl⟩ := exists_buildingClass z
    have hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a := by
      rw [← hg.sols_conn hca]; exact ⟨hq, Nat.one_le_iff_ne_zero.2 h0⟩
    have he : EarlierGood R stdRho 𝒟 a := ⟨h.empty, fun b hb _ => h.good b hb⟩
    obtain ⟨V, Λ', -, -, -, h3, h4⟩ := collarExists_of R (fun p _ V db hd hV => (nearDecompositionCont p hd hV).toId) (fun p => uniqueNearId p) (fun p => hasPieceForms p) hasStraightMembers hc 𝒟 a he p t hp
    obtain ⟨V', h5, h6, h7⟩ := collarUnique R hc 𝒟 a he p t hp _ _ (hg.collar p t hp) h3
    exact h4.congr h5 h6 h7

/-- **The data of the induction for another representative**: if `R`, `R'` are representatives of `∂̄_J̃` and `𝒟` are data for `R`, then there are data `𝒟'` for `R'` with the same `Λ_a`, `U⁺_a`, discs and solutions `𝒦̂_a`, and with open sets `U'_a ⊆ U_a`. -/
theorem PerturbationData.exists_rep (h : PerturbationData R 𝒟) (hn : 2 ≤ n) (hc : ModuliCompact δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hR' : ⟦R'⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ 𝒟' : K → ClassData δ, PerturbationData R' 𝒟' ∧ ∀ a, (𝒟' a).U ⊆ (𝒟 a).U ∧ (𝒟' a).Up = (𝒟 a).Up ∧ (𝒟' a).Λ = (𝒟 a).Λ ∧ (𝒟' a).d = (𝒟 a).d ∧ (𝒟' a).sols = (𝒟 a).sols := by
  classical
  have hRR := hR.trans hR'.symm
  -- the smaller sets
  have key : ∀ a, ∃ U₁ : Set (BldSpace δ), IsOpen U₁ ∧ Prod.fst '' (𝒟 a).sols ⊆ U₁ ∧ (¬ DataKeys.IsEmpty (δ := δ) a → DataKeys.free (δ := δ) a → ∃ (k : ℕ) (C : Fin k → EBSet R' (𝒟 a).Λ (𝒟 a).Up a), (∀ j, R'.g (C j).x ∈ Prod.fst '' (𝒟 a).sols) ∧ U₁ ⊆ ⋃ j, (C j).M) := fun a => by
    by_cases ha : ¬ DataKeys.IsEmpty (δ := δ) a ∧ DataKeys.free (δ := δ) a
    · have hg := h.good a ha.1
      obtain ⟨U₁, h1, h2, -, h4⟩ := endBlind_of_hasNeckRep (R := R') (a := a) hg.isOpen_Up hg.sub_class (hg.compact.image continuous_fst) (by rintro _ ⟨q, hq, rfl⟩; exact hg.sub hq.1) fun z hz => (h.hasNeckRep hc ha.1 ha.2 hz).rep hRR
      exact ⟨U₁, h1, h2, fun _ _ => h4⟩
    · exact ⟨univ, isOpen_univ, subset_univ _, fun h1 h2 => absurd ⟨h1, h2⟩ ha⟩
  choose U₁ u1 u2 u3 using key
  let 𝒟' : K → ClassData δ := fun a => ⟨(𝒟 a).U ∩ U₁ a, (𝒟 a).Up, (𝒟 a).Λ, (𝒟 a).d⟩
  have hs : ∀ a, (𝒟' a).sols = (𝒟 a).sols := fun a => by
    ext q
    exact ⟨fun hq => ⟨hq.1.1, hq.2⟩, fun hq => ⟨⟨hq.1, u2 a (mem_image_of_mem _ hq)⟩, hq.2⟩⟩
  have hP : prodSols 𝒟' = prodSols 𝒟 := by
    funext a
    unfold prodSols
    simp only [hs]
  refine ⟨𝒟', ⟨fun a ha => ?_, fun a ha => ?_⟩, fun a => ⟨inter_subset_left, rfl, rfl, rfl, hs a⟩⟩
  · change (⟨(𝒟 a).U ∩ U₁ a, (𝒟 a).Up, (𝒟 a).Λ, (𝒟 a).d⟩ : ClassData δ) = _
    rw [h.empty a ha]
    exact congrArg (fun U => (⟨U, _, _, _⟩ : ClassData δ)) (empty_inter _)
  · have hg := h.good a ha
    have hm := ebClass_isOver_of_rep hRR hg.multi
    exact
      { isOpen_U := hg.isOpen_U.inter (u1 a)
        isOpen_Up := hg.isOpen_Up
        sub := inter_subset_left.trans hg.sub
        sub_class := hg.sub_class
        multi := hm
        hol := fun α h1 h2 => ⟨hg.hol α h1 h2, u2 a ⟨_, hg.mem_sols_zero h1 h2, rfl⟩⟩
        height := fun α hα => hg.height α hα.1
        generalPos := fun x hx hpos => isInGeneralPositionAt_pullΛ_of_rep hRR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR').1
          ⟨isWFunctorOn_pullΛ R _ _, fun y hy => (ebClass R).hasRepNear (hg.multi.2 y (hg.sub hy))⟩ hg.generalPos hx.1 hpos
        compact := by rw [hs]; exact hg.compact
        sols_conn := fun h1 => by rw [hs, hP]; exact hg.sols_conn h1
        sols_not := fun h1 => by rw [hs, hP]; exact hg.sols_not h1
        collar := fun p t hp => hg.collar p t (hP ▸ hp)
        blind := fun h1 => by
          obtain ⟨k, C, c1, c2⟩ := u3 a ha h1
          exact ⟨k, C, fun j => by rw [hs]; exact c1 j, inter_subset_right.trans c2⟩
        disc := fun h1 => by rw [hs]; exact hg.disc h1
        coherent := fun h1 p t hp => hg.coherent h1 p t (hP ▸ hp)
        product := fun α hα h1 h2 e => hg.product α hα.1 h1 (fun p => (h2 p).1) e }

/-- **The perturbation for the new representative has the same functor and the same solutions**: for data with the same `Λ_a` and the same sets of solutions, the unions over the classes have the same functor and the same solutions. -/
theorem isSolutionFor_union_congr {𝒟 𝒟' : BClass H → ClassData δ} (hΛ : ∀ a, (𝒟' a).Λ = (𝒟 a).Λ) (hs : ∀ a, (𝒟' a).sols = (𝒟 a).sols) (h : PerturbationData R 𝒟) (h' : PerturbationData R' 𝒟') {α : Building H 3 (δ.δ 0).δ} :
    unionΛ 𝒟' = unionΛ 𝒟 ∧ (IsSolutionFor (unionU 𝒟') (unionΛ 𝒟') α ↔ IsSolutionFor (unionU 𝒟) (unionΛ 𝒟) α) := by
  refine ⟨?_, ?_⟩
  · funext w
    obtain ⟨β, e, rfl⟩ := exists_formClass w
    rw [unionΛ_formClass, unionΛ_formClass, hΛ]
  · have h1 : ∀ {R : CRRep δ} {𝒟 : BClass H → ClassData δ}, PerturbationData R 𝒟 → (IsSolutionFor (unionU 𝒟) (unionΛ 𝒟) α ↔ (buildingClass δ α, (1 : ℝ)) ∈ (𝒟 α.cls).sols) := fun {R 𝒟} h => by
      rw [ClassData.mem_sols_one, IsSolutionFor, unionΛ_formClass]
      refine and_congr_left fun _ => ⟨fun hα => ?_, fun hα => mem_iUnion.2 ⟨_, hα⟩⟩
      obtain ⟨a, ha⟩ := mem_iUnion.1 hα
      have hne : ¬ DataKeys.IsEmpty (δ := δ) a := fun h0 => by rw [h.empty a h0] at ha; exact ha
      have hg := h.good a hne
      have h3 : α.cls = a := (DataKeys.mem_memSet a α).1 (hg.sub_class (hg.sub ha))
      rwa [h3]
    rw [h1 h, h1 h', hs]

end SFT
