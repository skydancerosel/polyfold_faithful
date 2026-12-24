import SFT.Filler.GluedPullback
import SFT.Filler.RetractTransport
import SFT.Orbit.OrbitManifoldTheorem

/-!
# Maps into a neighbourhood of a periodic orbit, in coordinates

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28, 3.7.1.

`γ` is a periodic orbit in `Q`, `Φ : U → ℝⁿ` an `OrbitChart` with an inverse (a tube), `φ : Q → ℝᴺ` a proper embedding.

* **`TubeData c φ`**: an open set `O`, `γ(S¹) ⊆ O ⊆ U`, and smooth maps `f : ℝᴺ → ℝⁿ`, `g : ℝⁿ → ℝᴺ` with `f ∘ φ = Φ`, `g ∘ Φ = φ` on `O`.
  **`exists_tubeData`**: it exists, with `K ⊆ O` for any given compact `K ⊆ U`.
* `valQ O ⊆ Y_D(ℝ × Q, γ̄)`: the elements all of whose values lie in `ℝ × O`; `isOpen_valQ`; **`exists_compact_valQ`**: such an element has values in `ℝ × K` for a compact `K ⊆ O`.
* **`TubeData.push : Y_D(ℝ × Q, γ̄) → Y_D(ℝ × ℝⁿ, Φ_*γ̄)`**, `y ↦ (Id × f∘φ) ∘ y`: sc-smooth on `Y_D(ℝ × Q)`, and on `valQ O` it is `y ↦ (Id × Φ) ∘ y`.
* **`TubeData.isScDiffeoOn_push`**: it is an sc-diffeomorphism from the open set `valQ O` onto the open set of the elements with values in `ℝ × Φ(O)`.

`valQ O` is a neighbourhood of the broken curves with values in `ℝ × O`.  A disk pair is a neighbourhood of a pair of punctures, and this is a condition on the size of its disks: for a whole
curve one restricts to smaller disks (`SFT.Building.EndLocalization`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n N : ℕ}

/-! ## 1. The data -/

section Data

variable {γ : S1 → Q}

/-- `Φ` with values in the Euclidean space `ℝⁿ`. -/
def phiRN (c : OrbitChart E γ (Fin n)) (q : Q) : RN n := toRN n (c.Φ q)

/-- **Extensions of the change between `Φ` and `φ`** on a neighbourhood `O` of the orbit. -/
structure TubeData (c : OrbitChart E γ (Fin n)) (φ : Q → RN N) where
  /-- The neighbourhood of the orbit. -/
  O : Set Q
  isOpen : IsOpen O
  mem : ∀ t, γ t ∈ O
  subset : O ⊆ c.U
  injOn : InjOn c.Φ O
  isOpen_image : IsOpen (phiRN c '' O)
  /-- The map `ℝᴺ → ℝⁿ`. -/
  f : RN N → RN n
  smooth_f : ContDiff ℝ ∞ f
  f_eq : ∀ q ∈ O, f (φ q) = phiRN c q
  /-- The map `ℝⁿ → ℝᴺ`. -/
  g : RN n → RN N
  smooth_g : ContDiff ℝ ∞ g
  g_eq : ∀ q ∈ O, g (phiRN c q) = φ q

/-- **`(U, Φ)` is a tube**: `Φ` is a diffeomorphism from `U` onto an open subset of `ℝⁿ`; see `exists_injective_orbitChart`. -/
def IsTube (c : OrbitChart E γ (Fin n)) : Prop :=
  ∃ e : OpenPartialHomeomorph Q (Fin n → ℝ), e.source = c.U ∧ ⇑e = c.Φ ∧ ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target

/-- **The data exist**, for an `OrbitChart` with a smooth inverse as in `exists_injective_orbitChart`; `O` contains any given compact subset of `U`. -/
theorem exists_tubeData (hγ : Continuous γ) (c : OrbitChart E γ (Fin n)) (hc : IsTube c) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {K : Set Q} (hK : IsCompact K) (hKU : K ⊆ c.U) :
    ∃ T : TubeData c φ, K ⊆ T.O := by
  obtain ⟨e, h1, h2, h3⟩ := hc
  have : Nonempty Q := ⟨γ 0⟩
  set K' := K ∪ range γ
  have hK' : IsCompact K' := hK.union (isCompact_range hγ)
  have hKU' : K' ⊆ c.U := union_subset hKU (range_subset_iff.2 c.mem)
  -- the map `ℝᴺ → ℝⁿ`
  obtain ⟨W, π, hW, hW1, hπ, hπs⟩ := exists_open_retraction hφ
  have ho : IsOpen (W ∩ π ⁻¹' c.U) := hπs.continuousOn.isOpen_inter_preimage hW c.isOpen
  have hs1 : ContDiffOn ℝ ∞ (fun v => c.Φ (π v)) (W ∩ π ⁻¹' c.U) :=
    (c.smooth.comp (hπs.mono inter_subset_left) fun v hv => hv.2).contDiffOn
  obtain ⟨f, hf, -, hf1, -⟩ := exists_cutoff ho (hK'.image hφ.contMDiff.continuous)
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨hW1 q, by change π (φ q) ∈ c.U; rw [hπ]; exact hKU' hq⟩) hs1
  -- the map `ℝⁿ → ℝᴺ`
  have hs2 : ContDiffOn ℝ ∞ (fun v => φ (e.symm v)) e.target := (hφ.contMDiff.comp_contMDiffOn h3).contDiffOn
  have hKe : K' ⊆ e.source := h1 ▸ hKU'
  obtain ⟨g, hg, -, hg1, -⟩ := exists_cutoff e.open_target (hK'.image_of_continuousOn (e.continuousOn.mono hKe))
    (by rintro _ ⟨q, hq, rfl⟩; exact e.map_source (hKe hq)) hs2
  obtain ⟨A₁, hA₁, hA₁', hA₁''⟩ := mem_nhdsSet_iff_exists.1 hf1
  obtain ⟨A₂, hA₂, hA₂', hA₂''⟩ := mem_nhdsSet_iff_exists.1 hg1
  have hO : IsOpen (φ ⁻¹' A₁ ∩ (e.source ∩ e ⁻¹' A₂)) := (hA₁.preimage hφ.contMDiff.continuous).inter (e.continuousOn.isOpen_inter_preimage e.open_source hA₂)
  have hKO : K' ⊆ φ ⁻¹' A₁ ∩ (e.source ∩ e ⁻¹' A₂) := fun q hq => ⟨hA₁' ⟨q, hq, rfl⟩, hKe hq, hA₂' ⟨q, hq, rfl⟩⟩
  have hsub : φ ⁻¹' A₁ ∩ (e.source ∩ e ⁻¹' A₂) ⊆ e.source := fun q hq => hq.2.1
  refine ⟨⟨φ ⁻¹' A₁ ∩ (e.source ∩ e ⁻¹' A₂), hO, fun t => hKO (Or.inr ⟨t, rfl⟩), h1 ▸ hsub, h2 ▸ e.injOn.mono hsub, ?_, fun v => toRN n (f v),
    (toRN n).contDiff.comp hf, fun q hq => ?_, fun v => g ((toRN n).symm v), hg.comp (toRN n).symm.contDiff, fun q hq => ?_⟩, fun q hq => hKO (Or.inl hq)⟩
  · have h4 : phiRN c '' (φ ⁻¹' A₁ ∩ (e.source ∩ e ⁻¹' A₂)) = toRN n '' (e '' (φ ⁻¹' A₁ ∩ (e.source ∩ e ⁻¹' A₂))) := by rw [image_image, h2]; rfl
    rw [h4]
    exact (toRN n).toHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source hO hsub)
  · have h4 : f (φ q) = c.Φ (π (φ q)) := hA₁'' hq.1
    rw [h4, hπ]; rfl
  · have h4 : g (e q) = φ (e.symm (e q)) := hA₂'' hq.2.2
    rw [e.left_inv hq.2.1, h2] at h4
    change g ((toRN n).symm (toRN n (c.Φ q))) = φ q
    rw [ContinuousLinearEquiv.symm_apply_apply, h4]

end Data

/-! ## 2. The maps with values in `ℝ × O` -/

section Val

variable {D : DiskPair} {o : WeightedOrbit 𝓘(ℝ, E) Q}

/-- **The elements of `Y_D(ℝ × Q, γ̄)` all of whose values lie in `ℝ × O`.** -/
def valQ (O : Set Q) : Set (YQ D o) := {y | Sum.elim (fun u => tripleIn O u.1) (fun z => ∀ p, (z.2.1.2 p).2 ∈ O) y}

lemma node_mem_valQ {O : Set Q} {u : ZQ D o} : YQ.node u ∈ valQ O ↔ tripleIn O u.1 := Iff.rfl

variable {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma embQ_mem_valSet_iff {A : Set (RN N)} (y : YQ D o) : embQ hφ hβ y ∈ valSet hβ A ↔ y ∈ valQ (φ ⁻¹' A) := by
  induction y using YQ.ind with
  | h0 u => exact Iff.rfl
  | h1 z =>
    refine ⟨fun h p => ?_, fun h p hp => ?_⟩
    · have h1 := h p.1 p.2
      rwa [map_embX hφ hβ z.2 p] at h1
    · have h1 := h ⟨p, hp⟩
      have h2 := map_embX hφ hβ z.2 ⟨p, hp⟩
      change (XDot.map hβ (embX hφ hβ z.2) p).2 ∈ A
      rw [show XDot.map hβ (embX hφ hβ z.2) p = _ from h2]
      exact h1

/-- **This set is open** if `O` is open and contains the orbit. -/
theorem isOpen_valQ [HasProperEmbedding E Q] {O : Set Q} (hO : IsOpen O) {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (h : ∀ t, γ₀ t ∈ O) :
    IsOpen (valQ (D := D) (o := o) O) := by
  have hφ := chosenEmb_spec E Q
  obtain ⟨A, hA, rfl⟩ := hφ.isClosedEmbedding.isInducing.isOpen_iff.1 hO
  have h1 : valQ (D := D) (o := o) (chosenEmb E Q ⁻¹' A) = embQ hφ isCutoff_stdCutoff ⁻¹' valSet isCutoff_stdCutoff A :=
    Set.ext fun y => (embQ_mem_valSet_iff hφ isCutoff_stdCutoff y).symm
  rw [h1]
  exact (isOpen_valSet isCutoff_stdCutoff (o.mem_emb hφ hγ₀) hA (range_subset_iff.2 h)).preimage
    (continuousOn_univ.1 (isScSmoothMap_embQ hφ isCutoff_stdCutoff).continuousOn)

/-- The values `γ₀(kt + m) + h(s, t)` on a half-cylinder lie in a compact subset of `O`, if they lie in `O`. -/
private lemma exists_compact_half {X : Type*} [TopologicalSpace X] {γ₀ : S1 → RN N} (hγ₀ : Continuous γ₀) {O : Set (RN N)} (hO : IsOpen O) (h : range γ₀ ⊆ O)
    {a : X → S1} (ha : Continuous a) {v : X → Tgt N} (hv : Continuous v) (hs : ∀ ε > 0, ∃ C : Set X, IsCompact C ∧ ∀ p ∉ C, ‖v p‖ < ε)
    (h1 : ∀ p, γ₀ (a p) + (v p).2 ∈ O) : ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ p, γ₀ (a p) + (v p).2 ∈ K := by
  obtain ⟨ε, hε, h2⟩ := exists_uniform_nhd hγ₀ hO h
  obtain ⟨C, hC, h3⟩ := hs (ε / 2) (half_pos hε)
  have hc : Continuous fun p => γ₀ (a p) + (v p).2 := (hγ₀.comp ha).add (continuous_snd.comp hv)
  have hc2 : Continuous fun q : S1 × RN N => γ₀ q.1 + q.2 := (hγ₀.comp continuous_fst).add continuous_snd
  refine ⟨_, (hC.image hc).union ((isCompact_univ.prod (isCompact_closedBall (0 : RN N) (ε / 2))).image hc2), ?_, fun p => ?_⟩
  · rintro _ (⟨p, -, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact h1 p
    · exact h2 _ _ ((mem_closedBall_zero_iff.1 hq.2).trans_lt (half_lt_self hε))
  · by_cases hp : p ∈ C
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨(a p, (v p).2), ⟨mem_univ _, mem_closedBall_zero_iff.2 ((norm_snd_le (v p)).trans (h3 p hp).le)⟩, rfl⟩

/-- **An element of `Y_D(ℝ × ℝᴺ, γ̄)` with values in `ℝ × O` has values in `ℝ × K`** for a compact `K ⊆ O`. -/
theorem exists_compact_valSet {o : WOrbitRN N} {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) {O : Set (RN N)} (hO : IsOpen O) (h : range γ₀ ⊆ O) {y : YD D o hβ} (hy : y ∈ valSet hβ O) :
    ∃ K, IsCompact K ∧ K ⊆ O ∧ y ∈ valSet hβ K := by
  have hc : Continuous γ₀ := (orbitLoop hγ₀).continuous
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨⟨⟨r, u⟩, hq⟩, rfl⟩ := glueBar_surjective hβ y
  obtain ⟨⟨p, w⟩, rfl⟩ := zdLift_surjective hγ₀ x₀ y₀ u
  rcases r.2.1.eq_or_lt with hr | hr
  · have e0 : glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, w)) = YD.node hβ _ := glueBar_node hβ hr.symm
    have hy' : glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ valSet hβ O := hy
    rw [e0] at hy'
    obtain ⟨b1, b2⟩ := (tripleIn_zdLift hγ₀ x₀ y₀ p w).1 hy'
    obtain ⟨K₁, k1, k2, k3⟩ := exists_compact_half (X := HalfP) hc hO h (a := fun q => o.k • q.2 + (p.2.2.1 : S1)) (by fun_prop) (continuous_valP w) (fun ε hε => by
      obtain ⟨S, hS⟩ := exists_small_valP o.δ_pos w hε
      refine ⟨(Subtype.val ⁻¹' Icc (-S) S) ×ˢ univ, (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod isCompact_univ, fun q hq => ?_⟩
      exact hS.self_of_nhds q (not_lt.1 fun h' => hq ⟨abs_le.1 h'.le, mem_univ _⟩)) b1
    obtain ⟨K₂, l1, l2, l3⟩ := exists_compact_half (X := HalfN) hc hO h (a := fun q => o.k • q.2 + ((p.2.2.1 : S1) + o.k • (p.2.2.2 : S1))) (by fun_prop) (continuous_valN w)
      (fun ε hε => by
        obtain ⟨S, hS⟩ := exists_small_valN o.δ_pos w hε
        refine ⟨(Subtype.val ⁻¹' Icc (-S) S) ×ˢ univ, (isClosed_Iic.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod isCompact_univ, fun q hq => ?_⟩
        exact hS.self_of_nhds q (not_lt.1 fun h' => hq ⟨abs_le.1 h'.le, mem_univ _⟩)) b2
    refine ⟨K₁ ∪ K₂, k1.union l1, union_subset k2 l2, ?_⟩
    change glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ _
    rw [e0]
    exact (tripleIn_zdLift hγ₀ x₀ y₀ p w).2 ⟨fun q => Or.inl (k3 q), fun q => Or.inr (l3 q)⟩
  · have hV : (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ vPos D o := ⟨hq, hr⟩
    have e0 := glueBar_glued hβ (p := (r, zdLift hγ₀ x₀ y₀ (p, w))) hr
    have hy' : glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ valSet hβ O := hy
    rw [e0] at hy'
    have b := (xdotIn_gluedPt hβ hγ₀ x₀ y₀ hV).1 hy'
    set L := glLength (coreGl o.T ((r : ℝ), p))
    let f : {q : HalfP // q.1.1 ≤ L} → RN N := fun q => γ₀ (o.k • q.1.2 + (p.2.2.1 : S1)) + (glueVal β (coreGl o.T ((r : ℝ), p)) w q.1 q.2).2
    have hβc : Continuous β := hβ.smooth.continuous
    have hl : Continuous fun q : {q : HalfP // q.1.1 ≤ L} => lowPt L (glTwist (coreGl o.T ((r : ℝ), p)) : S1) q.1 q.2 := by
      unfold lowPt; fun_prop
    have hf : Continuous f := by
      have g1 : Continuous fun q : {q : HalfP // q.1.1 ≤ L} => glueVal β (coreGl o.T ((r : ℝ), p)) w q.1 q.2 := by
        unfold glueVal
        exact ((hβc.comp (by fun_prop)).smul ((continuous_valP w).comp continuous_subtype_val)).add ((hβc.comp (by fun_prop)).smul ((continuous_valN w).comp hl))
      exact (hc.comp (by fun_prop)).add (continuous_snd.comp g1)
    have hcp : CompactSpace {q : HalfP // q.1.1 ≤ L} := by
      have e : {q : HalfP | q.1.1 ≤ L} = (Subtype.val ⁻¹' Icc 0 L) ×ˢ univ := by
        ext q; exact ⟨fun hq => ⟨⟨q.1.2, hq⟩, mem_univ _⟩, fun hq => hq.1.2⟩
      refine (isCompact_iff_compactSpace (s := {q : HalfP | q.1.1 ≤ L})).1 ?_
      rw [e]; exact (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod isCompact_univ
    refine ⟨range f, isCompact_range hf, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩; exact b q.1 q.2
    · change glueBar hβ (r, zdLift hγ₀ x₀ y₀ (p, w)) ∈ _
      rw [e0]
      exact (xdotIn_gluedPt hβ hγ₀ x₀ y₀ hV).2 fun q hq => ⟨⟨q, hq⟩, rfl⟩

/-- **An element of `Y_D(ℝ × Q, γ̄)` with values in `ℝ × O` has values in `ℝ × K`** for a compact `K ⊆ O`. -/
theorem exists_compact_valQ (hφ : IsProperEmbedding E φ) {O : Set Q} (hO : IsOpen O) {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (h : ∀ t, γ₀ t ∈ O) {y : YQ D o} (hy : y ∈ valQ O) :
    ∃ K, IsCompact K ∧ K ⊆ O ∧ y ∈ valQ K := by
  obtain ⟨A, hA, rfl⟩ := hφ.isClosedEmbedding.isInducing.isOpen_iff.1 hO
  obtain ⟨K, h1, h2, h3⟩ := exists_compact_valSet isCutoff_stdCutoff (o.mem_emb hφ hγ₀) hA (range_subset_iff.2 h) ((embQ_mem_valSet_iff hφ isCutoff_stdCutoff y).2 hy)
  exact ⟨φ ⁻¹' K, hφ.isProperMap.isCompact_preimage h1, preimage_mono h2, (embQ_mem_valSet_iff hφ isCutoff_stdCutoff y).1 h3⟩

lemma valQ_mono {O O' : Set Q} (h : O ⊆ O') : valQ (D := D) (o := o) O ⊆ valQ O' := fun y hy => by
  induction y using YQ.ind with
  | h0 u => exact ⟨fun p => h (hy.1 p), fun p => h (hy.2 p)⟩
  | h1 z => exact fun p => h (hy p)

end Val

/-! ## 3. The map to the space of maps into `ℝ × ℝⁿ` -/

section Push

variable {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {c : OrbitChart E (γ.1 : S1 → Q) (Fin n)} (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ}
  (h0 : 0 < δ 0) (hmono : StrictMono δ) {φ : Q → RN N} (hφ : IsProperEmbedding E φ) (T : TubeData c φ)

include hγ in
lemma mem_weighted_cls : (γ.1 : S1 → Q) ∈ (P.weighted h0 hmono).cls := ⟨γ, hγ, rfl⟩

namespace TubeData

/-- The map `f : ℝᴺ → ℝⁿ` as a morphism. -/
def mapF : OrbitMap ((P.weighted h0 hmono).emb hφ) (orbitRN P c hi h0 hmono) :=
  ⟨T.f, T.smooth_f, rfl, rfl, rfl, φ ∘ γ.1, (P.weighted h0 hmono).mem_emb hφ (mem_weighted_cls hγ h0 hmono), by
    rw [show T.f ∘ φ ∘ γ.1 = hatLoop c from funext fun t => T.f_eq _ (T.mem t)]
    exact hatLoop_mem (P := P) c hi h0 hmono⟩

/-- The map `g : ℝⁿ → ℝᴺ` as a morphism. -/
def mapG : OrbitMap (orbitRN P c hi h0 hmono) ((P.weighted h0 hmono).emb hφ) :=
  ⟨T.g, T.smooth_g, rfl, rfl, rfl, hatLoop c, hatLoop_mem (P := P) c hi h0 hmono, by
    rw [show T.g ∘ hatLoop c = φ ∘ γ.1 from funext fun t => T.g_eq _ (T.mem t)]
    exact (P.weighted h0 hmono).mem_emb hφ (mem_weighted_cls hγ h0 hmono)⟩

variable {D : DiskPair} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`y ↦ (Id × f∘φ) ∘ y`**, `Y_D(ℝ × Q, γ̄) → Y_D(ℝ × ℝⁿ, Φ_*γ̄)`. -/
def push (y : YQ D (P.weighted h0 hmono)) : YD D (orbitRN P c hi h0 hmono) hβ := (T.mapF hγ hi h0 hmono hφ).mapYD D hβ (embQ hφ hβ y)

/-- The inverse map on the elements with values in `ℝ × Φ(O)`. -/
def back [Nonempty (YQ D (P.weighted h0 hmono))] (v : YD D (orbitRN P c hi h0 hmono) hβ) : YQ D (P.weighted h0 hmono) :=
  invFun (embQ hφ hβ) ((T.mapG hγ hi h0 hmono hφ).mapYD D hβ v)

lemma aBarY_push (y : YQ D (P.weighted h0 hmono)) : aBarY hβ (T.push hγ hi h0 hmono hφ hβ y) = aQ y :=
  (OrbitMap.aBarY_mapYD hβ _ _).trans (aBarY_embQ hφ hβ y)

lemma rBarY_push (y : YQ D (P.weighted h0 hmono)) : rBarY hβ (T.push hγ hi h0 hmono hφ hβ y) = rQ y :=
  (OrbitMap.rBarY_mapYD hβ _ _).trans (rBarY_embQ hφ hβ y)

variable [HasProperEmbedding E Q]

/-- `push` is sc-smooth on all of `Y_D(ℝ × Q, γ̄)`. -/
theorem isScSmoothMap_push : (yqPolyfold D (P.weighted h0 hmono)).IsScSmoothMap (yPolyfold D (orbitRN P c hi h0 hmono) hβ) (T.push hγ hi h0 hmono hφ hβ) :=
  IsScSmoothOn.comp (OrbitMap.isScSmoothMap_mapYD hβ _) (isScSmoothMap_embQ hφ hβ) (mapsTo_univ _ _)

/-- **`push` is an sc-diffeomorphism** from the open set `valQ O` onto the open set of the elements with values in `ℝ × Φ(O)`. -/
theorem isScDiffeoOn_push [Nonempty (YQ D (P.weighted h0 hmono))] : (yqPolyfold D (P.weighted h0 hmono)).IsScDiffeoOn (yPolyfold D (orbitRN P c hi h0 hmono) hβ)
    (T.push hγ hi h0 hmono hφ hβ) (T.back hγ hi h0 hmono hφ hβ) (valQ T.O) (valSet hβ (phiRN c '' T.O)) := by
  have hO := isOpen_valQ (D := D) (o := P.weighted h0 hmono) T.isOpen (mem_weighted_cls hγ h0 hmono) T.mem
  have hV : IsOpen (valSet (D := D) (o := orbitRN P c hi h0 hmono) hβ (phiRN c '' T.O)) :=
    isOpen_valSet hβ (hatLoop_mem (P := P) c hi h0 hmono) T.isOpen_image (by rintro _ ⟨t, rfl⟩; exact ⟨_, T.mem t, rfl⟩)
  have e1 : ∀ y : YQ D (P.weighted h0 hmono), embQ hφ hβ y ∈ valSet hβ (φ '' T.O) ↔ y ∈ valQ T.O := fun y => by
    rw [embQ_mem_valSet_iff, hφ.injective.preimage_image]
  have e2 : ∀ v ∈ valSet hβ (phiRN c '' T.O), (T.mapG hγ hi h0 hmono hφ).mapYD D hβ v ∈ valSet hβ (φ '' T.O) := fun v hv =>
    mapYD_mem_valSet hβ _ (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q, hq, (T.g_eq q hq).symm⟩) hv
  have e3 : ∀ v ∈ valSet hβ (phiRN c '' T.O), embQ hφ hβ (T.back hγ hi h0 hmono hφ hβ v) = (T.mapG hγ hi h0 hmono hφ).mapYD D hβ v := fun v hv =>
    invFun_eq ((range_embQ hφ hβ).symm.subset (valSet_mono hβ (image_subset_range _ _) (e2 v hv)))
  refine ⟨(T.isScSmoothMap_push hγ hi h0 hmono hφ hβ).mono hO (subset_univ _), (isScSmoothOn_into_yq_iff hφ hβ).2 ?_, fun y hy => ?_, fun v hv => ?_, fun y hy => ?_, fun v hv => ?_⟩
  · exact ((OrbitMap.isScSmoothMap_mapYD hβ (T.mapG hγ hi h0 hmono hφ)).mono hV (subset_univ _)).congr fun v hv => (e3 v hv).symm
  · exact mapYD_mem_valSet hβ _ (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q, hq, (T.f_eq q hq).symm⟩) ((e1 y).2 hy)
  · exact (e1 _).1 (by rw [e3 v hv]; exact e2 v hv)
  · refine (congrArg (invFun (embQ hφ hβ)) ?_).trans (leftInverse_invFun (embQ_injective hφ hβ) y)
    refine (OrbitMap.mapYD_comp hβ (T.mapF hγ hi h0 hmono hφ) (T.mapG hγ hi h0 hmono hφ) _).symm.trans (mapYD_eq_self hβ _ ?_ ((e1 y).2 hy))
    rintro _ ⟨q, hq, rfl⟩
    change T.g (T.f (φ q)) = φ q
    rw [T.f_eq q hq, T.g_eq q hq]
  · refine (congrArg _ (e3 v hv)).trans ((OrbitMap.mapYD_comp hβ (T.mapG hγ hi h0 hmono hφ) (T.mapF hγ hi h0 hmono hφ) _).symm.trans (mapYD_eq_self hβ _ ?_ hv))
    rintro _ ⟨q, hq, rfl⟩
    change T.f (T.g (phiRN c q)) = phiRN c q
    rw [T.g_eq q hq, T.f_eq q hq]

end TubeData

end Push

end SFT.Filler
