import SFT.MarkedInvariance.BlockJoinLimit
import SFT.MarkedInvariance.BlockRepeated

/-!
# The product formula at a face with a block, from the formula near each joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 9.5.4.

Let `v`, `u` be buildings with one floor, `v` below `u`, one of them a block with a marked sphere. Finitely many classes `b ∈ B` with one invariant `i` are considered at the same time, since the class of `join v u M` is not determined by the classes of the floors and the positions of the matched ends.

* `floorJoinSet a a' K K'`: the buildings `join v u M` with `v` in the class `a`, `u` in the class `a'`, `[v] ∈ K`, `[u] ∈ K'`, for all matchings `M`, also `M = ∅`.
* `BlockGerm`: the formula near each `join v u M`, for measures `m_b` on spaces over the space of buildings; in the application they are the boundary measures of the classes `b`.
* **`BlockGerm.sum_eq`**: the sum over `b` of the measures of all buildings joined from buildings near `v`, `u` is the sum over the buildings joined from `v`, `u` with the weights `1/#Aut`.
* **`BlockGerm.product`**: the product formula. If an end of `v` or `u` is bad, or an odd orbit occurs twice at the ends of one sign of `v` or `u`, both sides are zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The buildings `join v u M`** with `v` in the class `a` and `[v] ∈ K`, `u` in the class `a'` and `[u] ∈ K'`, `v` below `u`, for all partial matchings `M`. The floors have no trivial cylinders. -/
def floorJoinSet (a a' : BClass H) (K K' : Set (BldSpace δ)) : Set (BldSpace δ) :=
  {z | ∃ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), z = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧
    (∀ x, ¬ v.data.IsTrivialCyl x) ∧ (∀ x, ¬ u.data.IsTrivialCyl x) ∧ v.cls = a ∧ u.cls = a' ∧ buildingClass δ v ∈ K ∧ buildingClass δ u ∈ K'}

variable {par : orbits H → ZMod 2} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ}

/-- **The formula near each building `join v u M`** whose class lies in `B`. `Ω_b` are measurable spaces over the space of buildings with signed measures `m_b`. For all small open sets `W` around `join v u M` and all Borel sets `K`, `K'` of buildings near `v`, `u`, the measure of the buildings in `W` which are joined from `K` and `K'` is
`1/#Aut (join v u M)` times the sign of the face times `G K d' K'`, where `d'` is the decoration of `u` which fits to `M`. -/
structure BlockGerm (hN : H.IsNondegenerate) (Ω : BClass H → Type*) [∀ b, MeasurableSpace (Ω b)] (m : ∀ b, SignedMeasure (Ω b)) (p : ∀ b, Ω b → BldSpace δ) (B : Finset (BClass H)) (e : ℝ)
    (hv : v.data.top = 0) (hu : u.data.top = 0) (dv : Deco bp v) (du : Deco bp u) (G : Set (BldSpace δ) → Deco bp u → Set (BldSpace δ) → ℝ) : Prop where
  rotated : ∀ K K', IsRotated v du fun d' => G K d' K'
  face : ∀ M : PMatching v u, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls ∈ B →
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet (p (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls ⁻¹' (W ∩ floorJoinSet v.cls u.cls K K')) ∧
        m (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (p (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls ⁻¹' (W ∩ floorJoinSet v.cls u.cls K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * (e * ((geomSign (par := par) hN M dv (RigidCount.fitTo dv du M) : ℚ) : ℝ) * G K (RigidCount.fitTo dv du M) K')

namespace BlockGerm

variable {hN : H.IsNondegenerate} {Ω : BClass H → Type*} [∀ b, MeasurableSpace (Ω b)] {m : ∀ b, SignedMeasure (Ω b)} {p : ∀ b, Ω b → BldSpace δ} {B : Finset (BClass H)} {e : ℝ}
  {hv : v.data.top = 0} {hu : u.data.top = 0} {dv : Deco bp v} {du : Deco bp u} {G : Set (BldSpace δ) → Deco bp u → Set (BldSpace δ) → ℝ}

open Classical in
/-- **The measures of the buildings joined from buildings near `v` and `u`** as a sum over the buildings joined from `v` and `u`. -/
theorem sum_eq (hG : BlockGerm (par := par) hN Ω m p B e hv hu dv du G) (hp : ∀ b (q : Ω b), ∃ α : Building H 3 (δ.δ 0).δ, p b q = buildingClass δ α ∧ α.cls = b ∧ α.HasSphere)
    (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) {i : Invariants H} (hB : ∀ b ∈ B, b.inv = i) (hBM : ∀ M : PMatching v u, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls ∈ B) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      (∀ b ∈ B, MeasurableSet (p b ⁻¹' floorJoinSet v.cls u.cls K K')) ∧
      ∃ F₀ : Building H 3 (δ.δ 0).δ → ℝ, (∀ γ γ', Nonempty (Iso γ γ') → F₀ γ = F₀ γ') ∧ IsProductInv (par := par) hN hv hu dv du i F₀ 1 (fun d' => e * G K d' K') ∧
        ∑ b ∈ B, m b (p b ⁻¹' floorJoinSet v.cls u.cls K K') =
          ∑ᶠ z ∈ range fun M : PMatching v u => (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).toCl, wt z.out • (if z.out.inv = i then F₀ z.out else 0) := by
  have : MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  have fM := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt v u
  let jn : PMatching v u → Building H 3 (δ.δ 0).δ := fun M => join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  let pt : Cl H 3 (δ.δ 0).δ → BldSpace δ := fun z => buildingClass δ z.out
  have hpt : ∀ α : Building H 3 (δ.δ 0).δ, pt α.toCl = buildingClass δ α := fun α => buildingClass_eq.2 (toCl_eq_iff.1 (toCl_out α.toCl))
  have ptinj : Injective pt := fun z z' hz => by
    rw [← toCl_out z, ← toCl_out z']; exact toCl_eq_iff.2 (buildingClass_eq.1 hz)
  have clsout : ∀ α : Building H 3 (δ.δ 0).δ, α.toCl.out.cls = α.cls := fun α => (cls_iso (toCl_eq_iff.1 (toCl_out α.toCl)).some le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm
  have invB : ∀ α : Building H 3 (δ.δ 0).δ, α.cls ∈ B → α.inv = i := fun α h => α.inv_cls ▸ hB _ h
  -- the joined buildings
  let Z : Set (Cl H 3 (δ.δ 0).δ) := range fun M => (jn M).toCl
  have fZ : Z.Finite := finite_range _
  obtain ⟨O, hO1, hO2⟩ := (fZ.image pt).t2_separation
  -- the neighbourhoods
  have hf := hG.face
  choose W₁ o1 m1 hW using hf
  let W : Cl H 3 (δ.δ 0).δ → Set (BldSpace δ) := fun z => (O (pt z) ∩ classSet δ z.out.cls) ∩ ⋂ M : PMatching v u, {q | ∀ h2 : (jn M).cls ∈ B, (jn M).toCl = z → q ∈ W₁ M h2}
  have oW : ∀ z, IsOpen (W z) := fun z => ((hO1 (pt z)).2.inter (isClopen_classSet _).2).inter (isOpen_iInter_of_finite fun M => by
    by_cases h1 : (jn M).cls ∈ B ∧ (jn M).toCl = z
    · convert o1 M h1.1 using 1
      ext q; exact ⟨fun hq => hq h1.1 h1.2, fun hq _ _ => hq⟩
    · convert isOpen_univ using 1
      ext q; exact ⟨fun _ => trivial, fun _ a2 a3 => absurd ⟨a2, a3⟩ h1⟩)
  have mW : ∀ z, pt z ∈ W z := fun z => ⟨⟨(hO1 (pt z)).1, mem_classSet_iff.2 rfl⟩, mem_iInter.2 fun M h2 h3 => by rw [← h3, hpt]; exact m1 M h2⟩
  have sW : ∀ (M : PMatching v u) (h2 : (jn M).cls ∈ B), W (jn M).toCl ⊆ W₁ M h2 := fun M h2 q hq => mem_iInter.1 hq.2 M h2 rfl
  -- the value of a set of buildings
  let μ : BClass H → Set (BldSpace δ) → ℝ := fun b S => m b (p b ⁻¹' S)
  have hE : ∀ M : PMatching v u, ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), (jn M).cls ∈ B → ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet (p (jn M).cls ⁻¹' (W (jn M).toCl ∩ floorJoinSet v.cls u.cls K K')) ∧
        μ (jn M).cls (W (jn M).toCl ∩ floorJoinSet v.cls u.cls K K') = (wt (jn M) : ℝ) * (e * ((geomSign (par := par) hN M dv (RigidCount.fitTo dv du M) : ℚ) : ℝ) * G K (RigidCount.fitTo dv du M) K') := fun M => by
    by_cases h1 : (jn M).cls ∈ B
    · obtain ⟨E, e1, F, e2, e3⟩ := hW M h1 _ (sW M h1) (oW _) (hpt (jn M) ▸ mW _)
      exact ⟨E, e1, F, e2, fun _ => e3⟩
    · exact ⟨univ, univ_mem, univ, univ_mem, fun a2 => absurd a2 h1⟩
  choose EM hE1 FM hF1 hEF using hE
  obtain ⟨E₀, a1, F₀, a2, a3⟩ := exists_nhds_join hv hu nv nu B.finite_toSet (O := ⋃ z ∈ {z ∈ Z | z.out.cls ∈ B}, W z) (isOpen_biUnion fun z _ => oW z) fun M h2 =>
    mem_biUnion (x := (jn M).toCl) ⟨⟨M, rfl⟩, (clsout (jn M)).symm ▸ h2⟩ (hpt (jn M) ▸ mW _)
  refine ⟨E₀ ∩ ⋂ M, EM M, inter_mem a1 (iInter_mem.2 hE1), F₀ ∩ ⋂ M, FM M, inter_mem a2 (iInter_mem.2 hF1), fun K hK K' hK' mK mK' => ?_⟩
  have key := fun M h2 => hEF M h2 K (hK.trans (inter_subset_right.trans (iInter_subset _ M))) K' (hK'.trans (inter_subset_right.trans (iInter_subset _ M))) mK mK'
  let S := floorJoinSet v.cls u.cls K K'
  have fT : ∀ b, {z ∈ Z | z.out.cls = b}.Finite := fun b => fZ.subset fun z hz => hz.1
  -- the joined buildings of one class
  have hU : ∀ b ∈ B, p b ⁻¹' S = ⋃ z ∈ (fT b).toFinset, p b ⁻¹' (W z ∩ S) := fun b hb => by
    ext q
    simp only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    refine ⟨fun hq => ?_, fun ⟨z, _, hz⟩ => hz.2⟩
    obtain ⟨v', u', hv', hu', M, b1, b2, b3, b4, b5, b6, b7⟩ := id hq
    obtain ⟨α, c1, c2, c3⟩ := hp b q
    obtain ⟨f⟩ := buildingClass_eq.1 (c1.symm.trans b1)
    have h1 : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M).cls = b := (cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans c2
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (a3 v' u' hv' hu' M b2 b3 (hK b6).1 (hK' b7).1 (c3.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt) (h1.symm ▸ hb))
    have hz2 : q ∈ p b ⁻¹' (W z ∩ S) := ⟨by rw [b1]; exact hz', hq⟩
    have h2 := mem_classSet_iff.1 (c1 ▸ hz2.1.1.2)
    exact ⟨z, ⟨hz.1, h2.symm.trans c2⟩, hz2⟩
  have mP : ∀ b ∈ B, ∀ z ∈ {z ∈ Z | z.out.cls = b}, MeasurableSet (p b ⁻¹' (W z ∩ S)) := by
    rintro b hb _ ⟨⟨M, rfl⟩, h1⟩
    obtain rfl : (jn M).cls = b := (clsout (jn M)).symm.trans h1
    exact (key M hb).1
  have dP : ∀ b, PairwiseDisjoint ((fT b).toFinset : Set (Cl H 3 (δ.δ 0).δ)) fun z => p b ⁻¹' (W z ∩ S) := fun b z hz z' hz' hne => by
    refine disjoint_left.2 fun q hq hq' => ?_
    exact disjoint_left.1 (hO2 (mem_image_of_mem pt ((Set.Finite.mem_toFinset _).1 hz).1) (mem_image_of_mem pt ((Set.Finite.mem_toFinset _).1 hz').1) (ptinj.ne hne)) hq.1.1.1 hq'.1.1.1
  refine ⟨fun b hb => hU b hb ▸ Finset.measurableSet_biUnion _ fun z hz => mP b hb z ((Set.Finite.mem_toFinset _).1 hz), fun γ => (wt γ : ℝ)⁻¹ * μ γ.cls (W γ.toCl ∩ S), ?_, ?_, ?_⟩
  · rintro γ γ' ⟨f⟩
    change (wt γ : ℝ)⁻¹ * _ = (wt γ' : ℝ)⁻¹ * _
    rw [wt_congr f, toCl_eq_iff.2 ⟨f⟩, cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]
  · intro M h1
    have h3 : (wt (jn M) : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt (jn M)).ne'
    change (wt (jn M) : ℝ)⁻¹ * μ (jn M).cls (W (jn M).toCl ∩ S) = _
    rw [(key M (hBM M h1)).2, inv_mul_cancel_left₀ h3]
    ring
  · have h1 : ∀ b ∈ B, m b (p b ⁻¹' S) = ∑ z ∈ fZ.toFinset, if z.out.cls = b then μ b (W z ∩ S) else 0 := fun b hb => by
      rw [hU b hb, VectorMeasure.of_biUnion_finset (dP b) fun z hz => mP b hb z ((Set.Finite.mem_toFinset _).1 hz), ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
      rw [Set.Finite.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, finsum_mem_eq_finite_toFinset_sum _ fZ]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨M, rfl⟩ := (Set.Finite.mem_toFinset _).1 hz
    have h3 : (wt (jn M).toCl.out : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt _).ne'
    have h4 : (jn M).toCl.out.inv = i ↔ (jn M).toCl.out.cls ∈ B := by
      refine ⟨fun h => ?_, invB _⟩
      rw [clsout]
      refine hBM M ?_
      rw [← inv_cls, clsout, inv_cls] at h
      exact h
    rw [Finset.sum_ite_eq, if_congr h4 rfl rfl]
    split_ifs
    · change _ = wt (jn M).toCl.out • ((wt (jn M).toCl.out : ℝ)⁻¹ * μ (jn M).toCl.out.cls (W (jn M).toCl.out.toCl ∩ S))
      rw [toCl_out, Rat.smul_def, mul_inv_cancel_left₀ h3]
    · exact (smul_zero _).symm

open Classical in
/-- **The product formula near `(v, u)`** from the formula near each building joined from `v` and `u`. The number `val K K'` is the product of the measures of the two floors; it is `0` if an end of one of the floors is bad or an odd orbit occurs twice at the ends of one sign. The floors need not be connected, and the empty matching is included. -/
theorem product {τ : Type*} {odd : τ → Prop} {I : ClassIntegrals hN par odd ℝ} (hG : BlockGerm (par := par) hN Ω m p B e hv hu dv du G) (hp : ∀ b (q : Ω b), ∃ α : Building H 3 (δ.δ 0).δ, p b q = buildingClass δ α ∧ α.cls = b ∧ α.HasSphere)
    (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) {i : Invariants H} (b1 : AllGood i.2.1) (b2 : AllGood i.2.2)
    (hB : ∀ b ∈ B, b.inv = i) (hBM : ∀ M : PMatching v u, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls ∈ B)
    (wv : EndsGood v → goodWord v dv.N = I.LN v.cls ∧ goodWord v dv.P = I.LP v.cls) (wu : EndsGood u → goodWord u du.N = I.LN u.cls ∧ goodWord u du.P = I.LP u.cls) {val : Set (BldSpace δ) → Set (BldSpace δ) → ℝ}
    (hval : (GoodEnds par v.cls.1.2.2.1 ∧ GoodEnds par v.cls.1.2.2.2) ∧ GoodEnds par u.cls.1.2.2.1 ∧ GoodEnds par u.cls.1.2.2.2 →
      ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' → (wt v : ℝ) * (wt u : ℝ) * G K du K' = val K K')
    (hval0 : ¬ ((GoodEnds par v.cls.1.2.2.1 ∧ GoodEnds par v.cls.1.2.2.2) ∧ GoodEnds par u.cls.1.2.2.1 ∧ GoodEnds par u.cls.1.2.2.2) → ∀ K K', val K K' = 0) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      (∀ b ∈ B, MeasurableSet (p b ⁻¹' floorJoinSet v.cls u.cls K K')) ∧
      ∑ b ∈ B, m b (p b ⁻¹' floorJoinSet v.cls u.cls K K') = e * ((∑ M : Weyl.PMatch (I.LP v.cls) (I.LN u.cls) with I.joinInv v.cls u.cls M = i, I.faceWeight v.cls u.cls M : ℚ) : ℝ) * val K K' := by
  obtain ⟨E, e1, F, e2, e3⟩ := hG.sum_eq hp nv nu hB hBM
  have good : ∀ α : Building H 3 (δ.δ 0).δ, EndsGood α ↔ AllGood α.cls.1.2.2.1 ∧ AllGood α.cls.1.2.2.2 := fun α => by
    refine ⟨fun hg => ⟨fun o ho => ?_, fun o ho => ?_⟩, fun hg => endsGood_of_inv (t := 0) (by rw [add_zero, ← α.inv_cls]; exact hg.1) (by rw [add_zero, ← α.inv_cls]; exact hg.2)⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_labels α.isBuilding.finite_neg).1 (show o ∈ α.inv.2.1 by rw [← α.inv_cls]; exact ho)
      exact hg x (Or.inr hx)
    · obtain ⟨x, hx, rfl⟩ := (mem_labels α.isBuilding.finite_pos).1 (show o ∈ α.inv.2.2 by rw [← α.inv_cls]; exact ho)
      exact hg x (Or.inl hx)
  have hrot : ∀ K K', IsRotated v du fun d' => e * G K d' K' := fun K K' b _ j => by
    have h1 := hG.rotated K K' b j
    simp only at h1 ⊢
    rw [h1]; ring
  by_cases hg : (GoodEnds par v.cls.1.2.2.1 ∧ GoodEnds par v.cls.1.2.2.2) ∧ GoodEnds par u.cls.1.2.2.1 ∧ GoodEnds par u.cls.1.2.2.2
  · obtain ⟨E', e4, F', e5, e6⟩ := hval hg
    refine ⟨E ∩ E', inter_mem e1 e4, F ∩ F', inter_mem e2 e5, fun K hK K' hK' mK mK' => ?_⟩
    obtain ⟨c1, F₀, c2, c3, c4⟩ := e3 K (hK.trans inter_subset_left) K' (hK'.trans inter_subset_left) mK mK'
    have gv := (good v).2 ⟨hg.1.1.1, hg.1.2.1⟩
    have gu := (good u).2 ⟨hg.2.1.1, hg.2.2.1⟩
    refine ⟨c1, ?_⟩
    rw [c4, sum_join_inv I hv hu nv nu gv gu dv du (wv gv).1 (wv gv).2 (wu gu).1 (wu gu).2 i c2 c3 (hrot K K'), ← e6 K (hK.trans inter_subset_right) K' (hK'.trans inter_subset_right) mK mK']
    ring
  · refine ⟨E, e1, F, e2, fun K hK K' hK' mK mK' => ?_⟩
    obtain ⟨c1, F₀, c2, c3, c4⟩ := e3 K hK K' hK' mK mK'
    refine ⟨c1, ?_⟩
    rw [hval0 hg, mul_zero, c4]
    by_cases h1 : EndsGood v ∧ EndsGood u
    · have h2 := (good v).1 h1.1
      have h3 := (good u).1 h1.2
      rw [sum_join_inv I hv hu nv nu h1.1 h1.2 dv du (wv h1.1).1 (wv h1.1).2 (wu h1.2).1 (wu h1.2).2 i c2 c3 (hrot K K'), I.sum_faceWeight_inv_eq_zero_of_not_goodEnds _ _ _ h2.1 h2.2 h3.1 h3.2 hg, Rat.cast_zero, zero_mul, zero_mul]
    · exact sum_join_inv_eq_zero hN hv hu nv nu h1 dv du i b1 b2 c2 c3 (hrot K K')

end BlockGerm

end SFT
