import SFT.Marked.LocalProduct
import SFT.Marked.JoinLimit
import SFT.Marked.RepeatedOrbits

/-!
# The product formula at a face, from the formula near each joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 9.5.4.

Let `v`, `u` be connected curves with one floor. The buildings which are joined from curves near `v` and `u` lie near the finitely many buildings `join v u M`.

* `FaceGerm`: the formula for the boundary measure near each `join v u M`, with the number of the automorphisms of `join v u M`, for numbers `g_v`, `g_u` which belong to `v`, `u` with decorations. The number `g_u` changes its sign if a marker at a bad orbit is rotated by one step.
* **`FaceGerm.sum_eq`**: the boundary measure on all buildings joined from curves near `v`, `u` is the sum over these buildings with the weights `1/#Aut`.
* **`FaceGerm.localProduct`**: the formula of `LocalProduct` at `(v, u)`. If an end of `v` or `u` is bad, or an odd orbit occurs twice at the ends of one sign of `v` or `u`, both sides are zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- The points of the boundary over the part of the class `b` have the class `b`. -/
theorem cls_of_bd {b : BClass H} {m : ℕ} (q : R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (m + 1 : ℕ)) (modelTheta R Λ)) : R.S.γ q.1 ∈ classSet δ b := by
  obtain ⟨y, hy, hq⟩ := q.2
  have h1 := (supp_boundaryTheta_subset _ hy).2
  rw [supp_indicator] at h1
  rw [← hq]
  exact h1.1.1.2

section Face

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (h : ConsistentPerturbation R 𝒰 Λ)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))
  {v u : Building H 3 (δ.δ 0).δ}

/-- The numbers `g_v`, `g_u` for the distributions `S` of the marked points, with the signs: `S` on the lower floor, the other marked points on the upper floor. -/
def splitValue {τ : Type*} (d : τ → ℕ) (w : List τ) (gv gu : List τ → ℝ) : ℝ :=
  ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (gv (Weyl.restrictWord w S) * gu (Weyl.restrictWord w Sᶜ))

/-- **The formula near each building `join v u M`** of the class `b`. For all small open sets `W` around it, and for all Borel sets `K`, `K'` of buildings near `v`, `u`, the boundary measure of the buildings in `W` which are joined from `K` and `K'` is
`1/#Aut (join v u M)` times the sign of the face times the sum of the products `g_v(K) g_u(K')`. -/
structure FaceGerm (hN : H.IsNondegenerate) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) (b : BClass H) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ) (hm : 0 < wordDeg d w) (e : ℝ)
    (hv : v.data.top = 0) (hu : u.data.top = 0) (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u) (gv : List τ → Set (BldSpace δ) → ℝ) (gu : List τ → Deco 𝔉.basePoint u → Set (BldSpace δ) → ℝ) : Prop where
  rotated : ∀ w' K', IsRotated v du fun d' => gu w' d' K'
  face : ∀ M : PMatching v u, M.dom.Nonempty → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = b →
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ joinSet v.cls u.cls K K')) ∧
        faceMeasure h 𝒪 Θ hΘ b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ joinSet v.cls u.cls K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * (e * ((geomSign (par := 𝔉.orbPar) hN M dv (RigidCount.fitTo dv du M) : ℚ) : ℝ) *
            splitValue d w (fun w' => gv w' K) fun w' => gu w' (RigidCount.fitTo dv du M) K')

variable {Θ hΘ h} {hN : H.IsNondegenerate} {𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L} {b : BClass H} {eN : GoodEnds 𝔉.orbPar b.1.2.2.1} {eP : GoodEnds 𝔉.orbPar b.1.2.2.2} {w : List τ} {hm : 0 < wordDeg d w} {e : ℝ}
  {hv : v.data.top = 0} {hu : u.data.top = 0} {dv : Deco 𝔉.basePoint v} {du : Deco 𝔉.basePoint u} {gv : List τ → Set (BldSpace δ) → ℝ} {gu : List τ → Deco 𝔉.basePoint u → Set (BldSpace δ) → ℝ}

theorem splitValue_rotated (hr : ∀ w' K', IsRotated v du fun d' => gu w' d' K') (g : List τ → ℝ) (K' : Set (BldSpace δ)) : IsRotated v du fun d' => splitValue d w g fun w' => gu w' d' K' := fun p _ j => by
  simp only [splitValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by
    have h1 := hr (Weyl.restrictWord w Sᶜ) K' p j
    simp only at h1
    rw [h1]; ring

open Classical in
/-- **The boundary measure on the buildings joined from curves near `v` and `u`** as a sum over the buildings joined from `v` and `u`. -/
theorem FaceGerm.sum_eq (hG : FaceGerm h Θ hΘ hN 𝒪 b eN eP w hm e hv hu dv du gv gu) (hb : b.IsConn) (cv : v.cls.IsConn) (cu : u.cls.IsConn) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet v.cls u.cls K K')) ∧
      ∃ F₀ : Building H 3 (δ.δ 0).δ → ℝ, (∀ γ γ', Nonempty (Iso γ γ') → F₀ γ = F₀ γ') ∧ Building.IsProductAt (par := 𝔉.orbPar) hN hv hu dv du b F₀ 1 (fun d' => e * splitValue d w (fun w' => gv w' K) fun w' => gu w' d' K') ∧
        faceMeasure h 𝒪 Θ hΘ b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet v.cls u.cls K K')) =
          ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos v u α ∧ α.cls.IsConn}, wt z.out • (if z.out.cls = b then F₀ z.out else 0) := by
  have : MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  have fM := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt v u
  let jn : PMatching v u → Building H 3 (δ.δ 0).δ := fun M => join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  let pt : Cl H 3 (δ.δ 0).δ → BldSpace δ := fun z => buildingClass δ z.out
  have hpt : ∀ α : Building H 3 (δ.δ 0).δ, pt α.toCl = buildingClass δ α := fun α => buildingClass_eq.2 (toCl_eq_iff.1 (toCl_out α.toCl))
  have ptinj : Injective pt := fun z z' hz => by
    rw [← toCl_out z, ← toCl_out z']; exact toCl_eq_iff.2 (buildingClass_eq.1 hz)
  -- the joined buildings
  let Z : Set (Cl H 3 (δ.δ 0).δ) := {z | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos v u α ∧ α.cls.IsConn}
  have hjoin : ∀ α : Building H 3 (δ.δ 0).δ, IsJoin le_rfl (δ.δ 0).pos v u α → α.cls.IsConn → ∃ M : PMatching v u, M.dom.Nonempty ∧ Nonempty (Iso (jn M) α) := fun α h1 h2 => by
    obtain ⟨M, ⟨f⟩⟩ := exists_join_iso (δ.δ 0).lt hv hu h1 h2
    have h3 : (jn M).cls.IsConn := (cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt) ▸ h2
    exact ⟨M, (isConn_join_iff (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt hv hu cv cu M).1 h3, ⟨f⟩⟩
  have fZ : Z.Finite := (finite_range fun M => (jn M).toCl).subset fun z ⟨α, h1, h2, h3⟩ => by
    obtain ⟨M, -, f⟩ := hjoin α h2 h3
    exact ⟨M, (toCl_eq_iff.2 f).trans h1⟩
  obtain ⟨O, hO1, hO2⟩ := (fZ.image pt).t2_separation
  -- the neighbourhoods
  have hf := hG.face
  choose W₁ o1 m1 hW using hf
  let W : Cl H 3 (δ.δ 0).δ → Set (BldSpace δ) := fun z => O (pt z) ∩ ⋂ M : PMatching v u, {p | ∀ (h1 : M.dom.Nonempty) (h2 : (jn M).cls = b), (jn M).toCl = z → p ∈ W₁ M h1 h2}
  have oW : ∀ z, IsOpen (W z) := fun z => (hO1 (pt z)).2.inter (isOpen_iInter_of_finite fun M => by
    by_cases h1 : M.dom.Nonempty ∧ (jn M).cls = b ∧ (jn M).toCl = z
    · convert o1 M h1.1 h1.2.1 using 1
      ext p; exact ⟨fun hp => hp h1.1 h1.2.1 h1.2.2, fun hp _ _ _ => hp⟩
    · convert isOpen_univ using 1
      ext p; exact ⟨fun _ => trivial, fun _ a1 a2 a3 => absurd ⟨a1, a2, a3⟩ h1⟩)
  have mW : ∀ z, pt z ∈ W z := fun z => ⟨(hO1 (pt z)).1, mem_iInter.2 fun M h1 h2 h3 => by rw [← h3, hpt]; exact m1 M h1 h2⟩
  have sW : ∀ (M : PMatching v u) (h1 : M.dom.Nonempty) (h2 : (jn M).cls = b), W (jn M).toCl ⊆ W₁ M h1 h2 := fun M h1 h2 p hp => mem_iInter.1 hp.2 M h1 h2 rfl
  have hE : ∀ M : PMatching v u, ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ (_ : M.dom.Nonempty) (_ : (jn M).cls = b), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (W (jn M).toCl ∩ joinSet v.cls u.cls K K')) ∧
        faceMeasure h 𝒪 Θ hΘ b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (W (jn M).toCl ∩ joinSet v.cls u.cls K K')) =
          (wt (jn M) : ℝ) * (e * ((geomSign (par := 𝔉.orbPar) hN M dv (RigidCount.fitTo dv du M) : ℚ) : ℝ) * splitValue d w (fun w' => gv w' K) fun w' => gu w' (RigidCount.fitTo dv du M) K') := fun M => by
    by_cases h1 : M.dom.Nonempty ∧ (jn M).cls = b
    · obtain ⟨E, e1, F, e2, e3⟩ := hW M h1.1 h1.2 _ (sW M h1.1 h1.2) (oW _) (hpt (jn M) ▸ mW _)
      exact ⟨E, e1, F, e2, fun _ _ => e3⟩
    · exact ⟨univ, univ_mem, univ, univ_mem, fun a1 a2 => absurd ⟨a1, a2⟩ h1⟩
  choose EM hE1 FM hF1 hEF using hE
  obtain ⟨E₀, a1, F₀, a2, a3⟩ := exists_nhds_isJoin hv hu cv cu hb (O := ⋃ z ∈ {z ∈ Z | z.out.cls = b}, W z) (isOpen_biUnion fun z _ => oW z) fun α h1 h2 =>
    mem_biUnion (x := α.toCl) ⟨⟨α, rfl, h1, h2 ▸ hb⟩, (cls_iso (toCl_eq_iff.1 (toCl_out α.toCl)).some le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm.trans h2⟩ (hpt α ▸ mW _)
  refine ⟨E₀ ∩ ⋂ M, EM M, inter_mem a1 (iInter_mem.2 hE1), F₀ ∩ ⋂ M, FM M, inter_mem a2 (iInter_mem.2 hF1), fun K hK K' hK' mK mK' => ?_⟩
  have key := fun M h1 h2 => hEF M h1 h2 K (hK.trans (inter_subset_right.trans (iInter_subset _ M))) K' (hK'.trans (inter_subset_right.trans (iInter_subset _ M))) mK mK'
  let _ : MeasurableSpace (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) := R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)
  let P : Cl H 3 (δ.δ 0).δ → Set (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) := fun z => bdPart R 𝒰 Λ b (wordDeg d w) (W z ∩ joinSet v.cls u.cls K K')
  have fT : {z ∈ Z | z.out.cls = b}.Finite := fZ.subset fun z hz => hz.1
  have hU : bdPart R 𝒰 Λ b (wordDeg d w) (joinSet v.cls u.cls K K') = ⋃ z ∈ fT.toFinset, P z := by
    ext q
    simp only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    refine ⟨fun hq => ?_, fun ⟨z, _, hz⟩ => hz.2⟩
    obtain ⟨v', u', α, b1, b2, b3, b4, b5, b6, b7, b8⟩ := id hq
    have h1 : α.cls = b := mem_classSet_iff.1 (b1 ▸ cls_of_bd q)
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (a3 v' u' α b2 b3 (hK b6).1 (hK' b7).1 b8 h1)
    exact ⟨z, hz, by change R.S.γ q.1 ∈ W z; rw [b1]; exact hz', hq⟩
  have hrep : ∀ z ∈ {z ∈ Z | z.out.cls = b}, ∃ M : PMatching v u, M.dom.Nonempty ∧ (jn M).cls = b ∧ (jn M).toCl = z := fun z ⟨⟨α, c1, c2, c3⟩, c4⟩ => by
    obtain ⟨M, c5, c6⟩ := hjoin α c2 c3
    have c7 : (jn M).toCl = z := (toCl_eq_iff.2 c6).trans c1
    refine ⟨M, c5, ?_, c7⟩
    rw [← c4, ← c7]
    exact cls_iso (toCl_eq_iff.1 (toCl_out (jn M).toCl)).some le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have mP : ∀ z ∈ {z ∈ Z | z.out.cls = b}, MeasurableSet (P z) := fun z hz => by
    obtain ⟨M, c1, c2, rfl⟩ := hrep z hz
    exact (key M c1 c2).1
  have dP : PairwiseDisjoint (fT.toFinset : Set (Cl H 3 (δ.δ 0).δ)) P := fun z hz z' hz' hne => by
    refine disjoint_left.2 fun q hq hq' => ?_
    exact disjoint_left.1 (hO2 (mem_image_of_mem pt ((Set.Finite.mem_toFinset _).1 hz).1) (mem_image_of_mem pt ((Set.Finite.mem_toFinset _).1 hz').1) (ptinj.ne hne)) hq.1.1 hq'.1.1
  refine ⟨hU ▸ Finset.measurableSet_biUnion _ fun z hz => mP z ((Set.Finite.mem_toFinset _).1 hz), fun γ => (wt γ : ℝ)⁻¹ * faceMeasure h 𝒪 Θ hΘ b eN eP w hm (P γ.toCl), ?_, ?_, ?_⟩
  · rintro γ γ' ⟨f⟩
    change (wt γ : ℝ)⁻¹ * _ = (wt γ' : ℝ)⁻¹ * _
    rw [wt_congr f, toCl_eq_iff.2 ⟨f⟩]
  · intro M h1 h2
    have h3 : (wt (jn M) : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt (jn M)).ne'
    change (wt (jn M) : ℝ)⁻¹ * faceMeasure h 𝒪 Θ hΘ b eN eP w hm (P (jn M).toCl) = _
    rw [(key M h1 h2).2, inv_mul_cancel_left₀ h3]
    ring
  · rw [hU, VectorMeasure.of_biUnion_finset dP fun z hz => mP z ((Set.Finite.mem_toFinset _).1 hz), finsum_mem_eq_finite_toFinset_sum _ fZ]
    refine Finset.sum_subset_zero_on_sdiff (fun z hz => (Set.Finite.mem_toFinset _).2 ((Set.Finite.mem_toFinset _).1 hz).1) (fun z hz => ?_) fun z hz => ?_
    · rw [if_neg fun hc => (Finset.mem_sdiff.1 hz).2 ((Set.Finite.mem_toFinset _).2 ⟨(Set.Finite.mem_toFinset _).1 (Finset.mem_sdiff.1 hz).1, hc⟩), smul_zero]
    · have h3 : (wt z.out : ℝ) ≠ 0 := Rat.cast_ne_zero.2 (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt z.out).ne'
      rw [if_pos ((Set.Finite.mem_toFinset _).1 hz).2]
      change _ = wt z.out • ((wt z.out : ℝ)⁻¹ * faceMeasure h 𝒪 Θ hΘ b eN eP w hm (P z.out.toCl))
      rw [toCl_out, Rat.smul_def, mul_inv_cancel_left₀ h3]

theorem splitValue_zero {gv' gu' : List τ → ℝ} (h0 : (∀ S : Finset (Fin w.length), gv' (Weyl.restrictWord w S) = 0) ∨ ∀ S : Finset (Fin w.length), gu' (Weyl.restrictWord w Sᶜ) = 0) : splitValue d w gv' gu' = 0 :=
  Finset.sum_eq_zero fun S _ => by rcases h0 with h0 | h0 <;> rw [h0 S] <;> ring

theorem splitValue_mul (c c' : ℝ) (g g' : List τ → ℝ) : splitValue d w (fun w' => c * g w') (fun w' => c' * g' w') = c * c' * splitValue d w g g' := by
  simp only [splitValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem Building.endsGood_iff (α : Building H 3 (δ.δ 0).δ) : EndsGood α ↔ AllGood α.cls.1.2.2.1 ∧ AllGood α.cls.1.2.2.2 := by
  refine ⟨fun hg => ⟨fun o ho => ?_, fun o ho => ?_⟩, fun hg => endsGood_of_inv (t := 0) (by rw [add_zero, ← α.inv_cls]; exact hg.1) (by rw [add_zero, ← α.inv_cls]; exact hg.2)⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_labels α.isBuilding.finite_neg).1 (show o ∈ α.inv.2.1 by rw [← α.inv_cls]; exact ho)
    exact hg x (Or.inr hx)
  · obtain ⟨x, hx, rfl⟩ := (mem_labels α.isBuilding.finite_pos).1 (show o ∈ α.inv.2.2 by rw [← α.inv_cls]; exact ho)
    exact hg x (Or.inl hx)

variable {odd : τ → Prop} {I : ClassIntegrals hN 𝔉.orbPar odd ℝ} {𝒪' : ClassOrientations R 𝒰 hn hR 𝔉 I.L}

open Classical in
/-- **The product formula near `(v, u)`** from the formula near each building joined from `v` and `u`. The decorations have the words of the lists `L` if all ends are good. If moreover no odd orbit occurs twice at the ends of one sign, `1/#Aut v · g_v` and `1/#Aut u · g_u` are the measures of the classes; this is used only in the sum over the distributions of the marked points. -/
theorem FaceGerm.localProduct (hG : FaceGerm h Θ hΘ hN 𝒪' b eN eP w hm e hv hu dv du gv gu) (hb : b.IsConn) (cv : v.cls.IsConn) (cu : u.cls.IsConn)
    (wv : EndsGood v → goodWord v dv.N = I.LN v.cls ∧ goodWord v dv.P = I.LP v.cls) (wu : EndsGood u → goodWord u du.N = I.LN u.cls ∧ goodWord u du.P = I.LP u.cls)
    (val : GoodEnds 𝔉.orbPar v.cls.1.2.2.1 → GoodEnds 𝔉.orbPar v.cls.1.2.2.2 → GoodEnds 𝔉.orbPar u.cls.1.2.2.1 → GoodEnds 𝔉.orbPar u.cls.1.2.2.2 →
      ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        splitValue d w (fun w' => (wt v : ℝ) * gv w' K) (fun w' => (wt u : ℝ) * gu w' du K') = splitValue d w (fun w' => classMeasure h 𝒪' Θ hΘ v.cls w' K) fun w' => classMeasure h 𝒪' Θ hΘ u.cls w' K') :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
      MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet v.cls u.cls K K')) ∧
      faceMeasure h 𝒪' Θ hΘ b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (joinSet v.cls u.cls K K')) =
        e * ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP v.cls) (I.LN u.cls) with M.dom.Nonempty ∧ I.joinCls v.cls u.cls M = b,
          (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight v.cls u.cls M : ℝ) *
            (classMeasure h 𝒪' Θ hΘ v.cls (Weyl.restrictWord w S) K * classMeasure h 𝒪' Θ hΘ u.cls (Weyl.restrictWord w Sᶜ) K') := by
  obtain ⟨E, e1, F, e2, e3⟩ := hG.sum_eq hb cv cu
  have rhs : ∀ K K', (e * ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP v.cls) (I.LN u.cls) with M.dom.Nonempty ∧ I.joinCls v.cls u.cls M = b,
          (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight v.cls u.cls M : ℝ) *
            (classMeasure h 𝒪' Θ hΘ v.cls (Weyl.restrictWord w S) K * classMeasure h 𝒪' Θ hΘ u.cls (Weyl.restrictWord w Sᶜ) K')) =
      ((∑ M : Weyl.PMatch (I.LP v.cls) (I.LN u.cls) with M.dom.Nonempty ∧ I.joinCls v.cls u.cls M = b, I.faceWeight v.cls u.cls M : ℚ) : ℝ) *
        (e * splitValue d w (fun w' => classMeasure h 𝒪' Θ hΘ v.cls w' K) fun w' => classMeasure h 𝒪' Θ hΘ u.cls w' K') := fun K K' => by
    rw [splitValue, mul_left_comm]
    refine congrArg (e * ·) ?_
    rw [Finset.mul_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun M _ => by ring
  by_cases hg : (GoodEnds 𝔉.orbPar v.cls.1.2.2.1 ∧ GoodEnds 𝔉.orbPar v.cls.1.2.2.2) ∧ GoodEnds 𝔉.orbPar u.cls.1.2.2.1 ∧ GoodEnds 𝔉.orbPar u.cls.1.2.2.2
  · obtain ⟨E', e4, F', e5, e6⟩ := val hg.1.1 hg.1.2 hg.2.1 hg.2.2
    refine ⟨E ∩ E', inter_mem e1 e4, F ∩ F', inter_mem e2 e5, fun K hK K' hK' mK mK' => ?_⟩
    obtain ⟨c1, F₀, c2, c3, c4⟩ := e3 K (hK.trans inter_subset_left) K' (hK'.trans inter_subset_left) mK mK'
    have gv' : EndsGood v := (Building.endsGood_iff v).2 ⟨hg.1.1.1, hg.1.2.1⟩
    have gu' : EndsGood u := (Building.endsGood_iff u).2 ⟨hg.2.1.1, hg.2.2.1⟩
    refine ⟨c1, ?_⟩
    rw [rhs, c4, Building.sum_join_faceWeight I hv hu cv cu gv' gu' dv du (wv gv').1 (wv gv').2 (wu gu').1 (wu gu').2 b c2 c3 (fun p _ j => ?_),
      ← e6 K (hK.trans inter_subset_right) K' (hK'.trans inter_subset_right) mK mK', splitValue_mul]
    · ring
    · have h1 := splitValue_rotated (d := d) (w := w) hG.rotated (fun w' => gv w' K) K' p j
      simp only at h1 ⊢
      rw [h1]; ring
  · refine ⟨E, e1, F, e2, fun K hK K' hK' mK mK' => ?_⟩
    obtain ⟨c1, F₀, c2, c3, c4⟩ := e3 K hK K' hK' mK mK'
    have hrot : IsRotated v du fun d' => e * splitValue d w (fun w' => gv w' K) fun w' => gu w' d' K' := fun p _ j => by
      have h1 := splitValue_rotated (d := d) (w := w) hG.rotated (fun w' => gv w' K) K' p j
      simp only at h1 ⊢
      rw [h1]; ring
    refine ⟨c1, ?_⟩
    have h0 : splitValue d w (fun w' => classMeasure h 𝒪' Θ hΘ v.cls w' K) (fun w' => classMeasure h 𝒪' Θ hΘ u.cls w' K') = 0 := splitValue_zero (by
      by_cases h1 : GoodEnds 𝔉.orbPar v.cls.1.2.2.1 ∧ GoodEnds 𝔉.orbPar v.cls.1.2.2.2
      · exact Or.inr fun S => dif_neg fun h2 => hg ⟨h1, h2.2.2⟩
      · exact Or.inl fun S => dif_neg fun h2 => h1 h2.2.2)
    rw [rhs, h0, c4, mul_zero, mul_zero]
    by_cases h1 : EndsGood v ∧ EndsGood u
    · have h2 := (Building.endsGood_iff v).1 h1.1
      have h3 := (Building.endsGood_iff u).1 h1.2
      rw [Building.sum_join_faceWeight I hv hu cv cu h1.1 h1.2 dv du (wv h1.1).1 (wv h1.1).2 (wu h1.2).1 (wu h1.2).2 b c2 c3 hrot, I.sum_faceWeight_eq_zero_of_not_goodEnds _ _ _ h2.1 h2.2 h3.1 h3.2 hg, Rat.cast_zero, zero_mul, zero_mul]
    · exact Building.sum_join_eq_zero hN hv hu cv cu h1 dv du b eN.1 eP.1 c2 c3 hrot

end Face

end SFT
