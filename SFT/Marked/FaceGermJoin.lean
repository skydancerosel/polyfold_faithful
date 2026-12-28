import SFT.Marked.JoinFormula
import SFT.Marked.FaceIndex
import SFT.Marked.FormSplit

/-!
# The formula near each building joined from two solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4.

* `splitValue_eq_sum_of_degrees`, `splitValue_eq_zero_of_degrees`: the sum over the distributions of the marked points, if the numbers for the two floors are `0` except in one degree each.
* `exists_faceMeasure_floorNumber`: the boundary measure near a joined building, if its dimension is the degree of the form plus one.
* **`faceGerm`**: the structure `FaceGerm`, with numbers for `v` and for `u` which do not depend on the joined building.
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
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {τ : Type*} {d : τ → ℕ} {Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)} {hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)}

/-! ## 1. Two facts on the sum over the distributions -/

/-- One neighbourhood for finitely many conditions. -/
theorem exists_nhds_family {ι X : Type*} [Finite ι] [TopologicalSpace X] {a : X} {P : ι → Prop} {Q₀ : ∀ i, P i → Set X → Prop} (h : ∀ i hi, ∃ E ∈ 𝓝 a, ∀ K ⊆ E, Q₀ i hi K) : ∃ E ∈ 𝓝 a, ∀ i hi, ∀ K ⊆ E, Q₀ i hi K := by
  have h' : ∀ i, ∃ E ∈ 𝓝 a, ∀ hi, ∀ K ⊆ E, Q₀ i hi K := fun i => by
    by_cases hi : P i
    · obtain ⟨E, h1, h2⟩ := h i hi
      exact ⟨E, h1, fun _ => h2⟩
    · exact ⟨univ, univ_mem, fun h1 => absurd h1 hi⟩
  choose E h1 h2 using h'
  exact ⟨⋂ i, E i, iInter_mem.2 h1, fun i hi K hK => h2 i hi K (hK.trans (iInter_subset _ i))⟩

section Degrees

variable {w : List τ} {gv gu : List τ → ℝ} {p q : ℕ} (zv : ∀ w' : List τ, wordDeg d w' ≠ q → gv w' = 0) (zu : ∀ w' : List τ, wordDeg d w' ≠ p → gu w' = 0)
include zv zu

open Classical in
/-- **The sum over the distributions of the marked points with the degrees `p`, `q`** is the sum over all distributions. -/
theorem splitValue_eq_sum_of_degrees (e g : ℚ) {A : Finset (Fin w.length) → ℝ} {f : ∀ I : Finset (Fin w.length), (wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q) → ℝ} (hA : ∀ I, A I = (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I))
    (hf : ∀ I hI, f I hI = gu (Weyl.restrictWord w Iᶜ) * gv (Weyl.restrictWord w I)) :
    (((-1) ^ (p + 1) * (e * g) : ℚ) : ℝ) * (∑ I, if hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q then A I * f I hI else 0) = (e : ℝ) * (g : ℝ) * splitValue d w gv gu := by
  rw [splitValue, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q
  · rw [dif_pos hI, hf, hA, hI.1, add_comm 1 p]
    push_cast
    ring
  · rw [dif_neg hI, mul_zero]
    rcases not_and_or.1 hI with h1 | h1
    · rw [zu _ h1]; ring
    · rw [zv _ h1]; ring

theorem splitValue_eq_zero_of_degrees (hpq : p + q ≠ wordDeg d w) : splitValue d w gv gu = 0 := Finset.sum_eq_zero fun S _ => by
  have h1 := wordDeg_restrictWord_add d w S
  by_cases h2 : wordDeg d (Weyl.restrictWord w S) = q
  · rw [zu _ (by omega)]; ring
  · rw [zv _ h2]; ring

end Degrees

/-! ## 2. The formula -/

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {v u : Building H 3 (δ.δ 0).δ} {L : Multiset (OrbitsStar H) → List (Good H)}

set_option maxHeartbeats 12800000 in
/-- **The boundary measure near a joined building**, if the sum of the dimensions at the floors is the degree of the form. -/
theorem exists_faceMeasure_floorNumber (hN : H.IsNondegenerate) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) {b : BClass H} (hb : b.IsConn) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ) (hm : 0 < wordDeg d w)
    (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (sv : IsSolutionFor 𝒰 Λ v) (su : IsSolutionFor 𝒰 Λ u) (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u)
    {xv xu : R.S.A.X.PObj.Level 1} {Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)} {Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)} (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu)))
    (hgv : R.g (R.S.A.X.PObj.levelVal 1 xv) = buildingClass δ v) (hgu : R.g (R.S.A.X.PObj.levelVal 1 xu) = buildingClass δ u) (hsv : R.S.A.X.PObj.levelVal 1 xv ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 xu ∈ R.S.A.X.PObj.smoothSet)
    (M : PMatching v u) (hbe : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = b) {p q : ℕ} (hpq : p + q = wordDeg d w) (hiu : HasInd R u ((p : ℤ) + 1)) (hiv : HasInd R v ((q : ℤ) + 1)) :
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 b (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ joinSet v.cls u.cls K K')) ∧
        faceMeasure h 𝒪 Θ hΘ b eN eP w hm (bdPart R 𝒰 Λ b (wordDeg d w) (W ∩ joinSet v.cls u.cls K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * (((ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L b.1.2.2.1) (L b.1.2.2.2) : ℚ) : ℝ) * ((geomSign (par := 𝔉.orbPar) hN M dv (RigidCount.fitTo dv du M) : ℚ) : ℝ) *
            splitValue d w (fun w' => floorNumber hn hR 𝔉 𝒰 Λ Tv fv hsv dv (evalEp Θ hΘ w') dv K) fun w' => floorNumber hn hR 𝔉 𝒰 Λ Tu fu hsu du (evalEp Θ hΘ w') (RigidCount.fitTo dv du M) K') := by
  classical
  obtain ⟨yu, yv, Su, Sv, gu, gv, key⟩ := h.exists_faceMeasure_join hn hR Θ hΘ hN hL 𝒪 hv hu M cv cu sv su hb hbe eN eP
  obtain ⟨kv, ku, key⟩ := key dv (RigidCount.fitTo dv du M) (RigidCount.fits_fitTo dv du M)
  have iu := h.mem_indexClassPart_of_solution hn hR su hiu gu
  have iv := h.mem_indexClassPart_of_solution hn hR sv hiv gv
  have cou : IsContOver (hn := hn) (hR := hR) (Su.V ∩ indexClassPart R 𝒰 u.cls p) (chartOr hn hR 𝔉 Su Su.mem ((RigidCount.fitTo dv du M).map ku)) := (isContOn_chartOr hn hR Su Su.mem _).mono ((isContOn_chartOr hn hR Su Su.mem ((RigidCount.fitTo dv du M).map ku)).1.inter (h.isOpen_indexClassPart p)) inter_subset_left
  have cov : IsContOver (hn := hn) (hR := hR) (Sv.V ∩ indexClassPart R 𝒰 v.cls q) (chartOr hn hR 𝔉 Sv Sv.mem (dv.map kv)) := (isContOn_chartOr hn hR Sv Sv.mem _).mono ((isContOn_chartOr hn hR Sv Sv.mem (dv.map kv)).1.inter (h.isOpen_indexClassPart q)) inter_subset_left
  obtain ⟨Cu, hCu⟩ := h.exists_localStructure cou inter_subset_right subset_rfl ⟨Su.mem, iu⟩ (h.modelTheta_pos hn hR su gu)
  obtain ⟨Cv, hCv⟩ := h.exists_localStructure cov inter_subset_right subset_rfl ⟨Sv.mem, iv⟩ (h.modelTheta_pos hn hR sv gv)
  obtain ⟨W₁, o1, m1, hW⟩ := key w hm hpq hiu hiv Cu (fun _ i => FormEval.sheets_subset_msheets (hCu.sheets i)) hCu.represents Cv (fun _ i => FormEval.sheets_subset_msheets (hCv.sheets i)) hCv.represents
  have nu := fun (I : Finset (Fin w.length)) (hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q) => h.exists_floorValue_eq Tu fu hsu du su hgu gu cou ⟨Su.mem, iu⟩ iu hCu (orAt_chartOr Su ku (RigidCount.fitTo dv du M)) (castForm hI.1 (evalEp Θ hΘ (Weyl.restrictWord w Iᶜ)))
  have nv := fun (I : Finset (Fin w.length)) (hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q) => h.exists_floorValue_eq Tv fv hsv dv sv hgv gv cov ⟨Sv.mem, iv⟩ iv hCv (orAt_chartOr Sv kv dv) (castForm hI.2 (evalEp Θ hΘ (Weyl.restrictWord w I)))
  obtain ⟨F, f1, f2⟩ := exists_nhds_family nu
  obtain ⟨E, e1, e2⟩ := exists_nhds_family nv
  refine ⟨W₁, o1, m1, fun W hW₁ oW mW => ?_⟩
  obtain ⟨D, d1, D', d2, hD⟩ := hW W hW₁ oW mW
  refine ⟨D ∩ E, inter_mem d1 e1, D' ∩ F, inter_mem d2 f1, fun K hK K' hK' mK mK' => ?_⟩
  obtain ⟨r1, r2⟩ := hD K (hK.trans inter_subset_left) K' (hK'.trans inter_subset_left) mK mK'
  refine ⟨r1, r2.trans (congrArg _ ?_)⟩
  refine splitValue_eq_sum_of_degrees (p := p) (q := q) (fun w' hw => floorNumber_eq_zero_of_index (fun h1 => hw (h.dim_eq_of_mem hn hR sv hiv hgv h1)) _ _) (fun w' hw => floorNumber_eq_zero_of_index (fun h1 => hw (h.dim_eq_of_mem hn hR su hiu hgu h1)) _ _) _ _ (fun _ => rfl) fun I hI => ?_
  rw [f2 I hI K' (hK'.trans inter_subset_right) mK', e2 I hI K (hK.trans inter_subset_right) mK, floorNumber_castForm, floorNumber_castForm]

set_option maxHeartbeats 12800000 in
/-- **The formula near each building joined from `v` and `u`**, with the numbers `floorNumber`. -/
theorem faceGerm (hN : H.IsNondegenerate) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) {b : BClass H} (hb : b.IsConn) (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ) (hm : 0 < wordDeg d w)
    (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (sv : IsSolutionFor 𝒰 Λ v) (su : IsSolutionFor 𝒰 Λ u) (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u)
    {xv xu : R.S.A.X.PObj.Level 1} {Tv : ChartTriv R (R.S.A.X.PObj.levelVal 1 xv)} {Tu : ChartTriv R (R.S.A.X.PObj.levelVal 1 xu)} (fv : Building.Iso v (Tv.bld (R.S.A.X.PObj.levelVal 1 xv))) (fu : Building.Iso u (Tu.bld (R.S.A.X.PObj.levelVal 1 xu)))
    (hgv : R.g (R.S.A.X.PObj.levelVal 1 xv) = buildingClass δ v) (hgu : R.g (R.S.A.X.PObj.levelVal 1 xu) = buildingClass δ u) (hsv : R.S.A.X.PObj.levelVal 1 xv ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 xu ∈ R.S.A.X.PObj.smoothSet) :
    FaceGerm h Θ hΘ hN 𝒪 b eN eP w hm ((ClassIntegrals.endSign (vars hN 𝔉.orbPar) (L b.1.2.2.1) (L b.1.2.2.2) : ℚ) : ℝ) hv hu dv du
      (fun w' K => floorNumber hn hR 𝔉 𝒰 Λ Tv fv hsv dv (evalEp Θ hΘ w') dv K) (fun w' d' K' => floorNumber hn hR 𝔉 𝒰 Λ Tu fu hsu du (evalEp Θ hΘ w') d' K') := by
  refine ⟨fun w' K' => isRotated_floorNumber _ _, fun M hM hbe => ?_⟩
  obtain ⟨p, hiu⟩ := h.exists_dim hn hR su
  obtain ⟨q, hiv⟩ := h.exists_dim hn hR sv
  by_cases hpq : p + q = wordDeg d w
  · exact h.exists_faceMeasure_floorNumber hN hL 𝒪 hb eN eP w hm hv hu cv cu sv su dv du fv fu hgv hgu hsv hsu M hbe hpq hiu hiv
  · subst hbe
    have hα := (h.isSolutionFor_join hv hu (not_isTrivialCyl_of_conn hv cv) (not_isTrivialCyl_of_conn hu cu) sv su M).1
    obtain ⟨W₁, o1, m1, hW⟩ := h.exists_bdPart_eq_empty hn hR hα (h.hasInd_join hn hR hv hu cv cu sv su M hiu hiv) (m := wordDeg d w) (by omega)
    refine ⟨W₁, o1, m1, fun W hW₁ _ _ => ⟨univ, univ_mem, univ, univ_mem, fun K _ K' _ _ _ => ?_⟩⟩
    rw [hW _ (inter_subset_left.trans hW₁)]
    refine ⟨@MeasurableSet.empty _ (_), ?_⟩
    rw [VectorMeasure.empty, splitValue_eq_zero_of_degrees (p := p) (q := q) (fun w' hw => floorNumber_eq_zero_of_index (fun h1 => hw (h.dim_eq_of_mem hn hR sv hiv hgv h1)) _ _) (fun w' hw => floorNumber_eq_zero_of_index (fun h1 => hw (h.dim_eq_of_mem hn hR su hiu hgu h1)) _ _) hpq]
    ring

end ConsistentPerturbation

end SFT
