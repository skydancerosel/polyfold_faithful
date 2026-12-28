import SFT.MarkedInvariance.UnionGermInteg
import SFT.MarkedInvariance.SphereFactor
import SFT.MarkedInvariance.ValueSets

/-!
# The formula near one object over a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5.

* `UnionCuts.eventually_valueSet`: near `x` the value of the sphere of a solution is that of its parts.
* **`UnionPerturbation.unionGermFormula`**: near an object `x` over a union `x₁ ⊔ x₂ ⊔ c` the integral of the form `τ ∧ Ω_w`, times the integral at the constant sphere `c`, is the signed sum over the splittings of the word `w` of the products of the integrals near the objects over `x₁ ⊔ c` and `x₂ ⊔ c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {e : E ≃L[ℝ] Par k}

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)

/-- The signs of the exchange and of the constant sphere cancel. -/
theorem cancel_signs {I I₂ S s σ a b : ℝ} (h : I * I₂ = a * (b * (s * σ)) * S) (h1 : a * b = 1) (h2 : σ * σ = 1) : σ * I₂ * I = s * S := by
  linear_combination σ * h + s * S * σ ^ 2 * h1 + s * S * h2

/-- An open set is a Borel set. -/
theorem borel_of_isOpen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsOpen A) : MeasurableSet[borel X] A := MeasurableSpace.measurableSet_generateFrom hA

/-- A product of Borel sets is a Borel set. -/
theorem borel_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} (hA : MeasurableSet[borel X] A) (hB : MeasurableSet[borel Y] B) : MeasurableSet[borel (X × Y)] (A ×ˢ B) :=
  @MeasurableSet.inter _ (borel (X × Y)) _ _ (continuous_fst.borel_measurable hA) (continuous_snd.borel_measurable hB)

/-- The local integral depends only on the part of the set on the sheets. -/
theorem localInteg_congr_sheets {a : BClass H} {m : ℕ} {x₀ : R.S.A.X.PObj.Level 1} (C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x₀)) (α : R.S.A.baseEP.X.epForms m) (hm : m ≠ 0) {D D' : Set R.S.A.Obj}
    (hD : ∀ i, ∀ a ∈ C.M i, a ∈ D ↔ a ∈ D') : localInteg C α D = localInteg C α D' :=
  Finset.sum_congr rfl fun i _ => congrArg _ (partInteg_congr (A := R.S.A.baseEP) hm _ _ _ _ (hD i))

include h hP hn hR hs hz in
/-- Near `x` the value of the sphere of a solution is that of its parts. -/
theorem UnionCuts.eventually_valueSet {q₁ q₀ : Q} {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) (K : ∀ b : Fin 3, SphereCoords R 𝒰 Λ e q₁ q₀ (C.F.xb b)) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), IsOneSol R 𝒰 Λ a → ∀ b, IsOneSol R 𝒰 Λ (C.cut b a) ∧ ∀ V : Set Q, R.g (C.cut b a) ∈ valueSet δ V ↔ R.g a ∈ valueSet δ V := by
  filter_upwards [C.eventually_values h hP hn hR (fun _ hγ => mem_markedSet.1 (hs hγ.1)) K] with a h1 hsol b
  obtain ⟨-, -, -, gs, h2⟩ := h1 hsol
  obtain ⟨γ, hγm, q, g1, g2, g3, g4, -⟩ := hsol.exists_value hs hz
  obtain ⟨γ', g1', -, g3'⟩ := gs b
  refine ⟨gs b, fun V => ?_⟩
  have e1 : R.g a ∈ valueSet δ V ↔ q ∈ V := g1 ▸ mem_valueSet_iff' hγm g4
  have e2 : R.g (C.cut b a) ∈ valueSet δ V ↔ q ∈ V := g1' ▸ mem_valueSet_iff' (mem_markedSet.1 (hs g3'.1)) (((h2 γ q g1 g4).2 b).2 γ' g1')
  exact e2.trans e1.symm

variable (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hN : H.IsNondegenerate) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}
  (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

include h hP hs hz hz₀ hL in
set_option maxHeartbeats 12800000 in
-- the sheets, the coordinates and the forms at four objects
/-- **The formula near one object over a union.** -/
theorem UnionPerturbation.unionGermFormula (hco : HasSphereCoords R 𝒰 Λ e) (hfs : HasFormSplit R 𝒰 Λ hρ Θ β η e) (q₀ : Q) : UnionGermFormula (Λ := Λ) hN 𝒪 hρ Θ β hΘ hβ η hη q₀ := by
  classical
  intro α hm W₁ W₂ hW ht hα hok q hq x hxs hx f w p p' hpp C hC hCm C₀ hC₀ hCm₀ C₁ hC₁ hCm₁ C₂ hC₂ hCm₂ hx0 hx1
  have hkE : k = Module.finrank ℝ E := by rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hk : 0 < k := by have := H.dim; omega
  have hmk : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked := fun _ hγ => mem_markedSet.1 (hs hγ.1)
  obtain ⟨ix, ic, cc⟩ := f.mem_indexClassPart h hP hn hR hα hx hz e hpp hx0 hx1
  obtain ⟨s₁, s₂⟩ := (hP.parts f.top hW).1 hα
  have sc := hP.inter f.top hW hα
  -- the coordinates at the parts
  have hsm : ∀ b, R.S.A.X.PObj.levelVal 1 (f.F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => by rw [← f.cut_x b]; exact mem_smoothSet_of_isScSmoothOn (f.smooth_cut b) f.mem hxs
  have hK : ∀ b : Fin 3, Nonempty (SphereCoords R 𝒰 Λ e q q₀ (f.F.xb b)) := fun b => by
    match b with
    | 0 => exact hco _ s₁ rfl q q q₀ (hasMarkValue_part _ hq) (mem_chart_source E q) _ (hsm 0) f.left
    | 1 => exact hco _ s₂ rfl q q q₀ (hasMarkValue_part _ hq) (mem_chart_source E q) _ (hsm 1) f.right
    | 2 => exact hco _ sc rfl q q q₀ (hasMarkValue_part _ hq) (mem_chart_source E q) _ (hsm 2) f.common
  obtain ⟨K⟩ : Nonempty (∀ b : Fin 3, SphereCoords R 𝒰 Λ e q q₀ (f.F.xb b)) := ⟨fun b => (hK b).some⟩
  obtain ⟨ϑ, A, r1, r2, r3⟩ := hfs q q₀
  have hsol₀ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (f.F.xb 0)) := ⟨_, f.left, rfl, s₁⟩
  have hsol₁ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (f.F.xb 1)) := ⟨_, f.right, rfl, s₂⟩
  have hsol₂ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (f.F.xb 2)) := ⟨_, f.common, rfl, sc⟩
  have h3 : (Building.part (hW.isPart_inter f.top)).data.mark.ncard = 3 := by rw [← cls_marks, cc]; rfl
  -- the constant sphere
  obtain ⟨σ, hσ, Y₂, hY₂, hxY₂, -, hfac, 𝒜₂, h𝒜₂, k2⟩ := h.exists_sphere_factor hz₀ hn hR hs hz (K 2) hsol₂ (by rw [f.common]; exact mem_classSet_iff.2 cc) ⟨_, q, f.common, hmk _ sc, hasMarkValue_part _ hq, rfl⟩ C₂ hC₂ hCm₂
    (α := ⟨sphereBlockForm R hρ Θ β η [], sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη []⟩) (r1 _ (K 2) []) (r2 _ (K 2) _ (K 2).mem_V hsol₂ _ f.common h3)
  have hul := unionListSign_eq hN hL hok (hW.ends_add f.top).1 (hW.ends_add f.top).2
  have hε : ((-1 : ℝ) ^ (p * k) * (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls * σ : ℚ)) = 1 ∨ ((-1 : ℝ) ^ (p * k) * (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls * σ : ℚ)) = -1 := by
    rcases neg_one_pow_eq_or ℝ (p * k) with e1 | e1 <;> rcases hul with e2 | e2 <;> rcases hσ with e3 | e3 <;> simp [e1, e2, e3]
  have hdeg := fun S : Finset (Fin w.length) => wordDeg_restrictWord_add d w S
  -- the sheets
  obtain ⟨N⟩ := f.exists_unionSheets (K := K) (S := C) (S₁ := C₁) (S₀ := C₀) (p := p) (p' := p') C₂ h hP hmk hz hN hL 𝒪 hα hok hxs hx hk (by omega) (by omega) hC hC₁ hC₀ hC₂ (hCm (by omega)) (hCm₁ (by omega)) (hCm₀ (by omega)) ix
    (fun b => by
      match b with
      | 0 => exact hx0
      | 1 => exact hx1
      | 2 => exact ic) (hCm₂ (Nat.add_pos_left hk _)) hY₂ hxY₂ hfac hε rfl
    ((r3 α hm W₁ W₂ hW hα x f (K 0) (K 1) w).and ((f.eventually_valueSet h hP hn hR hs hz K).and (f.eventually_fst_eq K h hP hn hR hmk hz))) (eventually_all.2 fun S : Finset (Fin w.length) => r1 _ (K 1) (Weyl.restrictWord w Sᶜ)) (eventually_all.2 fun S : Finset (Fin w.length) => r1 _ (K 0) (Weyl.restrictWord w S))
  obtain ⟨Z₁, hZ₁, Z₀, hZ₀, main⟩ := N.exists_localInteg
  obtain ⟨A₁, hA₁, B₁, hB₁, sZ₁⟩ := mem_nhds_prod_iff.1 hZ₁
  obtain ⟨A₀, hA₀, B₀, hB₀, sZ₀⟩ := mem_nhds_prod_iff.1 hZ₀
  -- the sets in the coordinates
  obtain ⟨Y₁, hY₁, hxY₁, hYV₁, -, 𝒜₁, h𝒜₁, box₁⟩ := (K 1).exists_box hs hz hsol₁ ⟨_, q, f.right, hmk _ s₂, hasMarkValue_part _ hq, rfl⟩ N.hV₁ N.mem₁ (N.sub₁'.trans inter_subset_right) hA₁ hB₁
  obtain ⟨Y₀, hY₀, hxY₀, hYV₀, -, 𝒜₀, h𝒜₀, box₀⟩ := (K 0).exists_box hs hz hsol₀ ⟨_, q, f.left, hmk _ s₁, hasMarkValue_part _ hq, rfl⟩ N.hV₀ N.mem₀ (N.sub₀'.trans inter_subset_right) hA₀ hB₀
  have hcont : ∀ b, ContinuousOn (f.cut b) N.V := fun b => (f.smooth_cut b).continuousOn.mono (N.sub'.trans inter_subset_right)
  have hopen : ∀ b {Y : Set R.S.A.Obj}, IsOpen Y → IsOpen (N.V ∩ f.cut b ⁻¹' Y) := fun b Y hY => (hcont b).isOpen_inter_preimage N.hV hY
  refine ⟨(N.V ∩ f.cut 1 ⁻¹' Y₁) ∩ (N.V ∩ f.cut 0 ⁻¹' Y₀), ((hopen 1 hY₁).inter (hopen 0 hY₀)).mem_nhds ⟨⟨N.mem, by rw [mem_preimage, f.cut_x]; exact hxY₁⟩, N.mem, by rw [mem_preimage, f.cut_x]; exact hxY₀⟩, Y₀, hY₀.mem_nhds hxY₀, Y₁, hY₁.mem_nhds hxY₁, Y₂, hY₂.mem_nhds hxY₂,
    𝒜₁ ∩ 𝒜₀ ∩ 𝒜₂, inter_mem (inter_mem h𝒜₁ h𝒜₀) h𝒜₂, univ, univ_mem, univ, univ_mem, (hopen 1 hY₁).inter (hopen 0 hY₀), hY₀, hY₁, hY₂, fun V hV V' hV' K₀ _ K₁ _ mV mV' mK₀ mK₁ => ?_⟩
  obtain ⟨T₁, sT₁, mT₁, -, b1⟩ := box₁ K₁ mK₁
  obtain ⟨T₀, sT₀, mT₀, -, b0⟩ := box₀ K₀ mK₀
  obtain ⟨c1, c2, D₁, d1, d2, d3, d4⟩ := b1 V (fun _ h => (hV h).1.1) mV
  obtain ⟨c1', c2', D₀, d1', d2', d3', d4'⟩ := b0 V' (fun _ h => (hV' h).1.2) mV'
  obtain ⟨-, -, D₀', e1, e2, e3, e4⟩ := b0 V (fun _ h => (hV h).1.2) mV
  obtain ⟨i2, j2⟩ := k2 V' (fun _ h => (hV' h).2) mV'
  have hsol' : ∀ i, ∀ a ∈ C.M i ∩ N.V, IsOneSol R 𝒰 Λ a := N.sol
  have hmain := main (r := Finset (Fin w.length)) (fun S => wordDeg d (Weyl.restrictWord w Sᶜ)) (fun S => wordDeg d (Weyl.restrictWord w S)) (fun S => (hdeg S).trans hpp.symm) (fun S => by have := hdeg S; omega) (fun S => (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S)) ϑ (fun S => A _ (K 1) (Weyl.restrictWord w Sᶜ)) (fun S => A _ (K 0) (Weyl.restrictWord w S))
    (ζ := ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩) (ζ₁ := fun S => ⟨sphereBlockForm R hρ Θ β η (Weyl.restrictWord w Sᶜ), sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη _⟩) (ζ₀ := fun S => ⟨sphereBlockForm R hρ Θ β η (Weyl.restrictWord w S), sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη _⟩)
    (fun y hyV hsy L hL v hv => by
      refine ((N.sub hyV).1 y rfl hsy L hL v hv).trans ?_
      rw [alt_sum_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [dif_pos (by have := hdeg S; omega), AlternatingMap.smul_apply, smul_eq_mul]
      rfl)
    (fun S y hyV hsy L hL v hv => N.sub₁ hyV S y rfl hsy L hL v hv) (fun S y hyV hsy L hL v hv => N.sub₀ hyV S y rfl hsy L hL v hv)
    (A₁ := (valueChart e q '' V) ×ˢ T₁) (V' := valueChart e q '' V') (T₀ := T₀) (D := (N.V ∩ f.cut 1 ⁻¹' D₁) ∩ (N.V ∩ f.cut 0 ⁻¹' D₀')) (D₁ := D₁) (D₀ := D₀) ((prod_mono c1 sT₁).trans sZ₁) ((prod_mono c1' sT₀).trans sZ₀)
    (borel_prod (by rw [← BorelSpace.measurable_eq]; exact c2) mT₁) (borel_prod (by rw [← BorelSpace.measurable_eq]; exact c2') mT₀)
    (@MeasurableSet.inter _ (borel R.S.A.Obj) _ _ (borel_inter_preimage (borel_of_isOpen N.hV) (hcont 1) d1) (borel_inter_preimage (borel_of_isOpen N.hV) (hcont 0) e1)) d1 d1' (fun a ha => ha.1.1) d2 d2'
    (fun i a ha => by
      have h1 := d3 (f.cut 1 a) (N.cut₁ a ha.2)
      have h2 := e3 (f.cut 0 a) (N.cut₀ a ha.2)
      have h4 := (N.sub ha.2).2.2 (hsol' i a ha) 0
      constructor
      · rintro ⟨⟨-, h5⟩, -, h6⟩
        exact ⟨h1.1 h5, (h2.1 h6).2⟩
      · rintro ⟨h5, h6⟩
        exact ⟨⟨ha.2, h1.2 h5⟩, ha.2, h2.2 ⟨by rw [h4]; exact h5.1, h6⟩⟩)
    (fun i a ha => d3 a ha.2) (fun i a ha => d3' a ha.2) i2
  -- the sets agree on the sheets
  have g0 : localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ {a ∈ (N.V ∩ f.cut 1 ⁻¹' Y₁) ∩ (N.V ∩ f.cut 0 ⁻¹' Y₀) | R.g a ∈ valueSet δ V ∧ R.g (f.cutAt 0 a) ∈ normalSet q₀ K₀ ∧ R.g (f.cutAt 1 a) ∈ normalSet q₀ K₁} =
      localInteg C ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ ((N.V ∩ f.cut 1 ⁻¹' D₁) ∩ (N.V ∩ f.cut 0 ⁻¹' D₀')) := by
    refine localInteg_congr_sheets C _ (by omega) fun i a ha => ?_
    by_cases haV : a ∈ N.V
    · have h1 := (N.sub haV).2.1 (hsol' i a ⟨ha, haV⟩)
      have h4 := d4 (f.cut 1 a) fun _ => (h1 1).1
      have h5 := e4 (f.cut 0 a) fun _ => (h1 0).1
      rw [(h1 1).2 V] at h4
      rw [(h1 0).2 V] at h5
      constructor
      · rintro ⟨⟨⟨-, h6⟩, -, h7⟩, h8, h9, h10⟩
        exact ⟨⟨haV, h4.2 ⟨h6, h8, h10⟩⟩, haV, h5.2 ⟨h7, h8, h9⟩⟩
      · rintro ⟨⟨-, h6⟩, -, h7⟩
        obtain ⟨h8, h9, h10⟩ := h4.1 h6
        obtain ⟨h11, -, h12⟩ := h5.1 h7
        exact ⟨⟨⟨haV, h8⟩, haV, h11⟩, h9, h12, h10⟩
    · exact ⟨fun h6 => absurd h6.1.1.1 haV, fun h6 => absurd h6.1.1 haV⟩
  have g1 : ∀ ζ : R.S.A.baseEP.X.epForms (k + p'), localInteg C₁ ζ {a ∈ Y₁ | R.g a ∈ valueSet δ V ∧ R.g a ∈ normalSet q₀ K₁} = localInteg C₁ ζ D₁ := fun ζ =>
    localInteg_congr_sheets C₁ ζ (by omega) fun i a ha => (d4 a fun haV => N.sol₁ i a ⟨ha, haV⟩).symm
  have g2 : ∀ ζ : R.S.A.baseEP.X.epForms (k + p), localInteg C₀ ζ {a ∈ Y₀ | R.g a ∈ valueSet δ V' ∧ R.g a ∈ normalSet q₀ K₀} = localInteg C₀ ζ D₀ := fun ζ =>
    localInteg_congr_sheets C₀ ζ (by omega) fun i a ha => (d4' a fun haV => N.sol₀ i a ⟨ha, haV⟩).symm
  refine (congrArg₂ (· * ·) j2 g0).trans ?_
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  have hkp : (-1 : ℝ) ^ (k * p) * (-1 : ℝ) ^ (p * k) = 1 := by rw [mul_comm p k, ← mul_pow]; norm_num
  refine (cancel_signs (hmain.trans (by rw [Rat.cast_mul])) hkp hσ2).trans (congrArg _ (Finset.sum_congr rfl fun S _ => ?_))
  by_cases hS : wordDeg d (Weyl.restrictWord w S) = p ∧ wordDeg d (Weyl.restrictWord w Sᶜ) = p'
  · rw [dif_pos hS, dif_pos hS, g1, g2, mul_comm (localInteg C₀ _ _)]
    rfl
  · rw [dif_neg hS, dif_neg hS]

end SFT
