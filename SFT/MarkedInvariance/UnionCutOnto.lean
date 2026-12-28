import SFT.MarkedInvariance.UnionGermFormula
import SFT.MarkedInvariance.FormSplitPerturbation

/-!
# The parts of the solutions near a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.3 and 9.5.

* `Sheet.eventually_mem_of_swap`: if the weighted oriented tangents of the sheets `Nᵢ × ℝᵏ` and `M₁ × M₀` agree near a point, up to a sign, then near this point the products `M₁ × M₀` lie in the union of the `Nᵢ × ℝᵏ`.
* `PerturbationOver.exists_classStructure`: the local structures of the solutions in a class with good ends.
* **`UnionCuts.exists_of_parts`**: let `x` lie over a union `x₁ ⊔ x₂ ⊔ c`. Two solutions near the objects over `x₁ ⊔ c` and `x₂ ⊔ c` with the same value of the sphere are the parts of a solution near `x`.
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

/-- **Near one point the products of the sheets at the two parts lie in the sheets `Nᵢ × ℝᵏ`.** -/
theorem Sheet.eventually_mem_of_swap {G₁ G₀ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] {k m a b : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    (h : m + k = a + b) (N : ι → Sheet ((Par k × G₁) × G₀) m) (σ : ι → ℝ) (M₁ : κ → Sheet (Par k × G₁) a) (τ₁ : κ → ℝ) (M₀ : κ' → Sheet (Par k × G₀) b) (τ₀ : κ' → ℝ) {z₁ : Par k × G₁} {z₀ : Par k × G₀}
    (hN : ∀ i, (N i).RegularAt (z₁, z₀.2)) (hM₁ : ∀ k, (M₁ k).RegularAt z₁) (hM₀ : ∀ j, (M₀ j).RegularAt z₀) (hτ₁ : ∀ k, 0 < τ₁ k) (hτ₀ : ∀ j, 0 < τ₀ j) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ᶠ y in 𝓝 ((z₁, z₀.2), z₀.1), y.1 ∈ ⋃ i, (N i).carrier → tangentWeight (fun i => (((N i).prod (full k)).map (swapE k G₁ G₀)).cast h) σ (swapE k G₁ G₀ y) = tangentWeight (fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (fun x => τ₁ x.1 * τ₀ x.2) (swapE k G₁ G₀ y))
    (hw₀ : tangentWeight (fun i => (((N i).prod (full k)).map (swapE k G₁ G₀)).cast h) σ (z₁, z₀) = tangentWeight (fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (fun x => τ₁ x.1 * τ₀ x.2) (z₁, z₀)) :
    ∀ᶠ y in 𝓝 (z₁, z₀), ∀ j l, y.1 ∈ (M₁ j).carrier → y.2 ∈ (M₀ l).carrier → ∃ i, (y.1, y.2.2) ∈ (N i).carrier := by
  have hz : swapE k G₁ G₀ ((z₁, z₀.2), z₀.1) = (z₁, z₀) := rfl
  have h0 := eventually_all.2 fun x : κ × κ' => eventually_mem_iUnion (A := fun i => (((N i).prod (full k)).map (swapE k G₁ G₀)).cast h) (σ := σ) (B := fun x : κ × κ' => ((M₁ x.1).prod (M₀ x.2)).signed hε) (τ := fun x => τ₁ x.1 * τ₀ x.2) (z₀ := (z₁, z₀))
    (fun i => hz ▸ (((hN i).prod (regularAt_full z₀.1)).map (swapE k G₁ G₀)).cast h) (fun x => ((hM₁ x.1).prod (hM₀ x.2)).signed hε) (fun x => mul_pos (hτ₁ x.1) (hτ₀ x.2)) hw₀ (by
      have h1 : Tendsto (swapE k G₁ G₀).symm (𝓝 (z₁, z₀)) (𝓝 ((z₁, z₀.2), z₀.1)) := by
        have h2 := (swapE k G₁ G₀).symm.continuous.tendsto (z₁, z₀)
        rwa [← hz, (swapE k G₁ G₀).symm_apply_apply, hz] at h2
      filter_upwards [h1.eventually hw] with y hy hyU
      obtain ⟨i, hi⟩ := mem_iUnion.1 hyU
      rw [carrier_cast, carrier_map] at hi
      obtain ⟨w, hw', rfl⟩ := hi
      rw [carrier_prod] at hw'
      rw [(swapE k G₁ G₀).symm_apply_apply] at hy
      exact hy (mem_iUnion.2 ⟨i, hw'.1⟩)) x
  filter_upwards [h0] with y hy j l hj hl
  have h1 := hy (j, l) (by
    have h2 : y ∈ ((M₁ j).prod (M₀ l)).carrier := by rw [carrier_prod]; exact ⟨hj, hl⟩
    exact h2)
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  rw [carrier_cast, carrier_map] at hi
  obtain ⟨⟨⟨w, g⟩, t⟩, hw', e⟩ := hi
  rw [carrier_prod] at hw'
  refine ⟨i, ?_⟩
  rw [← e]
  exact hw'.1

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {e : E ≃L[ℝ] Par k}

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)
  (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hN : H.IsNondegenerate) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}
  (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)

include h in
/-- **The local structures of the solutions in a class with good ends.** -/
theorem PerturbationOver.exists_classStructure {a : BClass H} (ha : a.EndsOK 𝔉.orbPar) {p : ℕ} {x : R.S.A.X.PObj.Level 1} (hx : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x)) (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a (p : ℕ)) :
    ∃ S : ClassStructure R 𝒰 Λ a p x, S.IsFor 𝒪 ∧ ∀ i, S.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets := by
  have ho := 𝒪.isOr a p ha.1 ha.2
  have ho' : IsContOver (indexClassPart R 𝒰 a (p : ℕ)) (𝒪.o a p) := by
    have h1 := ho.isContOn
    unfold IsContOver
    with_reducible exact h1
  have hpos : 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := by
    change (0 : ℚ) < (pullΛ R Λ (R.F _) : ℚ)
    exact_mod_cast h.pos_of_isOneSol hn hR hx
  obtain ⟨C, hC⟩ := h.exists_localStructure (V := indexClassPart R 𝒰 a (p : ℕ)) (W := indexClassPart R 𝒰 a (p : ℕ)) ho' subset_rfl subset_rfl hxi hpos
  exact ⟨C, hC.represents, fun i => FormEval.sheets_subset_msheets (hC.sheets i)⟩

include h hP hn hR hs hz hz₀ hL hN 𝒪 in
set_option maxHeartbeats 12800000 in
-- the sheets and the coordinates at four objects
/-- **The parts of the solutions near a union**: two solutions near the objects over the two parts, with the same value of the sphere, are the parts of a solution near `x`. -/
theorem UnionCuts.exists_of_parts (hco : HasSphereCoords R 𝒰 Λ e) {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} (hα : IsSolutionFor 𝒰 Λ α) (hok : α.cls.EndsOK 𝔉.orbPar) {x : R.S.A.X.PObj.Level 1} (hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (f : UnionCuts R hW x) {p p' : ℕ} (hx0 : R.S.A.X.PObj.levelVal 1 (f.xb 0) ∈ indexClassPart R 𝒰 (Building.part hW.left).cls (k + p : ℕ)) (hx1 : R.S.A.X.PObj.levelVal 1 (f.xb 1) ∈ indexClassPart R 𝒰 (Building.part hW.right).cls (k + p' : ℕ))
    {Vx : Set R.S.A.Obj} (hVx : Vx ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ Y₀ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (f.xb 0)), ∃ Y₁ ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 (f.xb 1)), ∀ y₀ ∈ Y₀, ∀ y₁ ∈ Y₁, IsOneSol R 𝒰 Λ y₀ → IsOneSol R 𝒰 Λ y₁ → ∀ q, R.g y₀ ∈ valueSet δ {q} → R.g y₁ ∈ valueSet δ {q} →
      ∃ y ∈ Vx, IsOneSol R 𝒰 Λ y ∧ f.cutAt 0 y = y₀ ∧ f.cutAt 1 y = y₁ := by
  classical
  have hkE : k = Module.finrank ℝ E := by rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hk : 0 < k := by have := H.dim; omega
  have hmk : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked := fun _ hγ => mem_markedSet.1 (hs hγ.1)
  obtain ⟨ix, ic, cc⟩ := f.mem_indexClassPart h hP hn hR hα hx hz e rfl hx0 hx1
  obtain ⟨s₁, s₂⟩ := (hP.parts f.top hW).1 hα
  have sc := hP.inter f.top hW hα
  have hsol : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x) := ⟨α, hx, f.top, hα⟩
  obtain ⟨q, hq⟩ : ∃ q, α.HasMarkValue q := by
    obtain ⟨c, q, -, h1⟩ := (hmk α hα).exists_const (hz α hα)
    exact ⟨q, fun x hx => (h1 x (mark_subset_sphereSet hx))⟩
  have hsm : ∀ b, R.S.A.X.PObj.levelVal 1 (f.F.xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => by rw [← f.cut_x b]; exact mem_smoothSet_of_isScSmoothOn (f.smooth_cut b) f.mem hxs
  have hK : ∀ b : Fin 3, Nonempty (SphereCoords R 𝒰 Λ e q q (f.F.xb b)) := fun b => by
    match b with
    | 0 => exact hco _ s₁ rfl q q q (hasMarkValue_part _ hq) (mem_chart_source E q) _ (hsm 0) f.left
    | 1 => exact hco _ s₂ rfl q q q (hasMarkValue_part _ hq) (mem_chart_source E q) _ (hsm 1) f.right
    | 2 => exact hco _ sc rfl q q q (hasMarkValue_part _ hq) (mem_chart_source E q) _ (hsm 2) f.common
  obtain ⟨K⟩ : Nonempty (∀ b : Fin 3, SphereCoords R 𝒰 Λ e q q (f.F.xb b)) := ⟨fun b => (hK b).some⟩
  have hsol₀ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (f.F.xb 0)) := ⟨_, f.left, rfl, s₁⟩
  have hsol₁ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (f.F.xb 1)) := ⟨_, f.right, rfl, s₂⟩
  have hsol₂ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 (f.F.xb 2)) := ⟨_, f.common, rfl, sc⟩
  have h3 : (Building.part (hW.isPart_inter f.top)).data.mark.ncard = 3 := by rw [← cls_marks, cc]; rfl
  obtain ⟨ok₀, ok₁⟩ := hW.endsOK f.top hok
  -- the local structures
  obtain ⟨C, hC, hCm⟩ := h.exists_classStructure hn hR 𝒪 hok hsol ix
  obtain ⟨C₀, hC₀, hCm₀⟩ := h.exists_classStructure hn hR 𝒪 ok₀ (x := f.F.xb 0) hsol₀ hx0
  obtain ⟨C₁, hC₁, hCm₁⟩ := h.exists_classStructure hn hR 𝒪 ok₁ (x := f.F.xb 1) hsol₁ hx1
  obtain ⟨C₂, hC₂, hCm₂⟩ := h.exists_classStructure hn hR 𝒪 (a := blockSphereCls (H := H)) ⟨goodEnds_zero _, goodEnds_zero _⟩ (p := k + 0) (x := f.F.xb 2) hsol₂ ic
  -- the constant sphere, with the form `0`
  let d : Empty → ℕ := fun i => i.elim
  let Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i) := fun i => i.elim
  let β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1) := fun i => i.elim
  obtain ⟨ϑ, A, r1, r2, -⟩ := hP.hasFormSplit h hn hR hs hz isRise_smoothTransition Θ β (0 : ManifoldForm 𝓘(ℝ, E) Q k) e q q
  obtain ⟨σ, hσ, Y₂, hY₂, hxY₂, -, hfac, -⟩ := h.exists_sphere_factor hz₀ hn hR hs hz (K 2) hsol₂ (by rw [f.common]; exact mem_classSet_iff.2 cc) ⟨_, q, f.common, hmk _ sc, hasMarkValue_part _ hq, rfl⟩ C₂ hC₂ (fun _ => hCm₂)
    (α := ⟨sphereBlockForm R isRise_smoothTransition Θ β 0 [], sphereBlockForm_mem_epForms R isRise_smoothTransition Θ β (fun i => i.elim) (fun i => i.elim) 0 (ManifoldForm.contMDiffForm_zero_form _) []⟩) (r1 _ (K 2) []) (r2 _ (K 2) _ (K 2).mem_V hsol₂ _ f.common h3)
  have hul := unionListSign_eq hN hL hok (hW.ends_add f.top).1 (hW.ends_add f.top).2
  have hε : ((-1 : ℝ) ^ (p * k) * (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls * σ : ℚ)) = 1 ∨ ((-1 : ℝ) ^ (p * k) * (unionListSign hN 𝔉.orbPar L (Building.part hW.left).cls (Building.part hW.right).cls α.cls * σ : ℚ)) = -1 := by
    rcases neg_one_pow_eq_or ℝ (p * k) with e1 | e1 <;> rcases hul with e2 | e2 <;> rcases hσ with e3 | e3 <;> simp [e1, e2, e3]
  obtain ⟨N⟩ := f.exists_unionSheets (K := K) (S := C) (S₁ := C₁) (S₀ := C₀) (p := p) (p' := p') C₂ h hP hmk hz hN hL 𝒪 hα hok hxs hx hk (by omega) (by omega) hC hC₁ hC₀ hC₂ hCm hCm₁ hCm₀ ix
    (fun b => by
      match b with
      | 0 => exact hx0
      | 1 => exact hx1
      | 2 => exact ic) hCm₂ hY₂ hxY₂ hfac hε rfl
    (inter_mem hVx ((f.eventually_valueSet h hP hn hR hs hz K).and (f.eventually_fst_eq K h hP hn hR hmk hz))) univ_mem univ_mem
  -- near the point the products of the sheets lie in the sheets at `x`
  have hev := Sheet.eventually_mem_of_swap _ (fun i => (N.hc i).imageSheet ((C.orient i).restrict N.hV).tangent) (fun i => (C.σ i : ℝ)) (fun i => (N.hc₁ i).imageSheet ((C₁.orient i).restrict N.hV₁).tangent) (fun i => (C₁.σ i : ℝ))
    (fun i => (N.hc₀ i).imageSheet ((C₀.orient i).restrict N.hV₀).tangent) (fun i => (C₀.σ i : ℝ)) N.reg N.reg₁ N.reg₀ (fun i => by exact_mod_cast C₁.σ_pos i) (fun i => by exact_mod_cast C₀.σ_pos i) hε N.swap N.swap₀
  obtain ⟨Z₁, hZ₁, Z₀, hZ₀, hZ⟩ := mem_nhds_prod_iff.1 hev
  have hnear : ∀ b {Z : Set (Par k × (K b).G)}, Z ∈ 𝓝 ((K b).F (R.S.A.X.PObj.levelVal 1 (f.F.xb b))) → ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 (f.F.xb b)), (K b).F a ∈ Z := fun b Z hZ' =>
    ((K b).continuousOn_F.continuousAt ((K b).isOpen_V.mem_nhds (K b).mem_V)).eventually_mem hZ'
  refine ⟨_, inter_mem (inter_mem (N.hV₀.mem_nhds N.mem₀) ((h.isOpen_indexClassPart _).mem_nhds hx0)) (hnear 0 hZ₀), _, inter_mem (inter_mem (N.hV₁.mem_nhds N.mem₁) ((h.isOpen_indexClassPart _).mem_nhds hx1)) (hnear 1 hZ₁), fun y₀ hy₀ y₁ hy₁ sy₀ sy₁ q' v₀ v₁ => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hy₀
  obtain ⟨⟨b1, b2⟩, b3⟩ := hy₁
  obtain ⟨j, hj⟩ := h.exists_sheet_mem hn hR C₁ (N.sub₁' b1).1 b2 sy₁
  obtain ⟨l, hl⟩ := h.exists_sheet_mem hn hR C₀ (N.sub₀' a1).1 a2 sy₀
  obtain ⟨i, hi⟩ := hZ (mk_mem_prod b3 a3) j l (((N.hc₁ j).carrier_imageSheet _).superset ⟨y₁, ⟨hj, b1⟩, rfl⟩) (((N.hc₀ l).carrier_imageSheet _).superset ⟨y₀, ⟨hl, a1⟩, rfl⟩)
  obtain ⟨y, hy, hyF⟩ := ((N.hc i).carrier_imageSheet _).subset hi
  have sy := N.sol i y hy
  obtain ⟨u1, u2, u3⟩ := N.sub hy.2
  -- the values of the sphere agree
  have hval : ∀ b {a : R.S.A.Obj}, a ∈ (K b).V → IsOneSol R 𝒰 Λ a → R.g a ∈ valueSet δ {q'} → ((K b).F a).1 = valueChart e q q' := fun b a haV sa va => by
    obtain ⟨γ, hγm, q'', g1, g2, g3, g4, -⟩ := sa.exists_value hs hz
    have h1 : (buildingClass δ γ : BldSpace δ) ∈ valueSet δ {q'} := g1 ▸ va
    obtain rfl : q'' = q' := (mem_valueSet_iff' hγm g4).1 h1
    exact ((K b).value a haV.1 haV.2 γ g1 g3 g2 q'' g4).2
  have c1 : (K 1).F (f.cut 1 y) = (K 1).F y₁ := congrArg Prod.fst hyF
  have c0 : ((K 0).F (f.cut 0 y)).2 = ((K 0).F y₀).2 := congrArg (fun z : (Par k × (K 1).G) × (K 0).G => z.2) hyF
  have k1 := (N.sub₁' (N.cut₁ y hy.2)).2
  have k0 := (N.sub₀' (N.cut₀ y hy.2)).2
  have k1' := (N.sub₁' b1).2
  have k0' := (N.sub₀' a1).2
  have c0' : (K 0).F (f.cut 0 y) = (K 0).F y₀ := Prod.ext ((u3 sy 0).trans ((congrArg Prod.fst c1).trans ((hval 1 k1' sy₁ v₁).trans (hval 0 k0' sy₀ v₀).symm))) c0
  exact ⟨y, u1, sy, (K 0).inj _ k0.1 k0.2 _ k0'.1 k0'.2 (u2 sy 0).1 sy₀ c0', (K 1).inj _ k1.1 k1.2 _ k1'.1 k1'.2 (u2 sy 1).1 sy₁ c1⟩

end SFT
