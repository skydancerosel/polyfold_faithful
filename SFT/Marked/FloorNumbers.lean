import SFT.Marked.FloorTransport
import SFT.Marked.FaceValue
import SFT.Marked.ChartOrientation
import SFT.Marked.CentreSigns

/-!
# The numbers at a floor, for all decorations

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 9.5.1 and Theorem 12.5.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2.

Let `α` be a solution. We fix an object `x` over `α`, a chart `T` around `x`, an isomorphism `f` from `α` to the building over `x`, and a decoration `d₀` of `α`. They give the orientation for `f_* d₀`, continued in the chart `T`.

* `floorNumber`: the integral of a form over the sheets near `x`, over a set `K` of buildings, times the sign which compares the orientations for the decorations `d` and `d₀`.
* **`exists_floorValue_eq`**: for any object `x'` over `α`, and any orientation near `x'` which belongs to `d`, the integral over the sheets near `x'` is `floorNumber`, for small sets `K`.
* `exists_floorNumber_eq`: if the orientation of the class belongs to `d₀`, then the measure of the form near `α` is `1/#Aut α` times `floorNumber` for `d₀`.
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

theorem Building.Iso.trans_symm_trans {α β γ : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (g : Building.Iso α γ) : f.trans (f.symm.trans g) = g := by
  have key : ∀ a b : Building.Iso α γ, a.φ = b.φ → a = b := fun a b h => by cases a; cases b; cases h; rfl
  exact key _ _ (NodedSurface.Iso.ext fun x => congrArg g.φ.φ (f.φ.φ.symm_apply_apply x))

/-- **The orientation `o` at the object `x` over `α` belongs to the decoration `d` of `α`.** -/
def OrAt (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (x : R.S.A.X.PObj.Level 1) {α : Building H 3 (δ.δ 0).δ} (d : Deco 𝔉.basePoint α) (o : PtOrientation R hn hR) : Prop :=
  ∃ (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))), ∀ hs, o _ hs = repOr hn hR 𝔉 x T (d.map f) hs

theorem orAt_chartOr {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (d : Deco 𝔉.basePoint α) :
    OrAt hn hR 𝔉 x d (chartOr hn hR 𝔉 T T.mem (d.map f)) := ⟨T, f, fun hs => chartOr_self hn hR T (d.map f) hs⟩

theorem orComp_equiv {O O' : Type*} (e : O ≃ O') (o o' : O) : orComp (e o) (e o') = orComp o o' := by
  classical
  unfold orComp
  exact if_congr e.injective.eq_iff rfl rfl

set_option maxHeartbeats 3200000 in
/-- **The orientations for the decorations over two objects**: there is a morphism between the objects which carries the orientation for each decoration `d` of `α` at `x` to the one at `x'`. -/
theorem exists_mor_repOr {x x' : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) (f' : Building.Iso α (T'.bld (R.S.A.X.PObj.levelVal 1 x')))
    (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hs' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) :
    ∃ (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (h2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x'), ∀ d : Deco 𝔉.basePoint α, orAlong hn hR φ h1 h2 hs hs' (repOr hn hR 𝔉 x T (d.map f) hs) = repOr hn hR 𝔉 x' T' (d.map f') hs' := by
  obtain ⟨φ, h1, h2, h3⟩ := ChartTriv.exists_morIso_eq (T := T) (T' := T') T.mem T'.mem (f.symm.trans f')
  refine ⟨φ, h1, h2, fun d => ?_⟩
  have h6 := limDeco_map (hd := hR) (hX := isTame_rep R) (hF := (isTameFredholm_rep hn hR).1) (hft := (isTameFredholm_rep hn hR).2) (hsec := hasScPlusSectionsThrough_rep R) (hn := hn) (hb := 𝔉.isBased_basePoint) (centreContinuous_rep hn hR 𝔉) T T' φ h1 h2 (d.map f) hs hs'
  rw [h3, ← Building.Deco.map_trans, Building.Iso.trans_symm_trans] at h6
  exact h6

/-- **The number for the form `η` at the floor `α`** over the set `K` of buildings, for the decoration `d`. The orientation near `x` is the one for `d₀`. -/
def floorNumber (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x))
    (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d₀ : Deco 𝔉.basePoint α) {m : ℕ} (η : EpForm R m) (d : Deco 𝔉.basePoint α) (K : Set (BldSpace δ)) : ℝ :=
  ((orComp (repOr hn hR 𝔉 x T (d.map f) hs) (repOr hn hR 𝔉 x T (d₀.map f) hs) : ℚ) : ℝ) *
    localValue (hn := hn) (hR := hR) 𝒰 Λ α.cls (chartOr hn hR 𝔉 T T.mem (d₀.map f)) (T.V ∩ indexClassPart R 𝒰 α.cls m) x η K

section Number

variable {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))} {hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {d₀ d : Deco 𝔉.basePoint α}

theorem floorNumber_castForm {m p : ℕ} (hm : m = p) (η : EpForm R m) (K : Set (BldSpace δ)) : floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ (castForm hm η) d K = floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ η d K := by
  subst hm; rfl

theorem floorNumber_self {m : ℕ} (η : EpForm R m) (K : Set (BldSpace δ)) : floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ η d₀ K = localValue (hn := hn) (hR := hR) 𝒰 Λ α.cls (chartOr hn hR 𝔉 T T.mem (d₀.map f)) (T.V ∩ indexClassPart R 𝒰 α.cls m) x η K := by
  rw [floorNumber, orComp_self, Rat.cast_one, one_mul]

theorem localValue_eq_zero_of_index {a : BClass H} {o : PtOrientation R hn hR} {V : Set R.S.A.Obj} {m : ℕ} (hx : R.S.A.X.PObj.levelVal 1 x ∉ indexClassPart R 𝒰 a m) (η : EpForm R m) (K : Set (BldSpace δ)) : localValue 𝒰 Λ a o V x η K = 0 := if_neg hx

theorem floorNumber_eq_zero_of_index {m : ℕ} (hx : R.S.A.X.PObj.levelVal 1 x ∉ indexClassPart R 𝒰 α.cls m) (η : EpForm R m) (K : Set (BldSpace δ)) : floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ η d K = 0 := by
  rw [floorNumber, localValue_eq_zero_of_index hx, mul_zero]

/-- **The numbers under a step of the markers of `α` over a bad orbit** and under permutations of its free ends. -/
theorem isRotated_floorNumber {v : Building H 3 (δ.δ 0).δ} {m : ℕ} (η : EpForm R m) (K : Set (BldSpace δ)) : IsRotated v d₀ fun d' => floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ η d' K := fun p _ j => by
  have h1 := isRotated_orComp (v := v) (𝕜 := ℝ) hn hR 𝔉 hs f d₀ p j
  beta_reduce at h1 ⊢
  rw [floorNumber, floorNumber, h1, mul_assoc]

end Number

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) {m : ℕ} {o o' : PtOrientation R hn hR} {V : Set R.S.A.Obj} {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x)))
  (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d₀ : Deco 𝔉.basePoint α)

include h in
/-- The section has positive weight at the objects over a solution. -/
theorem modelTheta_pos (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hα : IsSolutionFor 𝒰 Λ α) {y : R.S.A.Obj} (hy : R.g y = buildingClass δ α) : 0 < modelTheta R Λ y := by
  have h3 := (h.exists_level hR (isTameFredholm_rep hn hR).1 hα hy).choose_spec.2.2.1
  change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
  exact_mod_cast h3

include h in
/-- The local value is the integral over the sheets of a structure near `x`. -/
theorem exists_localValue_eq_floorValue (hα : IsSolutionFor 𝒰 Λ α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hoV : IsContOver V o) (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V) (hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m) (hV : V ⊆ indexClassPart R 𝒰 α.cls m) :
    ∃ C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 α.cls m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x), IsLocalStructure Λ o V (indexClassPart R 𝒰 α.cls m) C ∧ ∀ (η : EpForm R m) (K : Set (BldSpace δ)), localValue 𝒰 Λ α.cls o V x η K = floorValue Λ o C η K := by
  have hC := h.exists_localStructure hoV hV subset_rfl hxV (h.modelTheta_pos hn hR hα hx)
  refine ⟨hC.choose, hC.choose_spec, fun η K => ?_⟩
  rw [localValue, if_pos hxi]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_neg (lt_irrefl _), floorValue_zero]
  · rw [if_pos hm, dif_pos hC, floorValue_of_pos hm]; rfl

set_option maxHeartbeats 3200000 in
include h in
/-- **The integral over the sheets near any object over `α`**, for an orientation which belongs to the decoration `d`. -/
theorem exists_floorValue_eq (hα : IsSolutionFor 𝒰 Λ α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) {x' : R.S.A.X.PObj.Level 1} (hx' : R.g (R.S.A.X.PObj.levelVal 1 x') = buildingClass δ α) (ho : IsContOver V o) (hxV : R.S.A.X.PObj.levelVal 1 x' ∈ V)
    (hxi : R.S.A.X.PObj.levelVal 1 x' ∈ indexClassPart R 𝒰 α.cls m) {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 α.cls m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x')} (hC : IsLocalStructure Λ o V (indexClassPart R 𝒰 α.cls m) C)
    {d : Deco 𝔉.basePoint α} (hd : OrAt hn hR 𝔉 x' d o) (η : EpForm R m) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → floorValue Λ o C η K = floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ η d K := by
  obtain ⟨T', f', hor⟩ := hd
  have hs' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet := (h.exists_level hR (isTameFredholm_rep hn hR).1 hα hx').choose_spec.2.1
  obtain ⟨φ, h1, h2, h3⟩ := exists_mor_repOr (hn := hn) (hR := hR) (𝔉 := 𝔉) T f T' f' hs hs'
  have hWs := isSaturated_indexClassPart (𝒰 := 𝒰) (a := α.cls) (isTameFredholm_rep hn hR).1 m
  have hxi₀ : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m := by
    have := R.S.A.X.isSaturated_iff.1 hWs (R.S.A.X.inv φ) (by rw [R.S.A.X.src_inv, h2]; exact hxi)
    rwa [R.S.A.X.tgt_inv, h1] at this
  have c0 : IsContOver (hn := hn) (hR := hR) (T.V ∩ indexClassPart R 𝒰 α.cls m) (chartOr hn hR 𝔉 T T.mem (d₀.map f)) := (isContOn_chartOr hn hR T T.mem (d₀.map f)).mono ((isContOn_chartOr hn hR T T.mem (d₀.map f)).1.inter (h.isOpen_indexClassPart m)) inter_subset_left
  have m0 : R.S.A.X.PObj.levelVal 1 x ∈ T.V ∩ indexClassPart R 𝒰 α.cls m := ⟨T.mem, hxi₀⟩
  obtain ⟨C₀, k1, k2⟩ := h.exists_localValue_eq_floorValue hα hx c0 m0 hxi₀ inter_subset_right
  obtain ⟨E, e1, e2, e3⟩ := h.exists_floorValue_mor k1 hC c0 ho m0 hxV hxi₀ (h.modelTheta_pos hn hR hα hx) φ h1 h2 hs hs' η
  refine ⟨E, e1.mem_nhds (hx ▸ e2), fun K hK hKm => ?_⟩
  rw [e3 K hK hKm, floorNumber, k2, chartOr_self hn hR T (d₀.map f) hs, h3, hor hs', ← h3 d₀, ← h3 d, orComp_equiv, orComp_comm]

set_option maxHeartbeats 3200000 in
include h in
/-- **The measure of the form near `α`** if the orientation of the class belongs to the lists of the orbits at the ends of `d₀`. -/
theorem exists_floorNumber_eq (hα : IsSolutionFor 𝒰 Λ α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ho : IsOrOver (indexClassPart R 𝒰 α.cls m) o') (hl : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 α.cls m) (d₀.N.map α.data.orbit) (d₀.P.map α.data.orbit) o') (η : EpForm R m) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → (wt α : ℝ) * floorNumber hn hR 𝔉 𝒰 Λ T f hs d₀ η d₀ K = h.partMeasure ho η K := by
  by_cases hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m
  · have c0 : IsContOver (hn := hn) (hR := hR) (T.V ∩ indexClassPart R 𝒰 α.cls m) (chartOr hn hR 𝔉 T T.mem (d₀.map f)) := (isContOn_chartOr hn hR T T.mem (d₀.map f)).mono ((isContOn_chartOr hn hR T T.mem (d₀.map f)).1.inter (h.isOpen_indexClassPart m)) inter_subset_left
    have hl' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 α.cls m) ((d₀.map f).N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit) ((d₀.map f).P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit) o' := by
      have e1 : (d₀.map f).N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₀.N.map α.data.orbit := by
        change (d₀.N.map f.φ.φ).map _ = _
        rw [List.map_map]
        exact List.map_congr_left fun z hz => f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt z
      have e2 : (d₀.map f).P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₀.P.map α.data.orbit := by
        change (d₀.P.map f.φ.φ).map _ = _
        rw [List.map_map]
        exact List.map_congr_left fun z hz => f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt z
      rw [e1, e2]; exact @hl
    have he : ∀ y ∈ T.V ∩ indexClassPart R 𝒰 α.cls m, ∀ hys, o' y hys = chartOr hn hR 𝔉 T T.mem (d₀.map f) y hys := fun y hy hys => by
      obtain ⟨y', rfl⟩ : ∃ y' : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y' = y := ⟨R.S.A.X.PObj.levelMk 1 y (mem_iInter.1 hys 1), rfl⟩
      exact (chartOr_eq_of_isListOrientation hn hR hl' hy.1 hy.2 hys).symm
    obtain ⟨E, e1, e2⟩ := h.exists_localValue_eq (o := chartOr hn hR 𝔉 T T.mem (d₀.map f)) (V := T.V ∩ indexClassPart R 𝒰 α.cls m) hα hx ⟨T.mem, hxi⟩ c0 ho (fun _ => he) η
    exact ⟨E, e1, fun K hK hKm => by rw [floorNumber_self]; exact e2 K hK hKm⟩
  · obtain ⟨E, e1, e2⟩ := h.exists_partMeasure_eq_zero hx (ConsistentPerturbation.mem_classPart_of_solution hα hx) hxi ho η
    exact ⟨E, e1, fun K hK _ => by rw [floorNumber_eq_zero_of_index hxi, mul_zero, e2 K hK]⟩

end PerturbationOver

end SFT
