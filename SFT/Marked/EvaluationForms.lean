import SFT.Marked.WordForms
import SFT.Invariance.MarkedMean
import SFT.Building.JoinCount
import GWMemoir.P1Frm1

/-!
Eliashberg–Givental–Hofer, *Introduction to symplectic field theory* (GAFA 2000, Special volume), 2.2 and 2.3; Fish–Hofer, *Lectures on
Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 16.1.8.

# The forms `Ω_w` on the buildings with marked points

The marked points of a building form a set without numbers. Let `Θ_i` be smooth forms on `Q` of degree `d i` and `w = i₁ … i_r` a word.

* `Building.markMultiset`: the values `u(z)` at the marked points `z`, with multiplicities; `Iso.markMultiset_eq`: it is invariant under
  isomorphisms; **`markMultiset_join`**: for a joined building it is the sum of those of the two curves.
* **`isFiniteValued_markValues`**: near each object of a representative of `∂̄_J̃` the values at the marked points are finitely many
  sc-smooth maps to `Q`.
* **`evalForm R Θ w`** `= Ω_w = ∑_σ ev_{σ(1)}^*Θ_{i₁} ∧ … ∧ ev_{σ(r)}^*Θ_{i_r}`, over all bijections onto the marked points;
  `evalForm_mem_epForms`: an sc-differential form which is compatible with the morphisms; **`evalClass`**: its class, to which the
  theorem of Stokes applies.
* **`extD_evalForm`**: `dΩ_w = ∑_j ± Ω_{w_j}`, `Θ_{i_j}` replaced by `dΘ_{i_j}` in `w_j`; **`epFormsInftyD_evalClass_eq_zero`**: `Ω_w` is
  closed if all `Θ_i` are closed.
* `evalForm_eq_zero_of_card`: `Ω_w = 0` at the buildings whose number of marked points is not `r`; `evalForm_eq_zero_of_odd`: `Ω_w = 0` if
  a letter of odd degree occurs twice; `evalForm_swap`: the sign for the exchange of two neighbours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The values at the marked points -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **The values at the marked points**, with multiplicities. -/
def markMultiset (α : Building H k δ) : Multiset Q := α.isBuilding.finite_mark.toFinset.val.map α.data.u

theorem card_markMultiset (α : Building H k δ) : Multiset.card α.markMultiset = α.data.mark.ncard := by
  rw [markMultiset, Multiset.card_map, ncard_eq_toFinset_card _ α.isBuilding.finite_mark]; rfl

/-- The values at the marked points, computed with a bijection onto them. -/
theorem markMultiset_eq {α : Building H k δ} {T : Type*} (s : Finset T) (z : T → α.dom.S) (hz : InjOn z s) (hm : z '' s = α.data.mark) : α.markMultiset = s.val.map fun t => α.data.u (z t) := by
  classical
  have h : α.isBuilding.finite_mark.toFinset = s.image z := Finset.coe_injective (by rw [Finite.coe_toFinset, Finset.coe_image, hm])
  rw [markMultiset, h, Finset.image_val_of_injOn hz, Multiset.map_map]
  rfl

theorem Iso.markMultiset_eq {α β : Building H k δ} (f : Iso α β) : β.markMultiset = α.markMultiset := by
  refine (Building.markMultiset_eq α.isBuilding.finite_mark.toFinset f.φ.φ f.φ.φ.injective.injOn (by rw [Finite.coe_toFinset, f.mark])).trans (Multiset.map_congr rfl fun x hx => ?_)
  exact f.comm_u x (notMem_punct_of_mark (α.isBuilding.finite_mark.mem_toFinset.1 hx))

/-- The values at the marked points of a building which consists of two parts. -/
theorem markMultiset_of_parts {α β γ : Building H k δ} {i : α.dom.S → γ.dom.S} {j : β.dom.S → γ.dom.S} (hi : Injective i) (hj : Injective j) (hij : ∀ x y, i x ≠ j y)
    (hc : ∀ z ∈ γ.data.mark, z ∈ range i ∨ z ∈ range j) (mi : ∀ x, i x ∈ γ.data.mark ↔ x ∈ α.data.mark) (mj : ∀ x, j x ∈ γ.data.mark ↔ x ∈ β.data.mark)
    (ui : ∀ x, α.data.u x = γ.data.u (i x)) (uj : ∀ x, β.data.u x = γ.data.u (j x)) : γ.markMultiset = α.markMultiset + β.markMultiset := by
  refine (Building.markMultiset_eq (α.isBuilding.finite_mark.toFinset.disjSum β.isBuilding.finite_mark.toFinset) (Sum.elim i j) ((hi.sumElim hj hij).injOn) ?_).trans ?_
  · ext z
    constructor
    · rintro ⟨x | x, hx, rfl⟩
      · exact (mi x).2 (α.isBuilding.finite_mark.mem_toFinset.1 (Finset.inl_mem_disjSum.1 hx))
      · exact (mj x).2 (β.isBuilding.finite_mark.mem_toFinset.1 (Finset.inr_mem_disjSum.1 hx))
    · intro hz
      rcases hc z hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨Sum.inl x, Finset.inl_mem_disjSum.2 (α.isBuilding.finite_mark.mem_toFinset.2 ((mi x).1 hz)), rfl⟩
      · exact ⟨Sum.inr x, Finset.inr_mem_disjSum.2 (β.isBuilding.finite_mark.mem_toFinset.2 ((mj x).1 hz)), rfl⟩
  · rw [Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun x _ => (ui x).symm) (Multiset.map_congr rfl fun x _ => (uj x).symm)

theorem markMultiset_stack (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {α β : Building H k δ} (M : Matching α β) : (stack hk hδ M).markMultiset = α.markMultiset + β.markMultiset := by
  refine markMultiset_of_parts (i := M.low) (j := M.upp) M.agree_low.emb.injective M.agree_upp.emb.injective (fun x y h => ?_) (fun z _ => ?_) M.agree_low.mark M.agree_upp.mark M.agree_low.u M.agree_upp.u
  · exact Bool.false_ne_true (congrArg Sigma.fst h)
  · obtain ⟨b, y⟩ := z
    cases b
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

/-- Trivial cylinders have no marked points. -/
theorem markMultiset_plus {S : Type} [Finite S] (P : S → orbits H) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {v : Building H k δ} (hv : v.data.top = 0) : (plus P hk hδ hv).markMultiset = v.markMultiset := by
  have h := agree_old (P := P) (hk := hk) (hδ := hδ) (hv := hv)
  refine (Building.markMultiset_eq v.isBuilding.finite_mark.toFinset (old P hk hδ hv) h.emb.injective.injOn ?_).trans (Multiset.map_congr rfl fun x _ => (h.u x).symm)
  rw [Finite.coe_toFinset]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h.mark x).2 hx
  · intro hz
    rcases plus_cases z with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact ⟨y, (h.mark y).1 hz, rfl⟩
    · exact (((agree_cyl (P := P) (hk := hk) (hδ := hδ) (hv := hv) s).mark y).1 hz).elim

/-- **Each marked point of a joined building lies on one of the two curves.** With `wordForm_add`, `m₁` the values on the upper curve `u`
and `m₂` those on the lower curve `v`, this gives `Ω_w = ∑ ± Ω_{w''}(u) ∧ Ω_{w'}(v)`. -/
theorem markMultiset_join (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {v u : Building H k δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) :
    (join hk hδ hδ' hv hu M).markMultiset = u.markMultiset + v.markMultiset := by
  rw [join, markMultiset_stack, markMultiset_plus, markMultiset_plus, add_comm]

end Building

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- The values at the marked points on the space of the stable buildings. -/
def markMultisetC (z : BldSpace δ) : Multiset Q := z.out.1.markMultiset

theorem markMultisetC_buildingClass (α : Building H 3 (δ.δ 0).δ) : markMultisetC (buildingClass δ α) = α.markMultiset := by
  obtain ⟨f⟩ := (buildingClass_eq_iff (buildingClass δ α).out.2).1 (Quotient.out_eq (buildingClass δ α)).symm
  exact f.markMultiset_eq

/-- `Q` as an M-polyfold. -/
abbrev QPoly (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : Type) [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] :
    MPolyfold (ULift.{1} Q) := manifoldMPolyfold 𝓘(ℝ, E) Q Homeomorph.ulift.{1}

/-- **The values at the marked points on the objects of a representative of `∂̄_J̃`.** -/
def markValues (R : CRRep δ) (x : R.S.A.Obj) : Multiset (ULift.{1} Q) := (markMultisetC (R.g x)).map ULift.up

theorem markValues_src_eq_tgt (R : CRRep δ) (φ : R.S.A.Mor) : markValues R (R.S.A.X.src φ) = markValues R (R.S.A.X.tgt φ) :=
  congrArg (fun z => (markMultisetC z).map ULift.up) ((g_eq_iff R).2 (R.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩))

theorem markValues_eq (R : CRRep δ) {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) : markValues R x = α.markMultiset.map ULift.up := by
  rw [markValues, hx, markMultisetC_buildingClass]

/-! ## 2. In a chart -/

namespace ChartData

/-- **In a chart the marked points have numbers**, and their values are sc-smooth maps to `Q`. -/
theorem exists_mark_numbering (X : ChartData δ) : ∃ (r : ℕ) (e : Fin r → X.Space → ULift.{1} Q), (∀ j, X.polyfold.IsScSmoothMap (QPoly E Q) (e j)) ∧
    ∀ x : X.Space, (glued x.down.1 x.down.2).markMultiset.map ULift.up = Finset.univ.val.map fun j => e j x := by
  have hfin := X.hB.finite_mark
  obtain ⟨x₀, -, -⟩ := X.hB.nontrivial 0 (Nat.zero_le _)
  have : Nonempty Q := ⟨X.B.u x₀⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction (IsProperEmbedding.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion)
  let ν := hfin.toFinset.equivFin.symm
  let z : Fin hfin.toFinset.card → (NodedSurface.sigma X.Y).S := fun j => (ν j).1
  have hz : ∀ j, z j ∈ X.B.mark := fun j => hfin.mem_toFinset.1 (ν j).2
  refine ⟨hfin.toFinset.card, fun j x => ULift.up ((glued x.down.1 x.down.2).data.u (pr x.down.1 (z j))), fun j => ?_, fun x => ?_⟩
  · have h4 := isScSmoothMap_of_clm (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift.{1} X.isScRetract ⟨_, X.center_mem⟩ (markCLM X (z j)) hO h3 fun p hp => by
      rw [← emb_glued_mark hp (hz j)]; exact h1 _
    refine h4.congr fun x _ => congrArg ULift.up ?_
    exact (congrArg π (emb_glued_mark x.down.2 (hz j))).symm.trans (h2 _)
  · have hc := X.𝓕.𝔅.free_subset_core (gluePar x.down.1.1)
    have hi : InjOn (pr x.down.1) X.B.mark := (MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar x.down.1.1) (X.𝓕.agrees_parO x.down.1)).mono fun y hy => hc (Or.inl (Or.inr hy))
    rw [Building.markMultiset_eq (α := glued x.down.1 x.down.2) Finset.univ (fun j => pr x.down.1 (z j)) (fun i _ j _ h => ν.injective (Subtype.ext (hi (hz i) (hz j) h))) ?_, Multiset.map_map]
    · rfl
    · refine Eq.trans ?_ (rfl : pr x.down.1 '' X.B.mark = _)
      ext y
      constructor
      · rintro ⟨j, -, rfl⟩; exact ⟨z j, hz j, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨ν.symm ⟨y, hfin.mem_toFinset.2 hy⟩, Finset.mem_coe.2 (Finset.mem_univ _), congrArg (fun t => pr x.down.1 t.1) (ν.apply_symm_apply ⟨y, hfin.mem_toFinset.2 hy⟩)⟩

end ChartData

/-! ## 3. The forms -/

section Rep

variable (R : CRRep δ)

/-- **The values at the marked points are, near each object, finitely many sc-smooth maps to `Q`.** -/
theorem isFiniteValued_markValues : IsFiniteValued R.S.A.X.PObj (QPoly E Q) (markValues R) := fun x => by
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨r, e, he, hv⟩ := ChartData.exists_mark_numbering T.i.X
  exact ⟨{ U := T.V
           isOpen := T.iso.base.isOpen_source
           mem := T.mem
           n := r
           e := fun j => e j ∘ T.ψ
           smooth := fun j => MPolyfold.IsScSmoothOn.comp (he j) T.iso.base.isScSmoothOn (mapsTo_univ _ _)
           values := fun y hy => (markValues_eq R (buildingClass_bld T hy).symm).trans (hv (T.ψ y)) }⟩

variable {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-- **`Ω_w = ∑_σ ev_{σ(1)}^*Θ_{i₁} ∧ … ∧ ev_{σ(r)}^*Θ_{i_r}`**, over all bijections `σ` from `{1, …, r}` onto the marked points, for forms
`Θ_i` on `Q` and a word `w = i₁ … i_r`. -/
def evalForm (w : List ι) : FormFam R.S.A.X.PObj (wordDeg d w) := wordForm (isFiniteValued_markValues R) (fun i => formFamily Homeomorph.ulift.{1} (Θ i)) w

include hΘ in
theorem formFamily_mem (i : ι) : (formFamily Homeomorph.ulift.{1} (Θ i) : FormFam (QPoly E Q) (d i)) ∈ (QPoly E Q).scForms (d i) := formFamily_mem_scForms _ (hΘ i)

include hΘ in
/-- **`Ω_w` is an sc-differential form on the ep-groupoid of the buildings.** -/
theorem evalForm_mem_epForms (w : List ι) : evalForm R Θ w ∈ R.S.A.baseEP.X.epForms (wordDeg d w) :=
  wordForm_mem_epForms (A := R.S.A.baseEP) (isFiniteValued_markValues R) (markValues_src_eq_tgt R) _ (formFamily_mem Θ hΘ) w

/-- **The class of `Ω_w`** in the forms to which the theorem of Stokes applies. -/
def evalClass (w : List ι) : R.S.A.baseEP.epFormsInfty (wordDeg d w) :=
  wordClass (A := R.S.A.baseEP) (isFiniteValued_markValues R) (fun i => formFamily Homeomorph.ulift.{1} (Θ i)) (markValues_src_eq_tgt R) (formFamily_mem Θ hΘ) w

theorem evalClass_eq (w : List ι) : evalClass R Θ hΘ w = R.S.A.baseEP.epFormsInftyOf (wordDeg d w) 0 ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩ := rfl

/-- The letters `Θ_i` and `dΘ_i`. -/
def extLetters : ∀ s : ι ⊕ ι, ManifoldForm 𝓘(ℝ, E) Q (dExt d s)
  | Sum.inl i => Θ i
  | Sum.inr i => ManifoldForm.extDeriv (Θ i)

include hΘ in
/-- **`dΩ_w = ∑_j (-1)^{d(i₁) + ⋯ + d(i_{j-1})} Ω_{w_j}`**, where in `w_j` the letter `Θ_{i_j}` is replaced by `dΘ_{i_j}`. -/
theorem extD_evalForm (w : List ι) : extD (evalForm R Θ w) =
    ∑ j : Fin w.length, (-1 : ℝ) ^ wordDeg d (w.take j) • formLower (formCast (wordDeg_replaceAt w j) (evalForm R (extLetters Θ) (replaceAt w j))) := by
  have h : (fun s => formFamily Homeomorph.ulift.{1} (extLetters Θ s) : ∀ s, FormFam (QPoly E Q) (dExt d s)) =
      famExt (fun i => formFamily Homeomorph.ulift.{1} (Θ i)) fun i => formFamily Homeomorph.ulift.{1} (ManifoldForm.extDeriv (Θ i)) := by
    funext s; cases s <;> rfl
  refine (extD_wordForm _ (formFamily_mem Θ hΘ) _ (fun i => p1fm_extD_formFamily _ (hΘ i)) (isFiniteValued_markValues R) w).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun F : ∀ s, FormFam (QPoly E Q) (dExt d s) => (-1 : ℝ) ^ wordDeg d (w.take j) •
    formLower (formCast (wordDeg_replaceAt w j) (wordForm (isFiniteValued_markValues R) F (replaceAt w j)))) h.symm

/-- **`Ω_w` is closed if all `Θ_i` are closed.** -/
theorem epFormsInftyD_evalClass_eq_zero (hc : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (w : List ι) : R.S.A.baseEP.epFormsInftyD _ (evalClass R Θ hΘ w) = 0 :=
  epFormsInftyD_wordClass_eq_zero (A := R.S.A.baseEP) _ _ _ _ (fun i => extD_formFamily_eq_zero _ (hΘ i) (hc i)) w

/-- **`Ω_w = 0` at the buildings whose number of marked points is not the number of letters.** -/
theorem evalForm_eq_zero_of_card (w : List ι) (x : R.S.A.X.PObj.Level 1) {α : Building H 3 (δ.δ 0).δ} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h : w.length ≠ α.data.mark.ncard) :
    evalForm R Θ w x = 0 :=
  wordForm_eq_zero_of_card _ _ w x (by rw [markValues_eq R hx, Multiset.card_map, α.card_markMultiset]; exact h)

/-- **`Ω_w = 0` if a letter of odd degree occurs twice.** -/
theorem evalForm_eq_zero_of_odd {i : ι} (hi : Odd (d i)) (w₁ w₂ w₃ : List ι) : evalForm R Θ (w₁ ++ i :: (w₂ ++ i :: w₃)) = 0 := wordForm_eq_zero_of_odd _ _ hi w₁ w₂ w₃

/-- **The exchange of two neighbours.** -/
theorem evalForm_swap (i j : ι) (w w' : List ι) : evalForm R Θ (w ++ i :: j :: w') = (-1 : ℝ) ^ (d i * d j) • formCast (wordDeg_swap d i j w w') (evalForm R Θ (w ++ j :: i :: w')) :=
  wordForm_swap _ _ i j w w'

end Rep

end SFT
