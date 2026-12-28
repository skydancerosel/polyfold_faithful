import SFT.Invariance.BlockSigns
import SFT.Perturbation.InductionZero
import Polyfold.Chapter15.CanonicalOrientationPullback

/-!
# The sign at the marked sphere without block

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4.

The constant sphere `c₀` over `q₀` is a rigid block, and near `c₀` there is no perturbation. So the linearization at `c₀` has one operator only, and the signed count at `c₀` is `1` or `-1`.

* `MarkedPerturbation.eq_of_mem_branchOps`: the linearization at a sphere without block has at most one operator;
* `BlockSigns.neg`: with `S` also `-S` satisfies the conditions `BlockSigns`, since they are linear in the signs at the blocks;
* **`BlockSigns.exists_count_eq`**: the signed count at `c₀` is the same number `1` or `-1` for all decorations;
* **`BlockSigns.exists_positive`**: one of `S`, `-S` has the count `1` at `c₀`. So no condition on the sign at `c₀` is needed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {bp : orbits H → Q} {q₀ : Q}

universe u

/-- **The sum of the weights in `T(f, Λ)(x)`** is `Λ(f(x))`. -/
theorem sum_linearization {A : SEP.{u}} {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (d : LocalLinData A Λ x) : ((linearization f Λ x).sum fun _ q => (q : ℚ)) = Λ (f (A.X.PObj.levelVal 1 x)) := by
  classical
  let ψ : GrF x →+ ℚ := Finsupp.liftAddHom fun _ => (NNRat.castHom ℚ).toAddMonoidHom
  change ψ (linearization f Λ x) = _
  have hx := A.X.PObj.toBase_levelLift d.c.isChart d.mem (levelVal_mem x)
  have hsec : A.P (f (A.X.PObj.levelVal 1 x)) = A.X.PObj.levelVal 1 x := hf.1.1.1 _
  have h2 := d.rep.2.2.2 (f (A.X.PObj.levelVal 1 x)) (by rw [hsec]; exact d.sub d.mem)
  rw [linearization_eq hf d, LocalLinData.sum, linSumIntr, linSumModelMap, map_sum, h2, hsec, NNRat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 := principal_eq_iff hf.1.1.1 (d.rep.2.1 i).1 d.sub d.mem
  rw [hx]
  by_cases h4 : d.s i (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x)
  · rw [if_pos (h3.2 h4), if_pos h4.symm]
    exact Finsupp.liftAddHom_apply_single _ _ _
  · rw [if_neg (mt h3.1 h4), if_neg (Ne.symm h4), map_zero, NNRat.cast_zero]

/-- The sum of the weights of the linearized branches at `x` is the value of `Λ` at `∂̄_J̃(x)`. -/
theorem branchSum_one (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {x : R.S.A.X.PObj.Level 1} (d : LocalLinData R.S.A (pullΛ R Λ) x) {s : Op R x → ℚ} (hs : ∀ L, s L = 1) :
    branchSum R Λ s = pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by
  refine Eq.trans ?_ (sum_linearization hF d)
  unfold ConsistentPerturbation.branchSum
  exact Finsupp.sum_congr fun L _ => by rw [hs, mul_one]

/-- An element which occurs in a sum of positive weights has a positive value. -/
theorem sum_ite_pos {ι W : Type*} [Fintype ι] {σ : ι → ℚ≥0} (hσ : ∀ i, 0 < σ i) (s : ι → W) (i : ι) {_ : ∀ j, Decidable (s i = s j)} : 0 < ∑ j, if s i = s j then σ j else 0 :=
  Finset.sum_pos' (fun j _ => by split_ifs; exacts [(hσ j).le, le_rfl]) ⟨i, Finset.mem_univ i, by rw [if_pos rfl]; exact hσ i⟩

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)

include h in
/-- Near a sphere without block the vectors with positive weight are zero. -/
theorem eq_zero_of_pos {z : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hα : α.inv = sphereInv) (hz : R.g z ∈ 𝒰) (hz' : R.g z ∈ classSet δ α.cls) (w : R.S.A.P ⁻¹' {z}) (hw : 0 < pullΛ R Λ w) : w = 0 := by
  obtain ⟨T⟩ := ChartTriv.nonempty R z
  rw [pullΛ_eq_form R Λ T w] at hw
  rw [← buildingClass_bld T T.mem] at hz hz'
  have h1 : (T.bld z).inv = sphereInv := by rw [← Building.inv_cls, mem_classSet_iff.1 hz', Building.inv_cls, hα]
  obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv h1 le_rfl (δ.δ 0).pos
  refine (form_eq_zero_iff T w).1 (Building.Forms.ext_eval fun y v => ?_)
  exact h.vanish _ hz _ hw x ⟨hx, by rw [hu]; exact congrArg (fun t => t.1) h1⟩ y (hu ▸ mem_univ y) v

include h in
/-- **The linearization at a sphere without block has at most one operator.** -/
theorem eq_of_mem_branchOps (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hα : α.inv = sphereInv) (hs : IsSolutionFor 𝒰 Λ α)
    {L L' : Op R x} (hL : L ∈ branchOps R Λ x) (hL' : L' ∈ branchOps R Λ x) : L = L' := by
  obtain ⟨d⟩ := h.nonempty_localLinData (x := x) (hx ▸ hs.1)
  have hG : IsOpen (R.over (𝒰 ∩ classSet δ α.cls)) := R.isOpen_over (h.isOpen.inter (isClopen_classSet α.cls).isOpen)
  have hxG : R.S.A.X.PObj.levelVal 1 x ∈ R.over (𝒰 ∩ classSet δ α.cls) := by
    change R.g (R.S.A.X.PObj.levelVal 1 x) ∈ 𝒰 ∩ classSet δ α.cls
    rw [hx]; exact ⟨hs.1, mem_classSet_iff.2 rfl⟩
  let c := d.c.restrict (s := d.c.φ.source ∩ R.over (𝒰 ∩ classSet δ α.cls)) inter_subset_left (d.c.φ.isOpen_source.inter hG)
  have hc : R.S.A.B.IsChart c := d.isChart.restrict _ _
  have hsub : c.φ.source ⊆ d.O := fun z hz => d.sub hz.1
  have hxc : R.S.A.X.PObj.levelVal 1 x ∈ c.φ.source := ⟨d.mem, hxG⟩
  have hz0 : ∀ i, ∀ z ∈ c.φ.source, d.s i z = fiberZero R.S.A.P z := fun i z hz => by
    have h1 : R.S.A.P (d.s i z) = z := (d.rep.2.1 i).1 z (hsub hz)
    have h2 : 0 < pullΛ R Λ (d.s i z) := by
      have h3 := d.rep.2.2.2 (d.s i z) (by rw [h1]; exact hsub hz)
      rw [h1] at h3
      rw [h3]
      exact sum_ite_pos d.rep.1 (fun j => d.s j z) i
    exact congrArg Subtype.val (h.eq_zero_of_pos hα hz.2.1 hz.2.2 ⟨d.s i z, h1⟩ h2)
  change L ∈ (linearization R.F (pullΛ R Λ) x).support at hL
  change L' ∈ (linearization R.F (pullΛ R Λ) x).support at hL'
  rw [linearization_eq hF ⟨d.O, d.isOpen, d.k, d.s, d.σ, d.rep, c, hc, hsub, hxc⟩] at hL hL'
  obtain ⟨i, -, rfl⟩ := (mem_support_linSumIntr_iff hF.1.1.1 d.rep.1 (fun i z hz => (d.rep.2.1 i).1 z hz) hsub hxc L).1 hL
  obtain ⟨j, -, rfl⟩ := (mem_support_linSumIntr_iff hF.1.1.1 d.rep.1 (fun i z hz => (d.rep.2.1 i).1 z hz) hsub hxc L').1 hL'
  have hU : c.φ.model.E.toBase 1 (levelLift c.φ 1 (R.S.A.X.PObj.levelVal 1 x)) ∈ c.U := by
    rw [R.S.A.X.PObj.toBase_levelLift c.isChart hxc (levelVal_mem x)]
    exact c.O_subset_U (c.φ.mapsTo_model _ hxc)
  exact congrArg _ (subDeriv_congr_sec hc hF.2.isScSmooth (d.rep.2.1 j) hsub (fun z hz => (hz0 j z hz).trans (hz0 i z hz).symm) hU)

end MarkedPerturbation

namespace BlockSigns

section Neg

variable {par : orbits H → ZMod 2} {S₀ : CurveSigns R 𝒰₀ Λ₀ par bp} {S₁ : CurveSigns R 𝒰₁ Λ₁ par bp}

theorem branchSum_neg {x : R.S.A.X.PObj.Level 1} (s : Op R x → ℚ) : branchSum R Λ (fun L => -s L) = -branchSum R Λ s :=
  (OrientationSigns.branchSum_smul (c := -1) fun L _ => (neg_one_mul (s L)).symm).trans (neg_one_mul _)

/-- **With `S` also `-S` satisfies the conditions.** The signs `S₀`, `S₁` are not changed. -/
def neg (S : BlockSigns S₀ S₁ 𝒰 Λ q₀) : BlockSigns S₀ S₁ 𝒰 Λ q₀ where
  sgn x T d L := -S.sgn x T d L
  unit x T d h1 L hL := (S.unit x T d h1 L hL).symm.imp (fun e => by rw [e, neg_neg]) fun e => by rw [e]
  natural T T' f d d' h1 h2 := by
    obtain ⟨φ, hx, hy, h3⟩ := S.natural T T' f d d' h1 h2
    exact ⟨φ, hx, hy, fun L hL => congrArg _ (h3 L hL)⟩
  renumber x T d d' h1 h2 L hL := by rw [S.renumber x T d d' h1 h2 L hL, mul_neg]
  rotate x T d d' z o h1 h2 h3 h4 h5 h6 h7 L hL := by rw [S.rotate x T d d' z o h1 h2 h3 h4 h5 h6 h7 L hL, mul_neg]
  above hv hu M d d' h1 h2 h3 _ _ _ T Tv Tu fv fu hi := by
    obtain ⟨e, h4, h5, h6⟩ := S.above hv hu M d d' h1 h2 h3 T Tv Tu fv fu hi
    exact ⟨e, h4, h5, by rw [branchSum_neg, branchSum_neg, h6]; ring⟩
  below hv hu M d d' h1 h2 h3 _ _ _ T Tv Tu fv fu hi := by
    obtain ⟨e, h4, h5, h6⟩ := S.below hv hu M d d' h1 h2 h3 T Tv Tu fv fu hi
    exact ⟨e, h4, h5, by rw [branchSum_neg, branchSum_neg, h6]; ring⟩
  stokes i h1 h2 h3 h4 LN LP x T e h5 := by
    have h6 := S.stokes i h1 h2 h3 h4 LN LP x T e h5
    refine (finsum_congr fun z => ?_).trans ((finsum_neg_distrib _).trans (by rw [h6, neg_zero]))
    rw [branchSum_neg, mul_neg]

end Neg

section Positive

variable {S₀ : CurveSigns R 𝒰₀ Λ₀ (czParity J) bp} {S₁ : CurveSigns R 𝒰₁ Λ₁ (czParity J) bp}

/-- A decoration of a building without ends has empty lists. -/
theorem _root_.SFT.Deco.eq_nil_of_inv {α : Building H 3 (δ.δ 0).δ} (hα : α.inv = sphereInv) (d : Deco bp α) : d.N = [] ∧ d.P = [] := by
  have h1 : ((d.N.map α.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = 0 := (labels_eq_coe d.nodupN d.memN _).symm.trans (congrArg (fun t => t.2.1) hα)
  have h2 : ((d.P.map α.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = 0 := (labels_eq_coe d.nodupP d.memP _).symm.trans (congrArg (fun t => t.2.2) hα)
  exact ⟨List.map_eq_nil_iff.1 (Multiset.coe_eq_zero _ |>.1 h1), List.map_eq_nil_iff.1 (Multiset.coe_eq_zero _ |>.1 h2)⟩

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {P : Set S2} (hP : P.ncard = 3)

include h hn hR in
/-- **The signed count at the constant sphere without block is `1` or `-1`**, the same number for all decorations. -/
theorem exists_count_eq (S : BlockSigns S₀ S₁ 𝒰 Λ q₀) : ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ ∀ d, S.count (constSphere q₀ hP (δ.δ 0).δ) d = ε := by
  have hF := (isTameFredholm_rep hn hR).1
  have hC := h.isCountable (q₀ := q₀) hR hF
  have hr := h.isRigidBlock_constSphere hn hR q₀ hP
  have hi := inv_constSphere (H := H) (δ' := (δ.δ 0).δ) q₀ hP
  obtain ⟨x, T, ⟨f⟩⟩ := h.exists_triv hR hF hr.1
  have hs : IsSolutionFor 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x)) := hr.1.iso ⟨f⟩
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ) := (buildingClass_bld T T.mem).symm.trans (buildingClass_eq.2 ⟨f.symm⟩)
  obtain ⟨D⟩ := h.nonempty_localLinData (x := x) (buildingClass_bld T T.mem ▸ hs.1)
  have h1 : branchSum R Λ (fun _ : Op R x => 1) = 1 := by
    rw [branchSum_one hF D fun _ => rfl, pullΛ_section hR hF.1.1.1 Λ hx, Building.cr_eq_zero_iff.2 (isHolomorphic_constSphere q₀ hP δ), h.start _ hi hr.1.1]
    rfl
  obtain ⟨L, hL⟩ : (branchOps R Λ x).Nonempty := by
    by_contra h2
    refine one_ne_zero (h1.symm.trans ?_)
    exact Finset.sum_eq_zero fun L hL => absurd ⟨L, hL⟩ h2
  have h2 : ∀ s : Op R x → ℚ, branchSum R Λ s = s L := fun s => by
    rw [OrientationSigns.branchSum_smul (c := s L) (s := fun _ => 1) fun L' hL' => by rw [h.eq_of_mem_branchOps hF hx hi hr.1 hL' hL, mul_one], h1, mul_one]
  by_cases h4 : Nonempty (Deco bp (constSphere (H := H) q₀ hP (δ.δ 0).δ))
  swap
  · exact ⟨1, Or.inl rfl, fun d => absurd ⟨d⟩ h4⟩
  obtain ⟨d₀⟩ := h4
  refine ⟨S.sgn x T (d₀.map f) L, S.unit x T _ (Or.inl (hr.iso f)) L hL, fun d => ?_⟩
  have h3 : Deco.Along (Building.Iso.refl _) d₀ d := by
    have k := Deco.eq_nil_of_inv hi d
    have k₀ := Deco.eq_nil_of_inv hi d₀
    refine ⟨by rw [k.1, k₀.1]; rfl, by rw [k.2, k₀.2]; rfl, fun y hy => ?_⟩
    rw [← d₀.memP, ← d₀.memN, k₀.1, k₀.2] at hy
    exact absurd hy (by simp)
  rw [S.count_iso hC hF (Or.inl hr) h3, S.count_eq hC hF (Or.inl hr) (Deco.Along.map f d₀), h2]

include h hn hR in
/-- **One of `S`, `-S` is positive at the constant sphere.** -/
theorem exists_positive (S : BlockSigns S₀ S₁ 𝒰 Λ q₀) : ∃ S' : BlockSigns S₀ S₁ 𝒰 Λ q₀, (S' = S ∨ S' = S.neg) ∧ ∀ d, S'.count (constSphere q₀ hP (δ.δ 0).δ) d = 1 := by
  obtain ⟨ε, hε, h1⟩ := S.exists_count_eq h hn hR hP
  rcases hε with rfl | rfl
  · exact ⟨S, Or.inl rfl, h1⟩
  · refine ⟨S.neg, Or.inr rfl, fun d => ?_⟩
    have h2 := h1 d
    unfold BranchSigns.count at h2 ⊢
    split_ifs at h2 ⊢ with h3
    · exact (branchSum_neg _).trans (by rw [h2, neg_neg])
    · norm_num at h2

end Positive

end BlockSigns

end SFT
