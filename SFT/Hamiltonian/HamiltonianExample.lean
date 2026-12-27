import SFT.Hamiltonian.Hamiltonian
import SFT.Perturbation.InductionForms
import SFT.Building.PlaneExample

/-!
# An example of a non-zero Hamiltonian

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The structures `RigidCount` and `BoundaryIdentity` have members which are not zero.

* **`Building.RigidCount.single`**: one connected curve `α₀` of height one without marked points, not a trivial cylinder, with one positive end over a good odd orbit and no negative ends, counted with the weight `c`.
* `Building.RigidCount.boundary_single`: the boundary identity holds, since no two such curves can be joined: every term of the sum is zero, so this example does not test a cancellation between boundary points. **`Building.RigidCount.hamiltonian_single`**: `H = ± (c / #Aut α₀) p_γ ħ^{g-1} T^A`, which is not zero for `c ≠ 0`.
* **`exists_rigidCount_ellipsoid`**: such a curve is the plane in the symplectization of the ellipsoid of `PlaneExample.lean`.

The weights here are formal: they are not obtained from a perturbation, and the parity of the orbit is chosen. An example in which several contributions to the boundary identity are not zero and cancel is the square of four cylinders in
`SFT/Algebra/BoundaryExamples.lean`, for the corresponding identity for words.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- The word `p_g` is not zero. -/
theorem word_singleton_ne_zero {O : Type*} (V : Weyl.Vars O) (g : O) : Weyl.word V [] [g] ≠ 0 := by
  classical
  exact (Weyl.word_ne_zero_iff _ _).2 fun o _ => ⟨by simp, by rw [List.count_singleton]; split_ifs <;> simp⟩

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- **A curve with one positive end** over the orbit `g`, no negative ends and no marked points: connected, of height one, not a trivial cylinder. -/
structure IsPlaneLike (α₀ : Building H 3 (δ.δ 0).δ) (g : Good H) : Prop where
  top : α₀.data.top = 0
  mark : α₀.data.mark = ∅
  conn : α₀.cls.IsConn
  not_cyl : ∀ x, ¬ α₀.data.IsTrivialCyl x
  neg : α₀.data.neg = ∅
  pos : ∃ x, α₀.data.pos = {x} ∧ α₀.data.orbit x = some g.1

namespace IsPlaneLike

variable {α₀ β : Building H 3 (δ.δ 0).δ} {g : Good H}

theorem iso (h : IsPlaneLike α₀ g) (f : Iso α₀ β) : IsPlaneLike β g where
  top := f.top.trans h.top
  mark := by rw [← f.mark, h.mark, image_empty]
  conn := by rw [cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]; exact h.conn
  not_cyl x := by
    obtain ⟨y, rfl⟩ : ∃ y, f.φ.φ y = x := ⟨_, f.φ.φ.apply_symm_apply x⟩
    rw [isTrivialCyl_iso]; exact h.not_cyl y
  neg := by rw [← f.neg, h.neg, image_empty]
  pos := by
    obtain ⟨x, hx, ho⟩ := h.pos
    exact ⟨f.φ.φ x, by rw [← f.pos, hx, image_singleton], (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x).trans ho⟩

theorem deco (h : IsPlaneLike β g) (d : Deco bp β) : d.N = [] ∧ ∃ x, d.P = [x] ∧ β.data.orbit x = some g.1 := by
  obtain ⟨x, hx, ho⟩ := h.pos
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_, x, ?_, ho⟩
  · have := (d.memN y).1 hy; rw [h.neg] at this; exact this
  · refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup d.nodupP (List.nodup_singleton x)).2 fun y => ?_)
    rw [d.memP, hx, List.mem_singleton]; rfl

theorem endsGood (h : IsPlaneLike β g) : EndsGood β := fun y hy => by
  obtain ⟨x, hx, ho⟩ := h.pos
  rcases hy with hy | hy
  · rw [hx] at hy; obtain rfl := hy; exact ⟨g, ho⟩
  · rw [h.neg] at hy; exact hy.elim

end IsPlaneLike

namespace RigidCount

variable {α₀ : Building H 3 (δ.δ 0).δ} {g : Good H}

open Classical in
/-- **One curve with one end**, counted with the weight `c`. -/
def single (bp : orbits H → Q) (h : IsPlaneLike α₀ g) (hg : par g.1 = 1) (c : ℚ) : RigidCount δ par bp where
  σ β _ := if Nonempty (Iso α₀ β) then c else 0
  rigid β d hd := by
    obtain ⟨⟨f⟩, -⟩ := ite_ne_right_iff.1 hd
    have h1 := h.iso f
    exact ⟨h1.top, h1.mark, h1.conn, h1.not_cyl⟩
  finite K := (finite_singleton α₀.toCl).subset fun z ⟨⟨d, hd⟩, _⟩ => by
    obtain ⟨h1, -⟩ := ite_ne_right_iff.1 hd
    exact ((toCl_eq_iff.2 h1).trans (toCl_out z)).symm
  odd β d hd := by
    obtain ⟨⟨f⟩, -⟩ := ite_ne_right_iff.1 hd
    obtain ⟨h1, x, h2, ho⟩ := (h.iso f).deco d
    rw [h1, h2]
    simp only [List.append_nil, Weyl.wpar_cons, Weyl.wpar_nil, add_zero]
    rw [ptPar, ho]; exact hg
  iso {β γ} f d d' _ _ _ := if_congr ⟨fun ⟨e⟩ => ⟨e.trans f.symm⟩, fun ⟨e⟩ => ⟨e.trans f⟩⟩ rfl rfl
  renumber β d d' _ := by
    split_ifs with hd
    · obtain ⟨f⟩ := hd
      obtain ⟨h1, x, h2, -⟩ := (h.iso f).deco d
      obtain ⟨h1', x', h2', -⟩ := (h.iso f).deco d'
      have hx : x' = x := by
        have h3 : x' ∈ d.P := (d.memP x').2 ((d'.memP x').1 (by rw [h2']; exact List.mem_singleton_self x'))
        rw [h2] at h3; exact List.mem_singleton.1 h3
      rw [h1, h2, h1', h2', hx, Weyl.koszul_eq, Weyl.koszulExp_self _ (by simp), Weyl.χ_zero, one_mul]
    · rw [mul_zero]
  rotate β d d' x o _ _ hx ho _ _ := by
    by_cases hd : Nonempty (Iso α₀ β)
    · obtain ⟨f⟩ := hd
      obtain ⟨g', hg'⟩ := (h.iso f).endsGood x hx
      obtain rfl := Option.some.inj (ho.symm.trans hg')
      rw [if_neg g'.2, one_mul]
    · rw [if_neg hd, mul_zero]

variable (hN : H.IsNondegenerate) (h : IsPlaneLike α₀ g) (hg : par g.1 = 1) (c : ℚ)

theorem single_σ_ne {β : Building H 3 (δ.δ 0).δ} {d : Deco bp β} (hd : (single bp h hg c).σ β d ≠ 0) : Nonempty (Iso α₀ β) := by
  classical exact (ite_ne_right_iff.1 hd).1

/-- **The boundary identity**: a curve without negative ends is not the upper floor of a joined building. -/
theorem boundary_single : BoundaryIdentity hN (single bp h hg c) := fun a _ _ _ d d' _ => by
  refine finsum_eq_zero_of_forall_eq_zero fun x => finsum_mem_eq_zero_of_forall_eq_zero fun M hM => ?_
  by_cases hd : (single bp h hg c).σ _ (d' x M) = 0
  · rw [hd, mul_zero, zero_mul, zero_smul]
  · obtain ⟨f⟩ := single_σ_ne h hg c hd
    obtain ⟨z, hz⟩ := hM.1
    exact absurd (M.e ⟨z, hz⟩).2 (eq_empty_iff_forall_notMem.1 (h.iso f).neg _)

/-- **The Hamiltonian** is the contribution of the curve. -/
theorem hamiltonian_single (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : (single bp h hg c).hamiltonian hN dec = (c * wt α₀) • Weyl.wordT (vars hN par) [] [g] (α₀.cls.1.1.sum - 1) α₀.cls.2 := by
  classical
  set C := single bp h hg c with hC
  obtain ⟨f⟩ : Nonempty (Iso α₀ α₀.toCl.out) := toCl_eq_iff.1 (toCl_out _).symm
  have hf := h.iso f
  have h0 : ∀ x : ClOne δ, x ≠ ⟨α₀.toCl, hf.top⟩ → C.contrib hN x.1.out (dec _) = 0 := fun x hx => by
    have h1 : C.σ x.1.out (dec _) = 0 := by
      by_contra h2
      exact hx (Subtype.ext ((toCl_out _).symm.trans (toCl_eq_iff.2 (single_σ_ne h hg c h2)).symm))
    rw [contrib, h1, mul_zero, ite_self, zero_mul, zero_smul]
  have h1 : C.hamiltonian hN dec = C.contrib hN α₀ (Deco.map f.symm (dec _)) := by
    rw [← C.contrib_congr hN f (Deco.map f.symm (dec _)) (dec _)]
    refine Weyl.W.ext fun m => ?_
    rw [hamiltonian_apply]
    exact finsum_eq_single _ (⟨α₀.toCl, hf.top⟩ : ClOne δ) fun x hx => by rw [h0 x hx]; rfl
  rw [h1]
  generalize Deco.map f.symm (dec _) = d
  obtain ⟨h2, x, h3, ho⟩ := h.deco d
  have w1 : goodWord α₀ d.N = [] := by rw [h2]; rfl
  have w2 : goodWord α₀ d.P = [g] := by rw [h3, goodWord, List.filterMap_cons_some (f := fun x => toGood (α₀.data.orbit x)) (toGood_eq_some.2 ho)]; rfl
  have hσ : C.σ α₀ d = c := if_pos ⟨Iso.refl α₀⟩
  rw [contrib, w1, w2, if_pos h.endsGood, hσ]
  congr 1
  rw [show Weyl.parity (vars hN par) [] = 0 from rfl, Weyl.χ_zero, mul_one, mul_comm]

theorem hamiltonian_single_ne_zero (hc : c ≠ 0) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : (single bp h hg c).hamiltonian hN dec ≠ 0 := by
  classical
  rw [hamiltonian_single]
  have h1 := word_singleton_ne_zero (vars hN par) g
  have h2 := Weyl.coeffWord_self (α₀.cls.1.1.sum - 1) α₀.cls.2 h1
  refine smul_ne_zero (mul_ne_zero hc (wt_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt α₀).ne') fun h3 => ?_
  rw [h3] at h2
  exact zero_ne_one ((mul_zero _).symm.trans h2)

end RigidCount

end Building

/-! ## The plane in the symplectization of the ellipsoid -/

open Building Ellipsoid BuildingDisks NodedSurface

variable {b : ℝ}

/-- **An example**: for the contact form of an irrational ellipsoid there are base points, a parity, and weights of rigid curves which satisfy the boundary identity, with `H ≠ 0`. All terms of the boundary identity are zero here. -/
theorem exists_rigidCount_ellipsoid (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (par : orbits (ellSH hb) → ZMod 2) (bp : orbits (ellSH hb) → S3) (C : RigidCount δ par bp) (dec : ∀ α : Building (ellSH hb) 3 (δ.δ 0).δ, Deco bp α),
      IsBase (ellSH hb) bp ∧ BoundaryIdentity (isNondegenerate_ell hb hirr) C ∧ C.hamiltonian (isNondegenerate_ell hb hirr) dec ≠ 0 ∧
        C.hamiltonian (isNondegenerate_ell hb hirr) dec * C.hamiltonian (isNondegenerate_ell hb hirr) dec = 0 := by
  have hn := isNondegenerate_ell hb hirr
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hn
  obtain ⟨bp, hbp⟩ := exists_isBase (ellSH hb)
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have hgood : ¬ IsBad (ellSH hb) (planeOrbit hb).1 := fun h => by
    have h1 : Even 1 := h.1
    exact absurd h1 (by decide)
  have hα : IsPlaneLike α ⟨planeOrbit hb, hgood⟩ := by
    refine ⟨rfl, rfl, ?_, not_isTrivialCyl_plane hb, rfl, sp () zeroS, rfl, if_pos rfl⟩
    refine isConn_iff.2 fun x y => ?_
    have h1 : IsPreconnected (univ : Set α.dom.S) := by rw [← component_plane x]; exact isPreconnected_connectedComponent
    have h2 := h1.image α.dom.pieceOf (NodedSurface.continuous_pieceOf _).continuousOn
    exact h2.subsingleton ⟨x, mem_univ _, rfl⟩ ⟨y, mem_univ _, rfl⟩
  have hdec : ∀ β : Building (ellSH hb) 3 (δ.δ 0).δ, Nonempty (Deco bp β) := fun β => Deco.exists_deco le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp β
  have hB := RigidCount.boundary_single (par := fun _ => 1) (bp := bp) hn hα rfl 1
  exact ⟨δ, fun _ => 1, bp, RigidCount.single bp hα rfl 1, fun β => (hdec β).some, hbp, hB, RigidCount.hamiltonian_single_ne_zero hn hα rfl 1 one_ne_zero _, RigidCount.hamiltonian_mul_self _ hn hB _⟩

end SFT
