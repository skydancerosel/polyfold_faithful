import SFT.Marked.Coefficients
import SFT.Algebra.MarkedZero

/-!
# `H(0)` is the Hamiltonian without marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

`H(t)` is a sum over the classes of curves, and the Hamiltonian without marked points is a sum over the curves. Here the two are compared at `t = 0`.

* `Weyl.MarkedPieces.zeroPieces`: the data without the letters `t_i`, if the coefficients for the empty word are rational; `Weyl.MarkedPieces.evalZero_eq`: `H(0)` is their series.
* `ClassIntegrals.withPar`: the same integrals for an equal parity function. The parity of the orbits in the frames `𝔉` is `CZ + n - 3 mod 2`, so `H(t)` lies in an algebra which does not depend on `𝔉`.
* `Building.RigidCount.finsum_contrib`: the Hamiltonian of a count of curves as a sum over the classes.
* **`ClassIntegrals.evalZero_eq_hamiltonian`**: if for the empty word each integral is the count of the rigid curves of the class, then `H(0)` is the image of the Hamiltonian of the count, as a whole series.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

/-! ## 1. The empty word -/

namespace Weyl.MarkedPieces

variable {O τ X : Type*} {V : Vars O} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (S : MarkedPieces V odd 𝕜 X)

/-- **The data for the empty word**, if its coefficients are the rational numbers `c₀ x`. -/
def zeroPieces (c₀ : X → ℚ) (hc : ∀ x, S.c x [] = (c₀ x : 𝕜)) : Pieces V X where
  N := S.N
  P := S.P
  g := S.g
  A := S.A
  c := c₀
  odd x h := by simpa using S.par x [] (hc x ▸ Rat.cast_ne_zero.2 h)
  bdd := by
    obtain ⟨b, hb⟩ := S.bdd
    exact ⟨b, fun x h => hb x [] (hc x ▸ Rat.cast_ne_zero.2 h)⟩
  finite C := (S.finite_words [] C).subset fun x hx => ⟨hc x ▸ Rat.cast_ne_zero.2 hx.1, hx.2⟩

theorem evalZero_eq [Finite τ] (c₀ : X → ℚ) (hc : ∀ x, S.c x [] = (c₀ x : 𝕜)) :
    evalZero V odd 𝕜 ⟨S.H, S.H_mem_noQ⟩ = V.data.cast 𝕜 (S.zeroPieces c₀ hc).H :=
  S.evalZero_H _ rfl rfl rfl rfl hc

end Weyl.MarkedPieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]

/-- **The same integrals for an equal parity function.** -/
def ClassIntegrals.withPar {τ : Type*} {hN : H.IsNondegenerate} {par par' : orbits H → ZMod 2} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (I : ClassIntegrals hN par odd 𝕜) (hp : par = par') : ClassIntegrals hN par' odd 𝕜 where
  L := I.L
  coe_L := I.coe_L
  c := I.c
  supp := I.supp
  nonneg := I.nonneg
  swap := I.swap
  parity := hp ▸ I.parity
  finite := I.finite

/-- The identity of the faces gives the boundary identity also for `withPar`. -/
theorem ClassIntegrals.withPar_boundary {τ : Type*} [Finite τ] {hN : H.IsNondegenerate} {par par' : orbits H → ZMod 2} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (I : ClassIntegrals hN par odd 𝕜) (hp : par = par') {d : τ → ℕ}
    (hd : ∀ i, Weyl.formPar odd i = d i) (h : I.FaceIdentity d) : (I.withPar hp).toPieces.Boundary := by
  subst hp
  exact I.boundary_toPieces hd h

/-! ## 2. The sum over the curves as a sum over the classes -/

theorem finsum_fibres {ι κ M : Type*} [AddCommMonoid M] (φ : ι → κ) (f : ι → M) (hf : (support f).Finite) : ∑ᶠ a, ∑ᶠ i ∈ {i | φ i = a}, f i = ∑ᶠ i, f i := by
  classical
  have h1 : ∀ a, ∑ᶠ i ∈ {i | φ i = a}, f i = ∑ i ∈ hf.toFinset with φ i = a, f i := fun a =>
    finsum_mem_eq_sum_of_inter_support_eq _ (by ext i; simp [and_comm])
  rw [finsum_congr h1, finsum_eq_sum_of_support_subset (s := hf.toFinset.image φ) _ ?_, finsum_eq_sum_of_support_subset (s := hf.toFinset) f (by simp)]
  · exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem φ hi) f
  · intro a ha
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨h2, rfl⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem φ h2)

variable {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

namespace Building.RigidCount

open Building

variable (C : RigidCount δ par bp) (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)

/-- A contribution which is not zero belongs to a rigid curve whose ends are good, without a repeated odd orbit. -/
theorem contrib_ne {α : Building H 3 (δ.δ 0).δ} {d : Deco bp α} {m : Weyl.Mon (Good H)} (h : (C.contrib hN α d).1 m ≠ 0) :
    EndsGood α ∧ C.σ α d ≠ 0 ∧ GoodEnds par α.cls.1.2.2.1 ∧ GoodEnds par α.cls.1.2.2.2 := by
  classical
  have h1 := left_ne_zero_of_mul (a := (_ : ℚ)) (b := (Weyl.wordT (vars hN par) (goodWord α d.N) (goodWord α d.P) (α.cls.1.1.sum - 1) α.cls.2).1 m) h
  have h2 := right_ne_zero_of_mul (a := (_ : ℚ)) (b := (Weyl.wordT (vars hN par) (goodWord α d.N) (goodWord α d.P) (α.cls.1.1.sum - 1) α.cls.2).1 m) h
  obtain ⟨hg, h3⟩ := ite_ne_right_iff.1 (left_ne_zero_of_mul h1)
  rw [Weyl.wordT_apply] at h2
  obtain ⟨⟨rfl, hr⟩, -⟩ := ite_ne_right_iff.1 h2
  refine ⟨hg, right_ne_zero_of_mul h3, ?_, ?_⟩
  · rw [cls_neg d, map_orbit_goodWord fun x hx => hg x (Or.inr ((d.memN x).1 hx)), coe_eq_toMultiset.2 rfl]
    exact ClassIntegrals.goodEnds_of (hN := hN) fun g hg => (hr g hg).1
  · rw [cls_pos d, map_orbit_goodWord fun x hx => hg x (Or.inl ((d.memP x).1 hx)), coe_eq_toMultiset.2 rfl]
    exact ClassIntegrals.goodEnds_of (hN := hN) fun g hg => (hr g hg).2

/-- **The Hamiltonian as a sum over the classes.** -/
theorem finsum_contrib (m : Weyl.Mon (Good H)) :
    (C.hamiltonian hN dec).1 m = ∑ᶠ a : BClass H, ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a}, (C.contrib hN z.out (dec _)).1 m := by
  have h0 : ∀ z : Cl H 3 (δ.δ 0).δ, (C.contrib hN z.out (dec _)).1 m ≠ 0 → z.out.data.top = 0 := fun z hz => (C.rigid _ _ (C.contrib_ne hN hz).2.1).1
  have hfin : (support fun z : Cl H 3 (δ.δ 0).δ => (C.contrib hN z.out (dec _)).1 m).Finite :=
    (((C.pieces hN dec).locFin.2 m).image Subtype.val).subset fun z hz => ⟨⟨z, h0 z hz⟩, hz, rfl⟩
  rw [finsum_fibres (fun z : Cl H 3 (δ.δ 0).δ => z.out.cls) _ hfin, hamiltonian_apply, ← finsum_mem_range (f := fun z : Cl H 3 (δ.δ 0).δ => (C.contrib hN z.out (dec _)).1 m) (g := fun x : ClOne δ => x.1) Subtype.val_injective, finsum_mem_def]
  have hs : (support fun z : Cl H 3 (δ.δ 0).δ => (C.contrib hN z.out (dec _)).1 m) ⊆ range fun x : ClOne δ => x.1 := fun z hz => ⟨⟨z, h0 z hz⟩, rfl⟩
  exact finsum_congr fun z => congrFun (indicator_eq_self.2 hs) z

end Building.RigidCount

/-! ## 3. `H(0)` -/

namespace ClassIntegrals

open Building Building.RigidCount

variable {hN : H.IsNondegenerate} {τ : Type*} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (I : ClassIntegrals hN par odd 𝕜)

theorem goodWord_eq {α : Building H 3 (δ.δ 0).δ} {L : List α.dom.S} (h : ∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) {l : List (Good H)} (e : L.map α.data.orbit = l.map fun g => some g.1) : goodWord α L = l :=
  List.map_injective_iff.2 (fun _ _ h => Subtype.ext (Option.some.inj h)) ((map_orbit_goodWord h).symm.trans e)

/-- **`H(0)` is the Hamiltonian of the rigid curves.** The hypothesis: for the empty word the integral over a class without marked points, whose ends are good, is the count of the rigid curves of the class, for decorations in the order `L` of the ends; for the other classes it is `0`. -/
theorem evalZero_eq_hamiltonian [HasProperEmbedding E Q] [Finite τ] (C : RigidCount δ par bp) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)
    (h0 : ∀ a : BClass H, a.HasGoodLists par ((I.LN a).map fun g => some g.1) ((I.LP a).map fun g => some g.1) → a.1.2.1 = 0 → ∀ D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco bp z.out,
      (∀ z, z.out.cls = a → (D z).N.map z.out.data.orbit = ((I.LN a).map fun g => some g.1) ∧ (D z).P.map z.out.data.orbit = ((I.LP a).map fun g => some g.1)) →
        I.c a [] = ((∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a}, wt z.out * C.σ z.out (D z) : ℚ) : 𝕜))
    (h1 : ∀ a : BClass H, I.c a [] ≠ 0 → GoodEnds par a.1.2.2.1 ∧ GoodEnds par a.1.2.2.2) :
    Weyl.evalZero (vars hN par) odd 𝕜 ⟨I.toPieces.H, I.toPieces.H_mem_noQ⟩ = (vars hN par).data.cast 𝕜 (C.hamiltonian hN dec) := by
  classical
  -- decorations in the order of the lists
  have hD : ∀ α : Building H 3 (δ.δ 0).δ, ∃ d : Deco bp α, AllGood α.cls.1.2.2.1 → AllGood α.cls.1.2.2.2 → d.N.map α.data.orbit = ((I.LN α.cls).map fun g => some g.1) ∧ d.P.map α.data.orbit = ((I.LP α.cls).map fun g => some g.1) := fun α => by
    by_cases h : AllGood α.cls.1.2.2.1 ∧ AllGood α.cls.1.2.2.2
    · obtain ⟨d, -, h2, h3⟩ := (dec α).exists_order (I.coe_L _ h.1).symm (I.coe_L _ h.2).symm
      exact ⟨d, fun _ _ => ⟨h2, h3⟩⟩
    · exact ⟨dec α, fun h2 h3 => absurd ⟨h2, h3⟩ h⟩
  choose D hD using hD
  let good : BClass H → Prop := fun a => a.IsConn ∧ GoodEnds par a.1.2.2.1 ∧ GoodEnds par a.1.2.2.2 ∧ a.1.2.1 = 0
  let c₀ : BClass H → ℚ := fun a => if good a then ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a}, wt z.out * C.σ z.out (D z.out) else 0
  have hc : ∀ a, I.toPieces.c a [] = (c₀ a : 𝕜) := fun a => by
    change (if a.1.2.1 = 0 then I.c (a.withMarks 0) [] else 0) = _
    by_cases ha : good a
    · obtain ⟨a1, a2, a3, a4⟩ := ha
      have e : a.withMarks 0 = a := by rw [← a4]; rfl
      rw [if_pos a4, e]
      refine (h0 a ⟨a1, a2, a3, (I.coe_L _ a2.1).symm, (I.coe_L _ a3.1).symm⟩ a4 (fun z => D z.out) fun z hz => ?_).trans (congrArg _ (if_pos ⟨a1, a2, a3, a4⟩).symm)
      subst hz
      exact hD _ a2.1 a3.1
    · rw [show c₀ a = 0 from if_neg ha, Rat.cast_zero]
      by_contra h
      obtain ⟨a4, h⟩ := ite_ne_right_iff.1 h
      have e : a.withMarks 0 = a := by rw [← a4]; rfl
      rw [e] at h
      exact ha ⟨(I.supp a _ h).1, (h1 a h).1, (h1 a h).2, a4⟩
  rw [I.toPieces.evalZero_eq c₀ hc, ← C.hamiltonian_indep hN dec D]
  refine congrArg _ (Weyl.W.ext fun m => ?_)
  rw [C.finsum_contrib hN D]
  refine finsum_congr fun a => ?_
  change (c₀ a * _) * _ = _
  by_cases ha : good a
  · rw [show c₀ a = _ from if_pos ha, mul_assoc, mul_comm, ← smul_eq_mul, smul_finsum]
    refine finsum_congr fun z => ?_
    rw [smul_finsum]
    refine finsum_congr fun hz => ?_
    obtain ⟨a1, a2, a3, a4⟩ := ha
    obtain rfl : z.out.cls = a := hz
    have hg : EndsGood z.out := (endsGood_iff (D z.out)).2 ⟨a2.1, a3.1⟩
    have eN := goodWord_eq (fun x hx => hg x (Or.inr (((D z.out).memN x).1 hx))) (hD _ a2.1 a3.1).1
    have eP := goodWord_eq (fun x hx => hg x (Or.inl (((D z.out).memP x).1 hx))) (hD _ a2.1 a3.1).2
    rw [contrib, if_pos hg, eN, eP, smul_eq_mul, mul_comm]
    exact (mul_assoc _ _ _).symm
  · rw [show c₀ a = 0 from if_neg ha, zero_mul, zero_mul]
    symm
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
    by_contra h
    refine ha ?_
    obtain rfl : z.out.cls = a := hz
    obtain ⟨-, h2, h3, h4⟩ := C.contrib_ne hN h
    obtain ⟨-, h5, h6, -⟩ := C.rigid _ _ h2
    exact ⟨h6, h3, h4, (congrArg ncard h5).trans (ncard_empty _)⟩

end ClassIntegrals

end SFT
