import SFT.Marked.PartValue
import SFT.Marked.FloorOrientation

/-!
# The value of a form on a class of solutions, for lists of the ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16, 18.

Let `Λ` be a perturbation of `∂̄_J̃` over `𝒰` as in `PerturbationOver`, `a` a class of buildings, which need not be connected, and `LN`, `LP` lists of its negative and positive ends.

* `BClass.HasGoodEnds`: the ends of `a` are good, no odd orbit occurs twice at the ends of one sign, and they are those of the lists.
* **`PerturbationOver.endsValue`**: the value of a form `η` of degree `m` on the solutions with `ind D = m + 1` in the class `a`, for the orientation of `∂̄_J̃` which belongs to the lists. It is `0` if `HasGoodEnds` does not hold. `endsValue_eq`: it does not depend on the choice of the orientation.
* **`endsValue_swapN`, `endsValue_swapP`**: the exchange of two neighbours in the lists of the ends has the sign `(-1)^{|p| |q|}`.
* **`exists_solution_of_endsValue`**: if the value is not `0`, there is a solution of index `m` in the class at which `η` is not `0`.

The orientation comes from decorations of the ends and does not use that the building is connected. If an end is bad, or an odd orbit occurs twice at the ends of one sign, it is not defined; the monomial of such ends is `0` or does not belong to the algebra.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

/-- The exchange of two neighbours has the sign `π x π y`. -/
theorem koszulExp_two {L : Type*} [DecidableEq L] (π : L → ZMod 2) (s t : List L) (x y : L) (h : (s ++ x :: y :: t).Nodup) : Weyl.koszulExp π (s ++ x :: y :: t) (s ++ y :: x :: t) = π x * π y := by
  have h1 : (s ++ [x, y] ++ t).Nodup := by simpa using h
  have h2 := Weyl.koszulExp_append (π := π) s t (List.Perm.swap y x []) h1
  have h3 := Weyl.koszulExp_swap (π := π) (a := [x]) (b := [y]) (by simpa using (List.nodup_append.1 (List.nodup_append.1 h1).1).2.1)
  simpa [Weyl.wpar] using h2.trans h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The ends of the class `a` are good, no odd orbit occurs twice at the ends of one sign, and the lists `LN`, `LP` contain the negative and positive ends.** The class need not be connected. -/
structure BClass.HasGoodEnds (par : orbits H → ZMod 2) (a : BClass H) (LN LP : List (OrbitsStar H)) : Prop where
  goodN : GoodEnds par a.1.2.2.1
  goodP : GoodEnds par a.1.2.2.2
  eqN : a.1.2.2.1 = LN
  eqP : a.1.2.2.2 = LP

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))

variable {a : BClass H} {LN LP LN' LP' : List (OrbitsStar H)} {k : ℤ}

/-- Over the objects of the class there are decorations over the lists. -/
theorem exists_numDeco_ends (hl : a.HasGoodEnds 𝔉.orbPar LN LP) {x : R.S.A.Obj} (hx : x ∈ indexClassPart R 𝒰 a k) (T : ChartTriv R x) : ∃ e : NumDeco 𝔉.basePoint (T.bld x), e.HasLists LN LP := by
  have h1 := hx.1.2
  rw [← buildingClass_bld T T.mem] at h1
  have h2 := mem_classSet_iff.1 h1
  obtain ⟨d⟩ := nonempty_numDeco (bp := 𝔉.basePoint) le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint (T.bld x)
  obtain ⟨d', -, h3, h4⟩ := d.toDeco.exists_order (LN := LN) (LP := LP) ((congrArg (fun b : BClass H => b.1.2.2.1) h2).trans hl.eqN) ((congrArg (fun b : BClass H => b.1.2.2.2) h2).trans hl.eqP)
  exact ⟨d'.num, h3, h4⟩

variable {hn hR 𝔉} in
/-- The orientation over the part of a class is determined by the lists. -/
theorem IsListOrientation.eq_of_ends {o o' : PtOrientation R hn hR} (hl : a.HasGoodEnds 𝔉.orbPar LN LP) (ho : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) LN LP o) (ho' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) LN LP o') :
    ∀ y ∈ indexClassPart R 𝒰 a k, ∀ hy, o' y hy = o y hy := fun y hy hys => by
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  obtain ⟨e, he⟩ := exists_numDeco_ends 𝔉 hl hy T
  exact (ho' T T.mem hy hys e he).symm.trans (ho T T.mem hy hys e he)

theorem nodup_puncts {bp : orbits H → Q} {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) : (d.P ++ d.N).Nodup :=
  List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x h1 y h2 e => Set.disjoint_left.1 α.isBuilding.neg_pos ((d.memN x).1 (e ▸ h2)) ((d.memP x).1 h1)⟩

namespace PerturbationOver

open Classical in
/-- **The value of a form `η` of degree `m` on the solutions of index `m` in the class `a` with the lists `LN`, `LP` of ends**: `partValue` for the orientation which belongs to the lists. The class need not be connected. The value is `0` if an end is bad, or if an odd orbit occurs twice at the ends of one sign. -/
def endsValue (a : BClass H) (LN LP : List (OrbitsStar H)) {m : ℕ} (η : EpForm R m) : ℝ :=
  if hl : a.HasGoodEnds 𝔉.orbPar LN LP then h.partValue (hn := hn) (hR := hR) (h.exists_orientation_lists hn hR 𝔉 a m hl.goodN hl.goodP LN LP).choose_spec.1 η else 0

/-- **The value does not depend on the chosen orientation.** -/
theorem endsValue_eq (hl : a.HasGoodEnds 𝔉.orbPar LN LP) {m : ℕ} {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (ho' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a m) LN LP o) (η : EpForm R m) :
    h.endsValue hn hR 𝔉 a LN LP η = h.partValue ho η := by
  rw [endsValue, dif_pos hl]
  exact h.partValue_congr ho _ (ho'.eq_of_ends hl (h.exists_orientation_lists hn hR 𝔉 a m hl.goodN hl.goodP LN LP).choose_spec.2) η

theorem endsValue_smul {m : ℕ} (c : ℝ) (η : EpForm R m) : h.endsValue hn hR 𝔉 a LN LP (c • η) = c * h.endsValue hn hR 𝔉 a LN LP η := by
  unfold endsValue
  split_ifs
  · exact h.partValue_smul _ c η
  · exact (mul_zero c).symm

/-- Two pairs of lists whose decorations differ by an order of sign `χ c`. -/
theorem endsValue_order (hl : a.HasGoodEnds 𝔉.orbPar LN LP) (hl' : a.HasGoodEnds 𝔉.orbPar LN' LP') (c : ZMod 2)
    (hc : ∀ (α : Building H 3 (δ.δ 0).δ) (e : NumDeco 𝔉.basePoint α), e.HasLists LN LP → ∃ e' : NumDeco 𝔉.basePoint α, e'.HasLists LN' LP' ∧ e'.ray = e.ray ∧ open Classical in Weyl.koszulExp (Building.ptPar 𝔉.orbPar α) e.toDeco.ends e'.toDeco.ends = c)
    {m : ℕ} (η : EpForm R m) : h.endsValue hn hR 𝔉 a LN' LP' η = (Weyl.χ c : ℝ) * h.endsValue hn hR 𝔉 a LN LP η := by
  classical
  obtain ⟨o, h1, h2⟩ := h.exists_orientation_lists hn hR 𝔉 a m hl.goodN hl.goodP LN LP
  obtain ⟨o', h1', h2'⟩ := h.exists_orientation_lists hn hR 𝔉 a m hl'.goodN hl'.goodP LN' LP'
  rw [h.endsValue_eq hn hR 𝔉 hl h1 h2, h.endsValue_eq hn hR 𝔉 hl' h1' h2']
  have key : ∀ y ∈ indexClassPart R 𝒰 a m, ∀ hy, o' y hy = o y hy ↔ c = 0 := fun y hy hys => by
    obtain ⟨T⟩ := ChartTriv.nonempty R y
    obtain ⟨e, he⟩ := exists_numDeco_ends 𝔉 hl hy T
    obtain ⟨e', he', hr, hk⟩ := hc _ e he
    have h3 := decoOrx_turn (centreContinuous_all hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint) T.mem hys (j := fun _ => 0) (hr.symm ▸ rayTurn_zero _ e.ray : RayTurn (T.bld y) (fun _ => 0) e.ray e'.ray)
    rw [h2 T T.mem hy hys e he, h2' T T.mem hy hys e' he', decoSign_zero, hk] at h3
    exact h3
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
  · rw [Weyl.χ_zero, Rat.cast_one, one_mul]
    exact h.partValue_congr h1 h1' (fun y hy hys => (key y hy hys).2 rfl) η
  · rw [Weyl.χ_one, Rat.cast_neg, Rat.cast_one, neg_one_mul]
    exact h.partValue_neg h1 h1' (fun y hy hys he => one_ne_zero ((key y hy hys).1 he)) η

/-- **The exchange of two neighbours in the list of the negative ends** has the sign `(-1)^{|p| |q|}`. -/
theorem endsValue_swapN (s t : List (OrbitsStar H)) (p q : OrbitsStar H) {m : ℕ} (η : EpForm R m) :
    h.endsValue hn hR 𝔉 a (s ++ q :: p :: t) LP η = (Weyl.χ (opar 𝔉.orbPar p * opar 𝔉.orbPar q) : ℝ) * h.endsValue hn hR 𝔉 a (s ++ p :: q :: t) LP η := by
  classical
  have hp : (s ++ p :: q :: t).Perm (s ++ q :: p :: t) := (List.Perm.swap q p t).append_left s
  by_cases hl : a.HasGoodEnds 𝔉.orbPar (s ++ p :: q :: t) LP
  · refine h.endsValue_order hn hR 𝔉 hl ⟨hl.1, hl.2, hl.3.trans (Multiset.coe_eq_coe.2 hp), hl.4⟩ _ (fun α e he => ?_) η
    obtain ⟨l₁, l₂, e1, e2, e3⟩ := List.map_eq_append_iff.1 he.1
    obtain ⟨x, l₃, rfl, rfl, e4⟩ := List.map_eq_cons_iff.1 e3
    obtain ⟨y, l₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e4
    have hq : e.N.Perm (l₁ ++ y :: x :: l₄) := e1 ▸ (List.Perm.swap y x l₄).append_left l₁
    refine ⟨{ e with N := l₁ ++ y :: x :: l₄, nodupN := hq.nodup_iff.1 e.nodupN, memN := fun z => hq.mem_iff.symm.trans (e.memN z) }, ⟨by simp [e2], he.2⟩, rfl, ?_⟩
    change Weyl.koszulExp _ (e.P ++ e.N) (e.P ++ (l₁ ++ y :: x :: l₄)) = _
    have hd : (e.P ++ e.N).Nodup := nodup_puncts e.toDeco
    rw [e1, ← List.append_assoc] at hd ⊢
    rw [← List.append_assoc, koszulExp_two _ _ _ _ _ hd]
    rfl
  · have hl' : ¬ a.HasGoodEnds 𝔉.orbPar (s ++ q :: p :: t) LP := fun h1 => hl ⟨h1.1, h1.2, h1.3.trans (Multiset.coe_eq_coe.2 hp.symm), h1.4⟩
    rw [endsValue, dif_neg hl', endsValue, dif_neg hl, mul_zero]

/-- **The exchange of two neighbours in the list of the positive ends.** -/
theorem endsValue_swapP (s t : List (OrbitsStar H)) (p q : OrbitsStar H) {m : ℕ} (η : EpForm R m) :
    h.endsValue hn hR 𝔉 a LN (s ++ q :: p :: t) η = (Weyl.χ (opar 𝔉.orbPar p * opar 𝔉.orbPar q) : ℝ) * h.endsValue hn hR 𝔉 a LN (s ++ p :: q :: t) η := by
  classical
  have hp : (s ++ p :: q :: t).Perm (s ++ q :: p :: t) := (List.Perm.swap q p t).append_left s
  by_cases hl : a.HasGoodEnds 𝔉.orbPar LN (s ++ p :: q :: t)
  · refine h.endsValue_order hn hR 𝔉 hl ⟨hl.1, hl.2, hl.3, hl.4.trans (Multiset.coe_eq_coe.2 hp)⟩ _ (fun α e he => ?_) η
    obtain ⟨l₁, l₂, e1, e2, e3⟩ := List.map_eq_append_iff.1 he.2
    obtain ⟨x, l₃, rfl, rfl, e4⟩ := List.map_eq_cons_iff.1 e3
    obtain ⟨y, l₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e4
    have hq : e.P.Perm (l₁ ++ y :: x :: l₄) := e1 ▸ (List.Perm.swap y x l₄).append_left l₁
    refine ⟨{ e with P := l₁ ++ y :: x :: l₄, nodupP := hq.nodup_iff.1 e.nodupP, memP := fun z => hq.mem_iff.symm.trans (e.memP z) }, ⟨he.1, by simp [e2]⟩, rfl, ?_⟩
    change Weyl.koszulExp _ (e.P ++ e.N) ((l₁ ++ y :: x :: l₄) ++ e.N) = _
    have hd : (e.P ++ e.N).Nodup := nodup_puncts e.toDeco
    rw [e1, List.append_assoc, List.cons_append, List.cons_append] at hd ⊢
    rw [List.append_assoc, List.cons_append, List.cons_append, koszulExp_two _ _ _ _ _ hd]
    rfl
  · have hl' : ¬ a.HasGoodEnds 𝔉.orbPar LN (s ++ q :: p :: t) := fun h1 => hl ⟨h1.1, h1.2, h1.3, h1.4.trans (Multiset.coe_eq_coe.2 hp.symm)⟩
    rw [endsValue, dif_neg hl', endsValue, dif_neg hl, mul_zero]

/-- If the value is not zero, the ends are good, and the form is not zero at a solution of index `m`. -/
theorem exists_solution_of_endsValue {m : ℕ} {η : EpForm R m} (hv : h.endsValue hn hR 𝔉 a LN LP η ≠ 0) : a.HasGoodEnds 𝔉.orbPar LN LP ∧
    ∃ (x : R.S.A.X.PObj.Level 1) (α : Building H 3 (δ.δ 0).δ), R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α ∧ HasInd R α (m + 1) ∧ η.1 x ≠ 0 := by
  unfold endsValue at hv
  split_ifs at hv with hl
  swap
  · exact absurd rfl hv
  refine ⟨hl, ?_⟩
  by_contra hno
  refine hv (h.partValue_eq_zero _ η fun x hx hpos => by_contra fun h0 => hno ?_)
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  have h1 := class_bld T
  have hpos' : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by exact_mod_cast hpos
  refine ⟨x, _, h1, mem_classSet_iff.1 (h1 ▸ hx.1.2), ⟨h1 ▸ hx.1.1, pullΛ_section hR hF.1.1.1 Λ h1 ▸ hpos'⟩, ⟨_, h1, ?_⟩, h0⟩
  rw [add_sub_cancel_right]
  exact h.isIndexAt_of_mem hF hft hx hpos'

theorem endsValue_cast {m m' : ℕ} (e : m = m') (η : EpForm R m) (η' : EpForm R m') (he : η'.1 = formCast e η.1) : h.endsValue hn hR 𝔉 a LN LP η' = h.endsValue hn hR 𝔉 a LN LP η := by
  subst e
  exact congrArg _ (Subtype.ext (he.trans (funext fun x => AlternatingMap.ext fun _ => rfl)))

end PerturbationOver

end SFT
