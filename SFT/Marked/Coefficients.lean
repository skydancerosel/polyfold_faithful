import SFT.Marked.PartValue
import SFT.Marked.ClassPieces
import SFT.Compactness.CompactnessTheorem

/-!
# The coefficients of the Hamiltonian with closed forms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16, 18.

Let `Λ` be a consistent perturbation of `∂̄_J̃` over `𝒰`, `a` a class of buildings, `LN`, `LP` lists of its negative and positive ends, and `Θ_i` smooth forms on `Q` of degree `d i`.

* **`ConsistentPerturbation.classValue`**: the value of a form `η` of degree `m` on the solutions with `ind D = m + 1` in the class `a`, for the orientation of `∂̄_J̃` which belongs to the lists. It is the branched integral for `m > 0` and the sum over the solutions for `m = 0`; it is `0` if the class is not connected, if an end is bad, or if an odd orbit occurs twice at the ends of one sign. `classValue_eq`: it does not depend on the chosen orientation.
* **`classValue_swapN`, `classValue_swapP`**: the exchange of two neighbours in the lists of the ends has the sign `(-1)^{|p| |q|}`.
* **`coefficient`**: `c_a(LN, LP; w)`, the value of `Ω_w`. `coefficient_swap`: the exchange of two neighbours in `w` has the sign `(-1)^{d_i d_j}`; `exists_solution_of_coefficient`: the conditions for a coefficient which is not zero.
* **`coefficient_nil`**: for the empty word it is the rational count of the rigid curves in the Hamiltonian without marked points.
* **`ConsistentPerturbation.classIntegrals`**: for each order `L` of the ends the coefficients satisfy the conditions of `ClassIntegrals`; so they define the Hamiltonian `H(t)`. **`classIntegrals_c`**: they are the values `partValue` of `Ω_w` for all orientations which belong to the lists given by `L`.

For `m = 0` the solutions with marked points are counted too. This is needed for words of functions. The closedness of the forms is not used here.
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
open ConsistentPerturbation (branchSum)

/-- The exchange of two neighbours has the sign `π x π y`. -/
theorem Weyl.koszulExp_neighbours {L : Type*} [DecidableEq L] (π : L → ZMod 2) (s t : List L) (x y : L) (h : (s ++ x :: y :: t).Nodup) : Weyl.koszulExp π (s ++ x :: y :: t) (s ++ y :: x :: t) = π x * π y := by
  have h1 : (s ++ [x, y] ++ t).Nodup := by simpa using h
  have h2 := Weyl.koszulExp_append (π := π) s t (List.Perm.swap y x []) h1
  have h3 := Weyl.koszulExp_swap (π := π) (a := [x]) (b := [y]) (by simpa using (List.nodup_append.1 (List.nodup_append.1 h1).1).2.1)
  simpa [Weyl.wpar] using h2.trans h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The value of a form, for lists of ends -/

/-- **The class `a` has good ends, and the lists `LN`, `LP` contain its negative and positive ends.** The class need not be connected. -/
structure BClass.HasEndLists (par : orbits H → ZMod 2) (a : BClass H) (LN LP : List (OrbitsStar H)) : Prop where
  goodN : GoodEnds par a.1.2.2.1
  goodP : GoodEnds par a.1.2.2.2
  eqN : a.1.2.2.1 = LN
  eqP : a.1.2.2.2 = LP

/-- **The class `a` is connected with good ends, and the lists `LN`, `LP` contain its negative and positive ends.** -/
structure BClass.HasGoodLists (par : orbits H → ZMod 2) (a : BClass H) (LN LP : List (OrbitsStar H)) : Prop where
  conn : a.IsConn
  goodN : GoodEnds par a.1.2.2.1
  goodP : GoodEnds par a.1.2.2.2
  eqN : a.1.2.2.1 = LN
  eqP : a.1.2.2.2 = LP

theorem BClass.HasGoodLists.endLists {par : orbits H → ZMod 2} {a : BClass H} {LN LP : List (OrbitsStar H)} (h : a.HasGoodLists par LN LP) : a.HasEndLists par LN LP := ⟨h.goodN, h.goodP, h.eqN, h.eqP⟩

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

variable (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))

variable {a : BClass H} {LN LP LN' LP' : List (OrbitsStar H)} {k : ℤ}

/-- Over the objects of the class there are decorations over the lists. -/
theorem exists_numDeco_lists (hl : a.HasEndLists 𝔉.orbPar LN LP) {x : R.S.A.Obj} (hx : x ∈ indexClassPart R 𝒰 a k) (T : ChartTriv R x) : ∃ e : NumDeco 𝔉.basePoint (T.bld x), e.HasLists LN LP := by
  have h1 := hx.1.2
  rw [← buildingClass_bld T T.mem] at h1
  have h2 := mem_classSet_iff.1 h1
  obtain ⟨d⟩ := nonempty_numDeco (bp := 𝔉.basePoint) le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint (T.bld x)
  obtain ⟨d', -, h3, h4⟩ := d.toDeco.exists_order (LN := LN) (LP := LP) ((congrArg (fun b : BClass H => b.1.2.2.1) h2).trans hl.eqN) ((congrArg (fun b : BClass H => b.1.2.2.2) h2).trans hl.eqP)
  exact ⟨d'.num, h3, h4⟩

variable {hn hR 𝔉} in
/-- The orientation over the part of a class is determined by the lists. -/
theorem IsListOrientation.eq_of {o o' : PtOrientation R hn hR} (hl : a.HasGoodLists 𝔉.orbPar LN LP) (ho : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) LN LP o) (ho' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) LN LP o') :
    ∀ y ∈ indexClassPart R 𝒰 a k, ∀ hy, o' y hy = o y hy := fun y hy hys => by
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  obtain ⟨e, he⟩ := exists_numDeco_lists 𝔉 hl.endLists hy T
  exact (ho' T T.mem hy hys e he).symm.trans (ho T T.mem hy hys e he)

theorem nodup_ends {bp : orbits H → Q} {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) : (d.P ++ d.N).Nodup :=
  List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x h1 y h2 e => Set.disjoint_left.1 α.isBuilding.neg_pos ((d.memN x).1 (e ▸ h2)) ((d.memP x).1 h1)⟩

namespace ConsistentPerturbation

open Classical in
/-- **The value of a form `η` of degree `m` on the solutions of index `m` in the class `a` with the lists `LN`, `LP` of ends**: `partValue` for the orientation which belongs to the lists. It is `0` if the class is not connected, if an end is bad, or if an odd orbit occurs twice at the ends of one sign. -/
def classValue (a : BClass H) (LN LP : List (OrbitsStar H)) {m : ℕ} (η : EpForm R m) : ℝ :=
  if hl : a.HasGoodLists 𝔉.orbPar LN LP then h.over.partValue (hn := hn) (hR := hR) (h.over.exists_orientation_lists hn hR 𝔉 a m hl.goodN hl.goodP LN LP).choose_spec.1 η else 0

/-- **The value does not depend on the chosen orientation.** -/
theorem classValue_eq (hl : a.HasGoodLists 𝔉.orbPar LN LP) {m : ℕ} {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (ho' : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a m) LN LP o) (η : EpForm R m) :
    h.classValue hn hR 𝔉 a LN LP η = h.over.partValue ho η := by
  rw [classValue, dif_pos hl]
  exact h.over.partValue_congr ho _ (ho'.eq_of hl (h.over.exists_orientation_lists hn hR 𝔉 a m hl.goodN hl.goodP LN LP).choose_spec.2) η

theorem classValue_smul {m : ℕ} (c : ℝ) (η : EpForm R m) : h.classValue hn hR 𝔉 a LN LP (c • η) = c * h.classValue hn hR 𝔉 a LN LP η := by
  unfold classValue
  split_ifs
  · exact h.over.partValue_smul _ c η
  · exact (mul_zero c).symm

/-- Two pairs of lists whose decorations differ by an order of sign `χ c`. -/
theorem classValue_order (hl : a.HasGoodLists 𝔉.orbPar LN LP) (hl' : a.HasGoodLists 𝔉.orbPar LN' LP') (c : ZMod 2)
    (hc : ∀ (α : Building H 3 (δ.δ 0).δ) (e : NumDeco 𝔉.basePoint α), e.HasLists LN LP → ∃ e' : NumDeco 𝔉.basePoint α, e'.HasLists LN' LP' ∧ e'.ray = e.ray ∧ open Classical in Weyl.koszulExp (Building.ptPar 𝔉.orbPar α) e.toDeco.ends e'.toDeco.ends = c)
    {m : ℕ} (η : EpForm R m) : h.classValue hn hR 𝔉 a LN' LP' η = (Weyl.χ c : ℝ) * h.classValue hn hR 𝔉 a LN LP η := by
  classical
  obtain ⟨o, h1, h2⟩ := h.over.exists_orientation_lists hn hR 𝔉 a m hl.goodN hl.goodP LN LP
  obtain ⟨o', h1', h2'⟩ := h.over.exists_orientation_lists hn hR 𝔉 a m hl'.goodN hl'.goodP LN' LP'
  rw [h.classValue_eq hn hR 𝔉 hl h1 h2, h.classValue_eq hn hR 𝔉 hl' h1' h2']
  have key : ∀ y ∈ indexClassPart R 𝒰 a m, ∀ hy, o' y hy = o y hy ↔ c = 0 := fun y hy hys => by
    obtain ⟨T⟩ := ChartTriv.nonempty R y
    obtain ⟨e, he⟩ := exists_numDeco_lists 𝔉 hl.endLists hy T
    obtain ⟨e', he', hr, hk⟩ := hc _ e he
    have h3 := decoOrx_turn (centreContinuous_all hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint) T.mem hys (j := fun _ => 0) (hr.symm ▸ rayTurn_zero _ e.ray : RayTurn (T.bld y) (fun _ => 0) e.ray e'.ray)
    rw [h2 T T.mem hy hys e he, h2' T T.mem hy hys e' he', decoSign_zero, hk] at h3
    exact h3
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
  · rw [Weyl.χ_zero, Rat.cast_one, one_mul]
    exact h.over.partValue_congr h1 h1' (fun y hy hys => (key y hy hys).2 rfl) η
  · rw [Weyl.χ_one, Rat.cast_neg, Rat.cast_one, neg_one_mul]
    exact h.over.partValue_neg h1 h1' (fun y hy hys he => one_ne_zero ((key y hy hys).1 he)) η

/-- **The exchange of two neighbours in the list of the negative ends** has the sign `(-1)^{|p| |q|}`. -/
theorem classValue_swapN (s t : List (OrbitsStar H)) (p q : OrbitsStar H) {m : ℕ} (η : EpForm R m) :
    h.classValue hn hR 𝔉 a (s ++ q :: p :: t) LP η = (Weyl.χ (opar 𝔉.orbPar p * opar 𝔉.orbPar q) : ℝ) * h.classValue hn hR 𝔉 a (s ++ p :: q :: t) LP η := by
  classical
  have hp : (s ++ p :: q :: t).Perm (s ++ q :: p :: t) := (List.Perm.swap q p t).append_left s
  by_cases hl : a.HasGoodLists 𝔉.orbPar (s ++ p :: q :: t) LP
  · refine h.classValue_order hn hR 𝔉 hl ⟨hl.1, hl.2, hl.3, hl.4.trans (Multiset.coe_eq_coe.2 hp), hl.5⟩ _ (fun α e he => ?_) η
    obtain ⟨l₁, l₂, e1, e2, e3⟩ := List.map_eq_append_iff.1 he.1
    obtain ⟨x, l₃, rfl, rfl, e4⟩ := List.map_eq_cons_iff.1 e3
    obtain ⟨y, l₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e4
    have hq : e.N.Perm (l₁ ++ y :: x :: l₄) := e1 ▸ (List.Perm.swap y x l₄).append_left l₁
    refine ⟨{ e with N := l₁ ++ y :: x :: l₄, nodupN := hq.nodup_iff.1 e.nodupN, memN := fun z => hq.mem_iff.symm.trans (e.memN z) }, ⟨by simp [e2], he.2⟩, rfl, ?_⟩
    change Weyl.koszulExp _ (e.P ++ e.N) (e.P ++ (l₁ ++ y :: x :: l₄)) = _
    have hd : (e.P ++ e.N).Nodup := nodup_ends e.toDeco
    rw [e1, ← List.append_assoc] at hd ⊢
    rw [← List.append_assoc, Weyl.koszulExp_neighbours _ _ _ _ _ hd]
    rfl
  · have hl' : ¬ a.HasGoodLists 𝔉.orbPar (s ++ q :: p :: t) LP := fun h1 => hl ⟨h1.1, h1.2, h1.3, h1.4.trans (Multiset.coe_eq_coe.2 hp.symm), h1.5⟩
    rw [classValue, dif_neg hl', classValue, dif_neg hl, mul_zero]

/-- **The exchange of two neighbours in the list of the positive ends.** -/
theorem classValue_swapP (s t : List (OrbitsStar H)) (p q : OrbitsStar H) {m : ℕ} (η : EpForm R m) :
    h.classValue hn hR 𝔉 a LN (s ++ q :: p :: t) η = (Weyl.χ (opar 𝔉.orbPar p * opar 𝔉.orbPar q) : ℝ) * h.classValue hn hR 𝔉 a LN (s ++ p :: q :: t) η := by
  classical
  have hp : (s ++ p :: q :: t).Perm (s ++ q :: p :: t) := (List.Perm.swap q p t).append_left s
  by_cases hl : a.HasGoodLists 𝔉.orbPar LN (s ++ p :: q :: t)
  · refine h.classValue_order hn hR 𝔉 hl ⟨hl.1, hl.2, hl.3, hl.4, hl.5.trans (Multiset.coe_eq_coe.2 hp)⟩ _ (fun α e he => ?_) η
    obtain ⟨l₁, l₂, e1, e2, e3⟩ := List.map_eq_append_iff.1 he.2
    obtain ⟨x, l₃, rfl, rfl, e4⟩ := List.map_eq_cons_iff.1 e3
    obtain ⟨y, l₄, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e4
    have hq : e.P.Perm (l₁ ++ y :: x :: l₄) := e1 ▸ (List.Perm.swap y x l₄).append_left l₁
    refine ⟨{ e with P := l₁ ++ y :: x :: l₄, nodupP := hq.nodup_iff.1 e.nodupP, memP := fun z => hq.mem_iff.symm.trans (e.memP z) }, ⟨he.1, by simp [e2]⟩, rfl, ?_⟩
    change Weyl.koszulExp _ (e.P ++ e.N) ((l₁ ++ y :: x :: l₄) ++ e.N) = _
    have hd : (e.P ++ e.N).Nodup := nodup_ends e.toDeco
    rw [e1, List.append_assoc, List.cons_append, List.cons_append] at hd ⊢
    rw [List.append_assoc, List.cons_append, List.cons_append, Weyl.koszulExp_neighbours _ _ _ _ _ hd]
    rfl
  · have hl' : ¬ a.HasGoodLists 𝔉.orbPar LN (s ++ q :: p :: t) := fun h1 => hl ⟨h1.1, h1.2, h1.3, h1.4, h1.5.trans (Multiset.coe_eq_coe.2 hp.symm)⟩
    rw [classValue, dif_neg hl', classValue, dif_neg hl, mul_zero]

/-- If the value is not zero, the ends are good, and the form is not zero at a solution of index `m`. -/
theorem exists_solution_of_classValue {m : ℕ} {η : EpForm R m} (hv : h.classValue hn hR 𝔉 a LN LP η ≠ 0) : a.HasGoodLists 𝔉.orbPar LN LP ∧
    ∃ (x : R.S.A.X.PObj.Level 1) (α : Building H 3 (δ.δ 0).δ), R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α ∧ HasInd R α (m + 1) ∧ η.1 x ≠ 0 := by
  unfold classValue at hv
  split_ifs at hv with hl
  swap
  · exact absurd rfl hv
  refine ⟨hl, ?_⟩
  by_contra hno
  refine hv (h.over.partValue_eq_zero _ η fun x hx hpos => by_contra fun h0 => hno ?_)
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  have h1 := class_bld T
  have hpos' : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by exact_mod_cast hpos
  refine ⟨x, _, h1, mem_classSet_iff.1 (h1 ▸ hx.1.2), ⟨h1 ▸ hx.1.1, pullΛ_section hR hF.1.1.1 Λ h1 ▸ hpos'⟩, ⟨_, h1, ?_⟩, h0⟩
  rw [add_sub_cancel_right]
  exact h.isIndexAt_of_mem hF hft hx hpos'

theorem classValue_cast {m m' : ℕ} (e : m = m') (η : EpForm R m) (η' : EpForm R m') (he : η'.1 = formCast e η.1) : h.classValue hn hR 𝔉 a LN LP η' = h.classValue hn hR 𝔉 a LN LP η := by
  subst e
  exact congrArg _ (Subtype.ext (he.trans (funext fun x => AlternatingMap.ext fun _ => rfl)))

/-! ## 2. The coefficients -/

variable {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-- **The coefficient `c_a(LN, LP; w)`** of the Hamiltonian: the value of `Ω_w = ∑_σ ev_{σ(1)}^*Θ_{i₁} ∧ … ∧ ev_{σ(r)}^*Θ_{i_r}` on the solutions of index `deg w` in the class `a`. -/
def coefficient (a : BClass H) (LN LP : List (OrbitsStar H)) (w : List τ) : ℝ := h.classValue hn hR 𝔉 a LN LP ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩

/-- **The exchange of two neighbours in the word** has the sign `(-1)^{d_i d_j}`. -/
theorem coefficient_swap (w w' : List τ) (i j : τ) : h.coefficient hn hR 𝔉 Θ hΘ a LN LP (w ++ i :: j :: w') = (-1) ^ (d i * d j) * h.coefficient hn hR 𝔉 Θ hΘ a LN LP (w ++ j :: i :: w') := by
  unfold coefficient
  rw [← h.classValue_smul]
  exact h.classValue_cast hn hR 𝔉 (wordDeg_swap d i j w w') _ _ (evalForm_swap R Θ i j w w')

/-- **A coefficient which is not zero** belongs to a class with good ends, one letter for each marked point, and a solution with `ind D = deg w + 1`. -/
theorem exists_solution_of_coefficient {w : List τ} (hv : h.coefficient hn hR 𝔉 Θ hΘ a LN LP w ≠ 0) : a.HasGoodLists 𝔉.orbPar LN LP ∧
    ∃ α : Building H 3 (δ.δ 0).δ, α.cls = a ∧ IsSolutionFor 𝒰 Λ α ∧ HasInd R α (wordDeg d w + 1) ∧ w.length = α.data.mark.ncard := by
  obtain ⟨h1, x, α, h2, h3, h4, h5, h6⟩ := h.exists_solution_of_classValue hn hR 𝔉 hv
  exact ⟨h1, α, h3, h4, h5, by_contra fun h7 => h6 (evalForm_eq_zero_of_card R Θ w x h2 h7)⟩

theorem partValue_zero {o : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 a ((0 : ℕ) : ℤ)) o) (η : EpForm R 0) : h.over.partValue ho η = zeroSum 𝒰 Λ a o η := dif_neg (lt_irrefl 0)

/-- For the empty word the form is the constant `1` at the buildings without marked points. -/
theorem evalForm_nil {x : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hm : α.data.mark = ∅) (v) : evalForm R Θ [] x v = 1 := by
  obtain ⟨T⟩ := isFiniteValued_markValues R (R.S.A.X.PObj.levelVal 1 x)
  have h1 := congrArg Multiset.card (T.values _ T.mem)
  rw [markValues_eq R hx, Multiset.card_map, α.card_markMultiset, hm, ncard_empty, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (Finset.univ : Finset (Fin T.n)) = ∅ := Finset.univ_eq_empty_iff.2 (h1 ▸ Fin.isEmpty)
  rw [evalForm, wordForm_eq _ _ _ T x T.mem, Numbering.form, h2]
  rfl

variable (hN : H.IsNondegenerate) {S : CountSigns R 𝒰 Λ (czParity J) 𝔉.basePoint} (hS : S.sgn = signOf (repOr hn hR 𝔉)) {o : PtOrientation R hn hR} {η : EpForm R 0}
include hS

/-- At a rigid curve the value of the constant `1` is the signed weight in the Hamiltonian without marked points. -/
theorem bldValue_eq_count {α : Building H 3 (δ.δ 0).δ} (h1 : IsOrOver (indexClassPart R 𝒰 α.cls ((0 : ℕ) : ℤ)) o) (h2 : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 α.cls ((0 : ℕ) : ℤ)) LN LP o) (hr : IsRigid R 𝒰 Λ α)
    (hη : ∀ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α → (η.1 x fun _ => 0) = 1) (d : Deco 𝔉.basePoint α) (hN' : d.N.map α.data.orbit = LN) (hP' : d.P.map α.data.orbit = LP) :
    bldValue Λ o η α = ((S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).σ α d : ℝ) := by
  obtain ⟨x, hx⟩ := h.over.exists_level_obj hn hR hr.1.1
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (class_bld T))
  have hys := smooth_of_solution h hR (isTameFredholm_rep hn hR).1 hr.1.1 hx
  have hd := Deco.Along.map f d
  have h3 : repOr hn hR 𝔉 x T (d.map f) hys = o _ hys := h2 T T.mem (h.over.mem_zeroPart hn hR hr.1.1 hr.1.2 hx) hys (d.map f).num ⟨hd.orbits.1.trans hN', hd.orbits.2.trans hP'⟩
  have h4 : branchSum R Λ (signOf (repOr hn hR 𝔉) x T (d.map f)) = branchSum R Λ (ptSign o x) := Finset.sum_congr rfl fun L hL => congrArg (_ * ·) <| by
    rw [(signOf_rigid h hR (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) _ (hr.iso f) hys hL).1, h3, ptSign, dif_pos hys]
  rw [CountSigns.rigidCount_eq_branchSum h hn hR hN hS hr d T f, h4, h.over.bldValue_eq h1 η hr.1.1 hr.1.2 hx, ptValue, hη x hx, mul_one]

theorem zeroSum_eq_count (h1 : IsOrOver (indexClassPart R 𝒰 a ((0 : ℕ) : ℤ)) o) (h2 : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a ((0 : ℕ) : ℤ)) LN LP o) (hc : a.IsConn) (ha : a.1.2.1 = 0)
    (hη : ∀ (x : R.S.A.X.PObj.Level 1) (α : Building H 3 (δ.δ 0).δ), R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α → α.data.mark = ∅ → (η.1 x fun _ => 0) = 1)
    (D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco 𝔉.basePoint z.out) (hD : ∀ z, z.out.cls = a → (D z).N.map z.out.data.orbit = LN ∧ (D z).P.map z.out.data.orbit = LP) :
    zeroSum 𝒰 Λ a o η = ((∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a}, wt z.out * (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).σ z.out (D z) : ℚ) : ℝ) := by
  have hfin := h.over.finite_oneSolutions hn hR a
  refine (finsum_mem_eq_finite_toFinset_sum _ hfin).trans ?_
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := hfin.toFinset) _ ?_, Rat.cast_sum]
  · refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨rfl, hz'⟩ := hfin.mem_toFinset.1 hz
    have hr : IsRigid R 𝒰 Λ z.out := ⟨hz', hc, (ncard_eq_zero z.out.isBuilding.finite_mark).1 ha⟩
    rw [Rat.cast_mul, h.bldValue_eq_count hn hR 𝔉 hN hS h1 h2 hr (fun x hx => hη x _ hx hr.2.2) (D z) (hD z rfl).1 (hD z rfl).2]
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_support, Finite.coe_toFinset]
    refine and_congr_left fun h3 => ⟨fun e => ?_, fun h4 => h4.1⟩
    have hr : IsRigid R 𝒰 Λ z.out := by_contra fun h4 => h3 (by rw [S.rigidCount_zero h hn hR _ _ hN _ h4, mul_zero])
    exact ⟨e, hr.1⟩

/-- **For the empty word** and a class without marked points the coefficient is the rational count of the rigid curves of the class, for the signs `S` in the Hamiltonian without marked points. -/
theorem coefficient_nil (hl : a.HasGoodLists 𝔉.orbPar LN LP) (ha : a.1.2.1 = 0)
    (D : ∀ z : Cl H 3 (δ.δ 0).δ, Deco 𝔉.basePoint z.out) (hD : ∀ z, z.out.cls = a → (D z).N.map z.out.data.orbit = LN ∧ (D z).P.map z.out.data.orbit = LP) :
    h.coefficient hn hR 𝔉 Θ hΘ a LN LP [] = ((∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a}, wt z.out * (S.rigidCount h hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).σ z.out (D z) : ℚ) : ℝ) := by
  obtain ⟨o, h1, h2⟩ := h.over.exists_orientation_lists hn hR 𝔉 a ((0 : ℕ) : ℤ) hl.goodN hl.goodP LN LP
  exact ((h.classValue_eq hn hR 𝔉 hl (m := 0) h1 h2 _).trans (h.partValue_zero hn hR h1 _)).trans
    (h.zeroSum_eq_count hn hR 𝔉 hN hS h1 h2 hl.conn ha (fun _ _ hx hm => evalForm_nil Θ hx hm _) D hD)

end ConsistentPerturbation

/-! ## 3. The integrals over the classes -/

theorem parity_eq_sum_opar (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) {s : Multiset (OrbitsStar H)} {l : List (Good H)} (hs : ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) :
    Weyl.parity (vars hN par) l = (s.map (opar par)).sum := by
  rw [← hs]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  by_cases h : par g.1 = 1
  · exact (if_pos h).trans h.symm
  · exact (if_neg h).trans ((show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ h).symm

theorem formPar_odd {τ : Type*} (d : τ → ℕ) (i : τ) : Weyl.formPar (fun i => Odd (d i)) i = (d i : ZMod 2) := by
  classical
  unfold Weyl.formPar
  split_ifs with h
  · exact (ZMod.natCast_eq_one_iff_odd.2 h).symm
  · exact (ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 h)).symm

variable (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s)

/-- **The integrals of forms over the classes of curves, for a consistent perturbation.** `L` is the order of the ends, for example `goodList`. -/
def ConsistentPerturbation.classIntegrals (hN : H.IsNondegenerate) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) :
    ClassIntegrals hN 𝔉.orbPar (fun i => Odd (d i)) ℝ where
  L := L
  coe_L := hL
  c a w := h.coefficient hn hR 𝔉 Θ hΘ a ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1) w
  supp a w hv := by
    obtain ⟨h1, α, rfl, -, -, h2⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ hv
    exact ⟨h1.conn, h2.symm, h1.goodN.1, h1.goodP.1⟩
  nonneg a w hv := by
    obtain ⟨-, α, rfl, -⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ hv
    exact ⟨Multiset.sum_nonneg α.genera_nonneg, α.area_nonneg⟩
  swap a l i j l' := by
    rw [h.coefficient_swap, formPar_odd, formPar_odd, ← Nat.cast_mul, Weyl.χ_natCast]
    push_cast
    rfl
  parity a w hv := by
    obtain ⟨h1, α, rfl, -, h2, -⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ hv
    obtain ⟨e⟩ := nonempty_numDeco (bp := 𝔉.basePoint) le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔉.isBase_basePoint α
    have h3 := hasInd_parity hn hR (isTameFredholm_rep hn hR).1 h2 e.toDeco
    rw [parity_eq_sum_opar hN _ (hL _ h1.goodN.1), parity_eq_sum_opar hN _ (hL _ h1.goodP.1), cls_neg e.toDeco, cls_pos e.toDeco, Weyl.wpar_eq_wordDeg (formPar_odd d), 𝔉.orbPar_eq, Multiset.map_coe, Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe, List.map_map, List.map_map,
      ← List.sum_append, ← List.map_append]
    refine h3.trans ?_
    push_cast
    exact add_comm _ _
  finite C := by
    refine ((moduliCompact hn δ).finite_classes_le hN ⌈C⌉₊ C).subset fun a ⟨⟨w, hv⟩, hC⟩ => ?_
    obtain ⟨-, α, rfl, h2, -⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ hv
    have h3 : (0 : ℝ) ≤ α.cls.1.1.sum := by exact_mod_cast Multiset.sum_nonneg α.genera_nonneg
    have h4 : (0 : ℝ) ≤ α.cls.2 := α.area_nonneg
    have h5 := totalPeriod_nonneg α.cls.1.2.2.2
    have h6 : (0 : ℝ) ≤ α.cls.1.2.1 := Nat.cast_nonneg _
    refine ⟨α.genera_nonneg, ?_, by rw [α.inv_cls]; exact h.maxHeight_ne_zero α h2.1 h2.2, by linarith⟩
    exact_mod_cast (show (α.cls.1.2.1 : ℝ) ≤ C by linarith).trans (Nat.le_ceil C)

open Classical in
/-- **The integral over a class is the value `partValue` of `Ω_w`**, for all orientations which belong to the lists given by `L`; it is `0` if the class is not connected, if the number of the marked points is not the length of `w`, or if the ends are not good. -/
theorem ConsistentPerturbation.classIntegrals_c (hN : H.IsNondegenerate) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (a : BClass H) (w : List τ) {o : PtOrientation R hn hR}
    (ho : GoodEnds 𝔉.orbPar a.1.2.2.1 → GoodEnds 𝔉.orbPar a.1.2.2.2 → IsOrOver (indexClassPart R 𝒰 a (wordDeg d w)) o)
    (ho' : GoodEnds 𝔉.orbPar a.1.2.2.1 → GoodEnds 𝔉.orbPar a.1.2.2.2 → IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a (wordDeg d w)) ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1) o) :
    (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a w =
      if ha : a.IsConn ∧ a.1.2.1 = w.length ∧ GoodEnds 𝔉.orbPar a.1.2.2.1 ∧ GoodEnds 𝔉.orbPar a.1.2.2.2 then h.over.partValue (ho ha.2.2.1 ha.2.2.2) ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩ else 0 := by
  split_ifs with ha
  · exact h.classValue_eq hn hR 𝔉 ⟨ha.1, ha.2.2.1, ha.2.2.2, (hL _ ha.2.2.1.1).symm, (hL _ ha.2.2.2.1).symm⟩ _ (ho' ha.2.2.1 ha.2.2.2) _
  · by_contra hv
    obtain ⟨h1, α, rfl, -, -, h2⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ hv
    exact ha ⟨h1.conn, h2.symm, h1.goodN, h1.goodP⟩

end SFT
