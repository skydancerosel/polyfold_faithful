import SFT.Invariance.BlockSignLaws
import SFT.Orientation.DecoFree

/-!
# The orientations over the classes with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 15; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.16 and 12.5.4.

For a class `a` of buildings and two lists `LN`, `LP` of orbits, the orientations `limDeco(x, d)` for the decorations `d` whose punctures stand over `LN` and `LP` do not depend on `d`, if all orbits at the ends of `a` are good and no odd orbit occurs twice at the ends of one sign. So they form one orientation of `∂̄_J̃` over the part of `a`. This holds for every class: marked points, several parts and every index are allowed.

* `Building.NumDeco.HasLists`, `ModelDeco.HasLists`: the punctures stand over the given lists; morphisms and the transport in the charts preserve this;
* **`Building.decoSign_eq_zero_of_lists`**: the sign for two such decorations is `+1`;
* `IsFloorOrientation.exists_isOrientationOver`: orientations with values in decorations which satisfy a condition `P` give an orientation over `V`, if they do not depend on the decoration;
* **`exists_isOrientationOver_lists`**: the orientation over an open saturated part of a class;
* **`MarkedPerturbation.exists_orientation_block`**: the hypothesis of `isBlockSumZero_of_orientations` for the signs `blockSignOf hΦ limDeco`;
* **`MarkedPerturbation.isBlockSumZero_blockSignOf`**: with these signs the sums over the boundary points are zero; **`MarkedPerturbation.exists_branchSigns`**: they satisfy the laws `BranchSigns`.

The continuity `CentreContinuous` of the orientations at the buildings with one floor is a hypothesis here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

/-! ## 1. Decorations over given lists of orbits -/

section FirstLE

variable {S M : Type*} [DecidableEq M]

/-- The label of `x` occurs in the list `L` not later than that of `y`, if the label of `y` occurs at most once in `L`. -/
def FirstLE (f : S → M) (L : List M) (x y : S) : Prop := L.count (f y) ≤ 1 → L.idxOf (f x) ≤ L.idxOf (f y)

theorem idxOf_le_of_getElem {L : List M} {i : ℕ} (hi : i < L.length) : L.idxOf L[i] ≤ i := by
  by_contra h
  have h1 := List.not_of_lt_findIdx (not_le.1 h)
  simp at h1

/-- The elements of a list `l` stand in the order given by the list of their labels. -/
theorem pairwise_firstLE (f : S → M) (l : List S) : l.Pairwise (FirstLE f (l.map f)) := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij hc => ?_
  have hi' : i < (l.map f).length := by rwa [List.length_map]
  have hj' : j < (l.map f).length := by rwa [List.length_map]
  have h1 : (l.map f)[i] = f l[i] := List.getElem_map _
  have h2 : (l.map f)[j] = f l[j] := List.getElem_map _
  have h3 : (l.map f).idxOf (f l[i]) ≤ i := by rw [← h1]; exact idxOf_le_of_getElem hi'
  have h4 : (l.map f).idxOf (f l[j]) ≤ j := by rw [← h2]; exact idxOf_le_of_getElem hj'
  refine h3.trans ?_
  by_contra h5
  have h6 : (l.map f).idxOf (f l[j]) < j := (not_le.1 h5).trans hij
  have h7 : (l.map f)[(l.map f).idxOf (f l[j])]'(h6.trans hj') = f l[j] := List.getElem_idxOf (h6.trans hj')
  have h8 : List.Duplicate (f l[j]) (l.map f) := List.duplicate_iff_exists_distinct_get.2 ⟨⟨_, h6.trans hj'⟩, ⟨j, hj'⟩, h6, h7.symm, h2.symm⟩
  exact absurd hc (not_le.2 (List.duplicate_iff_two_le_count.1 h8))

/-- Two different elements of `l`, whose labels occur once, stand in one order only. -/
theorem FirstLE.false {f : S → M} {l : List S} {x y : S} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) (cx : Multiset.count (f x) (l.map f : Multiset M) ≤ 1) (cy : Multiset.count (f y) (l.map f : Multiset M) ≤ 1)
    (h1 : FirstLE f (l.map f) x y) (h2 : FirstLE f (l.map f) y x) : False := by
  rw [Multiset.coe_count] at cx cy
  have h7 : f x = f y := (List.idxOf_inj (List.mem_map_of_mem hx)).1 (le_antisymm (h1 cy) (h2 cx))
  have h8 : ({x, y} : Multiset S) ≤ (l : Multiset S) := (Multiset.le_iff_subset (by simpa using hxy)).2 fun z hz => by
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · exact hx
    · rw [Multiset.mem_singleton.1 hz]; exact hy
  have h9 := Multiset.count_le_of_le (f x) (Multiset.map_le_map (f := f) h8)
  rw [Multiset.map_coe, Multiset.coe_count] at h9
  refine absurd (h9.trans cx) ?_
  simp [← h7]

end FirstLE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {bp : orbits H → Q}

namespace Building

section Lists

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α β : Building H k δ₀}

/-- **The punctures stand over the lists** `LN` (negative) and `LP` (positive) of orbits. -/
def NumDeco.HasLists (LN LP : List (OrbitsStar H)) (d : NumDeco bp α) : Prop := d.N.map α.data.orbit = LN ∧ d.P.map α.data.orbit = LP

/-- The same for the classes. -/
def DecoClass.HasLists (LN LP : List (OrbitsStar H)) (c : DecoClass bp α) : Prop := ∃ d : NumDeco bp α, d.cls = c ∧ d.HasLists LN LP

variable {LN LP : List (OrbitsStar H)}

theorem NumDeco.hasLists_cls_iff {d : NumDeco bp α} : d.cls.HasLists LN LP ↔ d.HasLists LN LP := by
  refine ⟨fun ⟨d', h1, h2⟩ => ?_, fun h => ⟨d, rfl, h⟩⟩
  have h3 := NumDeco.cls_eq_iff.1 h1
  rw [HasLists, h3.1, h3.2.1]
  exact h2

/-- Maps of decorations preserve the lists of orbits. -/
theorem DecoMap.hasLists_map_iff (F : DecoMap bp α β) {c : DecoClass bp α} : (F.map c).HasLists LN LP ↔ c.HasLists LN LP := by
  obtain ⟨d, rfl⟩ := c.exists_rep
  obtain ⟨d', hd⟩ := F.exists_rel d
  rw [F.map_mk_iff.2 hd, NumDeco.hasLists_cls_iff, NumDeco.hasLists_cls_iff, NumDeco.HasLists, NumDeco.HasLists, hd.1, hd.2.1, List.map_map, List.map_map]
  rw [show d.N.map (β.data.orbit ∘ F.f) = d.N.map α.data.orbit from List.map_congr_left fun x hx => F.orbit x (Or.inr ((d.memN x).1 hx)), show d.P.map (β.data.orbit ∘ F.f) = d.P.map α.data.orbit from List.map_congr_left fun x hx => F.orbit x (Or.inl ((d.memP x).1 hx))]

/-- **The sign for two decorations over the same lists of orbits** is `+1`, if all orbits at the ends are good and no odd orbit occurs twice at the ends of one sign. The rays may differ by rotations. -/
theorem decoSign_eq_zero_of_lists {par : orbits H → ZMod 2} (hg : AllGood α.inv.2.1) (hg' : AllGood α.inv.2.2) (h1' : OddOnce par α.inv.2.1) (h2' : OddOnce par α.inv.2.2) {d d' : NumDeco bp α} (hd : d.HasLists LN LP) (hd' : d'.HasLists LN LP) (j : α.dom.S → ℕ) :
    decoSign par α j (d.P ++ d.N) (d'.P ++ d'.N) = 0 := by
  classical
  have hP : d.P.Perm d'.P := (List.perm_ext_iff_of_nodup d.nodupP d'.nodupP).2 fun x => (d.memP x).trans (d'.memP x).symm
  have hN : d.N.Perm d'.N := (List.perm_ext_iff_of_nodup d.nodupN d'.nodupN).2 fun x => (d.memN x).trans (d'.memN x).symm
  have hdis : ∀ x, x ∈ α.data.pos → x ∈ α.data.neg → False := fun z h1 h2 => Set.disjoint_left.1 α.isBuilding.isShape.neg_pos h2 h1
  have eN : α.inv.2.1 = (LN : Multiset (OrbitsStar H)) := (labels_eq_coe d.nodupN d.memN _).trans (congrArg _ hd.1)
  have eP : α.inv.2.2 = (LP : Multiset (OrbitsStar H)) := (labels_eq_coe d.nodupP d.memP _).trans (congrArg _ hd.2)
  rw [eN] at hg h1'
  rw [eP] at hg' h2'
  -- at one sign: the order of the odd letters in the lists; positive punctures before negative ones
  let A : List (OrbitsStar H) → α.dom.S → α.dom.S → Prop := FirstLE α.data.orbit
  let R : α.dom.S → α.dom.S → Prop := fun x y => (x ∈ α.data.pos ∧ y ∈ α.data.pos ∧ A LP x y) ∨ (x ∈ α.data.neg ∧ y ∈ α.data.neg ∧ A LN x y) ∨ (x ∈ α.data.pos ∧ y ∈ α.data.neg)
  have hR : ∀ e : NumDeco bp α, e.HasLists LN LP → (e.P ++ e.N).Pairwise R := fun e he => by
    have a1 := pairwise_firstLE α.data.orbit e.P
    have a2 := pairwise_firstLE α.data.orbit e.N
    rw [he.2] at a1
    rw [he.1] at a2
    exact List.pairwise_append.2 ⟨a1.imp_of_mem fun hx hy h => Or.inl ⟨(e.memP _).1 hx, (e.memP _).1 hy, h⟩, a2.imp_of_mem fun hx hy h => Or.inr (Or.inl ⟨(e.memN _).1 hx, (e.memN _).1 hy, h⟩), fun x hx y hy => Or.inr (Or.inr ⟨(e.memP x).1 hx, (e.memN y).1 hy⟩)⟩
  have hn : (d.P ++ d.N).Nodup := List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x hx y hy e => hdis x ((d.memP x).1 hx) ((d.memN x).1 (e ▸ hy))⟩
  -- one odd letter cannot occur twice in a list
  have key : ∀ (L : List (OrbitsStar H)) (l : List α.dom.S), l.map α.data.orbit = L → OddOnce par (L : Multiset (OrbitsStar H)) → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ P P', α.data.orbit x = some P → α.data.orbit y = some P' → A L x y → A L y x → par P * par P' = 0 := by
    rintro L l rfl hc x hx y hy hxy P P' hxP hyP h3 h4
    by_contra h5
    have o1 : par P = 1 := (by decide : ∀ a b : ZMod 2, a * b ≠ 0 → a = 1) _ _ h5
    have o2 : par P' = 1 := (by decide : ∀ a b : ZMod 2, a * b ≠ 0 → b = 1) _ _ h5
    exact FirstLE.false hx hy hxy (by rw [hxP]; convert hc P o1) (by rw [hyP]; convert hc P' o2) h3 h4
  have hf : ∀ (e : NumDeco bp α), ∀ x ∈ e.P ++ e.N, α.IsFree x := fun e x hx => (List.mem_append.1 hx).imp (e.memP x).1 (e.memN x).1
  rw [decoSign, List.sum_eq_zero, zero_add]
  · refine Weyl.koszulExp_eq_zero _ (hP.append hN) (hR d hd) (hR d' hd') (fun x hx y hy hxy h1 h2 => ?_) hn
    obtain ⟨P, hxP⟩ := α.exists_orbit_of_isFree (hf d x hx)
    obtain ⟨P', hyP⟩ := α.exists_orbit_of_isFree (hf d y hy)
    have e1 : ptPar par α x = par P := by rw [ptPar, hxP]; rfl
    have e2 : ptPar par α y = par P' := by rw [ptPar, hyP]; rfl
    rw [e1, e2]
    rcases h1 with ⟨s1, s2, r1⟩ | ⟨s1, s2, r1⟩ | ⟨s1, s2⟩
    · rcases h2 with ⟨-, -, r2⟩ | ⟨s3, -, -⟩ | ⟨-, s4⟩
      · exact key LP d.P hd.2 h2' x ((d.memP x).2 s1) y ((d.memP y).2 s2) hxy P P' hxP hyP r1 r2
      · exact (hdis y s2 s3).elim
      · exact (hdis x s1 s4).elim
    · rcases h2 with ⟨s3, -, -⟩ | ⟨-, -, r2⟩ | ⟨s3, -⟩
      · exact (hdis y s3 s2).elim
      · exact key LN d.N hd.1 h1' x ((d.memN x).2 s1) y ((d.memN y).2 s2) hxy P P' hxP hyP r1 r2
      · exact (hdis y s3 s2).elim
    · rcases h2 with ⟨s3, -, -⟩ | ⟨-, s4, -⟩ | ⟨s3, -⟩
      · exact (hdis y s3 s2).elim
      · exact (hdis x s1 s4).elim
      · exact (hdis y s3 s2).elim
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨P, hP⟩ := α.exists_orbit_of_isFree (hf d' x hx)
    have hgood : ¬ IsBad H P.1 := by
      have h3 : ∃ g : Good H, some P = some g.1 := by
        rcases List.mem_append.1 hx with h | h
        · exact hP ▸ hg' _ (Multiset.mem_coe.2 (hd'.2 ▸ List.mem_map_of_mem h))
        · exact hP ▸ hg _ (Multiset.mem_coe.2 (hd'.1 ▸ List.mem_map_of_mem h))
      obtain ⟨g, h4⟩ := h3
      rw [Option.some.inj h4]
      exact g.2
    rw [hP, badPar, if_neg hgood, mul_zero]

end Lists

end Building

/-! ## 2. The decorations at the objects of the model -/

section Model

variable [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

namespace ModelDeco

variable {x₀ x y : a.S.A.Obj} {T : ChartTriv a x₀} {hx : x ∈ T.V} {hy : y ∈ T.V} {LN LP : List (OrbitsStar H)}

/-- The punctures stand over the lists `LN`, `LP`. -/
def HasLists (LN LP : List (OrbitsStar H)) (d : ModelDeco a bp x) : Prop := DecoClass.HasLists LN LP d

variable {d : ModelDeco a bp x}

theorem hasLists_inTriv_iff : (inTriv T hx d).HasLists LN LP ↔ d.HasLists LN LP := (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt _).hasLists_map_iff

/-- The morphisms preserve the lists. -/
theorem hasLists_act_iff {φ : a.S.A.Mor} {h1 : a.S.A.X.src φ = x} {h2 : a.S.A.X.tgt φ = y} : (act bp φ h1 h2 d).HasLists LN LP ↔ d.HasLists LN LP := (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt _).hasLists_map_iff

/-- The transport in a chart preserves the lists. -/
theorem hasLists_loc_iff : (loc T hx d hy).HasLists LN LP ↔ d.HasLists LN LP := by
  have h1 : ∀ c : DecoClass bp (T.bld x), (T.decoTrans bp x y c).HasLists LN LP ↔ c.HasLists LN LP := fun c => by
    have h := ((decoMap bp (T.pt x).2).hasLists_map_iff (LN := LN) (LP := LP) (c := (transport bp (T.pt x).2).symm c)).symm
    rw [show (decoMap bp (T.pt x).2).map ((transport bp (T.pt x).2).symm c) = c from (transport bp (T.pt x).2).apply_symm_apply c] at h
    exact (decoMap bp (T.pt y).2).hasLists_map_iff.trans h
  rw [← hasLists_inTriv_iff (T := T) (hx := hy), loc, Equiv.apply_symm_apply, h1, hasLists_inTriv_iff]

end ModelDeco

variable {hX : a.S.A.X.PObj.IsTame} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}

/-- **An orientation from orientations with values in decorations.** Let `P` be a condition on the decorations which the morphisms and the transport in the charts preserve, such that over the open saturated set `V` there are decorations with `P` and the limits `o(x, d)` do not depend on the decoration `d` with `P`. Then they form an orientation over `V`. -/
theorem IsFloorOrientation.exists_isOrientationOver {o : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), ModelDeco a bp y → Orx a.F hF.2 y hy} (ho : IsFloorOrientation hX hF hft hsec o) {V : Set a.S.A.Obj} (hV : IsOpen V) (hs : a.S.A.X.IsSaturated V)
    (P : ∀ y, ModelDeco a bp y → Prop) (hne : ∀ y ∈ V, ∃ d, P y d) (hact : ∀ (φ : a.S.A.Mor) (d : ModelDeco a bp (a.S.A.X.src φ)), P _ d → P _ (ModelDeco.act bp φ rfl rfl d))
    (hloc : ∀ {x y : a.S.A.Obj} (T : ChartTriv a x) (hy : y ∈ T.V) (d : ModelDeco a bp x), P _ d → P _ (ModelDeco.loc T T.mem d hy))
    (hc : ∀ y ∈ V, ∀ (hy : y ∈ a.S.A.X.PObj.smoothSet) (d d' : ModelDeco a bp y), P _ d → P _ d' → limOrx hX hF hft hsec o y hy d = limOrx hX hF hft hsec o y hy d') :
    ∃ o₁ : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 y hy, IsOrientationOver hX hF hft hsec V o₁ ∧ ∀ y ∈ V, ∀ hy d, P y d → o₁ y hy = limOrx hX hF hft hsec o y hy d := by
  have h : IsDecoratedOrientation hX hF hft hsec V (fun x => {d : ModelDeco a bp x // P x d}) fun y hy d => limOrx hX hF hft hsec o y hy d.1 := by
    refine ⟨hV, hs, fun x hx => let ⟨d, hd⟩ := hne x hx; ⟨⟨d, hd⟩⟩, fun φ _ h1 h2 d => ⟨⟨_, hact φ d.1 d.2⟩, ho.limOrx_act φ rfl rfl h1 h2 d.1⟩, fun x hx => ?_, fun x hx hxs d d' => hc x hx hxs d.1 d'.1 d.2 d'.2⟩
    obtain ⟨d, hd⟩ := hne x hx
    let T := modelTriv a x
    let s := triSec hF hft hsec (limOrx hX hF hft hsec o) T T.mem d
    have hTV : IsOpen (T.V ∩ V) := T.iso.base.isScSmoothOn.isOpen.inter hV
    refine ⟨T.V ∩ V, ⟨T.mem, hx⟩, inter_subset_right, fun y hy => ⟨ModelDeco.loc T T.mem d hy.1, hloc T hy.1 d hd⟩, fun y hy => (orxLocEquiv hft hsec y hy).symm (s y hy), fun y hyT hy => ?_, ?_⟩
    · change (orxLocEquiv hft hsec y hy).symm (triSec hF hft hsec (limOrx hX hF hft hsec o) T T.mem d y hy) = _
      rw [triSec_of_mem _ hyT.1, Equiv.symm_apply_apply]
    · exact ((ho.isLimitOn_limOrx T T.mem d).cont.mono hTV inter_subset_left).congr fun y _ hy => ((orxLocEquiv hft hsec y hy).apply_symm_apply _).symm
  obtain ⟨o₁, h1, h2⟩ := h.exists_isOrientationOver
  exact ⟨o₁, h1, fun y hy hys d hd => h2 y hy hys ⟨d, hd⟩⟩

/-- The start points of the loops of the frames are base points. -/
theorem isBase_of_isBased (hb : 𝔉.IsBased bp) : IsBase H bp := fun P => by
  obtain ⟨γ, hγ, h⟩ := 𝔉.isFor P
  exact ⟨γ, hγ, 0, (congrFun h 0).symm.trans (hb P)⟩

variable {hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}

/-- **The orientation over a part of a class.** Let `V` be an open saturated set of objects whose buildings have the invariants `i`, with good orbits at the ends and no odd orbit twice at the ends of one sign. For all lists `LN`, `LP` there is an orientation `o₁` of `∂̄_J̃` over `V`, such that for the decorations `e` over these lists, in all trivializations, the orientation `decoOrx(x, e)` is `o₁(x)`. -/
theorem exists_isOrientationOver_lists (hC : CentreContinuous hd hX hF hft hsec hn hb) {i : Invariants H} (g1 : AllGood i.2.1) (g2 : AllGood i.2.2) (g3 : OddOnce 𝔉.orbPar i.2.1) (g4 : OddOnce 𝔉.orbPar i.2.2)
    {V : Set a.S.A.Obj} (hV : IsOpen V) (hs : a.S.A.X.IsSaturated V) (hi : ∀ {x₀ x : a.S.A.Obj} (T : ChartTriv a x₀), x ∈ T.V → x ∈ V → (T.bld x).inv = i) (LN LP : List (OrbitsStar H)) :
    ∃ o₁ : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 y hy, IsOrientationOver hX hF hft hsec V o₁ ∧
      ∀ {x₀ x : a.S.A.Obj} (T : ChartTriv a x₀) (hx : x ∈ T.V) (_ : x ∈ V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (e : NumDeco bp (T.bld x)), e.HasLists LN LP → decoOrx hd hX hF hft hsec hn hb T hx hxs e = o₁ x hxs := by
  have ho := isFloorOrientation_floorOrx hC
  -- for lists over which there are decorations
  have key : ∀ LN LP : List (OrbitsStar H), i.2.1 = LN → i.2.2 = LP → ∃ o₁ : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 y hy, IsOrientationOver hX hF hft hsec V o₁ ∧
      ∀ {x₀ x : a.S.A.Obj} (T : ChartTriv a x₀) (hx : x ∈ T.V) (_ : x ∈ V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (e : NumDeco bp (T.bld x)), e.HasLists LN LP → decoOrx hd hX hF hft hsec hn hb T hx hxs e = o₁ x hxs := by
    intro LN LP hLN hLP
    have hne : ∀ y ∈ V, ∃ d : ModelDeco a bp y, d.HasLists LN LP := fun y hy => by
      have h1 := hi (modelTriv a y) (modelTriv a y).mem hy
      obtain ⟨d⟩ := nonempty_numDeco (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (isBase_of_isBased hb) ((modelTriv a y).bld y)
      obtain ⟨d', -, h2, h3⟩ := d.toDeco.exists_order (LN := LN) (LP := LP) (by rw [h1]; exact hLN) (by rw [h1]; exact hLP)
      exact ⟨d'.num.cls, d'.num, rfl, h2, h3⟩
    have hc : ∀ y ∈ V, ∀ (hy : y ∈ a.S.A.X.PObj.smoothSet) (d d' : ModelDeco a bp y), d.HasLists LN LP → d'.HasLists LN LP →
        limOrx hX hF hft hsec (floorOrx hd hF hft hsec hn hb) y hy d = limOrx hX hF hft hsec (floorOrx hd hF hft hsec hn hb) y hy d' := fun y hy hys d d' h h' => by
      have h1 := hi (modelTriv a y) (modelTriv a y).mem hy
      obtain ⟨e, he⟩ := (ModelDeco.inTriv (modelTriv a y) (modelTriv a y).mem d).exists_rep
      obtain ⟨e', he'⟩ := (ModelDeco.inTriv (modelTriv a y) (modelTriv a y).mem d').exists_rep
      have l1 : e.HasLists LN LP := NumDeco.hasLists_cls_iff.1 (he ▸ ModelDeco.hasLists_inTriv_iff.2 h)
      have l2 : e'.HasLists LN LP := NumDeco.hasLists_cls_iff.1 (he' ▸ ModelDeco.hasLists_inTriv_iff.2 h')
      obtain ⟨j, hj⟩ := exists_rayTurn le_rfl (δ.δ 0).pos (δ.δ 0).lt e e'
      have h3 := (decoOrx_turn hC (modelTriv a y).mem hys hj).2 (decoSign_eq_zero_of_lists (h1 ▸ g1) (h1 ▸ g2) (h1 ▸ g3) (h1 ▸ g4) l1 l2 j)
      rw [decoOrx, decoOrx, he, he', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h3
      exact h3.symm
    obtain ⟨o₁, h1, h2⟩ := ho.exists_isOrientationOver hV hs (fun _ d => d.HasLists LN LP) hne (fun φ d h => ModelDeco.hasLists_act_iff.2 h) (fun T hy d h => ModelDeco.hasLists_loc_iff.2 h) hc
    refine ⟨o₁, h1, fun T hx hxV hxs e he => (h2 _ hxV hxs _ ?_).symm⟩
    rw [← ModelDeco.hasLists_inTriv_iff (T := T) (hx := hx), Equiv.apply_symm_apply]
    exact NumDeco.hasLists_cls_iff.2 he
  by_cases h : i.2.1 = LN ∧ i.2.2 = LP
  · exact key LN LP h.1 h.2
  · -- there are no decorations over these lists
    obtain ⟨o₁, h1, -⟩ := key i.2.1.toList i.2.2.toList (Multiset.coe_toList _).symm (Multiset.coe_toList _).symm
    refine ⟨o₁, h1, fun T hx hxV hxs e he => (h ?_).elim⟩
    rw [← hi T hx hxV]
    exact ⟨(labels_eq_coe e.nodupN e.memN _).trans (congrArg _ he.1), (labels_eq_coe e.nodupP e.memP _).trans (congrArg _ he.2)⟩

end Model

/-! ## 3. The classes with a marked sphere -/

variable [T2Space Q] {J : H.CompatibleJ} [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q} {m : ℕ} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough} {hb : 𝔉.IsBased bp}
  (hC : CentreContinuous hR hX hF hft hsec hn hb)
  {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))

include h hC in
/-- **The orientations over the classes with a marked sphere**, in the form of the hypothesis of `isBlockSumZero_of_orientations`, for the signs `blockSignOf hΦ limDeco`. -/
theorem exists_orientation_block (hℓ : m + 1 = 2 * n) (a : BClass H) (g1 : AllGood a.inv.2.1) (g2 : AllGood a.inv.2.2) (g3 : OddOnce 𝔉.orbPar a.inv.2.1) (g4 : OddOnce 𝔉.orbPar a.inv.2.2) (LN LP : List (OrbitsStar H)) :
    ∃ o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy, IsOrientationOver hX hF hft hsec (indexClassPart R 𝒰 a (2 * n)) o ∧
      ∀ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet), IsBlockFace R 𝒰 Λ q₀ (T.bld (R.S.A.X.PObj.levelVal 1 x)) →
        (T.bld (R.S.A.X.PObj.levelVal 1 x)).cls = a → d.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LN → d.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LP →
          ∀ L ∈ branchOps R Λ x, blockSignOf hΦ (limDeco hR hX hF hft hsec hn hb) x T d L = valueSign hΦ hF.2 hys (o _ hys) L := by
  have hcls : ∀ {x₀ x : R.S.A.Obj} (T : ChartTriv R x₀), x ∈ T.V → x ∈ indexClassPart R 𝒰 a (2 * n) → (T.bld x).inv = a.inv := fun {x₀ x} T hx hxV => by
    have h1 := hxV.1.2
    rw [← buildingClass_bld T hx] at h1
    rw [← mem_classSet_iff.1 h1, Building.inv_cls]
  obtain ⟨o, h1, h2⟩ := exists_isOrientationOver_lists (hX := hX) (hF := hF) (hft := hft) hC g1 g2 g3 g4 (h.isOpen_classPart.inter (isOpen_indexPart (2 * n))) (isSaturated_indexClassPart hF _) hcls LN LP
  refine ⟨o, h1, fun x T d hys hT ha hLN hLP L hL => ?_⟩
  have hxV : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a (2 * n) := by
    refine (mem_indexClassPart_iff hft hys).2 ⟨⟨?_, ?_⟩, ?_⟩
    · change R.g _ ∈ 𝒰
      rw [class_bld T]; exact hT.1.1
    · change R.g _ ∈ classSet δ a
      rw [class_bld T]; exact mem_classSet_iff.2 ha
    · have h3 := h.isIndexAt_of_hasInd hR hF hT.1 hT.2.1 (class_bld T)
      rwa [add_sub_cancel_right] at h3
  have h4 : limDeco hR hX hF hft hsec hn hb x T d hys = o _ hys := h2 T T.mem hxV hys d.num ⟨hLN, hLP⟩
  have hd := (h.linOr_branch hn hR (hF := hF) hT.1 (k := m + 1) ((show (2 * n + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by rw [hℓ]; push_cast; ring) ▸ hT.2.1) (class_bld T) hys (limDeco hR hX hF hft hsec hn hb x T d hys) hL).1
  rw [(blockSignOf_eq (T := T) (d := d) hΦ (limDeco hR hX hF hft hsec hn hb) hys L).2 (by rw [hd]; omega), h4]

include h hC hΦq in
/-- **The sums over the boundary points are zero** for the signs `blockSignOf hΦ limDeco` over a regular value `q₀`. -/
theorem isBlockSumZero_blockSignOf (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) (hreg : IsRegularValue R 𝒰 Λ q₀) :
    IsBlockSumZero 𝒰 Λ 𝔉.orbPar q₀ (blockSignOf hΦ (limDeco hR hX hF hft hsec hn hb)) :=
  isBlockSumZero_of_orientations h hn hR h₀ h₁ hq hreg hF hft hsec hΦ hΦq _ (h.exists_orientation_block hn hR hC hΦ (value_dim H ℓ))

include h hC hΦq in
/-- **Signs at the blocks with all laws**: over a regular value `q₀` there are signs `BranchSigns` at the rigid blocks and at the boundary points, given by the orientations `limDeco`, for which the sums over the boundary points are zero. -/
theorem exists_branchSigns (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) (hreg : IsRegularValue R 𝒰 Λ q₀) :
    ∃ B : BranchSigns R Λ 𝔉.orbPar bp (IsBlockPoint R 𝒰 Λ q₀), B.sgn = blockSignOf hΦ (limDeco hR hX hF hft hsec hn hb) ∧ IsBlockSumZero 𝒰 Λ 𝔉.orbPar q₀ B.sgn :=
  ⟨h.blockBranchSigns hn hR hreg hΦ hΦq (isLawful_limDeco hC), rfl, h.isBlockSumZero_blockSignOf hn hR hC hΦ hΦq h₀ h₁ hq hreg⟩

end MarkedPerturbation

end SFT
