import SFT.Marked.Coefficients
import SFT.Marked.FaceCount
import SFT.Marked.FloorOrientation

/-!
# The signs which compare the orientations for two decorations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1 and Sections 15.1–15.5.

At a smooth object there are two orientations. `orComp o o'` is `1` if `o = o'`, and `-1` otherwise.

* `orComp_mul`: `orComp o o'' = orComp o o' * orComp o' o''`.
* `orComp_repOr`: the sign for two decorations of the building over one object is `(-1)^ε` with the exponent `ε = decoSign` of the order of the ends and the rotations of the markers; `orComp_repOr_map`: the same for the images of two decorations under an isomorphism.
* **`orComp_repOr_lists`**: let the orientation `o` belong to the lists `LN`, `LP` of good orbits, and let the ends of the decoration `e` stand over the lists `N`, `P`, permutations of `LN`, `LP`. Then `orComp (repOr e) o` is the product of the signs `endSign` of the two words of the ends.
* **`Building.isRotated_orComp`**: the sign changes at a rotation of a marker over a bad orbit by one step, and only there. No condition on the ends is needed.
* `orComp_map_eq`: for two isomorphisms `f`, `f'` onto the building over one object the signs for the images of a decoration `d` differ by a factor which does not depend on `d`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

/-! ## 1. Two orientations -/

open Classical in
/-- **The comparison of two orientations**: `1` if they are equal, `-1` otherwise. -/
def orComp {O : Type*} (o o' : O) : ℚ := if o = o' then 1 else -1

@[simp] theorem orComp_self {O : Type*} (o : O) : orComp o o = 1 := if_pos rfl

theorem orComp_comm {O : Type*} (o o' : O) : orComp o o' = orComp o' o := by
  classical
  unfold orComp
  exact if_congr eq_comm rfl rfl

theorem orComp_mul_self {O : Type*} (o o' : O) : orComp o o' * orComp o o' = 1 := by
  unfold orComp; split_ifs <;> norm_num

/-- In a set with two elements the comparison is multiplicative. -/
theorem orComp_mul_of_two {O : Type*} {p q : O} (h : ∀ r, r = p ∨ r = q) (o o' o'' : O) : orComp o o'' = orComp o o' * orComp o' o'' := by
  classical
  unfold orComp
  by_cases h1 : o = o'
  · subst h1; rw [if_pos rfl, one_mul]
  by_cases h2 : o' = o''
  · subst h2; rw [if_pos rfl, mul_one]
  have h3 : o = o'' := by
    rcases h o with rfl | rfl <;> rcases h o' with rfl | rfl <;> rcases h o'' with rfl | rfl <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  rw [if_pos h3, if_neg h1, if_neg h2]; norm_num

theorem orComp_eq_χ {O : Type*} {o o' : O} {c : ZMod 2} (h : o = o' ↔ c = 0) : orComp o o' = Weyl.χ c := by
  unfold orComp Weyl.χ
  by_cases h1 : c = 0
  · rw [if_pos (h.2 h1), if_pos h1]
  · rw [if_neg (mt h.1 h1), if_neg h1]

/-! ## 2. The words of the ends -/

section Words

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

variable [T2Space Q] [CompactSpace Q]

/-- `endSign` is `± 1` if it is not zero. -/
theorem ClassIntegrals.endSign_mul_self {V : Weyl.Vars (Good H)} {N P : List (Good H)} (h : ClassIntegrals.endSign V N P ≠ 0) : ClassIntegrals.endSign V N P * ClassIntegrals.endSign V N P = 1 := by
  have h1 := ClassIntegrals.endSign_ne_zero.1 h
  rw [ClassIntegrals.endSign, ← Weyl.wordT_zero, Weyl.wordT_apply, if_pos ⟨rfl, h1⟩]
  exact Weyl.χ_mul_self _

/-- The sign of the word of the ends is not zero if no odd orbit occurs twice at the ends of one sign. -/
theorem ClassIntegrals.endSign_ne_zero_of_oddOnce (hN : H.IsNondegenerate) {par : orbits H → ZMod 2} {N P : List (Good H)}
    (h : OddOnce par ((N.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H))) (h' : OddOnce par ((P.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H))) :
    ClassIntegrals.endSign (vars hN par) N P ≠ 0 := by
  classical
  have key : ∀ {l : List (Good H)}, OddOnce par ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) → ∀ g : Good H, par g.1 = 1 → Weyl.cnt l g ≤ 1 := fun {l} h g hg => by
    have h1 := h g.1 hg
    have h2 := Multiset.count_map_eq_count' (fun g : Good H => (some g.1 : OrbitsStar H)) (l : Multiset (Good H)) (fun a b h => Subtype.ext (Option.some.inj h)) g
    rw [Multiset.coe_count] at h2
    rw [Weyl.cnt_apply, ← h2]
    convert h1
    exact Multiset.map_coe _ _
  exact ClassIntegrals.endSign_ne_zero.2 fun g hg => ⟨key h g hg, key h' g hg⟩

/-- **The Koszul sign of two numberings of the same ends** is the product of the signs of the two words. -/
theorem Building.χ_koszulExp_ends (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) {k : ℕ} {δ : OrbitsStar H → ℝ} {α : Building H k δ} {N N' P P' : List α.dom.S} {lN lN' lP lP' : List (Good H)}
    (h : N.Perm N') (h' : P.Perm P') (hn : (P ++ N).Nodup) (e1 : N.map α.data.orbit = lN.map fun g => some g.1) (e2 : P.map α.data.orbit = lP.map fun g => some g.1)
    (e1' : N'.map α.data.orbit = lN'.map fun g => some g.1) (e2' : P'.map α.data.orbit = lP'.map fun g => some g.1) (h0 : ClassIntegrals.endSign (vars hN par) lN lP ≠ 0) :
    Weyl.χ (Weyl.koszulExp (ptPar par α) (P ++ N) (P' ++ N')) = ClassIntegrals.endSign (vars hN par) lN' lP' * ClassIntegrals.endSign (vars hN par) lN lP := by
  classical
  let p : α.dom.S → Prop := fun x => ∃ g : Good H, α.data.orbit x = some g.1
  have hgood : ∀ {l : List α.dom.S} {w : List (Good H)}, l.map α.data.orbit = w.map (fun g => some g.1) → ∃ l' : List {x // p x}, l'.map Subtype.val = l := fun {l w} he =>
    CanLift.prf (β := List {x // p x}) l fun x hx => by
      have h1 : α.data.orbit x ∈ w.map fun g : Good H => (some g.1 : OrbitsStar H) := he ▸ List.mem_map_of_mem hx
      obtain ⟨g, -, hg⟩ := List.mem_map.1 h1
      exact ⟨g, hg.symm⟩
  let ℓ : {x // p x} → Good H := fun x => x.2.choose
  have hℓ : ∀ x : {x // p x}, α.data.orbit x.1 = some (ℓ x).1 := fun x => x.2.choose_spec
  have hinj : Injective fun g : Good H => (some g.1 : OrbitsStar H) := fun a b h => Subtype.ext (Option.some.inj h)
  have hw : ∀ {l : List {x // p x}} {w : List (Good H)}, (l.map Subtype.val).map α.data.orbit = w.map (fun g => some g.1) → l.map ℓ = w := fun {l w} he => by
    refine hinj.list_map ?_
    rw [← he, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => (hℓ x).symm
  obtain ⟨N, rfl⟩ := hgood e1
  obtain ⟨P, rfl⟩ := hgood e2
  obtain ⟨N', rfl⟩ := hgood e1'
  obtain ⟨P', rfl⟩ := hgood e2'
  obtain rfl := hw e1
  obtain rfl := hw e2
  obtain rfl := hw e1'
  obtain rfl := hw e2'
  have hv : Injective (Subtype.val : {x // p x} → α.dom.S) := Subtype.val_injective
  have hp := (List.map_perm_map_iff hv).1 h
  have hp' := (List.map_perm_map_iff hv).1 h'
  rw [← List.map_append] at hn
  have h1 := ClassIntegrals.endSign_perm (vars hN par) ℓ hp hp' hn.of_map
  have h2 : Weyl.koszulExp (ptPar par α) (P.map Subtype.val ++ N.map Subtype.val) (P'.map Subtype.val ++ N'.map Subtype.val) = Weyl.koszulExp (Weyl.lpar (vars hN par) ℓ) (P ++ N) (P' ++ N') := by
    rw [← List.map_append, ← List.map_append, Weyl.koszulExp_map _ _ (hp'.append hp) hn]
    refine koszulExp_congr fun x _ => ?_
    change opar par (α.data.orbit x.1) = (vars hN par).π (ℓ x)
    rw [hℓ x]
    change par (ℓ x).1 = _
    by_cases h : par (ℓ x).1 = 1
    · exact h.trans (if_pos h).symm
    · exact ((show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ h).trans (if_neg h).symm
  have h3 : ClassIntegrals.endSign (vars hN par) (N'.map ℓ) (P'.map ℓ) ≠ 0 := fun h => h0 (by rw [h1, h, mul_zero])
  rw [h2, ← Weyl.koszul_lpar, h1]
  linear_combination (-Weyl.koszul (fun x => (vars hN par).odd (ℓ x)) (P ++ N) (P' ++ N')) * ClassIntegrals.endSign_mul_self h3

end Words

/-! ## 3. The orientations for two decorations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))

/-- **The comparison of the orientations at a smooth object is multiplicative.** -/
theorem orComp_mul {x : R.S.A.Obj} {hxs : x ∈ R.S.A.X.PObj.smoothSet} (o o' o'' : Orx R.F (isTameFredholm_rep hn hR).1.2 x hxs) : orComp o o'' = orComp o o' * orComp o' o'' := by
  obtain ⟨p, q, -, h⟩ := exists_two_orxLoc (isTameFredholm_rep hn hR).2 hxs
  let e := orxLocEquiv (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) x hxs
  exact orComp_mul_of_two (p := e.symm p) (q := e.symm q) (fun r => (h (e r)).imp (fun h => (e.eq_symm_apply).2 h) fun h => (e.eq_symm_apply).2 h) o o' o''

variable {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (hxs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)

/-- **The sign for two decorations of the building over `x`**: the order of the ends and the rotations of the markers. -/
theorem orComp_repOr {d d' : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x))} {j : (T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.S → ℕ} (hj : RayTurn _ j d.ray d'.ray) :
    orComp (repOr hn hR 𝔉 x T d' hxs) (repOr hn hR 𝔉 x T d hxs) = Weyl.χ (decoSign 𝔉.orbPar _ j d.ends d'.ends) :=
  orComp_eq_χ (decoOrx_turn (centreContinuous_all hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint) T.mem hxs (e := d.num) (e' := d'.num) hj)

/-- **The sign for the images of two decorations** under an isomorphism onto the building over `x`. -/
theorem orComp_repOr_map {u : Building H 3 (δ.δ 0).δ} (f : Building.Iso u (T.bld (R.S.A.X.PObj.levelVal 1 x))) {d d' : Deco 𝔉.basePoint u} {j : u.dom.S → ℕ} (hj : RayTurn u j d.ray d'.ray) :
    orComp (repOr hn hR 𝔉 x T (d'.map f) hxs) (repOr hn hR 𝔉 x T (d.map f) hxs) = Weyl.χ (decoSign 𝔉.orbPar u j d.ends d'.ends) := by
  obtain ⟨e, h1, h2⟩ := exists_mapNum f d.num
  obtain ⟨e', h1', h2'⟩ := exists_mapNum f d'.num
  have r : (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f).Rel d.num e := (DecoMap.map_mk_iff _).1 h2
  have r' : (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f).Rel d'.num e' := (DecoMap.map_mk_iff _).1 h2'
  obtain ⟨j', h3, h4⟩ := RayTurn.push (par := 𝔉.orbPar) (isRot_ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f) r r' hj
  have h5 : e.toDeco = d.map f := h1
  have h5' : e'.toDeco = d'.map f := h1'
  rw [← h5, ← h5']
  exact (orComp_repOr hn hR 𝔉 hxs h3).trans (congrArg _ h4)

/-- **Two isomorphisms**: the comparison of the orientations for the images of a decoration `d` under `f` and `f'` does not depend on `d`. -/
theorem orComp_map_eq {u : Building H 3 (δ.δ 0).δ} (f f' : Building.Iso u (T.bld (R.S.A.X.PObj.levelVal 1 x))) (d d' : Deco 𝔉.basePoint u) :
    orComp (repOr hn hR 𝔉 x T (d.map f) hxs) (repOr hn hR 𝔉 x T (d.map f') hxs) = orComp (repOr hn hR 𝔉 x T (d'.map f) hxs) (repOr hn hR 𝔉 x T (d'.map f') hxs) := by
  obtain ⟨j, hj⟩ := exists_rayTurn le_rfl (δ.δ 0).pos (δ.δ 0).lt d.num d'.num
  have h1 := orComp_repOr_map hn hR 𝔉 hxs f (d := d) (d' := d') hj
  have h2 := orComp_repOr_map hn hR 𝔉 hxs f' (d := d) (d' := d') hj
  rw [orComp_mul hn hR (repOr hn hR 𝔉 x T (d'.map f) hxs) (repOr hn hR 𝔉 x T (d.map f) hxs), orComp_mul hn hR (repOr hn hR 𝔉 x T (d.map f) hxs) (repOr hn hR 𝔉 x T (d.map f') hxs) (repOr hn hR 𝔉 x T (d'.map f') hxs),
    orComp_comm (repOr hn hR 𝔉 x T (d.map f') hxs), h1, h2, mul_left_comm, Weyl.χ_mul_self, mul_one]

/-! ## 4. The orientation for lists of the ends -/

/-- **The orientation for a decoration and the orientation for lists.** Let `o` belong to the lists `LN`, `LP` of good orbits over `V ∋ x`, and let the ends of `e` stand over the lists `N`, `P`, which are permutations of `LN`, `LP`, with no odd orbit twice at one sign. -/
theorem orComp_repOr_lists (hN : H.IsNondegenerate) {V : Set R.S.A.Obj} {LN LP N P : List (Good H)} {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy}
    (ho : IsListOrientation R hn hR 𝔉 V (LN.map fun g => some g.1) (LP.map fun g => some g.1) o) (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V) (e : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x)))
    (eN : e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = N.map fun g => some g.1) (eP : e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = P.map fun g => some g.1) (pN : N.Perm LN) (pP : P.Perm LP)
    (h0 : ClassIntegrals.endSign (vars hN 𝔉.orbPar) N P ≠ 0) :
    orComp (repOr hn hR 𝔉 x T e hxs) (o _ hxs) = ClassIntegrals.endSign (vars hN 𝔉.orbPar) LN LP * ClassIntegrals.endSign (vars hN 𝔉.orbPar) N P := by
  have c1 : ((LN.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = (T.bld (R.S.A.X.PObj.levelVal 1 x)).cls.1.2.2.1 :=
    (Multiset.coe_eq_coe.2 ((pN.symm.map _).trans (List.Perm.of_eq eN.symm))).trans (labels_eq_coe e.nodupN e.memN _).symm
  have c2 : ((LP.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = (T.bld (R.S.A.X.PObj.levelVal 1 x)).cls.1.2.2.2 :=
    (Multiset.coe_eq_coe.2 ((pP.symm.map _).trans (List.Perm.of_eq eP.symm))).trans (labels_eq_coe e.nodupP e.memP _).symm
  obtain ⟨d, h1, h2⟩ := exists_deco_words e c1 c2
  have qN : e.N.Perm d.N := (List.perm_ext_iff_of_nodup e.nodupN d.nodupN).2 fun z => (e.memN z).trans (d.memN z).symm
  have qP : e.P.Perm d.P := (List.perm_ext_iff_of_nodup e.nodupP d.nodupP).2 fun z => (e.memP z).trans (d.memP z).symm
  have hgood : ∀ {l l' : List (T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.S} {w : List (Good H)}, l.Perm l' → l.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = w.map (fun g => some g.1) → ∀ z ∈ l', ∃ g : Good H, (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit z = some g.1 := fun {l l' w} hp he z hz => by
    have h3 : (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit z ∈ w.map fun g : Good H => (some g.1 : OrbitsStar H) := he ▸ List.mem_map_of_mem (hp.mem_iff.2 hz)
    obtain ⟨g, -, hg⟩ := List.mem_map.1 h3
    exact ⟨g, hg.symm⟩
  -- the decoration with the markers of `e` and the order of `d`
  let e₁ : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x)) := { e with N := d.N, P := d.P, nodupN := d.nodupN, nodupP := d.nodupP, memN := d.memN, memP := d.memP }
  have f1 : d.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LN.map fun g => some g.1 := (map_orbit_goodWord (hgood qN eN)).trans (by rw [h1])
  have f2 : d.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LP.map fun g => some g.1 := (map_orbit_goodWord (hgood qP eP)).trans (by rw [h2])
  have h3 : repOr hn hR 𝔉 x T e₁ hxs = o _ hxs := ho T T.mem hxV hxs e₁.num ⟨f1, f2⟩
  have h4 := orComp_repOr hn hR 𝔉 hxs (T := T) (d := e) (d' := e₁) (j := fun _ => 0) (rayTurn_zero _ e.ray)
  rw [decoSign_zero, h3, orComp_comm] at h4
  exact h4.trans (χ_koszulExp_ends hN 𝔉.orbPar qN qP (nodup_ends e) eN eP f1 f2 h0)

/-! ## 5. The rotations of the markers -/

namespace Building

theorem χ_badPar (o : OrbitsStar H) (m : ℕ) : Weyl.χ ((m : ZMod 2) * badPar o) = bsgn o ^ m := by
  have h1 : bsgn o = Weyl.χ (badPar o) := by
    cases o with
    | none => rfl
    | some P =>
      by_cases h : IsBad H P.1
      · rw [bsgn, badPar, if_pos h, if_pos h, Weyl.χ_one]
      · rw [bsgn, badPar, if_neg h, if_neg h, Weyl.χ_zero]
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul, Weyl.χ_zero, pow_zero]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, Weyl.χ_add, ih, ← h1, pow_succ]

variable {bp : orbits H → Q} {u v : Building H 3 (δ.δ 0).δ}

/-- **The rotated markers at the matched ends**, and the exponent of the sign. -/
theorem exists_rayTurn_fitDeco (par : orbits H → ZMod 2) (d : Deco bp u) (b : PBij v u) [Fintype b.dom] (j : b.Rots) :
    ∃ i : u.dom.S → ℕ, RayTurn u i d.ray (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt d b j).ray ∧
      Weyl.χ (decoSign par u i d.ends (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt d b j).ends) = ∏ z : b.dom, bsgn (v.data.orbit z.1.1) ^ (j z : ℕ) := by
  classical
  let f : b.dom ↪ u.dom.S := b.e.trans (Embedding.subtype _)
  let i : u.dom.S → ℕ := fun y => if h : ∃ z : b.dom, f z = y then j h.choose else 0
  have hi : ∀ z, i (f z) = j z := fun z => by
    have h : ∃ z', f z' = f z := ⟨z, rfl⟩
    change (if h : ∃ z' : b.dom, f z' = f z then (j h.choose : ℕ) else 0) = _
    rw [dif_pos h, f.injective h.choose_spec]
  have hi0 : ∀ y, (¬ ∃ z, f z = y) → i y = 0 := fun y h => dif_neg h
  refine ⟨i, fun y hy P hP => ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [one_smul]
    by_cases h : ∃ z, f z = y
    · obtain ⟨z, rfl⟩ := h
      rw [hi]
      refine (fitRay_e d b j z).trans ?_
      rw [rotRay]
      have h1 : v.data.orbit z.1.1 = some P := (b.orbit z).trans hP
      generalize ((j z : Fin _) : ℕ) = m
      rw [h1]; rfl
    · rw [hi0 y h, Nat.cast_zero, zero_div, rot_zero]
      exact fitRay_of_notMem d b j fun z hz => h ⟨z, hz⟩
  · change Weyl.χ (decoSign par u i d.ends d.ends) = _
    have hnd : d.ends.Nodup := nodup_ends d
    rw [decoSign, Weyl.koszulExp_self _ hnd, add_zero]
    have h1 : ∀ l : List u.dom.S, Weyl.χ (l.map fun x => (i x : ZMod 2) * badPar (u.data.orbit x)).sum = (l.map fun x => bsgn (u.data.orbit x) ^ i x).prod := fun l => by
      induction l with
      | nil => exact Weyl.χ_zero
      | cons y l ih => rw [List.map_cons, List.sum_cons, Weyl.χ_add, ih, χ_badPar, List.map_cons, List.prod_cons]
    rw [h1, ← List.prod_toFinset _ hnd]
    have h2 : Finset.univ.map f ⊆ d.ends.toFinset := fun y hy => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hy
      exact List.mem_toFinset.2 (List.mem_append_right _ ((d.memN _).2 (b.e z).2))
    rw [← Finset.prod_subset h2 fun y _ hy => by rw [hi0 y fun ⟨z, hz⟩ => hy (Finset.mem_map.2 ⟨z, Finset.mem_univ z, hz⟩), pow_zero], Finset.prod_map]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [hi]
    generalize ((j z : Fin _) : ℕ) = m
    rw [b.orbit z]; rfl

/-- **The rotation of the markers of `u`**: the comparison of the orientation for the image of `d'` with a fixed orientation `r` changes its sign if a marker over a bad orbit is rotated by one step. All ends of `u` are allowed. -/
theorem isRotated_orComp_right {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (f : Building.Iso u (T.bld (R.S.A.X.PObj.levelVal 1 x))) (du : Deco 𝔉.basePoint u) (r : Orx R.F (isTameFredholm_rep hn hR).1.2 _ hxs) :
    IsRotated v du fun d' => ((orComp (repOr hn hR 𝔉 x T (d'.map f) hxs) r : ℚ) : 𝕜) := fun b _ j => by
  obtain ⟨i, h1, h2⟩ := exists_rayTurn_fitDeco 𝔉.orbPar du b j
  beta_reduce
  rw [orComp_mul hn hR _ (repOr hn hR 𝔉 x T (du.map f) hxs), orComp_repOr_map hn hR 𝔉 hxs f h1, h2, Rat.cast_mul]

/-- **The same for the orientation of the image of `du`**; the value at `du` is `1`. -/
theorem isRotated_orComp {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (f : Building.Iso u (T.bld (R.S.A.X.PObj.levelVal 1 x))) (du : Deco 𝔉.basePoint u) :
    IsRotated v du fun d' => ((orComp (repOr hn hR 𝔉 x T (d'.map f) hxs) (repOr hn hR 𝔉 x T (du.map f) hxs) : ℚ) : 𝕜) := isRotated_orComp_right hn hR 𝔉 hxs f du _

end Building

end SFT
