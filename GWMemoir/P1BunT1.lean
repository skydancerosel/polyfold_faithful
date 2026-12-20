import GWMemoir.P1BunG4

/-!
# The bundle transitions over the chart family `P1GData2`: reduction to the overlaps with the
smooth chart and the nodal overlaps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39) and Section 4 (Theorem 1.12, p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family
`P1GData2` (`GWMemoir.P1Glob2Data`), with the construction of `GWMemoir.P1BunG1`: the bundle
transitions `P1GBTrans` follow from coordinates `e_i(x) : L_i(x) → W` (`P1GBCoords`), and these
need coordinate data (`MBCoordData`) at every pair of isomorphic objects.

The pairs of isomorphic objects are sorted as the base transitions of `GWMemoir.P1Glob2Trans`:

* `(Ψ_sm, Ψ_sm)` and `(Ψ_i, Ψ_i)`: the identity (`MBCoordData.refl`);
* `(Ψ_i, Ψ_sm)`, `i ≠ sm`, at the points of the overlap `p1g2V D i`: given (**N**);
  `(Ψ_sm, Ψ_i)`: its inverse (`MBCoordData.symm'`);
* `(Ψ_i, Ψ_{i'})`, `i, i' ≠ sm`, at a point of `p1g2V D i`: the composite through the smooth
  chart (`MBCoordData.trans`);
* `(Ψ_i, Ψ_{i'})` at a point off `p1g2V D i` (an object isomorphic to no object of `Ψ_sm`,
  `p1btZ`): the pairs `(N_s, N_{s'})`, `s ≠ s'`, and `(N, T)` have no isomorphic objects
  (`p1g2_isEmpty_NN`, `p1g2_isEmpty_NT`), so the pair meets (`P1gMeet2`), and the data is asked
  for the ordered pairs of the fields `offNN`, `offNC`, `offTT`, `offTC`, `offCC` of
  `P1G2TransIn` (`P1BtOff`), the other order being the inverse.

## Main results

* `p1bt_rel_iff`: related points of the charts are isomorphic objects;
  `p1btZ` (no isomorphic object in `Ψ_sm`), `p1btZ_iff` (invariant under isomorphism),
  `p1btZ_iff_not_mem` (`p1btZ i x ↔ x ∉ p1g2V D i` for `i ≠ sm`), `p1bt_meet_of_rel`;
* `P1BtOff e r`: coordinate data at the points off the smooth overlap for the ordered nodal pairs;
  `p1btOffPair_symm`, `p1bt_off_all`;
* **`p1bt_coordData`**: coordinate data at every pair of isomorphic objects from (N) and
  `P1BtOff`;
* **`p1bt_coords`**, **`p1bt_trans`**: `P1GBCoords` and `P1GBTrans` from coordinates, (N) and
  `P1BtOff`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. Isomorphic objects of the charts -/

section Rel

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}

/-- **Related points of the charts are isomorphic objects.** -/
theorem p1bt_rel_iff {i j : P1GIdx nN nT nC} (x : (p1gbΨ D In h322 i).O)
    (y : (p1gbΨ D In h322 j).O) :
    MBRel (p1gbΨ D In h322) i x j y ↔
      Nonempty (StableMap.Iso ((p1g2Psi D i).obj x).1 ((p1g2Psi D j).obj y).1) := by
  refine Iff.trans ?_ (t4g_trans_exists_iff (Φ := p1g2Psi D i) (Φ' := p1g2Psi D j) x y)
  unfold MBRel
  rw [GroupoidStr.π_eq_π_iff]
  constructor
  · rintro ⟨φ, hs, ht⟩
    exact ⟨⟨x, φ, y, hs, ht⟩, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h.mor, h.src_mor, h.tgt_mor⟩

variable (D In h322) in
/-- **A point whose object is isomorphic to no object of the smooth chart.** -/
def p1btZ (i : P1GIdx nN nT nC) (x : (p1gbΨ D In h322 i).O) : Prop :=
  ∀ z, ¬ MBRel (p1gbΨ D In h322) i x .sm z

theorem p1btZ_sm (x : (p1gbΨ D In h322 .sm).O) : ¬ p1btZ D In h322 .sm x :=
  fun h => h x rfl

/-- **`p1btZ` is invariant under isomorphism.** -/
theorem p1btZ_iff {i j : P1GIdx nN nT nC} {x : (p1gbΨ D In h322 i).O}
    {y : (p1gbΨ D In h322 j).O} (h : MBRel (p1gbΨ D In h322) i x j y) :
    p1btZ D In h322 i x ↔ p1btZ D In h322 j y :=
  ⟨fun hx z hz => hx z (h.trans hz), fun hy z hz => hy z (h.symm.trans hz)⟩

/-- **`p1btZ i x` exactly when `x` is off the overlap `p1g2V D i` with the smooth chart.** -/
theorem p1btZ_iff_not_mem {i : P1GIdx nN nT nC} (x : (p1gbΨ D In h322 i).O) :
    p1btZ D In h322 i x ↔ x ∉ p1g2V D i := by
  constructor
  · rintro hx ⟨z, hz⟩
    exact hx z ((p1bt_rel_iff x z).2 hz)
  · intro hx z hz
    exact hx ⟨z, (p1bt_rel_iff x z).1 hz⟩

/-- A point not in `p1btZ` is related to a point of the smooth chart. -/
theorem p1bt_exists_sm {i : P1GIdx nN nT nC} {x : (p1gbΨ D In h322 i).O}
    (hx : ¬ p1btZ D In h322 i x) : ∃ z, MBRel (p1gbΨ D In h322) i x .sm z := by
  by_contra h
  exact hx fun z hz => h ⟨z, hz⟩

/-- **Related points of two distinct nodal charts belong to a meeting pair** (`P1gMeet2`). -/
theorem p1bt_meet_of_rel {i j : P1GIdx nN nT nC} (hij : i ≠ j) (hi : i ≠ .sm) (hj : j ≠ .sm)
    {x : (p1gbΨ D In h322 i).O} {y : (p1gbΨ D In h322 j).O}
    (h : MBRel (p1gbΨ D In h322) i x j y) : P1gMeet2 i j := by
  obtain ⟨f⟩ := (p1bt_rel_iff x y).1 h
  refine p1g2_meet_of hij hi hj ?_ ?_
  · rintro s j₁ s' j₂ rfl rfl
    by_contra hss
    exact (p1g2_isEmpty_NN D hss j₁ j₂ x y).false f
  · intro s j₁ j₂
    constructor
    · rintro ⟨rfl, rfl⟩
      exact (p1g2_isEmpty_NT D s j₁ j₂ x y).false f
    · rintro ⟨rfl, rfl⟩
      exact (p1g2_isEmpty_NT D s j₁ j₂ y x).false f.symm

end Rel

/-! ## 2. Coordinate data at every pair of isomorphic objects -/

section Coord

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {W : Type 1} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] W)
  (r : ∀ i (x : (p1gbΨ D In h322 i).O), W →L[ℝ] (B i).rep.L x)

/-- **Coordinate data for the pair `(i, i')` off the smooth overlap**: at every point `x` of
`Ψ_i` isomorphic to no object of `Ψ_sm` and to an object of `Ψ_{i'}`. -/
def P1BtOffPair (i i' : P1GIdx nN nT nC) : Prop :=
  ∀ x y, p1btZ D In h322 i x → MBRel (p1gbΨ D In h322) i x i' y → MBCoordData e r i i' x

/-- **Coordinate data off the smooth overlap for the ordered nodal pairs**, the pairs of the
fields `offNN`, `offNC`, `offTT`, `offTC`, `offCC` of `P1G2TransIn` (the bundle part of the base
transitions of those fields). -/
structure P1BtOff : Prop where
  offNN : ∀ s j j', j < j' → P1BtOffPair e r (.N s j) (.N s j')
  offNC : ∀ s j s' j', P1BtOffPair e r (.N s j) (.C s' j')
  offTT : ∀ j j', j < j' → P1BtOffPair e r (.T j) (.T j')
  offTC : ∀ j s j', P1BtOffPair e r (.T j) (.C s j')
  offCC : ∀ s j s' j', P1g2CLt s j s' j' → P1BtOffPair e r (.C s j) (.C s' j')

variable {e r}
variable (hre : ∀ i x v, r i x (e i x v) = v)
  (hproj : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v)

include hre hproj in
/-- **The other order of a pair**: the inverse (`MBCoordData.symm'`). -/
theorem p1btOffPair_symm {i i' : P1GIdx nN nT nC} (H : P1BtOffPair e r i i') :
    P1BtOffPair e r i' i := by
  intro y x hy hyx
  have hx := (p1btZ_iff hyx).1 hy
  exact (H x y hx hyx.symm).symm' hre hproj (p1gb_hG D In h322 i') hyx.symm

include hre hproj in
/-- **Coordinate data off the smooth overlap for every meeting pair.** -/
theorem p1bt_off_all (H : P1BtOff e r) :
    ∀ i i' : P1GIdx nN nT nC, P1gMeet2 i i' → P1BtOffPair e r i i' := by
  intro i i' hm
  cases i with
  | sm => cases i' <;> exact hm.elim
  | N s j =>
    cases i' with
    | sm => exact hm.elim
    | N s' j' =>
      obtain ⟨rfl, hjj⟩ := hm
      rcases lt_or_gt_of_ne hjj with h | h
      · exact H.offNN s j j' h
      · exact p1btOffPair_symm hre hproj (H.offNN s j' j h)
    | T _ => exact hm.elim
    | C s' j' => exact H.offNC s j s' j'
  | T j =>
    cases i' with
    | sm => exact hm.elim
    | N _ _ => exact hm.elim
    | T j' =>
      rcases lt_or_gt_of_ne (hm : j ≠ j') with h | h
      · exact H.offTT j j' h
      · exact p1btOffPair_symm hre hproj (H.offTT j' j h)
    | C s' j' => exact H.offTC j s' j'
  | C s j =>
    cases i' with
    | sm => exact hm.elim
    | N s' j' => exact p1btOffPair_symm hre hproj (H.offNC s' j' s j)
    | T j' => exact p1btOffPair_symm hre hproj (H.offTC j' s j)
    | C s' j' =>
      rcases p1g2CLt_or hm with h | h
      · exact H.offCC s j s' j' h
      · exact p1btOffPair_symm hre hproj (H.offCC s' j' s j h)

include hre hproj in
/-- **Coordinate data at every pair of isomorphic objects**, from (N) — coordinate data from
every nodal chart into the smooth chart at the points of the overlap — and `P1BtOff`. -/
theorem p1bt_coordData
    (hN : ∀ i, i ≠ .sm → ∀ x z, MBRel (p1gbΨ D In h322) i x .sm z → MBCoordData e r i .sm x)
    (hoff : P1BtOff e r) :
    ∀ i j (x : (p1gbΨ D In h322 i).O) (y : (p1gbΨ D In h322 j).O),
      MBRel (p1gbΨ D In h322) i x j y → MBCoordData e r i j x := by
  have hG := p1gb_hG D In h322
  intro i j x y hxy
  by_cases hij : i = j
  · subst hij
    exact MBCoordData.refl hre i x
  by_cases hj : j = .sm
  · subst hj
    exact hN i hij x y hxy
  by_cases hi : i = .sm
  · subst hi
    exact (hN j hj y x hxy.symm).symm' hre hproj (hG .sm) hxy.symm
  by_cases hz : p1btZ D In h322 i x
  · exact p1bt_off_all hre hproj hoff i j (p1bt_meet_of_rel hij hi hj hxy) x y hz hxy
  · obtain ⟨z, hxz⟩ := p1bt_exists_sm hz
    refine MBCoordData.trans hproj (k := .sm) (hN i hi x z hxz) fun z' hz' => ?_
    have hyz : MBRel (p1gbΨ D In h322) j y .sm z' := hxy.symm.trans hz'
    exact (hN j hj y z' hyz).symm' hre hproj (hG .sm) hyz

end Coord

/-! ## 3. `P1GBCoords` and `P1GBTrans` -/

section Trans

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x}
  {W : Type 1} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] W}
  {r : ∀ i (x : (p1gbΨ D In h322 i).O), W →L[ℝ] (B i).rep.L x}
  (hre : ∀ i x v, r i x (e i x v) = v)
  (hproj : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v)
  (hsec : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → e i x (g i x) = e j y (g j y))
  (hN : ∀ i, i ≠ .sm → ∀ x z, MBRel (p1gbΨ D In h322) i x .sm z → MBCoordData e r i .sm x)
  (hoff : P1BtOff e r)

include hre hproj hsec hN hoff in
/-- **`P1GBCoords` from coordinates, (N) and `P1BtOff`.** -/
theorem p1bt_coords : P1GBCoords D In h322 B g :=
  ⟨W, inferInstance, inferInstance, e, r, hre, hproj, hsec, p1bt_coordData hre hproj hN hoff⟩

include hre hproj hsec hN hoff in
/-- **The bundle transitions `P1GBTrans` from coordinates, (N) and `P1BtOff`.** -/
theorem p1bt_trans : P1GBTrans D In h322 B g :=
  p1gb_trans_of_coords D In h322 B g (p1bt_coords hre hproj hsec hN hoff)

end Trans

end GWMemoir
