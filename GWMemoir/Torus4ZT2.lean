import GWMemoir.Torus4ZT1

/-!
# Bundle transitions from coordinates and local chart data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the lifted
families and Proposition 3.39), for the multi-chart construction of `GWMemoir.Torus4ZB1`, with the
cocycle `T_{ij}(x, y) = r_j(y) ∘ e_i(x)` of `GWMemoir.Torus4ZT1`.

In coordinates the bundle map from the chart `i` to the chart `j` along a map `θ` of the bases is
`k ↦ lift_{θ x}(r_j(θ x) e_i(x) k)` over `x = p(k)` (`mbCoordMap`).  `MBCoordData i j x₀` asks for
an open `V ∋ x₀` with `Ψ_i(x) ≅ Ψ_j(θ x)` on `V` over which this map is a local strong bundle
isomorphism (`MBLocIso`).

* `MBCoordData.refl`, **`MBCoordData.trans`**, **`MBCoordData.symm`** (`symm'` at a given point
  of a chart with a trivial group): the identity, composites through a third chart, and inverses.
* `mbLocalData_of_coord`: on the transitions with source in `V` the target is `θ(s)` (trivial
  groups), so `MBCoordData` gives the local data `MBLocalData` of `GWMemoir.Torus4ZT1`.
* **`mb_exists_trans`**: coordinates `e`, `r`, coordinate data at all isomorphic pairs, and
  sections `g_i` with `e_i(x) g_i(x) = e_j(y) g_j(y)` give a cocycle with `MBTrans` carrying
  `g_i` to `g_j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongBundle

/-! ## 1. The identity is a local strong bundle isomorphism -/

section Id

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

theorem MBLocIso.id (B : StrongBundle PX P) : MBLocIso B B _root_.id _root_.id univ univ :=
  ⟨fun _ _ => rfl, ⟨_root_.id, MPolyfold.isScDiffeoOn_id isOpen_univ⟩,
    ⟨_root_.id, by rw [preimage_univ]; exact MPolyfold.isScDiffeoOn_id isOpen_univ⟩,
    ⟨_root_.id, _root_.id, fun _ _ => rfl, by
      rw [preimage_univ]; exact MPolyfold.isScDiffeoOn_id isOpen_univ⟩⟩

end Id

/-! ## 2. The bundle map in coordinates -/

section Coord

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  {W : Type 1} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : ∀ i (x : (Ψ i).O), (D i).rep.L x →L[ℝ] W) (r : ∀ i (x : (Ψ i).O), W →L[ℝ] (D i).rep.L x)

lemma gwIsoBun_lift_fiber {C' : GroupoidalCategory.{1}} {Φ : C'.Uniformizer} {F' : Type 1}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (D' : GwIsoBunData Φ F') {q : Φ.O} (k : D'.K)
    (hk : D'.p k = q) : D'.lift q (D'.fiber q ⟨k, hk⟩) = k := by
  unfold GwIsoBunData.lift
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma gwIsoBun_fiber_lift {C' : GroupoidalCategory.{1}} {Φ : C'.Uniformizer} {F' : Type 1}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (D' : GwIsoBunData Φ F') (q : Φ.O)
    (v : D'.rep.L q) : D'.fiber q ⟨D'.lift q v, D'.p_lift q v⟩ = v :=
  (D'.fiber q).apply_symm_apply v

lemma gwIsoBun_lift_congr {C' : GroupoidalCategory.{1}} {Φ : C'.Uniformizer} {F' : Type 1}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (D' : GwIsoBunData Φ F')
    (r' : ∀ x : Φ.O, W →L[ℝ] D'.rep.L x) {y₁ y₂ : Φ.O} (h : y₁ = y₂) (w : W) :
    D'.lift y₁ (r' y₁ w) = D'.lift y₂ (r' y₂ w) := by
  subst h; rfl

/-- **The bundle map in coordinates** along `θ`: `k ↦ lift_{θ x}(r_j(θ x) e_i(x) k)`,
`x = p(k)`. -/
def mbCoordMap (i j : ι) (θ : (Ψ i).O → (Ψ j).O) (k : (D i).K) : (D j).K :=
  (D j).lift (θ ((D i).p k)) (r j (θ ((D i).p k)) (e i ((D i).p k) ((D i).fiber _ ⟨k, rfl⟩)))

variable {e r}

lemma mbCoordMap_eq {i j : ι} (θ : (Ψ i).O → (Ψ j).O) (k : (D i).K) {x : (Ψ i).O}
    (hk : (D i).p k = x) {w : W} (hw : e i x ((D i).fiber x ⟨k, hk⟩) = w) :
    mbCoordMap e r i j θ k = (D j).lift (θ x) (r j (θ x) w) := by
  subst hk; subst hw; rfl

lemma p_mbCoordMap {i j : ι} (θ : (Ψ i).O → (Ψ j).O) (k : (D i).K) :
    (D j).p (mbCoordMap e r i j θ k) = θ ((D i).p k) :=
  (D j).p_lift _ _

variable (e r)

/-- **Coordinate data for the pair `(i, j)` at `x₀`**: an open `V ∋ x₀` and `θ` with
`Ψ_i(x) ≅ Ψ_j(θ x)` on `V`, over which `mbCoordMap θ` is a local strong bundle isomorphism. -/
def MBCoordData (i j : ι) (x₀ : (Ψ i).O) : Prop :=
  ∃ (V : Set (Ψ i).O) (V' : Set (Ψ j).O) (θ : (Ψ i).O → (Ψ j).O),
    IsOpen V ∧ x₀ ∈ V ∧ (∀ x ∈ V, MBRel Ψ i x j (θ x)) ∧
      MBLocIso (D i).B (D j).B θ (mbCoordMap e r i j θ) V V'

variable {e r}
variable (hre : ∀ i x v, r i x (e i x v) = v)
  (hproj : ∀ i x j y, MBRel Ψ i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v)

include hre in
/-- **The identity**: `θ = id`. -/
theorem MBCoordData.refl (i : ι) (x₀ : (Ψ i).O) : MBCoordData e r i i x₀ := by
  refine ⟨univ, univ, _root_.id, isOpen_univ, mem_univ _, fun x _ => rfl,
    (MBLocIso.id (D i).B).congr (fun _ _ => rfl) fun k _ => ?_⟩
  change k = (D i).lift ((D i).p k) (r i ((D i).p k) (e i ((D i).p k) ((D i).fiber _ ⟨k, rfl⟩)))
  rw [hre, gwIsoBun_lift_fiber]

include hproj in
/-- **Composition through a third chart.** -/
theorem MBCoordData.trans {i k j : ι} {x₀ : (Ψ i).O} (h₁ : MBCoordData e r i k x₀)
    (h₂ : ∀ y, MBRel Ψ i x₀ k y → MBCoordData e r k j y) : MBCoordData e r i j x₀ := by
  obtain ⟨V₁, V₁', θ₁, hV₁, hx₀, hrel₁, hl₁⟩ := h₁
  obtain ⟨V₂, V₂', θ₂, hV₂, hx₂, hrel₂, hl₂⟩ := h₂ (θ₁ x₀) (hrel₁ x₀ hx₀)
  obtain ⟨g₁, hg₁⟩ := hl₁.base
  have hVo : IsOpen (V₁ ∩ θ₁ ⁻¹' V₂) :=
    hg₁.isScSmoothOn.continuousOn.isOpen_inter_preimage hV₁ hV₂
  have hr₁ := hl₁.restrict hVo inter_subset_left
  have hsub : θ₁ '' (V₁ ∩ θ₁ ⁻¹' V₂) ⊆ V₂ := by
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hr₂ := hl₂.restrict hr₁.isOpen' hsub
  refine ⟨V₁ ∩ θ₁ ⁻¹' V₂, _, θ₂ ∘ θ₁, hVo, ⟨hx₀, hx₂⟩, fun x hx =>
    (hrel₁ x hx.1).trans (hrel₂ _ hx.2), (hr₂.comp hr₁).congr (fun _ _ => rfl) fun y hy => ?_⟩
  have hy₁ : (D i).p y ∈ V₁ := hy.1
  change mbCoordMap e r k j θ₂ (mbCoordMap e r i k θ₁ y) = mbCoordMap e r i j (θ₂ ∘ θ₁) y
  rw [mbCoordMap_eq (e := e) (r := r) (j := j) θ₂ (mbCoordMap e r i k θ₁ y) (p_mbCoordMap θ₁ y)
    (w := e i ((D i).p y) ((D i).fiber _ ⟨y, rfl⟩)) ?_]
  · rfl
  · have hf := gwIsoBun_fiber_lift (D k) (θ₁ ((D i).p y))
      (r k (θ₁ ((D i).p y)) (e i ((D i).p y) ((D i).fiber _ ⟨y, rfl⟩)))
    change e k _ ((D k).fiber _ ⟨(D k).lift _ _, _⟩) = _
    rw [hf]
    exact hproj _ _ _ _ (hrel₁ _ hy₁) _

include hre hproj in
/-- **Inverses**: coordinate data for `(i, j)` at `x₀` give coordinate data for `(j, i)` at
`θ(x₀)`, along the inverse of `θ`. -/
theorem MBCoordData.symm {i j : ι} {x₀ : (Ψ i).O} (h : MBCoordData e r i j x₀) :
    ∃ y₀, MBRel Ψ i x₀ j y₀ ∧ ∀ y, MBRel Ψ i x₀ j y → y = y₀ → MBCoordData e r j i y₀ := by
  obtain ⟨V, V', θ, hV, hx₀, hrel, hl⟩ := h
  obtain ⟨g, hg⟩ := hl.base
  refine ⟨θ x₀, hrel x₀ hx₀, fun _ _ _ => ⟨V', V, g, hg.isOpen_target, hg.mapsTo hx₀,
    fun y hy => ?_, hl.symm_of hg.mapsTo_inv hg.right_inv (fun k' hk' => ?_) fun k' hk' => ?_⟩⟩
  · have := hrel (g y) (hg.mapsTo_inv hy)
    rw [hg.right_inv y hy] at this
    exact this.symm
  · change (D i).p (mbCoordMap e r j i g k') ∈ V
    rw [p_mbCoordMap]; exact hg.mapsTo_inv hk'
  · have hk'' : (D j).p k' ∈ V' := hk'
    have hgy := hg.right_inv _ hk''
    have hrel' : MBRel Ψ j ((D j).p k') i (g ((D j).p k')) := by
      have := hrel _ (hg.mapsTo_inv hk'')
      rw [hgy] at this
      exact this.symm
    rw [mbCoordMap_eq (e := e) (r := r) (j := j) θ (mbCoordMap e r j i g k') (p_mbCoordMap g k')
      (w := e j ((D j).p k') ((D j).fiber _ ⟨k', rfl⟩)) ?_]
    · rw [gwIsoBun_lift_congr (D j) (r j) hgy, hre, gwIsoBun_lift_fiber]
    · have hf := gwIsoBun_fiber_lift (D i) (g ((D j).p k'))
        (r i (g ((D j).p k')) (e j ((D j).p k') ((D j).fiber _ ⟨k', rfl⟩)))
      change e i _ ((D i).fiber _ ⟨(D i).lift _ _, _⟩) = _
      rw [hf]
      exact hproj _ _ _ _ hrel' _

include hre hproj in
/-- **Inverses at a given point**: with a trivial group on the chart `j`, coordinate data for
`(i, j)` at `x₀` give coordinate data for `(j, i)` at every `y` with `Ψ_i(x₀) ≅ Ψ_j(y)`. -/
theorem MBCoordData.symm' {i j : ι} (hG : Subsingleton (Ψ j).G) {x₀ : (Ψ i).O} {y : (Ψ j).O}
    (h : MBCoordData e r i j x₀) (hy : MBRel Ψ i x₀ j y) : MBCoordData e r j i y := by
  obtain ⟨y₀, hr, hf⟩ := h.symm hre hproj
  have hy₀ : y = y₀ := mb_eq_of_rel hG (hy.symm.trans hr)
  subst hy₀
  exact hf _ hy rfl

end Coord

/-! ## 3. The transitions from coordinate data -/

section Assembly

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  {W : Type 1} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : ∀ i (x : (Ψ i).O), (D i).rep.L x →L[ℝ] W} {r : ∀ i (x : (Ψ i).O), W →L[ℝ] (D i).rep.L x}
  (hre : ∀ i x v, r i x (e i x v) = v)
  (hproj : ∀ i x j y, MBRel Ψ i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)

/-- The source and target of a transition carry isomorphic objects. -/
lemma mbRel_of_tr {i j : ι} (b : S.Tr (mbU S hmemS i) (mbU S hmemS j)) :
    MBRel Ψ i b.src j b.tgt :=
  (GroupoidStr.π_eq_π_iff _).2 ⟨b.mor, b.src_mor, b.tgt_mor⟩

/-- **Local data from coordinate data**, the groups being trivial. -/
theorem mbLocalData_of_coord (hG : ∀ i, Subsingleton (Ψ i).G) {i j : ι}
    (a : S.Tr (mbU S hmemS i) (mbU S hmemS j)) (h : MBCoordData e r i j a.src) :
    MBLocalData (mbCocycleOfCoords e r hre hproj) S hmemS i j a := by
  obtain ⟨V, V', θ, hV, ha, hrel, hl⟩ := h
  refine ⟨V, V', θ, mbCoordMap e r i j θ, hV, ha, hl, fun b hb => ?_⟩
  have ht : b.tgt = θ b.src :=
    mb_eq_of_rel (hG j) ((mbRel_of_tr S hmemS b).symm.trans (hrel _ hb))
  refine ⟨ht, fun k hk => ?_⟩
  rw [mbCoordMap_eq θ k hk rfl, mbCocycleOfCoords_T, gwIsoBun_lift_congr (D j) (r j) ht.symm]

include hre hproj in
/-- **The bundle transitions from coordinates**: given trivial groups, coordinate data at every
pair of isomorphic objects, and sections `g_i` whose coordinates agree on isomorphic objects,
there is a cocycle `T` with `MBTrans` carrying `g_i` to `g_j`. -/
theorem mb_exists_trans (hG : ∀ i, Subsingleton (Ψ i).G)
    (hcd : ∀ i j (x : (Ψ i).O) (y : (Ψ j).O), MBRel Ψ i x j y → MBCoordData e r i j x)
    (g : ∀ i (x : (Ψ i).O), (D i).rep.L x)
    (hg : ∀ i x j y, MBRel Ψ i x j y → e i x (g i x) = e j y (g j y)) :
    ∃ T : MBCocycle Ψ D, MBTrans T S hmemS ∧
      ∀ i j x y, MBRel Ψ i x j y → T.T i j x y (g i x) = g j y :=
  ⟨mbCocycleOfCoords e r hre hproj,
    mb_trans_of_local fun i j a => mbLocalData_of_coord hre hproj S hmemS hG a
      (hcd i j _ _ (mbRel_of_tr S hmemS a)),
    fun i j x y h => mbCocycleOfCoords_sec e r hre hproj g (hg i x j y h)⟩

end Assembly

end GWMemoir
