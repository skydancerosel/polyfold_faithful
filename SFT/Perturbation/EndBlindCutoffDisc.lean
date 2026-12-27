import SFT.Perturbation.EndBlindCutoffLevel
import SFT.Perturbation.EndBlindBuildings
import SFT.Perturbation.EndBlindCutoff

/-!
# Cut-off functions for fields of discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1; HWZ, *Polyfold and Fredholm Theory*, §5.5.

The fields of discs at the free punctures are combined with functions `χ_i`, `∑ χ_i = 1`, which are functions of the domain and of the map on the core, smooth on every level (`IsLevelFun`).  At a building with interfaces the
cut-off functions of `ebClass a` depend in addition on `r` and on the angles.  So they are used here only if they are constant near the buildings with interfaces of a compact set `K`: this is the case if one of the
sets of the covering contains these buildings.

* `levelAt a f z`: `f` is a function of the class `ebClass a` near `z`, and has the local form of `IsLevelFun` if the buildings of `z` have no interfaces; `isSmoothClass_levelAt`, `separates_levelAt`.
* **`exists_cutoff_isLevelFun`**: functions `χ_i` with `∑ χ_i = 1` on a neighbourhood of a compact set `K`, with supports in given open sets, and `χ_none = 1` near the points of `K` with interfaces.
* **`exists_isDiscField_extend`**: a field of discs near the points of `K` with interfaces extends, after shrinking, to a neighbourhood of `K`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open Polyfold.GCT.VectorBundle Polyfold.StrongBundle Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Operations with the local form -/

namespace Perturbation

section Ops

attribute [local instance] marksFintype

variable {X : ChartData δ} {p₀ : X.Sp 0} {χ χ' : Building H 3 (δ.δ 0).δ → ℝ}

theorem hasLevelForm_const (X : ChartData δ) (p₀ : X.Sp 0) (c : ℝ) : HasLevelForm X p₀ (fun _ : Building H 3 (δ.δ 0).δ => c) :=
  ⟨∅, univ, fun _ _ => c, core_empty X, visible_empty _, levelSmoothOn_const _, mem_univ _, Eventually.of_forall fun _ _ => rfl⟩

theorem HasLevelForm.congr (h : HasLevelForm X p₀ χ) (he : ∀ᶠ p in 𝓝 p₀, ∀ hp : p ∈ X.O, χ' (X.glued p hp) = χ (X.glued p hp)) : HasLevelForm X p₀ χ' :=
  let ⟨K, 𝒰, F, a1, a2, a3, a4, a5⟩ := h; ⟨K, 𝒰, F, a1, a2, a3, a4, by filter_upwards [a5, he] with p b c hp using (c hp).trans (b hp)⟩

theorem HasLevelForm.comp₂ (h : HasLevelForm X p₀ χ) (h' : HasLevelForm X p₀ χ') {σ : ℝ → ℝ → ℝ} (hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 q.2) : HasLevelForm X p₀ fun α => σ (χ α) (χ' α) := by
  obtain ⟨K, 𝒰, F, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨K', 𝒰', F', a1', a2', a3', a4', a5'⟩ := h'
  have hd := a3.dom.superset (subset_union_left (t := K'))
  have hd' := a3'.dom.superset (subset_union_right (s := K))
  have h1 := (a3.superset subset_union_left).mono (hd.inter hd') inter_subset_left
  have h2 := (a3'.superset subset_union_right).mono (hd.inter hd') inter_subset_right
  refine ⟨K ∪ K', 𝒰 ∩ 𝒰', fun b u => σ (F b u) (F' b u), a1.union a1', ?_, (h1.prodMk h2).smooth_comp (g := fun q : ℝ × ℝ => σ q.1 q.2) fun _ _ _ => hσ.contDiffAt, ⟨a4, a4'⟩, ?_⟩
  · filter_upwards [a2, a2'] with p b b' hp x hx
    exact hx.elim (b hp x) (b' hp x)
  · filter_upwards [a5, a5'] with p b b' hp
    exact congrArg₂ σ (b hp) (b' hp)

end Ops

end Perturbation

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-! ## 2. The class of functions -/

/-- **The functions of the class with the local form of `IsLevelFun` at the buildings without interfaces.** -/
def LevelAt (f : a.S.A.X.OrbitSpace → ℝ) (z : a.S.A.X.OrbitSpace) : Prop :=
  OrbitFn a f z ∧ ∀ X : ChartData δ, X.B.top = 0 → orb a (X.glued X.center X.center_mem) = z → HasLevelForm X X.center (f ∘ orb a)

/-- Neighbourhoods of a point of the orbit space, in a chart. -/
theorem eventually_orb {X : ChartData δ} {P : a.S.A.X.OrbitSpace → Prop} (h : ∀ᶠ z in 𝓝 (orb a (X.glued X.center X.center_mem)), P z) :
    ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, P (orb a (X.glued p hp)) := by
  obtain ⟨V, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 h
  exact ((isLevelOpen_preimage_orb h2).near X h3).mono fun p k hp => h1 (k hp)

theorem isSmoothClass_levelAt : IsSmoothClass (LevelAt a) where
  const c z := ⟨(isSmoothClass_orbitFn a).const c z, fun X _ _ => hasLevelForm_const X _ c⟩
  add h h' := ⟨(isSmoothClass_orbitFn a).add h.1 h'.1, fun X hX hz => (h.2 X hX hz).comp₂ (h'.2 X hX hz) (σ := (· + ·)) (contDiff_fst.add contDiff_snd)⟩
  mul h h' := ⟨(isSmoothClass_orbitFn a).mul h.1 h'.1, fun X hX hz => (h.2 X hX hz).comp₂ (h'.2 X hX hz) (σ := (· * ·)) (contDiff_fst.mul contDiff_snd)⟩
  comp {_ _ σ} hσ h := ⟨(isSmoothClass_orbitFn a).comp hσ h.1, fun X hX hz => (h.2 X hX hz).comp₂ (h.2 X hX hz) (σ := fun s _ => σ s) (hσ.comp contDiff_fst)⟩
  congr h he := ⟨(isSmoothClass_orbitFn a).congr h.1 he, fun X hX hz => (h.2 X hX hz).congr (eventually_orb a (hz ▸ he))⟩

/-- **The invariant functions of a chart have the local form at the buildings without interfaces.** -/
theorem hasLevelForm_pullFn {i : CRChart δ 𝒞} {f : i.X.Space → ℝ} (h : ChartFn i.X f) (hf : ∀ (g : i.X.Grp) x, f (g • x) = f x) {F : a.S.A.X.OrbitSpace → ℝ} (hF : ∀ y, F (a.S.A.X.π y) = pullFn a i f y)
    {X : ChartData δ} (hX : X.B.top = 0) (hz : orb a (X.glued X.center X.center_mem) ∈ a.S.A.X.π '' chartDom a i) : HasLevelForm X X.center (F ∘ orb a) := by
  have hval : ∀ p : i.X.Space, F (orb a (i.X.glued p.down.1 p.down.2)) = f p := fun p => by
    obtain ⟨y, j, q, h1, h2⟩ := exists_obj a (i.X.glued p.down.1 p.down.2)
    rw [Rep.orb_eq ⟨j, q, h1, h2⟩, hF, pullFn_eq hf (h1.trans (clsAt_eq_iff.2 h2).symm)]
  obtain ⟨y, ⟨p, hp⟩, hy⟩ := hz
  have h1 : Rep a y (i.X.glued p.down.1 p.down.2) := ⟨i, p, hp, ⟨Building.Iso.refl _⟩⟩
  obtain ⟨Φ₀⟩ := orb_eq_iff.1 (hy.symm.trans h1.orb_eq.symm)
  obtain ⟨C⟩ := Change.nonempty p.down.2 Φ₀
  exact (h.form p.down.1 p.down.2).hasLevelForm C hX (V := univ) (fun α β hαβ _ => congrArg F (orb_eq_iff.2 hαβ).symm) (Eventually.of_forall fun _ _ => mem_univ _) (Eventually.of_forall fun q hq => hval (ULift.up ⟨q, hq⟩))

/-- **The functions separate the points.** -/
theorem separates_levelAt (z : a.S.A.X.OrbitSpace) : Separates (LevelAt a) z := by
  obtain ⟨α, rfl⟩ := surjective_orb a z
  obtain ⟨x, T, hx, hT⟩ := exists_triv_center a α
  have hi : zcls a x = clsAt 𝒬 T.i T.i.X.centerPt := by rw [T.zcls_eq T.mem, hT]
  obtain ⟨ι, f, f1, f2, f3, f4, f5⟩ := exists_chartFns T.i.X
  let F : ι → a.S.A.X.OrbitSpace → ℝ := fun k z => pullFn a T.i (f k) (Function.surjInv a.S.A.X.surjective_π z)
  have hF : ∀ k y, F k (a.S.A.X.π y) = pullFn a T.i (f k) y := fun k y => pullFn_of_π_eq T.i _ (Function.surjInv_eq a.S.A.X.surjective_π _)
  have hU := a.S.A.X.proposition_7_1_8 _ (isOpen_chartDom (a := a) T.i)
  have hF' : ∀ k, F k ∘ a.S.A.X.π = pullFn a T.i (f k) := fun k => funext (hF k)
  have hmem : ∀ y, a.S.A.X.π y ∈ a.S.A.X.π '' chartDom a T.i → y ∈ chartDom a T.i := fun y hy => by
    have := isSaturated_chartDom (a := a) T.i
    exact this ▸ hy
  rw [hx.orb_eq]
  refine ⟨_, ι, F, hU, mem_image_of_mem _ ⟨_, hi⟩, fun k y => ?_, fun k => (hF k x).trans ((pullFn_eq (f4 k) hi).trans (f3 k)), fun k => ?_, fun k z hz => ⟨fun y hy => ?_, fun X hX hz' => ?_⟩, ?_⟩
  · change 0 ≤ pullFn a T.i (f k) _
    unfold pullFn
    split_ifs
    · exact f2 k _
    · exact le_rfl
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := fn_pullFn (f1 k) (f4 k) hy
    have hc : ContinuousAt (F k ∘ a.S.A.X.π) y := by rw [hF']; exact v3.continuousOn.continuousAt (v1.mem_nhds v2)
    have hq : ContinuousAt (F k) (a.S.A.X.π y) := by
      rw [ContinuousAt, ← (show IsOpenMap a.S.A.X.π from fun s hs => a.S.A.X.proposition_7_1_8 s hs).map_nhds_eq a.S.A.X.continuous_π.continuousAt, tendsto_map'_iff]
      exact hc
    exact hq.continuousWithinAt
  · subst hy
    rw [hF']
    exact ⟨fn_pullFn (f1 k) (f4 k) (hmem y hz), hasCoreRep_pullFn (f1 k) (f4 k) (hmem y hz)⟩
  · exact hasLevelForm_pullFn a (f1 k) (f4 k) (hF k) hX (hz' ▸ hz)
  · rintro _ ⟨y, ⟨p, hp⟩, rfl⟩ h
    have h6 : p = T.i.X.centerPt := f5 p fun k => ((hF k y).trans (pullFn_eq (f4 k) hp)).symm.trans (h k)
    exact π_eq_of_zcls_eq (hp.trans (by rw [h6, hi]))

/-! ## 3. The points with interfaces -/

/-- The points of the buildings with at least one interface. -/
def ifacePts : Set a.S.A.X.OrbitSpace := a.S.A.X.π '' a.S.A.X.PObj.boundary

theorem isClosed_ifacePts : IsClosed (ifacePts a) := a.S.A.X.isClosed_image_π_of_isSaturated isSaturated_boundary a.S.A.X.PObj.isClosed_boundary

variable {a} in
theorem orb_mem_ifacePts {α : Building H 3 (δ.δ 0).δ} : orb a α ∈ ifacePts a ↔ 0 < α.data.top := by
  obtain ⟨y, hy⟩ := exists_obj a α
  rw [← hy.mem_boundary_iff, hy.orb_eq]
  refine ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩
  have := isSaturated_boundary (A := a.S.A)
  exact this ▸ h

variable {a} in
/-- **A function which is of the class on `V` and constant near the points of `V` with interfaces is smooth on every level.** -/
theorem isLevelFun_of_levelAt {V : Set a.S.A.X.OrbitSpace} {f : a.S.A.X.OrbitSpace → ℝ} (h : ∀ z ∈ V, LevelAt a f z) (h' : ∀ z ∈ V, z ∈ ifacePts a → ∃ c, ∀ᶠ z' in 𝓝 z, f z' = c) :
    IsLevelFun (orb a ⁻¹' V) (f ∘ orb a) := by
  refine ⟨fun α β hαβ _ => congrArg f (orb_eq_iff.2 hαβ).symm, fun X hX => ?_⟩
  rcases Nat.eq_zero_or_pos (X.glued X.center X.center_mem).data.top with h0 | h0
  · obtain ⟨Φ, -⟩ := X.exists_isoCenter
    exact (h _ hX).2 X (Φ.top.symm.trans h0) rfl
  · obtain ⟨c, hc⟩ := h' _ hX (orb_mem_ifacePts.2 h0)
    exact (hasLevelForm_const X _ c).congr (eventually_orb a hc)

/-! ## 4. The cut-off functions -/

/-- **Cut-off functions for fields of discs.**  Let `K ⊆ |X|` be compact, `V₀` and `U_k`, `k ∈ κ`, finitely many sets of buildings, invariant and open in the charts, such that every building with a point in `K` is in one of the sets, and
the buildings with interfaces and with a point in `K` are in `V₀`.  Then there are an open `V ⊇ K` and functions `χ_none`, `χ_k` on the buildings, with values in `[0, 1]`, which satisfy on `V` the conditions of `IsDiscField.comb`
for the sets `V₀`, `U_k`: they are smooth on every level, `∑ χ_i = 1`, and every building of `V` is in the set with the index `i` or has a neighbourhood on which `χ_i = 0`.  In addition `χ_none = 1` near the points of `K` with interfaces. -/
theorem exists_cutoff_isLevelFun {K : Set a.S.A.X.OrbitSpace} (hK : IsCompact K) {V₀ : Set (Building H 3 (δ.δ 0).δ)} (hV₀ : IsLevelOpen V₀) {κ : Type} [Fintype κ] {U : κ → Set (Building H 3 (δ.δ 0).δ)}
    (hU : ∀ k, IsLevelOpen (U k)) (h0 : ∀ α, orb a α ∈ K → 0 < α.data.top → α ∈ V₀) (hcov : ∀ α, orb a α ∈ K → α ∈ V₀ ∨ ∃ k, α ∈ U k) :
    ∃ (V : Set a.S.A.X.OrbitSpace) (χ : Option κ → Building H 3 (δ.δ 0).δ → ℝ), IsOpen V ∧ K ⊆ V ∧ IsLevelOpen (orb a ⁻¹' V) ∧ (∀ i, IsLevelFun (orb a ⁻¹' V) (χ i)) ∧ (∀ i, ∀ α ∈ orb a ⁻¹' V, χ i α ∈ Icc (0 : ℝ) 1) ∧
      (∀ α ∈ orb a ⁻¹' V, ∑ i, χ i α = 1) ∧
      (∀ i, ∀ X : ChartData δ, X.glued X.center X.center_mem ∈ orb a ⁻¹' V → X.glued X.center X.center_mem ∈ (i.elim V₀ U : Set (Building H 3 (δ.δ 0).δ)) ∨ ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, χ i (X.glued p hp) = 0) ∧
      ∃ O : Set a.S.A.X.OrbitSpace, IsOpen O ∧ K ∩ ifacePts a ⊆ O ∧ ∀ α, orb a α ∈ O ∩ V → χ none α = 1 ∧ ∀ k, χ (some k) α = 0 := by
  classical
  have : ParacompactSpace a.S.A.X.OrbitSpace := a.S.paracompact
  have hP := isSmoothClass_levelAt a
  have hsep := fun z (_ : z ∈ K) => separates_levelAt a z
  -- the sets in the orbit space
  obtain ⟨W₀, hW₀⟩ : ∃ W, W = orb a '' V₀ := ⟨_, rfl⟩
  have hW₀o : IsOpen W₀ := hW₀ ▸ isOpen_image_orb hV₀
  have hUo : ∀ k, IsOpen (orb a '' U k) := fun k => isOpen_image_orb (hU k)
  have hKi : K ∩ ifacePts a ⊆ W₀ := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨α, rfl⟩ := surjective_orb a z
    exact hW₀ ▸ mem_image_of_mem _ (h0 α hz (orb_mem_ifacePts.1 hz'))
  let A : Option κ → Set a.S.A.X.OrbitSpace := fun i => i.elim W₀ fun k => orb a '' U k
  have hA : ∀ i, IsOpen (A i) := by rintro (_ | k); exacts [hW₀o, hUo k]
  have hKA : K ⊆ ⋃ i, A i := fun z hz => by
    obtain ⟨α, rfl⟩ := surjective_orb a z
    rcases hcov α hz with h | ⟨k, h⟩
    · exact mem_iUnion.2 ⟨none, show _ ∈ W₀ from hW₀ ▸ mem_image_of_mem _ h⟩
    · exact mem_iUnion.2 ⟨some k, mem_image_of_mem _ h⟩
  -- closed sets
  obtain ⟨O₀, o1, o2, o3⟩ := normal_exists_closure_subset (hK.isClosed.inter (isClosed_ifacePts a)) hW₀o hKi
  obtain ⟨B, b1, b2, b3⟩ := exists_subset_iUnion_closed_subset hK.isClosed hA (fun _ _ => Set.toFinite _) hKA
  have cut : ∀ (W D : Set a.S.A.X.OrbitSpace), IsOpen W → IsClosed D → D ⊆ W → ∃ (V : Set a.S.A.X.OrbitSpace) (χ : a.S.A.X.OrbitSpace → ℝ) (O O' : Set a.S.A.X.OrbitSpace), IsOpen V ∧ K ⊆ V ∧ (∀ y ∈ V, LevelAt a χ y) ∧
      (∀ y ∈ V, χ y ∈ Icc (0 : ℝ) 1) ∧ IsOpen O ∧ Wᶜ ⊆ O ∧ (∀ y ∈ O ∩ V, χ y = 0) ∧ IsOpen O' ∧ D ⊆ O' ∧ ∀ y ∈ O' ∩ V, χ y = 1 := fun W D hW hD hDW => by
    obtain ⟨V, χ, h1, h2, h3, h4, ⟨O, h5, h6, h7⟩, O', h8, h9, h10⟩ := exists_cutoff_of_separating hP hK hsep hW.isClosed_compl hD (disjoint_left.2 fun z hz hz' => hz (hDW hz'))
    exact ⟨V, χ, O, O', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨V₁, χ₀, N₀, N₁, c1, c2, c3, c4, n1, n2, n3, n1', n2', n3'⟩ := cut W₀ (closure O₀ ∪ B none) hW₀o (isClosed_closure.union (b2 none)) (union_subset o3 (b3 none))
  choose V' χ' M₀ M₁ d1 d2 d3 d4 m1 m2 m3 m1' m2' m3' using fun k : κ => cut (orb a '' U k) (B (some k)) (hUo k) (b2 (some k)) (b3 (some k))
  obtain ⟨ρ, hρ, hρ'⟩ := Polyfold.LocalPart.exists_contDiff_inv one_pos
  obtain ⟨S, hS⟩ : ∃ S : a.S.A.X.OrbitSpace → ℝ, S = fun y => ∑ k, χ' k y := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = (V₁ ∩ ⋂ k, V' k) ∩ ((N₁ ∪ ⋃ k, M₁ k) ∩ (N₁ ∪ (ifacePts a)ᶜ)) := ⟨_, rfl⟩
  have hVo : IsOpen V := hV ▸ (c1.inter (isOpen_iInter_of_finite d1)).inter ((n1'.union (isOpen_iUnion m1')).inter (n1'.union (isClosed_ifacePts a).isOpen_compl))
  have e1 : ∀ z ∈ V, z ∈ V₁ := fun z hz => by rw [hV] at hz; exact hz.1.1
  have e2 : ∀ z ∈ V, ∀ k, z ∈ V' k := fun z hz k => by rw [hV] at hz; exact mem_iInter.1 hz.1.2 k
  have e3 : ∀ z ∈ V, z ∈ N₁ ∨ ∃ k, z ∈ M₁ k := fun z hz => by rw [hV] at hz; exact hz.2.1.imp id mem_iUnion.1
  have e4 : ∀ z ∈ V, z ∈ ifacePts a → z ∈ N₁ := fun z hz h => by rw [hV] at hz; exact hz.2.2.resolve_right fun h' => h' h
  have hKV : K ⊆ V := fun z hz => by
    rw [hV]
    refine ⟨⟨c2 hz, mem_iInter.2 fun k => d2 k hz⟩, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (b1 hz)
      rcases i with _ | k
      · exact Or.inl (n2' (Or.inr hi))
      · exact Or.inr (mem_iUnion.2 ⟨k, m2' k hi⟩)
    · by_cases h : z ∈ ifacePts a
      · exact Or.inl (n2' (Or.inl (subset_closure (o2 ⟨hz, h⟩))))
      · exact Or.inr h
  have hS1 : ∀ z ∈ V, z ∉ N₁ → 1 ≤ S z := fun z hz h => by
    obtain ⟨k, hk⟩ := (e3 z hz).resolve_left h
    rw [← m3' k z ⟨hk, e2 z hz k⟩, hS]
    exact Finset.single_le_sum (f := fun k => χ' k z) (fun k _ => (d4 k z (e2 z hz k)).1) (Finset.mem_univ k)
  have hχ₀ : ∀ z ∈ V, z ∈ N₁ → χ₀ z = 1 := fun z hz h => n3' z ⟨h, e1 z hz⟩
  -- the functions
  let g : Option κ → a.S.A.X.OrbitSpace → ℝ := fun i => i.elim χ₀ fun k z => (1 + -1 * χ₀ z) * (χ' k z * ρ (S z))
  have hg0 : ∀ k z, g (some k) z = (1 + -1 * χ₀ z) * (χ' k z * ρ (S z)) := fun _ _ => rfl
  have hgL : ∀ i, ∀ z ∈ V, LevelAt a (g i) z := by
    rintro (_ | k) z hz
    · exact c3 z (e1 z hz)
    · have hSL : LevelAt a S z := hS ▸ hP.sum _ fun k _ => d3 k z (e2 z hz k)
      exact hP.mul (hP.add (hP.const 1 z) (hP.mul (hP.const (-1) z) (c3 z (e1 z hz)))) (hP.mul (d3 k z (e2 z hz k)) (hP.comp hρ hSL))
  have hg1 : ∀ z ∈ V, z ∈ N₁ → g none z = 1 ∧ ∀ k, g (some k) z = 0 := fun z hz h => ⟨hχ₀ z hz h, fun k => by rw [hg0, hχ₀ z hz h]; ring⟩
  refine ⟨V, fun i => g i ∘ orb a, hVo, hKV, isLevelOpen_preimage_orb hVo, fun i => isLevelFun_of_levelAt (hgL i) fun z hz h => ⟨i.elim 1 fun _ => 0, ?_⟩, fun i α hα => ?_, fun α hα => ?_, fun i X hX => ?_,
    N₁, n1', fun z hz => n2' (Or.inl (subset_closure (o2 hz))), fun α hα => hg1 _ hα.2 hα.1⟩
  · filter_upwards [(n1'.inter hVo).mem_nhds ⟨e4 z hz h, hz⟩] with z' hz'
    rcases i with _ | k
    · exact (hg1 z' hz'.2 hz'.1).1
    · exact (hg1 z' hz'.2 hz'.1).2 k
  · rcases i with _ | k
    · exact c4 _ (e1 _ hα)
    · by_cases h : orb a α ∈ N₁
      · change g (some k) (orb a α) ∈ _
        rw [(hg1 _ hα h).2 k]; exact ⟨le_rfl, zero_le_one⟩
      · have h1 := hS1 _ hα h
        have h2 := c4 _ (e1 _ hα)
        have h3 := d4 k _ (e2 _ hα k)
        have h4 : χ' k (orb a α) ≤ S (orb a α) := by
          rw [hS]; exact Finset.single_le_sum (f := fun k => χ' k (orb a α)) (fun k _ => (d4 k _ (e2 _ hα k)).1) (Finset.mem_univ k)
        change (1 + -1 * χ₀ (orb a α)) * (χ' k (orb a α) * ρ (S (orb a α))) ∈ _
        rw [hρ' _ h1, ← div_eq_mul_inv]
        have h5 : χ' k (orb a α) / S (orb a α) ≤ 1 := (div_le_one (by linarith)).2 h4
        have h6 : 0 ≤ χ' k (orb a α) / S (orb a α) := div_nonneg h3.1 (by linarith)
        exact ⟨mul_nonneg (by linarith [h2.2]) h6, mul_le_one₀ (by linarith [h2.1]) h6 h5⟩
  · rw [Fintype.sum_option]
    change χ₀ (orb a α) + ∑ k, (1 + -1 * χ₀ (orb a α)) * (χ' k (orb a α) * ρ (S (orb a α))) = 1
    rw [← Finset.mul_sum, ← Finset.sum_mul, show ∑ k, χ' k (orb a α) = S (orb a α) by rw [hS]]
    by_cases h : orb a α ∈ N₁
    · rw [hχ₀ _ hα h]; ring
    · have h1 := hS1 _ hα h
      rw [hρ' _ h1, mul_inv_cancel₀ (by linarith)]; ring
  · have hX' : orb a (X.glued X.center X.center_mem) ∈ V := hX
    rcases i with _ | k
    · by_cases h : orb a (X.glued X.center X.center_mem) ∈ W₀
      · exact Or.inl ((mem_image_orb_iff hV₀.invariant).1 (hW₀ ▸ h))
      · exact Or.inr (eventually_orb a (P := fun z => χ₀ z = 0) (Filter.mem_of_superset ((n1.inter c1).mem_nhds ⟨n2 h, e1 _ hX'⟩) n3))
    · by_cases h : orb a (X.glued X.center X.center_mem) ∈ orb a '' U k
      · exact Or.inl ((mem_image_orb_iff (hU k).invariant).1 h)
      · refine Or.inr (eventually_orb a (P := fun z => g (some k) z = 0) (Filter.mem_of_superset (((m1 k).inter (d1 k)).mem_nhds ⟨m2 k h, e2 _ hX' k⟩) fun z hz => ?_))
        change (1 + -1 * χ₀ z) * (χ' k z * ρ (S z)) = 0
        rw [m3 k z hz]; ring

/-- **A field of discs near the points with interfaces extends.**  Let `K ⊆ |X|` be compact and `d₀` a field of discs on `V₀`, where `V₀` contains the buildings with interfaces and with a point in `K`.  Then there are an open `V ⊇ K` and a field of
discs on the buildings of `V` which is equal to `d₀` near the points of `K` with interfaces. -/
theorem exists_isDiscField_extend {K : Set a.S.A.X.OrbitSpace} (hK : IsCompact K) {V₀ : Set (Building H 3 (δ.δ 0).δ)} {d₀ : DiscFam δ} (hd₀ : IsDiscField V₀ d₀) (h0 : ∀ α, orb a α ∈ K → 0 < α.data.top → α ∈ V₀) :
    ∃ (V : Set a.S.A.X.OrbitSpace) (d : DiscFam δ), IsOpen V ∧ K ⊆ V ∧ IsDiscField (orb a ⁻¹' V) d ∧ ∃ O : Set a.S.A.X.OrbitSpace, IsOpen O ∧ K ∩ ifacePts a ⊆ O ∧ ∀ α, orb a α ∈ O ∩ V → d α = d₀ α := by
  classical
  choose U d hU hd using fun α : Building H 3 (δ.δ 0).δ => exists_isDiscField α
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun α => orb a '' U α) (fun α => isOpen_image_orb (hd α).toIsLevelOpen) fun z _ => by
    obtain ⟨α, rfl⟩ := surjective_orb a z
    exact mem_iUnion.2 ⟨α, mem_image_of_mem _ (hU α)⟩
  let e : Fin t.card → Building H 3 (δ.δ 0).δ := fun k => (t.equivFin.symm k).1
  obtain ⟨V, χ, h1, h2, h3, h4, -, h5, h6, O, o1, o2, o3⟩ := exists_cutoff_isLevelFun a hK hd₀.toIsLevelOpen (U := fun k => U (e k)) (fun k => (hd (e k)).toIsLevelOpen) h0 fun α hα => by
    obtain ⟨β, hβ, h⟩ := mem_iUnion₂.1 (ht hα)
    refine Or.inr ⟨t.equivFin ⟨β, hβ⟩, ?_⟩
    change α ∈ U (t.equivFin.symm (t.equivFin ⟨β, hβ⟩)).1
    rw [Equiv.symm_apply_apply]
    exact (mem_image_orb_iff (hd β).invariant).1 h
  let D : Option (Fin t.card) → DiscFam δ := fun i => i.elim d₀ fun k => d (e k)
  have hD : ∀ i : Option (Fin t.card), IsDiscField (i.elim V₀ fun k => U (e k)) (D i) := by rintro (_ | k); exacts [hd₀, hd (e k)]
  refine ⟨V, combFam χ D, h1, h2, IsDiscField.comb h3 hD h4 h5 h6, O, o1, o2, fun α hα => funext fun ζ => ?_⟩
  have h7 : (fun i => χ i α) = Pi.single none 1 := funext fun i => by
    rcases i with _ | k
    · rw [(o3 α hα).1, Pi.single_eq_same]
    · rw [(o3 α hα).2 k, Pi.single_eq_of_ne (by simp)]
  change DiscAt.comb (fun i => χ i α) (fun i => D i α ζ) = _
  rw [h7, DiscAt.comb_single]; rfl

end SFT
