import GWMemoir.General.HomologyInvariance

/-!
# The homology class of a continuous map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §3.1: the class `A` of a stable map, and its invariance under the deformations
`ex_u(η)` of Definition 3.6.

The `C¹` maps are dense in the continuous maps `S → Q` in the `C⁰`-topology, and `[u]` is locally
constant; so `[u] ∈ H₂(Q; ℝ)` is defined for every continuous map `u` of a noded surface and is a
homotopy invariant.

## Main results

* **`exists_contMDiff_near`**: `C¹` maps `S → Q` are `C⁰`-dense.
* **`IsClassOf X u A`**: `A` is the class of the admissible maps near `u`; `existsUnique_isClassOf`.
* `continuousClass`; **`PunctAdm.continuousClass_eq`**: it extends `PunctAdm.homologyClass`.
* **`homologyClass_eq_of_homotopic`**: homotopic admissible maps have the same class.
* **`homologyClass_exp`**, **`StableMap.homologyClass_exp`**: `[ex_u(η)] = [u]` for a local addition
  `ex` and a continuous section `η` of `u*TQ` with values in its domain.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m}

/-! ## 1. Density of `C¹` maps -/

/-- A uniform radius: `W` open, `V` continuous near the compact set `K`, `(x, V(x)) ∈ W` on `K`. -/
lemma exists_uniform_coord_radius {K U : Set X.S} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {V : X.S → E} (hV : ContinuousOn V U) {W : Set (X.S × E)} (hW : IsOpen W)
    (hVW : ∀ x ∈ K, (x, V x) ∈ W) : ∃ ε > 0, ∀ x ∈ K, ∀ e, dist e (V x) < ε → (x, e) ∈ W := by
  refine hK.induction_on (p := fun s => ∃ ε > 0, ∀ x ∈ s, ∀ e, dist e (V x) < ε → (x, e) ∈ W)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨ε, h0, h⟩ => ⟨ε, h0, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨ε, h0, h⟩ ⟨ε', h0', h'⟩ => ⟨min ε ε', lt_min h0 h0', fun x hx e he => ?_⟩)
    fun x hx => ?_
  · rcases hx with hx | hx
    · exact h x hx e (he.trans_le (min_le_left _ _))
    · exact h' x hx e (he.trans_le (min_le_right _ _))
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds (hVW x hx))
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
    have hVx := (hV.continuousAt (hU.mem_nhds (hKU hx))).preimage_mem_nhds
      (ball_mem_nhds (V x) (half_pos hε))
    refine ⟨A ∩ V ⁻¹' ball (V x) (ε / 2), mem_nhdsWithin_of_mem_nhds (inter_mem hA hVx),
      ε / 2, half_pos hε, fun y hy e he => hAB ⟨hy.1, hεB ?_⟩⟩
    calc dist e (V x) ≤ dist e (V y) + dist (V y) (V x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add he hy.2
      _ = ε := add_halves ε

/-- **Smoothing in one chart**: `v` is replaced by a map `v'` close to `v`, which is `C¹` where
`ρ = 1` and where `v` is `C¹`. -/
lemma exists_smoothing {v : X.S → Q} (hv : Continuous v) {q : Q} {c : E} {R : ℝ}
    (hR : ball c R ⊆ (extChartAt 𝓘(ℝ, E) q).target) {ρ : X.S → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (hρ01 : ∀ y, ρ y ∈ Icc (0 : ℝ) 1)
    (hvb : ∀ y ∈ tsupport ρ, v y ∈ coordBall E q c R) {𝒯 : Set (X.S × Q)} (h𝒯 : IsOpen 𝒯)
    (hv𝒯 : ∀ x, (x, v x) ∈ 𝒯) :
    ∃ v' : X.S → Q, Continuous v' ∧ (∀ x, (x, v' x) ∈ 𝒯) ∧
      ∀ y, ((∀ᶠ z in 𝓝 y, ρ z = 1) ∨ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v y) →
        ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v' y := by
  classical
  obtain ⟨𝒱, h𝒱, hv𝒱, hstep⟩ := exists_step hv hR hρ hρ01 hvb
    (𝒱 := {z | (z.1, z.2.1) ∈ 𝒯}) (h𝒯.preimage (by fun_prop)) hv𝒯
  set U : Set X.S := v ⁻¹' coordBall E q c R with hU
  have hUo : IsOpen U := (isOpen_coordBall q c R).preimage hv
  have hKU : tsupport ρ ⊆ U := hvb
  set V : X.S → E := fun x => extChartAt 𝓘(ℝ, E) q (v x) with hVdef
  have hV : ContinuousOn V U := (continuousOn_extChartAt q).comp hv.continuousOn fun y hy => hy.1
  set W : Set (X.S × E) := (univ ×ˢ (extChartAt 𝓘(ℝ, E) q).target) ∩
    (fun z : X.S × E => (z.1, v z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) ⁻¹' 𝒱 with hWdef
  have hW : IsOpen W := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_univ.prod (isOpen_extChartAt_target q)) h𝒱
    exact continuousOn_fst.prodMk ((hv.comp continuous_fst).continuousOn.prodMk
      ((continuousOn_extChartAt_symm q).comp continuousOn_snd fun z hz => hz.2))
  obtain ⟨ε, hε, hεW⟩ := exists_uniform_coord_radius (isClosed_tsupport ρ).isCompact hUo hKU hV hW
    fun x hx => ⟨⟨mem_univ _, (extChartAt 𝓘(ℝ, E) q).map_source (hKU hx).1⟩, by
      rw [mem_preimage]
      simp only [hVdef, (extChartAt 𝓘(ℝ, E) q).left_inv (hKU hx).1]
      exact hv𝒱 x⟩
  -- a smooth map `g` close to `V` on the support of `ρ`
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := 1) 𝓘(ℝ, E2)
    (t := fun x => if x ∈ tsupport ρ then ball (V x) ε else univ)
    (fun x => by split_ifs; exacts [convex_ball _ _, convex_univ]) fun x => by
      by_cases hx : x ∈ tsupport ρ
      · refine ⟨V x, ?_⟩
        filter_upwards [(hV.continuousAt (hUo.mem_nhds (hKU hx))).preimage_mem_nhds
          (ball_mem_nhds (V x) hε)] with y hy
        split_ifs
        · rw [mem_ball, dist_comm]; exact hy
        · trivial
      · refine ⟨0, ?_⟩
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with y hy
        rw [if_neg hy]; trivial
  have hgW : ∀ x ∈ tsupport ρ, (x, g x) ∈ W := fun x hx => hεW x hx _ (by
    have := hg x; rwa [if_pos hx] at this)
  set w' : X.S → Q := fun x =>
    if x ∈ tsupport ρ then (extChartAt 𝓘(ℝ, E) q).symm (g x) else v x with hw'
  obtain ⟨h1, h2⟩ := hstep v w' fun x => by
    by_cases hx : x ∈ tsupport ρ
    · simp only [hw', if_pos hx]; exact (hgW x hx).2
    · simp only [hw', if_neg hx]; exact hv𝒱 x
  set v' := interpolate E X q ρ v w' with hv'
  -- the reading of `v'`
  set V' : X.S → E := fun x => V x + ρ x • (g x - V x) with hV'
  have hread : ∀ x ∈ U, v' x = (extChartAt 𝓘(ℝ, E) q).symm (V' x) := by
    intro x hx
    rw [hv', interpolate_eq hx.1, chartSegment]
    by_cases hxρ : x ∈ tsupport ρ
    · simp only [hw', if_pos hxρ, (extChartAt 𝓘(ℝ, E) q).right_inv (hgW x hxρ).1.2]
      rfl
    · simp only [hV', image_eq_zero_of_notMem_tsupport hxρ, zero_smul]
      rfl
  have hV't : ∀ x ∈ tsupport ρ, V' x ∈ (extChartAt 𝓘(ℝ, E) q).target := fun x hx => by
    have h3 := (chartSegment_mem hR (hρ01 x) (h1 x hx).1 (h1 x hx).2)
    have h4 : extChartAt 𝓘(ℝ, E) q (w' x) = g x := by
      simp only [hw', if_pos hx, (extChartAt 𝓘(ℝ, E) q).right_inv (hgW x hx).1.2]
    rw [h4] at h3
    rw [show V' x = _ from h3.2.symm]
    exact (extChartAt 𝓘(ℝ, E) q).map_source h3.1.1
  have hoff : ∀ y ∉ tsupport ρ, v' =ᶠ[𝓝 y] v := fun y hy => by
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hy] with z hz
    exact interpolate_of_notMem hz
  refine ⟨v', continuous_iff_continuousAt.2 fun y => ?_, h2, fun y hy => ?_⟩
  · by_cases hyρ : y ∈ tsupport ρ
    · have hVy := hV.continuousAt (hUo.mem_nhds (hKU hyρ))
      have hV'y : ContinuousAt V' y := hVy.add
        (hρ.continuous.continuousAt.smul (g.contMDiff.continuous.continuousAt.sub hVy))
      refine (((continuousOn_extChartAt_symm q).continuousAt
        ((isOpen_extChartAt_target q).mem_nhds (hV't y hyρ))).comp hV'y).congr ?_
      filter_upwards [hUo.mem_nhds (hKU hyρ)] with z hz using (hread z hz).symm
    · exact hv.continuousAt.congr (hoff y hyρ).symm
  · by_cases hyρ : y ∈ tsupport ρ
    · have hgy : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 g y := g.contMDiff y
      have hV'y : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V' y := by
        rcases hy with hy | hy
        · refine hgy.congr_of_eventuallyEq ?_
          filter_upwards [hy] with z hz
          simp only [hV', hz, one_smul, add_sub_cancel]
        · have hVy : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 V y :=
            (contMDiffAt_extChartAt' (n := 1)
              ((extChartAt_source 𝓘(ℝ, E) q) ▸ (hKU hyρ).1)).comp y hy
          exact hVy.add (((hρ y).of_le (by simp)).smul (hgy.sub hVy))
      have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1
          (fun y => (extChartAt 𝓘(ℝ, E) q).symm (V' y)) y :=
        ContMDiffAt.comp y (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hV't y hyρ))).of_le (by simp)) hV'y
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds (hKU hyρ)] with z hz using hread z hz
    · refine (hy.resolve_left fun h => hyρ (subset_tsupport _ ?_)).congr_of_eventuallyEq
        (hoff y hyρ)
      rw [mem_support, h.self_of_nhds]; exact one_ne_zero

/-- **The `C¹` maps are dense**: in every neighbourhood of the graph of a continuous `u : S → Q`
there is the graph of a `C¹` map. -/
theorem exists_contMDiff_near {u : X.S → Q} (huc : Continuous u) {𝒯 : Set (X.S × Q)}
    (h𝒯 : IsOpen 𝒯) (hu𝒯 : ∀ x, (x, u x) ∈ 𝒯) :
    ∃ v : X.S → Q, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v ∧ ∀ x, (x, v x) ∈ 𝒯 := by
  classical
  have hloc : ∀ x : X.S, ∃ (R : ℝ) (ρ : X.S → ℝ),
      ball (extChartAt 𝓘(ℝ, E) (u x) (u x)) R ⊆ (extChartAt 𝓘(ℝ, E) (u x)).target ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ y, ρ y ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ z in 𝓝 x, ρ z = 1) ∧
      ∀ y ∈ tsupport ρ, u y ∈ coordBall E (u x) (extChartAt 𝓘(ℝ, E) (u x) (u x)) R := by
    intro x
    obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.1
      (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (u x))
    obtain ⟨ρ, h1, h2, h3, h4⟩ := p1na_exists_cutoff X (isClosed_singleton (x := x))
      ((isOpen_coordBall (u x) (extChartAt 𝓘(ℝ, E) (u x) (u x)) R).preimage huc)
      (singleton_subset_iff.2 ⟨mem_extChartAt_source (u x), mem_ball_self hR⟩)
    exact ⟨R, ρ, hRt, h1, h4, h2 x rfl, fun y hy => h3 hy⟩
  choose R ρ hR hρ hρ01 hρ1 hρu using hloc
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun x => {z | ∀ᶠ y in 𝓝 z, ρ x y = 1})
    fun x _ => eventually_eventually_nhds.2 (hρ1 x)
  set 𝒯' : Set (X.S × Q) := 𝒯 ∩ ⋂ k ∈ T, {z | z.1 ∉ tsupport (ρ k)} ∪
    {z | z.2 ∈ coordBall E (u k) (extChartAt 𝓘(ℝ, E) (u k) (u k)) (R k)} with h𝒯'
  have h𝒯'o : IsOpen 𝒯' := h𝒯.inter (isOpen_biInter_finset fun k _ =>
    ((isClosed_tsupport (ρ k)).isOpen_compl.preimage continuous_fst).union
      ((isOpen_coordBall _ _ _).preimage continuous_snd))
  have hball : ∀ {v : X.S → Q}, (∀ x, (x, v x) ∈ 𝒯') → ∀ k ∈ T, ∀ y ∈ tsupport (ρ k),
      v y ∈ coordBall E (u k) (extChartAt 𝓘(ℝ, E) (u k) (u k)) (R k) := fun hv k hk y hy =>
    (mem_iInter₂.1 (hv y).2 k hk).resolve_left fun h => h hy
  have ind : ∀ T' ⊆ T, ∃ v : X.S → Q, Continuous v ∧ (∀ x, (x, v x) ∈ 𝒯') ∧
      ∀ k ∈ T', ∀ y, (∀ᶠ z in 𝓝 y, ρ k z = 1) → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 v y := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨u, huc, fun x => ⟨hu𝒯 x, mem_iInter₂.2 fun k _ => ?_⟩, by simp⟩
      by_cases hx : x ∈ tsupport (ρ k)
      · exact Or.inr (hρu k x hx)
      · exact Or.inl hx
    | insert a T' ha ih =>
      intro hsub
      obtain ⟨v, hv, hv𝒯, hvs⟩ := ih ((Finset.subset_insert _ _).trans hsub)
      obtain ⟨v', h1, h2, h3⟩ := exists_smoothing hv (hR a) (hρ a) (hρ01 a)
        (hball hv𝒯 a (hsub (Finset.mem_insert_self _ _))) h𝒯'o hv𝒯
      refine ⟨v', h1, h2, fun k hk y hy => h3 y ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Or.inl hy
      · exact Or.inr (hvs k hk y hy)
  obtain ⟨v, -, h1, h2⟩ := ind T le_rfl
  refine ⟨v, fun y => ?_, fun x => (h1 x).1⟩
  obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
  exact h2 k hk y hy

/-! ## 2. The class of a continuous map -/

/-- **`A` is the class of `u`**: the admissible maps with graph in some neighbourhood of the graph of
`u` have the class `A`. -/
def IsClassOf (X : NodalSurface m) (u : X.S → Q) (A : Module.Dual ℝ (DeRhamH2 E Q)) : Prop :=
  ∃ 𝒯 : Set (X.S × Q), IsOpen 𝒯 ∧ (∀ x, (x, u x) ∈ 𝒯) ∧
    ∀ (P : Finset X.S) (w : X.S → Q) (hw : PunctAdm E X P w), (∀ x, (x, w x) ∈ 𝒯) →
      hw.homologyClass = A

/-- **Every continuous map has exactly one class.** -/
theorem existsUnique_isClassOf {u : X.S → Q} (huc : Continuous u) :
    ∃! A : Module.Dual ℝ (DeRhamH2 E Q), IsClassOf X u A := by
  obtain ⟨𝒱, h𝒱, hu𝒱, h⟩ := exists_nhd_homologyClass_eq (E := E) huc
  obtain ⟨v, hv, hv𝒱⟩ := exists_contMDiff_near (E := E) huc
    (h𝒱.preimage (f := fun z : X.S × Q => (z.1, u z.1, z.2)) (by fun_prop)) hu𝒱
  refine ⟨(punctAdm_of_contMDiff hv ∅).homologyClass, ⟨{z | (z.1, z.2, v z.1) ∈ 𝒱},
    h𝒱.preimage (by have := hv.continuous; fun_prop), hv𝒱, fun P w hw hw𝒱 => ?_⟩, ?_⟩
  · exact h P w v hw (punctAdm_of_contMDiff hv P) hw𝒱
  · rintro B ⟨𝒯, h𝒯, hu𝒯, hB⟩
    obtain ⟨w, hw, hw𝒯⟩ := exists_contMDiff_near (E := E) huc
      (h𝒯.inter (h𝒱.preimage (f := fun z : X.S × Q => (z.1, z.2, v z.1))
        (by have := hv.continuous; fun_prop))) fun x => ⟨hu𝒯 x, hv𝒱 x⟩
    rw [← hB ∅ w (punctAdm_of_contMDiff hw ∅) fun x => (hw𝒯 x).1]
    exact h ∅ w v _ _ fun x => (hw𝒯 x).2

/-- **The class in `H₂(Q; ℝ)` of a continuous map of a noded surface.** -/
def continuousClass (u : C(X.S, Q)) : Module.Dual ℝ (DeRhamH2 E Q) :=
  (existsUnique_isClassOf (E := E) u.continuous).choose

lemma isClassOf_continuousClass (u : C(X.S, Q)) : IsClassOf X u (continuousClass (E := E) u) :=
  (existsUnique_isClassOf (E := E) u.continuous).choose_spec.1

lemma IsClassOf.eq_continuousClass {u : C(X.S, Q)} {A : Module.Dual ℝ (DeRhamH2 E Q)}
    (h : IsClassOf X u A) : A = continuousClass u :=
  (existsUnique_isClassOf (E := E) u.continuous).choose_spec.2 A h

/-- For an admissible map it is the class given by the integrals `∫_S u*θ`. -/
theorem PunctAdm.continuousClass_eq {P : Finset X.S} {u : C(X.S, Q)} (hu : PunctAdm E X P u) :
    continuousClass u = hu.homologyClass := by
  obtain ⟨𝒯, -, hu𝒯, h⟩ := isClassOf_continuousClass (E := E) u
  exact (h P u hu hu𝒯).symm

/-- **The class of a continuous map is locally constant.** -/
theorem isLocallyConstant_continuousClass :
    IsLocallyConstant (continuousClass (E := E) : C(X.S, Q) → _) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_
  obtain ⟨𝒯, h𝒯, hu𝒯, h⟩ := isClassOf_continuousClass (E := E) u
  have hc : Continuous fun w : C(X.S, Q) => (ContinuousMap.id X.S).prodMk w :=
    ContinuousMap.continuous_of_continuous_uncurry _ <| continuous_snd.prodMk
      (continuous_fst.eval continuous_snd)
  have ho := (ContinuousMap.isOpen_setOf_mapsTo (isCompact_univ (X := X.S)) h𝒯).preimage hc
  filter_upwards [ho.mem_nhds (show u ∈ _ from fun x _ => hu𝒯 x)] with w hw
  exact (IsClassOf.eq_continuousClass ⟨𝒯, h𝒯, fun x => hw (mem_univ x), h⟩).symm

/-- **Homotopic maps have the same class.** -/
theorem continuousClass_eq_of_homotopic {u w : C(X.S, Q)} (h : ContinuousMap.Homotopic u w) :
    continuousClass (E := E) u = continuousClass w := by
  obtain ⟨H⟩ := h
  have hc := (isLocallyConstant_continuousClass (E := E) (X := X) (Q := Q)).comp_continuous
    H.curry.continuous
  have h1 := hc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ 1)
  have e0 : H.curry 0 = u := by ext x; exact H.apply_zero x
  have e1 : H.curry 1 = w := by ext x; exact H.apply_one x
  simpa only [comp_apply, e0, e1] using h1

/-- **Homotopic admissible maps have the same class.**  The homotopy is only continuous. -/
theorem homologyClass_eq_of_homotopic {P P' : Finset X.S} {u w : C(X.S, Q)}
    (hu : PunctAdm E X P u) (hw : PunctAdm E X P' w) (h : ContinuousMap.Homotopic u w) :
    hu.homologyClass = hw.homologyClass := by
  rw [← hu.continuousClass_eq, ← hw.continuousClass_eq, continuousClass_eq_of_homotopic h]

/-! ## 3. The maps `ex_u(η)` -/

/-- Multiplication by scalars is continuous on `TQ`. -/
lemma continuous_smul_tangent :
    Continuous fun z : ℝ × TangentBundle 𝓘(ℝ, E) Q =>
      (⟨z.2.1, z.1 • z.2.2⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : Q → Type _) z₀.2.1 with he
  have hproj : Continuous fun z : ℝ × TangentBundle 𝓘(ℝ, E) Q => z.2.1 :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : Q → Type _)).comp continuous_snd
  have hb : ∀ᶠ z : ℝ × TangentBundle 𝓘(ℝ, E) Q in 𝓝 z₀, z.2.1 ∈ e.baseSet :=
    hproj.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀.2.1))
  have hz₀ : z₀.2.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z₀.2.1
  refine (FiberBundle.continuousAt_totalSpace (F := E) _).2 ⟨hproj.continuousAt, ?_⟩
  have h1 : ContinuousAt (fun z : ℝ × TangentBundle 𝓘(ℝ, E) Q => z.1 • (e z.2).2) z₀ :=
    continuousAt_fst.smul (continuousAt_snd.comp
      ((e.continuousAt (e.mem_source.2 hz₀)).comp continuousAt_snd))
  refine h1.congr ?_
  filter_upwards [hb] with z hz
  exact ((e.linear ℝ hz).map_smul z.1 z.2.2).symm

/-- `u` and `ex_u(η)` are homotopic, through `ex_u(tη)`. -/
theorem homotopic_exp (L : LocalAddition E Q) {u w : C(X.S, Q)}
    {η : ∀ x, TangentSpace 𝓘(ℝ, E) (u x)}
    (hη : Continuous fun x => (⟨u x, η x⟩ : TangentBundle 𝓘(ℝ, E) Q))
    (hO : ∀ x, (⟨u x, η x⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) (hw : ∀ x, w x = L.ex ⟨u x, η x⟩) :
    ContinuousMap.Homotopic u w := by
  have h1 : Continuous fun z : unitInterval × X.S =>
      (⟨u z.2, (z.1 : ℝ) • η z.2⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
    continuous_smul_tangent.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hη.comp continuous_snd))
  refine ⟨⟨⟨fun z => L.ex ⟨u z.2, (z.1 : ℝ) • η z.2⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact L.smooth.continuousOn.comp_continuous h1 fun z => L.smul_mem (hO z.2) z.1.2
  · change L.ex ⟨u x, ((0 : unitInterval) : ℝ) • η x⟩ = u x
    rw [Set.Icc.coe_zero, zero_smul]; exact L.ex_zero (u x)
  · change L.ex ⟨u x, ((1 : unitInterval) : ℝ) • η x⟩ = w x
    rw [Set.Icc.coe_one, one_smul, hw]

/-- **`[ex_u(η)] = [u]`** for admissible `u`, `ex_u(η)` and a continuous section `η` of `u*TQ`. -/
theorem homologyClass_exp (L : LocalAddition E Q) {P P' : Finset X.S} {u w : X.S → Q}
    (hu : PunctAdm E X P u) (hw : PunctAdm E X P' w) {η : ∀ x, TangentSpace 𝓘(ℝ, E) (u x)}
    (hη : Continuous fun x => (⟨u x, η x⟩ : TangentBundle 𝓘(ℝ, E) Q))
    (hO : ∀ x, (⟨u x, η x⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) (he : ∀ x, w x = L.ex ⟨u x, η x⟩) :
    hw.homologyClass = hu.homologyClass :=
  (homologyClass_eq_of_homotopic (u := ⟨u, hu.continuous⟩) (w := ⟨w, hw.continuous⟩) hu hw
    (homotopic_exp L hη hO he)).symm

/-- The class of a stable map with the domain `S` and the map `ex_u(η)`. -/
theorem StableMap.homologyClass_exp {om : SymplecticForm E Q} {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (L : LocalAddition E Q) (α : StableMap om m k δ)
    {w : α.dom.S → Q} (hwc : Continuous w)
    (hn : ∀ p ∈ α.dom.nodes, ∀ x ∈ p, α.dom.IsClassNear (E := E) k δ w x)
    (hr : ∀ x, (∀ p ∈ α.dom.nodes, x ∉ p) → α.dom.IsHlocNear (E := E) k w x)
    {η : ∀ x, TangentSpace 𝓘(ℝ, E) (α.u x)}
    (hη : Continuous fun x => (⟨α.u x, η x⟩ : TangentBundle 𝓘(ℝ, E) Q))
    (hO : ∀ x, (⟨α.u x, η x⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (he : ∀ x, w x = L.ex ⟨α.u x, η x⟩) :
    (punctAdm_of_regular hk hδ hδ' hwc hn hr).homologyClass =
      StableMap.homologyClass hk hδ hδ' α :=
  General.homologyClass_exp L _ _ hη hO he

end GWMemoir.General
