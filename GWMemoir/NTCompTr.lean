import GWMemoir.NTCut
import GWMemoir.NTMainIn
import GWMemoir.P1NCBOp

/-!
# The atlas of one component of a tree of spheres

HWZ, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §3.1 (p. 66) and (4.2)
(p. 102), for a domain which is a tree of round spheres (`SphTree`) and a normalized centre
`c : NTCentre T`.

Let `A` be an atlas of `T.X` along `c.fold` whose neck charts are the charts `nodeChart`, with
`s₀ ≥ 1`.  For each component `v` the atlas `ntCompAtlas` of `sphere3` along `c.u v` consists of
the discs of `A` centred on `v`, read on `S²`, and of one disc of scale `1` at each nodal point
`±e₂` of `v`; the discs of `A` centred on the other components are dropped.

* Charts on a component: `ntExtChart_symm`, `ntExtChart_apply`, `ntTcc_comp`, `ntDiscPt_comp`:
  the charts of `T.X` at a point of the component `v` are those of `S²`.
* Heights: `ntInner_chart_symm` (`⟪c, φ_c⁻¹ w⟫ = (4 − |w|²)/(|w|² + 4)`), `ntHt_eq_inner`,
  `ntHt_discPt` (on the disc of scale `1` at `±e₂`), `ntCover_top` (above the height `63/65`
  from `±e₂` a point lies in the core of that disc), `ntNeck_ht` (the necks lie above `63/65`).
* `ntIsEnd T v b`: `(v, b)` is an end of a node, `ntIsEnd_iff`; `NTCompIx A v`: the discs of `A`
  centred on `v` and the ends at `v`, `ntCompEquiv`.
* `NTNodeDiscs c`: the discs of scale `1` at the nodal points are mapped by `c.u v` into the
  charts of `S²`; **`ntNodeDiscs_std`** for `NTCentre.std`.
* **`ntCompAtlas c hA hs0 hcap v`**, **`ntCompAtlas_discsInCharts`**, `ntComp_frameGood`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Charts on a component -/

/-- The inverse chart of `NTSph k` at a point of the component `v` is that of `S²`. -/
theorem ntExtChart_symm : ∀ (k : ℕ) (v : Fin (k + 1)) (z : S2),
    ⇑(extChartAt 𝓘(ℝ, E2) (NTSph.comp k v z)).symm =
      NTSph.comp k v ∘ (extChartAt 𝓘(ℝ, E2) z).symm
  | 0, _, _ => rfl
  | k + 1, v, z => by
    induction v using Fin.cases with
    | zero => exact extChartAt_inl_symm (M' := NTSph k) z
    | succ v =>
      refine (extChartAt_inr_symm (M := S2) (M' := NTSph k) (NTSph.comp k v z)).trans ?_
      rw [ntExtChart_symm k v z]
      rfl

/-- The chart of `NTSph k` at a point of the component `v` is that of `S²`. -/
theorem ntExtChart_apply : ∀ (k : ℕ) (v : Fin (k + 1)) (z y : S2),
    extChartAt 𝓘(ℝ, E2) (NTSph.comp k v z) (NTSph.comp k v y) = extChartAt 𝓘(ℝ, E2) z y
  | 0, _, _, _ => rfl
  | k + 1, v, z, y => by
    induction v using Fin.cases with
    | zero => exact extChartAt_inl_apply (M' := NTSph k)
    | succ v => exact (extChartAt_inr_apply (M := S2)).trans (ntExtChart_apply k v z y)

/-- The tangent coordinate changes of `NTSph k` on the component `v` are those of `S²`. -/
theorem ntTcc_comp (k : ℕ) (v : Fin (k + 1)) (a b c : S2) :
    tangentCoordChange 𝓘(ℝ, E2) (NTSph.comp k v a) (NTSph.comp k v b) (NTSph.comp k v c) =
      tangentCoordChange 𝓘(ℝ, E2) a b c := by
  have e : ⇑(extChartAt 𝓘(ℝ, E2) (NTSph.comp k v b)) ∘ NTSph.comp k v =
      extChartAt 𝓘(ℝ, E2) b := funext (ntExtChart_apply k v b)
  rw [tangentCoordChange_def, tangentCoordChange_def, ntExtChart_symm, ← Function.comp_assoc, e,
    ntExtChart_apply]

/-- **The disc points of `T.X` on the component `v` are those of `S²`.** -/
theorem ntDiscPt_comp {m : ℕ} (T : SphTree m) (v : Fin (T.k + 1)) (z : S2) (ε : ℝ)
    (p : ℝ × ℝ) :
    T.X.discPt (NTSph.comp T.k v z) ε p = NTSph.comp T.k v (sphere3.discPt z ε p) := by
  change (extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z)).symm
      (extChartAt 𝓘(ℝ, E2) (NTSph.comp T.k v z) (NTSph.comp T.k v z) + _) =
    NTSph.comp T.k v ((extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z + _))
  rw [ntExtChart_symm, ntExtChart_apply]
  rfl

/-! ## 2. Heights -/

/-- `⟪c, φ_c⁻¹ w⟫ = (4 − |w|²)/(|w|² + 4)` for the chart `φ_c` of `S²` at `c`. -/
theorem ntInner_chart_symm (c : S2) (w : E2) :
    inner ℝ (c : E3) (((extChartAt 𝓘(ℝ, E2) c).symm w : S2) : E3) =
      (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) := by
  have hn : ‖chartV c w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_chartV]
  rw [p1lSinv_chartV, inner_p1lSinv (norm_eq_of_mem_sphere c) (inner_chartV_centre c w), hn]

/-- The height from `±e₂` is the inner product with `±e₂`. -/
theorem ntHt_eq_inner (b : Bool) (y : S2) :
    ntHt b y = inner ℝ ((ntSignPt b : S2) : E3) (y : E3) := by
  cases b
  · simp [ntSignPt, pt, coe_neg_sphere, EuclideanSpace.inner_single_left]
  · simp [ntSignPt, pt, EuclideanSpace.inner_single_left]

/-- The placement of scale `1` at a point of `S²`. -/
theorem ntPlace_norm (c : S2) (p : ℝ × ℝ) :
    ‖sphere3.place c 1 p‖ ^ 2 = p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 := by
  change ‖extChartAt 𝓘(ℝ, E2) c c + (1 : ℝ) • (EuclideanSpace.single (0 : Fin 2) p.1 +
    EuclideanSpace.single 1 (p.2 - 1 / 2))‖ ^ 2 = _
  rw [one_smul, gwIso_extChartAt_self, zero_add, norm_sq_single_add_single]

/-- **The height of a point of the disc of scale `1` at `±e₂`.** -/
theorem ntHt_discPt (b : Bool) (p : ℝ × ℝ) :
    ntHt b (sphere3.discPt (ntSignPt b) 1 p) =
      (4 - (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2)) / (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 + 4) := by
  have h := ntInner_chart_symm (ntSignPt b) (sphere3.place (ntSignPt b) 1 p)
  rw [ntPlace_norm] at h
  exact (ntHt_eq_inner b _).trans h

/-- The disc of scale `1` at `c` passes through `c`. -/
theorem ntDiscPt_centre (c : S2) : sphere3.discPt c 1 (0, 1 / 2) = c := by
  change (extChartAt 𝓘(ℝ, E2) c).symm (extChartAt 𝓘(ℝ, E2) c c + (1 : ℝ) •
    (EuclideanSpace.single (0 : Fin 2) (0 : ℝ) + EuclideanSpace.single 1 (1 / 2 - 1 / 2))) = c
  have e : (EuclideanSpace.single (0 : Fin 2) (0 : ℝ) + EuclideanSpace.single 1 (1 / 2 - 1 / 2) :
      E2) = 0 := by
    ext i; fin_cases i <;> simp
  rw [e, smul_zero, add_zero]
  exact (extChartAt 𝓘(ℝ, E2) c).left_inv (mem_extChartAt_source c)

/-- **Above the height `63/65` from `±e₂` a point lies in the core of the disc of scale `1` at
`±e₂`.** -/
theorem ntCover_top (b : Bool) {y : S2} (h : 63 / 65 ≤ ntHt b y) :
    ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      y = sphere3.discPt (ntSignPt b) 1 p := by
  set c : S2 := ntSignPt b
  have hy : y ∈ (extChartAt 𝓘(ℝ, E2) c).source := by
    rw [extChartAt_source]
    change y ∈ (stereographic' 2 (-c)).source
    rw [stereographic'_source]
    intro h'
    have h'' : y = -c := h'
    rw [h'', ntHt_eq_inner, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere c] at h
    norm_num at h
  set w := extChartAt 𝓘(ℝ, E2) c y
  have hyw : (extChartAt 𝓘(ℝ, E2) c).symm w = y := (extChartAt 𝓘(ℝ, E2) c).left_inv hy
  have hpl : sphere3.place c 1 (placeInv (X := sphere3) c 1 w) = w :=
    place_placeInv (X := sphere3) c one_ne_zero w
  refine ⟨placeInv (X := sphere3) c 1 w, ?_, ?_⟩
  · rw [← ntPlace_norm c, hpl]
    rw [ntHt_eq_inner, ← hyw, ntInner_chart_symm, le_div_iff₀ (by positivity)] at h
    linarith
  · change y = (extChartAt 𝓘(ℝ, E2) c).symm (sphere3.place c 1 _)
    rw [hpl, hyw]

/-- On the disc of scale `1` at `±e₂`, the height from `±e₂` is at least `43/50`. -/
theorem ntHt_discPt_ge (b : Bool) {p : ℝ × ℝ} (hp : p ∈ discD) :
    43 / 50 ≤ ntHt b (sphere3.discPt (ntSignPt b) 1 p) := by
  rw [ntHt_discPt, le_div_iff₀ (by positivity)]
  simp only [discD, mem_ofPred_eq] at hp
  nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]

section Neck

variable {m : ℕ} {T : SphTree m}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {u : T.X.S → Q}
  {A : SectionAtlas (E := E) T.X u}

/-- **The necks lie above the height `63/65`** from their nodal point, when the neck charts are
the charts `nodeChart` and `s₀ ≥ 1`. -/
theorem ntNeck_ht (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (hs0 : ∀ j, 1 ≤ A.s0 j)
    (j : Fin A.nn) {vb : Fin (T.k + 1) × Bool} (hj : A.node j = T.endPt vb) (p : ℝ × ℝ)
    (hp : A.s0 j ≤ p.1) :
    ∃ z, T.X.polar (A.hol j) p = NTSph.comp T.k vb.1 z ∧ 63 / 65 ≤ ntHt vb.2 z := by
  refine ⟨(ntSgnHol vb.2).symm (expPolar p), ?_, ?_⟩
  · rw [NodalSurface.polar_eq, hA j, hj, SphTree.nodeChart_endPt, NTSph.liftChart_symm]
    rfl
  · rw [ntHt_sgnHol_symm]
    have hn : Complex.normSq (expPolar p) = Real.exp (-4 * Real.pi * p.1) := by
      rw [Complex.normSq_eq_norm_sq, norm_expPolar_sq]
    rw [hn]
    have h1 := hs0 j
    have ht : Real.exp (-4 * Real.pi * p.1) ≤ Real.exp (-3) ^ 4 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by push_cast; nlinarith [Real.pi_gt_three])
    have h3 : (4 : ℝ) ≤ Real.exp 3 := by
      have := Real.add_one_le_exp (3 : ℝ)
      linarith
    have h3' : Real.exp (-3) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    have h4 : Real.exp (-3) ^ 4 ≤ (1 / 4) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h3' 4
    have ht0 := Real.exp_pos (-4 * Real.pi * p.1)
    rw [le_div_iff₀ (by linarith)]
    norm_num at h4
    linarith

end Neck

/-! ## 3. The ends at a component and the index of the discs -/

section Ix

variable {m : ℕ} (T : SphTree m)

/-- `(v, b)` is an end of a node: the point `±e₂` (`e₂` for `b = true`) of the component `v` is
a nodal point. -/
def ntIsEnd (v : Fin (T.k + 1)) (b : Bool) : Prop :=
  ∃ j, (v, b) = (T.par j, T.sgn j) ∨ (v, b) = (j.succ, true)

instance ntIsEnd_decidable (v : Fin (T.k + 1)) : DecidablePred (ntIsEnd T v) := fun b => by
  unfold ntIsEnd; infer_instance

variable {T}

theorem ntIsEnd_iff {v : Fin (T.k + 1)} {b : Bool} :
    ntIsEnd T v b ↔ T.endPt (v, b) ∈ T.X.nodalPts :=
  (nt_endPt_nodal_iff T (v, b)).symm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {u : T.X.S → Q}

/-- The discs of the component `v`: the discs of `A` centred on `v`, and the ends at `v`. -/
abbrev NTCompIx (A : SectionAtlas (E := E) T.X u) (v : Fin (T.k + 1)) : Type :=
  {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v} ⊕ {b : Bool // ntIsEnd T v b}

/-- The enumeration of the discs of the component `v`. -/
def ntCompEquiv (A : SectionAtlas (E := E) T.X u) (v : Fin (T.k + 1)) :
    NTCompIx A v ≃ Fin (Fintype.card (NTCompIx A v)) :=
  Fintype.equivFin _

/-- The centre on `S²` of a disc of the component `v`. -/
def ntCompCen {A : SectionAtlas (E := E) T.X u} {v : Fin (T.k + 1)} : NTCompIx A v → S2 :=
  Sum.elim (fun i => (NTSph.proj T.k (A.center i.1)).2) fun b => ntSignPt b.1

/-- The scale of a disc of the component `v`: that of `A`, or `1` at a nodal point. -/
def ntCompSc {A : SectionAtlas (E := E) T.X u} {v : Fin (T.k + 1)} : NTCompIx A v → ℝ :=
  Sum.elim (fun i => A.ε i.1) fun _ => 1

lemma ntCompSc_pos {A : SectionAtlas (E := E) T.X u} {v : Fin (T.k + 1)} (o : NTCompIx A v) :
    0 < ntCompSc o := by
  rcases o with i | b
  · exact A.ε_pos i.1
  · exact one_pos

/-- A centre of `A` on the component `v` is the point `ntCompCen` of `v`. -/
lemma ntCompCen_inl {A : SectionAtlas (E := E) T.X u} {v : Fin (T.k + 1)}
    (i : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v}) :
    A.center i.1 = NTSph.comp T.k v (ntCompCen (A := A) (Sum.inl i)) := by
  conv_lhs => rw [← NTSph.comp_proj T.k (A.center i.1)]
  rw [i.2]
  rfl

/-- The disc of `A` centred on `v` is the disc of `S²`, on the component `v`. -/
lemma ntDiscPt_inl {A : SectionAtlas (E := E) T.X u} {v : Fin (T.k + 1)}
    (i : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v}) (p : ℝ × ℝ) :
    T.X.discPt (A.center i.1) (A.ε i.1) p =
      NTSph.comp T.k v (sphere3.discPt (ntCompCen (A := A) (Sum.inl i))
        (ntCompSc (A := A) (Sum.inl i)) p) := by
  rw [ntCompCen_inl i, ntDiscPt_comp]
  rfl

end Ix

/-! ## 4. The atlas of a component -/

section Atlas

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- **The discs of scale `1` at the nodal points are mapped into the charts**: on each component
`v`, `c.u v` maps the disc of scale `1` at a nodal point `±e₂` into the chart of `S²` at the
image of the nodal point. -/
def NTNodeDiscs : Prop :=
  ∀ v b, ntIsEnd T v b → ∀ p ∈ KP, c.u v (sphere3.discPt (ntSignPt b) 1 p) ∈
    (extChartAt 𝓘(ℝ, E2) (c.u v (ntSignPt b))).source

/-- **The identity on the main components satisfies `NTNodeDiscs`.** -/
theorem ntNodeDiscs_std (main : Finset (Fin (T.k + 1)))
    (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) : NTNodeDiscs (NTCentre.std T main h) :=
  fun v b _ p _ => by
    by_cases hv : v ∈ main
    · rw [NTCentre.std_u_main hv]
      exact discPt_mem_source sphere3_chartsOnto _ _ p
    · rw [(NTCentre.std T main h).u_ghost hv]
      exact mem_extChartAt_source _

variable {c} {A : SectionAtlas (E := E2) T.X c.fold}
  (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (hs0 : ∀ j, 1 ≤ A.s0 j) (hcap : NTNodeDiscs c)
  (v : Fin (T.k + 1))

/-- The point of `S²` of a nodal point of `T.X` on the component `v` is an end at `v`. -/
lemma ntIsEnd_of_nodal {y : S2} (hy : NTSph.comp T.k v y ∈ T.X.nodalPts) :
    ∃ b, ntIsEnd T v b ∧ y = ntSignPt b := by
  obtain ⟨vb, hvb⟩ := T.exists_endPt_of_nodal hy
  obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 hvb
  refine ⟨vb.2, ntIsEnd_iff.2 ?_, h2⟩
  have e : (v, vb.2) = vb := Prod.ext h1 rfl
  rw [e, ← hvb]
  exact hy

include hA hs0 in
/-- The covering of a component by its discs. -/
lemma ntComp_cover (y : S2) : ∃ o : NTCompIx A v, ∃ p : ℝ × ℝ,
    p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧ y = sphere3.discPt (ntCompCen o) (ntCompSc o) p := by
  have hnode : ∀ j, ∃ vb, A.node j = T.endPt vb ∧ T.endPt vb ∈ T.X.nodalPts := fun j => by
    obtain ⟨q, hq, hj⟩ := A.node_nodal j
    obtain ⟨vb, hvb⟩ := T.exists_endPt_of_nodal ⟨q, hq, hj⟩
    exact ⟨vb, hvb, hvb ▸ ⟨q, hq, hj⟩⟩
  rcases A.cover (NTSph.comp T.k v y) with ⟨i, p, hp, hy⟩ | ⟨j, hj | ⟨p, hp, hy⟩⟩
  · have e := ntDiscPt_comp T (NTSph.proj T.k (A.center i)).1 (NTSph.proj T.k (A.center i)).2
      (A.ε i) p
    rw [NTSph.comp_proj] at e
    rw [e] at hy
    obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 hy
    exact ⟨Sum.inl ⟨i, h1.symm⟩, p, hp, h2⟩
  · obtain ⟨b, hb, rfl⟩ := ntIsEnd_of_nodal v (y := y) (by
      rw [hj]
      obtain ⟨q, hq, hj'⟩ := A.node_nodal j
      exact ⟨q, hq, hj'⟩)
    exact ⟨Sum.inr ⟨b, hb⟩, (0, 1 / 2), by norm_num, (ntDiscPt_centre _).symm⟩
  · obtain ⟨vb, hvb, hn⟩ := hnode j
    obtain ⟨z, hz, hh⟩ := ntNeck_ht hA hs0 j hvb p (by linarith)
    rw [hz] at hy
    obtain ⟨h1, rfl⟩ := NTSph.comp_inj.1 hy
    obtain ⟨p', hp', hy'⟩ := ntCover_top vb.2 hh
    have hb : ntIsEnd T v vb.2 := by
      rw [ntIsEnd_iff]
      have e : (v, vb.2) = vb := Prod.ext h1 rfl
      rw [e]
      exact hn
    exact ⟨Sum.inr ⟨vb.2, hb⟩, p', hp', hy'⟩

/-- **The atlas of the component `v`** along `c.u v`: the discs of `A` centred on `v`, and a disc
of scale `1` at each nodal point of `v`. -/
def ntCompAtlas : SectionAtlas (E := E2) sphere3 (c.u v) where
  nd := Fintype.card (NTCompIx A v)
  center n := ntCompCen ((ntCompEquiv A v).symm n)
  ε n := ntCompSc ((ntCompEquiv A v).symm n)
  ε_pos n := ntCompSc_pos _
  disc_chart n p hp := ⟨mem_target sphere3_chartsOnto _ _, by
    rcases ho : (ntCompEquiv A v).symm n with i | b
    · have h := (A.disc_chart i.1 p hp).2
      rw [ntDiscPt_inl i, ntCompCen_inl i] at h
      exact (congrArg₂ (fun a b : S2 => a ∈ (extChartAt 𝓘(ℝ, E2) b).source)
        (c.fold_comp_apply v _) (c.fold_comp_apply v _)).mp h
    · exact hcap v b.1 b.2 p (discD_sub_KP hp)⟩
  disc_avoid _ _ _ q hq := absurd hq (notMem_empty q)
  nn := 0
  node := Fin.elim0
  hol := Fin.elim0
  s0 := Fin.elim0
  isHol j := j.elim0
  neck_chart j := j.elim0
  node_nodal j := j.elim0
  nodal_node q hq := absurd hq (notMem_empty q)
  cover y := Or.inl (by
    obtain ⟨o, p, hp, hy⟩ := ntComp_cover hA hs0 v y
    refine ⟨ntCompEquiv A v o, p, hp, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hy)

local notation "CA" => ntCompAtlas hA hs0 hcap v

lemma ntCompAtlas_nd : (CA).nd = Fintype.card (NTCompIx A v) := rfl

lemma ntCompAtlas_center (n : Fin (CA).nd) :
    (CA).center n = ntCompCen ((ntCompEquiv A v).symm n) := rfl

lemma ntCompAtlas_ε (n : Fin (CA).nd) : (CA).ε n = ntCompSc ((ntCompEquiv A v).symm n) := rfl

/-- **The discs of the atlas of a component lie in the charts**, when those of `A` do. -/
theorem ntCompAtlas_discsInCharts (hD : DiscsInCharts A) : DiscsInCharts (CA) := by
  intro n p hp
  change c.u v (sphere3.discPt (ntCompCen ((ntCompEquiv A v).symm n))
    (ntCompSc ((ntCompEquiv A v).symm n)) p) ∈
      (extChartAt 𝓘(ℝ, E2) (c.u v (ntCompCen ((ntCompEquiv A v).symm n)))).source
  rcases (ntCompEquiv A v).symm n with i | b
  · have h := hD i.1 p hp
    rw [ntDiscPt_inl i, ntCompCen_inl i] at h
    exact (congrArg₂ (fun a b : S2 => a ∈ (extChartAt 𝓘(ℝ, E2) b).source)
      (c.fold_comp_apply v _) (c.fold_comp_apply v _)).mp h
  · exact hcap v b.1 b.2 p hp

/-- The frame condition for the atlas of a component. -/
theorem ntComp_frameGood : S2Q.QFrameGood jStd (c.u v) (CA) := nt_frameGood _ _

end Atlas

end GWMemoir
