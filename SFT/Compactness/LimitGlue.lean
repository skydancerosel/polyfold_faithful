import SFT.Compactness.GluedPubForms
import SFT.Compactness.LimitBuilding
import SFT.Compactness.LimitHolomorphic

/-!
# The limit building from the forms and the floors

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.3 and 10.2.4.  Given are holomorphic buildings on glued surfaces with limit data, the forms at the nodal points and the marked points, and the floors.  Then the limit surface with the maps `a₀ + e`, `u₀` is a stable holomorphic building,
and the sequence converges to it.  Here `e x` is the limit of `σ_n(x) - s_n(j)` on the floor `j`, where `s_n(j)` is the shift of one chosen component of this floor.  The proofs are ours.

* `MarkedFormsStd.kind_iff`: the kinds of the marked points in the limit are those of the sequence.
* `IsFloored.exists_shift`: the shifts `s` of the floors and the function `e`.
* `limitFloors`: the data of the limit, `FloorData`.
* `isLimit_limitFloors`, `isLimitCyl_of_isVertCyl`, `isMadeFrom_limitFloors`: its properties.
* `RateAbove`, `rateAbove_of_lt`: rates above admissible weights.
* **`exists_limitBuilding`**: the limit building, its stability, and the conditions `PlumbConv` of the convergence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {N M : ℕ} {Φ : Q → RN N}
  {Y : ℕ → NodalSurface M} [∀ i, MeasurableSpace (Y i).S] [∀ i, BorelSpace (Y i).S] {D : GluedSeq Y} {Bn : ∀ i, BuildingData H (NodedSurface.ofNodal (Y i))} {ν : ∀ i, Measure (Y i).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
  {rate : EndKind H → ℝ} {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q} {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κm : Fin M → EndKind H} {cm mm : Fin M → ℝ} {qm : Fin M → Q} {top : ℕ} {lev : D.X.S → ℕ} {g : ℕ → ℕ}
  {kind : Fin M → Option Bool}

/-! ## 1. The kinds of the marked points, and the shifts of the floors -/

/-- **The kinds of the marked points in the limit are those of the sequence.** -/
theorem MarkedFormsStd.kind_iff (hM : MarkedFormsStd D Bn Φ σ a₀ u₀ rate χ κm cm mm qm) (hneg : ∀ i, (Bn i).neg = {x | ∃ m, kind m = some false ∧ (Y i).marked m = x})
    (hpos : ∀ i, (Bn i).pos = {x | ∃ m, kind m = some true ∧ (Y i).marked m = x}) (m : Fin M) (b : Bool) : kind m = some b ↔ ∃ P, κm m = some (P, b) := by
  have h1 : ∀ i b, kind m = some b → if b then (Y i).marked m ∈ (Bn i).pos else (Y i).marked m ∈ (Bn i).neg := fun i b hb => by
    cases b
    · exact (hneg i).symm.subset ⟨m, hb, rfl⟩
    · exact (hpos i).symm.subset ⟨m, hb, rfl⟩
  have h2 : ∀ P b, κm m = some (P, b) → kind m = some b := fun P b hb => by
    obtain ⟨i, -, hi⟩ := (hM.punct m P b hb).exists
    cases b
    · obtain ⟨m', h3, h4⟩ := (hneg i).subset hi; rwa [← (Y i).marked.injective h4]
    · obtain ⟨m', h3, h4⟩ := (hpos i).subset hi; rwa [← (Y i).marked.injective h4]
  refine ⟨fun hb => ?_, fun ⟨P, hP⟩ => h2 P b hP⟩
  rcases h3 : κm m with _ | ⟨P, b'⟩
  · obtain ⟨i, hi⟩ := (hM.smooth m h3).exists
    refine absurd ?_ hi
    have h4 := h1 i b hb
    cases b
    · exact Or.inr (Or.inl h4)
    · exact Or.inl (Or.inl h4)
  · have h4 := h2 P b' h3
    rw [hb] at h4; cases h4
    exact ⟨P, rfl⟩

open Classical in
/-- **The shifts of the floors**: `s j n` is the shift of one component of the floor `j`, and `e x` is the limit of the differences. -/
theorem IsFloored.exists_shift (hF : IsFloored D Bn σ a₀ u₀ κ κm top lev g) (hσ : ∀ i, IsLocallyConstant (σ i)) :
    ∃ (s : ℕ → ℕ → ℝ) (e : D.X.S → ℝ), IsLocallyConstant e ∧ ∀ x, Tendsto (fun i => σ i x - s (lev x) i) atTop (𝓝 (e x)) := by
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  let s : ℕ → ℕ → ℝ := fun j i => if h : ∃ x, lev x = j then σ i h.choose else 0
  have h1 : ∀ x, ∃ c, Tendsto (fun i => σ i x - s (lev x) i) atTop (𝓝 c) := fun x => by
    have h : ∃ y, lev y = lev x := ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := hF.conv h.choose x h.choose_spec
    refine ⟨c, hc.congr fun i => ?_⟩
    simp only [s, dif_pos h]
  choose e he using h1
  refine ⟨s, e, (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, he⟩
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
  refine tendsto_nhds_unique (he y) ((he x).congr fun i => ?_)
  rw [(hσ i).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent, hF.const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent]

/-! ## 2. The data of the limit -/

open Classical in
/-- **The data of the limit**: the maps `(a, u)`, the floors, the orbits of the forms, and the matching with the numbers `e^{-2πi ϑ₀}`. -/
def limitFloors (D : GluedSeq Y) (kind : Fin M → Option Bool) (κ : nodalPts D.X → EndKind H) (κm : Fin M → EndKind H) (ϑ₀ : nodalPts D.X → ℝ) (top : ℕ) (lev : D.X.S → ℕ) (a : D.X.S → ℝ) (u : D.X.S → Q) : FloorData H (NodedSurface.ofNodal D.X) M where
  pt := D.X.marked
  kind := kind
  top := top
  floor := lev
  a := a
  u := u
  orbit x := if h : x ∈ nodalPts D.X then (κ ⟨x, h⟩).map Prod.fst else if h : x ∈ range D.X.marked then (κm h.choose).map Prod.fst else none
  χ := chartAtNode D.𝒟
  r := matchAt fun y => Circle.exp (-(2 * Real.pi) * ϑ₀ y)

section Data

variable {a : D.X.S → ℝ} {u : D.X.S → Q}

theorem limitFloors_orbit_node (y : nodalPts D.X) : (limitFloors D kind κ κm ϑ₀ top lev a u).orbit y.1 = (κ y).map Prod.fst := dif_pos y.2

theorem limitFloors_orbit_marked (m : Fin M) : (limitFloors D kind κ κm ϑ₀ top lev a u).orbit (D.X.marked m) = (κm m).map Prod.fst := by
  have h : D.X.marked m ∈ range D.X.marked := ⟨m, rfl⟩
  exact (dif_neg (GWMemoir.General.marked_not_mem_nodalPts m)).trans ((dif_pos h).trans (congrArg (fun j => (κm j).map Prod.fst) (D.X.marked.injective h.choose_spec)))

/-- The special points of the limit building. -/
theorem limitFloors_special : (limitFloors D kind κ κm ϑ₀ top lev a u).building.special = D.X.special := by
  ext x
  constructor
  · rintro (((⟨m, -, h⟩ | ⟨m, -, h⟩) | ⟨m, -, h⟩) | h)
    exacts [Or.inl ⟨m, h⟩, Or.inl ⟨m, h⟩, Or.inl ⟨m, h⟩, Or.inr h]
  · rintro (⟨m, rfl⟩ | h)
    · rcases hk : kind m with _ | _ | _
      exacts [Or.inl (Or.inl (Or.inr ⟨m, hk, rfl⟩)), Or.inl (Or.inl (Or.inl ⟨m, hk, rfl⟩)), Or.inl (Or.inr ⟨m, hk, rfl⟩)]
    · exact Or.inr h

/-- The form of the end at a special point, for the maps `a₀ + e`, `u₀` near the point. -/
theorem decaysOn_of_lim {x : D.X.S} {φ : OpenPartialHomeomorph D.X.S ℂ} (hφ : (NodedSurface.ofNodal D.X).IsHolChart φ x) {P : orbits H} {b : Bool} {S C μ c m e : ℝ} {q : Q} (h : ∀ᶠ y in 𝓝[≠] x, a y = a₀ y + e ∧ u y = u₀ y)
    (hl : DecaysOn S C μ False 0 fun p => neckRead Φ a₀ u₀ φ.symm p - neckModel Φ (some (P, b)) c m q p) :
    ∃ S', DecaysOn S' C μ False 0 fun p => ((a ((NodedSurface.ofNodal D.X).polar φ p), Φ (u ((NodedSurface.ofNodal D.X).polar φ p))) : Tgt N) - stdEnd (loopR (Φ ∘ (rep P.1).1)) (sgn b * P.1.T) (sgnK b P.1.k) (c + e) m p := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem h
  refine ⟨max S s, (hl.mono_const (le_max_left S s) le_rfl).congr' fun p hp _ => ?_⟩
  obtain ⟨-, h1, h2⟩ := hs p ((le_max_right S s).trans hp.le)
  rw [h1, h2]
  refine Prod.ext ?_ rfl
  change a₀ (φ.symm (expPolar p)) + e - (sgn b * P.1.T * p.1 + (c + e)) = a₀ (φ.symm (expPolar p)) - (sgn b * P.1.T * p.1 + c)
  ring

end Data

/-! ## 3. The properties of the limit -/

/-- **The weights below the rates.** -/
def RateAbove (J : H.CompatibleJ) (rate : EndKind H → ℝ) : Prop := 0 < rate none ∧ ∀ P : orbits H, ∃ d, IsAdmissibleWeight J P.1 d ∧ d < 2 * Real.pi ∧ ∀ b, d < rate (some (P, b))

theorem RateAbove.pos (h : RateAbove J rate) : ∀ κ, 0 < rate κ
  | none => h.1
  | some (P, b) => by obtain ⟨d, h1, -, h2⟩ := h.2 P; exact h1.1.trans (h2 b)

/-- The rates of a good choice of constants are above the weights. -/
theorem rateAbove_of_lt (δ : WeightSelector J) {μ : orbits H → Bool → ℝ} {μ₀ : ℝ} (h0 : 0 < μ₀) (h : ∀ P b, δ.δ (some P) < μ P b) : RateAbove J (EndKind.rate μ μ₀) := ⟨h0, fun P => ⟨δ.δ (some P), δ.admissible P, δ.lt _, h P⟩⟩

/-- **The limit has the properties of `FloorData.IsLimit`.**  The maps `(a, u)` are holomorphic at the points which are not punctures, and equal to `(a₀ + e, u₀)` off the points of kind `none`; at these points the values are the constants of the forms. -/
theorem isLimit_limitFloors (hn : 2 ≤ n) (hΦ : IsProperEmbedding E Φ) (hr : RateAbove J rate) (hN : NodeForms D Bn Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hM : MarkedFormsStd D Bn Φ σ a₀ u₀ rate χ κm cm mm qm) (hχ : MarkedDiscs D χ)
    (hF : IsFloored D Bn σ a₀ u₀ κ κm top lev g) (hk : ∀ m b, kind m = some b ↔ ∃ P, κm m = some (P, b)) {a : D.X.S → ℝ} {u : D.X.S → Q} {e : D.X.S → ℝ} (he : IsLocallyConstant e)
    (h0 : ∀ x ∉ D.X.special, a x = a₀ x + e x ∧ u x = u₀ x) (hh : ∀ x ∉ D.X.special, CylHol J.Jtilde D.X.j a u x)
    (hnode : ∀ y, κ y = none → a y.1 = c₀ y + e y.1 ∧ u y.1 = q₀ y ∧ CylHol J.Jtilde D.X.j a u y.1) (hmark : ∀ m, κm m = none → CylHol J.Jtilde D.X.j a u (D.X.marked m))
    (hec : ∀ y, κ y = none → c₀ (partner y) + e (partner y).1 = c₀ y + e y.1) : (limitFloors D kind κ κm ϑ₀ top lev a u).IsLimit J := by
  have hev : ∀ x : D.X.S, ∀ᶠ y in 𝓝[≠] x, y ∉ D.X.special := fun x => eventually_notMem_finite (finite_special D.X) x
  have hev1 : ∀ x : D.X.S, ∀ᶠ y in 𝓝[≠] x, a y = a₀ y + e x ∧ u y = u₀ y := fun x => by
    filter_upwards [hev x, nhdsWithin_le_nhds (he.eventually_eq x)] with y hy hy'
    rw [← hy']; exact h0 y hy
  have hev2 : ∀ x : D.X.S, ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde D.X.j a u y := fun x => (hev x).mono hh
  have hχ' : ∀ m, (NodedSurface.ofNodal D.X).IsHolChart (χ m) (D.X.marked m) := (hM.markedLim hΦ hr.pos hχ).hol
  -- the ends at the marked points
  have hend : ∀ m P b, κm m = some (P, b) → PubEnd (NodedSurface.ofNodal D.X) H b P.1 a u (D.X.marked m) := fun m P b hP => by
    obtain ⟨S, C, c, m', q, hf⟩ := hM.form m
    have h1 := hf.lim
    rw [hP] at h1
    obtain ⟨S', h2⟩ := decaysOn_of_lim (hχ' m) (hev1 _) h1
    obtain ⟨d, hd, hd2, hd3⟩ := hr.2 P
    exact pubEnd_of_decaysOn hn P.2 (rep_mem P.1) hΦ (hev2 _) (hχ' m) hd hd2 (hd3 b) h2
  -- a pair between two floors
  have hif : ∀ y P, κ y = some (P, true) → (limitFloors D kind κ κm ϑ₀ top lev a u).IsIfaceAt y.1 (partner y).1 := fun y P hP => by
    have hP' : κ (partner y) = some (P, false) := by rw [hN.kind, hP]; rfl
    obtain ⟨S, C, c, m, q, hf⟩ := hN.form y
    obtain ⟨S', C', c', m', q', hf'⟩ := hN.form (partner y)
    have h1 := hf.lim
    have h1' := hf'.lim
    rw [hP] at h1; rw [hP'] at h1'
    obtain ⟨T, h2⟩ := decaysOn_of_lim (D.𝒟.isHolChart y) (hev1 _) h1
    obtain ⟨T', h2'⟩ := decaysOn_of_lim (D.𝒟.isHolChart (partner y)) (hev1 _) h1'
    obtain ⟨d, hd, hd2, hd3⟩ := hr.2 P
    have e1 : (limitFloors D kind κ κm ϑ₀ top lev a u).χ y.1 = D.𝒟.chart y := chartAtNode_eq D.𝒟 y
    have e2 : (limitFloors D kind κ κm ϑ₀ top lev a u).χ (partner y).1 = D.𝒟.chart (partner y) := chartAtNode_eq D.𝒟 (partner y)
    refine FloorData.isIfaceAt_of_decaysOn hn hΦ (hF.iface y P hP) (P := P) ((limitFloors_orbit_node y).trans (by rw [hP]; rfl)) ((limitFloors_orbit_node (partner y)).trans (by rw [hP']; rfl)) (hev2 _) (hev2 _)
      (chartAtNode_hol D.𝒟 _ y.2) (chartAtNode_hol D.𝒟 _ (partner y).2) (rep_mem P.1) hd hd2 (hd3 true) (hd3 false) (by rw [e1]; exact h2) (by rw [e2]; exact h2') (m := m₀ y) (m' := m₀ (partner y)) (ϑ := ϑ₀ y) ?_ (matchAt_eq (fun y => Circle.exp (-(2 * Real.pi) * ϑ₀ y)) y)
    rw [hN.angle y, hP]; rfl
  refine
  { pt_notMem := fun m => GWMemoir.General.marked_not_mem_nodalPts m
    floor_const := hF.const
    floor_le := hF.le
    hol := fun x hx hx' => hh x fun h => h.elim hx' hx
    chart := fun x hx => chartAtNode_hol D.𝒟 x hx
    node := fun x y hxy => ?_
    marked := fun m hm => hmark m ?_
    pos := fun m hm => ?_
    neg := fun m hm => ?_ }
  · obtain ⟨y, rfl, rfl⟩ := exists_pair hxy
    rcases h1 : κ y with _ | ⟨P, b⟩
    · have h2 : κ (partner y) = none := by rw [hN.kind, h1]; rfl
      obtain ⟨a1, a2, a3⟩ := hnode y h1
      obtain ⟨b1, b2, b3⟩ := hnode _ h2
      exact Or.inl ⟨(hF.node y h1).symm, a3, b3, a1.trans ((hec y h1).symm.trans b1.symm), a2.trans ((hN.point y).symm.trans b2.symm)⟩
    · cases b
      · have h2 := hif (partner y) P (by rw [hN.kind, h1]; rfl)
        rw [partner_partner] at h2
        exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (hif y P h1))
  · rcases h1 : κm m with _ | ⟨P, b⟩
    · rfl
    · have h2 := (hk m b).2 ⟨P, h1⟩
      have hm : kind m = none := hm
      rw [hm] at h2; cases h2
  · obtain ⟨P, hP⟩ := (hk m true).1 hm
    exact ⟨hF.pos m P hP, P, (limitFloors_orbit_marked m).trans (by rw [hP]; rfl), hend m P true hP⟩
  · obtain ⟨P, hP⟩ := (hk m false).1 hm
    exact ⟨hF.neg m P hP, P, (limitFloors_orbit_marked m).trans (by rw [hP]; rfl), hend m P false hP⟩

/-- **A trivial cylinder of the limit building is one for the maps `a₀`, `u₀`**, since these differ from `a`, `u` by a constant off the special points. -/
theorem isLimitCyl_of_isVertCyl {a : D.X.S → ℝ} {u : D.X.S → Q} {e : D.X.S → ℝ} (he : IsLocallyConstant e) (h0 : ∀ x ∉ D.X.special, a x = a₀ x + e x ∧ u x = u₀ x) {x : D.X.S} (h : (limitFloors D kind κ κm ϑ₀ top lev a u).building.IsVertCyl x) :
    IsLimitCyl H D.X a₀ u₀ x := by
  obtain ⟨h1, z, -, z', -, h2, φ, φ', hc, P, -, γ, hγ, c, h3⟩ := h
  rw [limitFloors_special] at h2
  have hz : z ∈ connectedComponent x := (h2.symm.subset (Or.inl rfl)).2
  refine ⟨h1, z, z', by rw [union_comm]; exact h2, φ, φ', hc, P, γ, hγ, c - e x, fun r => ?_⟩
  have h4 : expPolar r ∈ φ.target := by rw [hc.target]; exact mem_univ _
  have h5 : φ.symm (expPolar r) ∈ connectedComponent z \ {z'} := hc.source ▸ φ.map_target h4
  have h6 : (NodedSurface.ofNodal D.X).polar φ r ∈ connectedComponent x := (connectedComponent_eq hz).symm.subset h5.1
  have h7 : (NodedSurface.ofNodal D.X).polar φ r ∉ D.X.special := fun h => by
    rcases h2.subset ⟨h, h6⟩ with h8 | h8
    · refine expPolar_ne_zero r ?_
      rw [← φ.right_inv h4, show φ.symm (expPolar r) = z from h8]; exact hc.pos.2.1
    · exact h5.2 h8
  obtain ⟨h8, h9⟩ := h0 _ h7
  obtain ⟨h10, h11⟩ := h3 r
  have h12 : e ((NodedSurface.ofNodal D.X).polar φ r) = e x := he.apply_eq_of_isPreconnected isPreconnected_connectedComponent h6 mem_connectedComponent
  refine ⟨?_, h9.symm.trans h11⟩
  have h13 := h8.symm.trans h10
  rw [h12] at h13
  linarith

/-- **The limit building is made from the limit data**, `IsMadeFrom`. -/
theorem isMadeFrom_limitFloors (hBmark : ∀ i, (Bn i).mark = {x | ∃ m, kind m = none ∧ (Y i).marked m = x}) (hk : ∀ m b, kind m = some b ↔ ∃ P, κm m = some (P, b)) {a : D.X.S → ℝ} {u : D.X.S → Q} {e : D.X.S → ℝ} {s : ℕ → ℕ → ℝ}
    (h0 : ∀ x ∉ D.X.special, a x = a₀ x + e x ∧ u x = u₀ x) (hL : (limitFloors D kind κ κm ϑ₀ top lev a u).IsLimit J) (hs : ∀ x, Tendsto (fun i => σ i x - s (lev x) i) atTop (𝓝 (e x))) :
    IsMadeFrom D Bn σ a₀ u₀ ϑ₀ κm top lev (limitFloors D kind κ κm ϑ₀ top lev a u).building (fun y => Circle.exp (-(2 * Real.pi) * ϑ₀ y)) s e where
  neg := Set.ext fun x => exists_congr fun m => (and_congr_left fun _ => hk m false).trans exists_and_right.symm
  pos := Set.ext fun x => exists_congr fun m => (and_congr_left fun _ => hk m true).trans exists_and_right.symm
  mark_sub := by rintro _ ⟨m, -, h⟩; exact ⟨m, h⟩
  mark := Eventually.of_forall fun i => by
    rw [hBmark]
    ext y
    constructor
    · rintro ⟨m, h1, rfl⟩; exact ⟨_, ⟨m, h1, rfl⟩, toY_marked D i m⟩
    · rintro ⟨_, ⟨m, h1, rfl⟩, rfl⟩; exact ⟨m, h1, (toY_marked D i m).symm⟩
  top := rfl
  floor := rfl
  map x hx hx' := (h0 x fun h => h.elim hx' hx).symm
  cont x _ hx := ⟨(hL.isCurveBuilding.smooth_u x hx).continuousAt, (hL.isCurveBuilding.smooth_a x hx).continuousAt⟩
  num y := by
    rw [Circle.coe_exp, expPolar]; congr 1; push_cast; ring
  angle y hy := by
    have h1 := FloorData.angleNum hy
    have e1 : (limitFloors D kind κ κm ϑ₀ top lev a u).χ y.1 = D.𝒟.chart y := chartAtNode_eq D.𝒟 y
    have e2 : (limitFloors D kind κ κm ϑ₀ top lev a u).χ (partner y).1 = D.𝒟.chart (partner y) := chartAtNode_eq D.𝒟 (partner y)
    have e3 : (limitFloors D kind κ κm ϑ₀ top lev a u).r y.1 (partner y).1 = Circle.exp (-(2 * Real.pi) * ϑ₀ y) := matchAt_eq (fun y => Circle.exp (-(2 * Real.pi) * ϑ₀ y)) y
    rwa [e1, e2, e3] at h1
  shift := hs

/-! ## 4. The limit building -/

/-- **The limit building**, [BEHWZ], 10.2.3 and 10.2.4.  Let `B_n` be holomorphic buildings on glued surfaces `Y_n`, whose free punctures and marked points are the marked points of `Y_n` with the kinds `kind`.  Given are limit data, the forms at the nodal points and at the marked points, with rates above admissible weights, and the floors `lev`; and each unstable
component on which `u₀` is constant has an end.  Then there are maps `a`, `u` such that the limit surface with the floors `lev` is a holomorphic building, each floor has a component which is not a trivial cylinder, the constant components are stable, and the conditions `PlumbConv` for the convergence hold.  Here `2 ≤ n` is used, as in the asymptotics at the punctures. -/
theorem exists_limitBuilding (hn : 2 ≤ n) (hΦ : IsProperEmbedding E Φ) (hr : RateAbove J rate) (hBn : ∀ i, (Bn i).IsCurveBuilding J) (hneg : ∀ i, (Bn i).neg = {x | ∃ m, kind m = some false ∧ (Y i).marked m = x})
    (hBmark : ∀ i, (Bn i).mark = {x | ∃ m, kind m = none ∧ (Y i).marked m = x}) (hpos : ∀ i, (Bn i).pos = {x | ∃ m, kind m = some true ∧ (Y i).marked m = x}) (hD : LimitData (E := E) D (fun i => (Bn i).a) (fun i => (Bn i).u) ν σ a₀ u₀)
    (hN : NodeForms D Bn Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hM : MarkedFormsStd D Bn Φ σ a₀ u₀ rate χ κm cm mm qm) (hχ : MarkedDiscs D χ) (hF : IsFloored D Bn σ a₀ u₀ κ κm top lev g) (hU : UnstableHasEnd D.X u₀ κ κm) :
    ∃ (a : D.X.S → ℝ) (u : D.X.S → Q), (limitFloors D kind κ κm ϑ₀ top lev a u).IsLimit J ∧ (∀ i ≤ top, ∃ x, lev x = i ∧ ¬ (limitFloors D kind κ κm ϑ₀ top lev a u).building.IsVertCyl x) ∧
      (∀ x, (limitFloors D kind κ κm ϑ₀ top lev a u).building.IsConstOn x → ¬ (limitFloors D kind κ κm ϑ₀ top lev a u).building.IsUnstable x) ∧
      ∃ ρ s, PlumbConv D (limitFloors D kind κ κm ϑ₀ top lev a u).building Bn (fun y => Circle.exp (-(2 * Real.pi) * ϑ₀ y)) ρ g s := by
  have hk := hM.kind_iff hneg hpos
  obtain ⟨s, e, he, hs⟩ := hF.exists_shift hD.shift
  -- the maps are holomorphic off the special points
  have hfree : ∀ i, ∀ x ∈ (Bn i).punct, x ∈ (Y i).special := by
    rintro i x ((h | ⟨y, h⟩) | (h | ⟨y, h⟩))
    · rw [hpos] at h; obtain ⟨m, -, h⟩ := h; exact Or.inl ⟨m, h⟩
    · exact Or.inr ⟨_, h.1, Sym2.mem_mk_left _ _⟩
    · rw [hneg] at h; obtain ⟨m, -, h⟩ := h; exact Or.inl ⟨m, h⟩
    · exact Or.inr ⟨_, h.1, Sym2.mem_mk_right _ _⟩
  have hh₀ : ∀ p ∉ D.X.special, CylHol J.Jtilde D.X.j a₀ u₀ p := fun p hp =>
    hD.cylHol_of_special (Eventually.of_forall fun i q hq => (hBn i).cylHol fun h => hq (hfree i q h)) hp
  obtain ⟨a₁, u₁, v0, v1, v2⟩ := exists_values hΦ hN hM hχ hr.1 hh₀
  have v0' : ∀ p ∉ D.X.special, a₁ p = a₀ p ∧ u₁ p = u₀ p := fun p hp => v0 p (by
    rintro (⟨y, -, rfl⟩ | ⟨m, -, rfl⟩)
    exacts [hp (Or.inr y.2), hp (Or.inl ⟨m, rfl⟩)])
  have hadd : ∀ x, CylHol J.Jtilde D.X.j a₁ u₁ x → CylHol J.Jtilde D.X.j (fun y => a₁ y + e y) u₁ x := fun x h => by
    refine (h.sub_const (-e x)).congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [he.eventually_eq x] with y hy
    rw [hy]; ring
  have h0 : ∀ x ∉ D.X.special, a₁ x + e x = a₀ x + e x ∧ u₁ x = u₀ x := fun x hx => ⟨by rw [(v0' x hx).1], (v0' x hx).2⟩
  have hh : ∀ x ∉ D.X.special, CylHol J.Jtilde D.X.j (fun y => a₁ y + e y) u₁ x := fun x hx => hadd x (by
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ D.X.special := (finite_special D.X).isClosed.isOpen_compl.mem_nhds hx
    exact (hh₀ x hx).congr (h1.mono fun y hy => (v0' y hy).1) (h1.mono fun y hy => (v0' y hy).2))
  -- the values on the two sides of a node are equal
  have hec : ∀ y, κ y = none → c₀ (partner y) + e (partner y).1 = c₀ y + e y.1 := fun y hy => by
    have h1 := hN.shift y (Or.inr hy)
    rw [hy] at h1
    have h2 := (hs (partner y).1).sub (hs y.1)
    rw [hF.node y hy] at h2
    have h3 := tendsto_nhds_unique h2 (h1.congr fun i => by simp only [EndKind.slope]; ring)
    linarith
  have hL := isLimit_limitFloors (kind := kind) hn hΦ hr hN hM hχ hF hk he h0 hh (fun y hy => ⟨by rw [(v1 y hy).1], (v1 y hy).2.1, hadd _ (v1 y hy).2.2⟩) (fun m hm => hadd _ (v2 m hm).2.2) hec
  refine ⟨_, _, hL, fun i hi => ?_, fun x hx hx' => ?_, ?_⟩
  · obtain ⟨x, h1, h2⟩ := hF.stable i hi
    exact ⟨x, h1, fun h => h2 (isLimitCyl_of_isVertCyl he h0 h)⟩
  · -- an unstable component has an end, so the map is not constant on it
    have h1 : D.X.IsUnstableComponent x := by
      unfold BuildingData.IsUnstable at hx'
      rw [limitFloors_special] at hx'
      exact hx'
    rcases hU x h1 ⟨_, fun p hp hp' => (h0 p hp').2.symm.trans (hx p hp).2.2⟩ with ⟨y, hy, h2⟩ | ⟨m, hm, h2⟩
    · obtain ⟨⟨P, b⟩, hP⟩ := Option.ne_none_iff_exists'.1 h2
      refine (hx _ hy).1 (FloorData.mem_punct _ |>.2 (Or.inr (Or.inr ⟨(partner y).1, ?_⟩)))
      cases b
      · refine Or.inr ⟨mem_nodes_iff.2 (partner_partner y).symm, ?_⟩
        have h3 := hF.iface (partner y) P (by rw [hN.kind, hP]; rfl)
        rwa [partner_partner] at h3
      · exact Or.inl ⟨mem_nodes_iff.2 rfl, hF.iface y P hP⟩
    · obtain ⟨⟨P, b⟩, hP⟩ := Option.ne_none_iff_exists'.1 h2
      have h3 := (hk m b).2 ⟨P, hP⟩
      refine (hx _ hm).1 (FloorData.mem_punct _ |>.2 ?_)
      cases b
      exacts [Or.inr (Or.inl ⟨m, h3, rfl⟩), Or.inl ⟨m, h3, rfl⟩]
  · have hfr : ∀ i, (Bn i).neg ∪ (Bn i).pos ⊆ range (Y i).marked := fun i x hx => by
      rw [hneg, hpos] at hx
      rcases hx with ⟨m, -, h⟩ | ⟨m, -, h⟩ <;> exact ⟨m, h⟩
    obtain ⟨ρ, h1⟩ := plumbConv_of_forms hΦ hr.pos hBn hfr hD hN (hM.markedLim hΦ hr.pos hχ) hF (isMadeFrom_limitFloors hBmark hk h0 hL hs)
    exact ⟨ρ, s, h1⟩

end SFT.Compactness
