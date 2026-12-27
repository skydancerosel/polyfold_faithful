import SFT.Building.FilledNecksCentre
import SFT.Building.FilledNecksRead

/-!
# The necks of a building, in the charts of the sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, §4.5.

The filled section is read at each pair in the chart `κ_j` of the coordinates by sections.  The linearized operators on the necks are formed with a trivialization of the bundle at the ends.  Here both are matched: the trivialization is
`Λ_y = 1 ⊕ dκ_j(u₀(y))` near the ends, and the element `h₀` of the linearized operators is the reading of the centre there.

* `Matched`: the trivializations of a neck are `Λ_y` on the tangent vectors, for large `s`.
* **`exists_ifaceTriv`**, **`exists_nodeTriv`**: the matched trivializations with the gluing parameters `(r, c^x, c^y)`, resp. `a ∈ ℂ`, in given charts and extensions of `J̃`, as they occur in `ReadsIface`, `ReadsNode`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-- **The trivializations of the neck `j` are matched with the readings**: for large `s` they are `Λ_y` on the tangent vectors `(r, T emb v)`. -/
def Matched (j : Pr X.B) (𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))) : Prop :=
  ∃ S : ℝ, ∀ b (y : ℝ × ℝ), S < y.1 → ∀ (r : ℝ) (v : E), (𝒯.T b).L (polP X j (!b) y) (r, tanMap E (emC X.L) (X.B.u (polP X j (!b) y)) v) = linAtP C j (polP X j (!b) y) (r, tanMap E (emC X.L) (X.B.u (polP X j (!b) y)) v)

lemma linAtP_tan (j : Pr X.B) (b : Bool) {y : ℝ × ℝ} (hy : C.T.s₁ ≤ y.1) (r : ℝ) (v : E) :
    linAtP C j (polP X j b y) (r, tanMap E (emC X.L) (X.B.u (polP X j b y)) v) = (r, chartD (F := Fin (finrank ℝ E) → ℝ) E (C.Λ.ch j) (X.B.u (polP X j b y)) v) := by
  rw [linAtP, SFT.idProd_apply, C.Λ.Θ_tan _ _ (near_K C j b hy)]

/-- The point of the circle at the first end of an interface pair. -/
lemma angE_false (z : IfacePair X.B) (m : NPar X.B) (t : ℝ) : angE (pEnd z false) (m, t) = ((covOf X.B z.1.1 * t + phX (m.1 z) 0 : ℝ) : S¹) := by
  change ((1 * (covOf X.B z.1.1 : ℝ) * t + (m.1 z).2.2.1 : ℝ) : S¹) = _
  rw [one_mul, phX, Prod.snd_zero, add_zero]

/-- The point of the circle at the second end of an interface pair. -/
lemma angE_true (z : IfacePair X.B) (m : NPar X.B) (t : ℝ) : angE (pEnd z true) (m, t) = ((covOf X.B z.1.1 * (-t) + phY (covOf X.B z.1.1) (m.1 z) 0 : ℝ) : S¹) := by
  have hk : covOf X.B z.1.2 = covOf X.B z.1.1 := by rw [covOf, covOf, X.hB.orbit_iface _ _ z.2]
  change ((-1 * (covOf X.B z.1.2 : ℝ) * t + ((m.1 z).2.2.1 + covOf X.B z.1.1 * (m.1 z).2.2.2) : ℝ) : S¹) = _
  rw [hk, phY, Prod.snd_zero, add_zero, Int.cast_natCast]
  ring_nf

/-- **An interface pair**, in a chart `c` along the orbit with an extension `A` of `J̃`: matched trivializations, the gluing parameters `(r, c^x, c^y)`, and `h₀` is the reading of the centre near the ends. -/
theorem exists_ifaceTriv (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} {γ : EmbeddedLoop E Q} {c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E))}
    {A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))} (hA : ContDiff ℝ ∞ A) (hP : X.B.orbit z.1.1 = some P) (hr : γ ∈ P.1.reps) (hγ : X.L.γ z.1.1 = γ.1)
    (hc : ⇑(C.κ z.1.1) = c.Φ) (hE : c.Extends J A) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X (.inl z)) (Fin (finrank ℝ E))) (h₀ : (pairSc 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E)))) 0)
      (hh : ∀ m, h₀ ∈ range ((pairSc 3 (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) (Option (Fin (finrank ℝ E)))).toBase m)),
      GluingFamily 𝒯 {b : ℝ × ℝ × ℝ | 0 ≤ b.1}
        (fun b => linGlued (c.neck γ.2 hA (k_ne_zero P.1) P.1.T ((ZSp.par X.v₀).1 z)) (c.dataAt γ.2 hA P.1.k (contDiff_phX ((ZSp.par X.v₀).1 z))) (c.dataAt γ.2 hA P.1.k (contDiff_phY P.1.k ((ZSp.par X.v₀).1 z)))
          (ℓ := 2) le_rfl (wtP X (.inl z)) (wtP_pos X (.inl z)) (wtP_mono X (.inl z)) X.hβ hh (orbGl b)) ∧ Matched C (.inl z) 𝒯 ∧
      ∃ S : ℝ, 0 ≤ S ∧ NearAt S h₀ (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2) := by
  classical
  obtain ⟨γ₁, γ₂, h1, h2, l1, l2⟩ := centre_orbit hB z hP hγ
  have e0 : C.κ z.1.1 = C.Λ.ch (.inl z) := C.Λ.ch_eq (.inl z, false)
  have hd : IsDiffeoChart E (C.κ z.1.1) := e0 ▸ C.Λ.diffeo (.inl z)
  -- the chart on the domain of `c`
  let e : OpenPartialHomeomorph Q (Fin (finrank ℝ E) → ℝ) := (C.κ z.1.1).restrOpen c.U c.isOpen
  have e3 : ContMDiffOn 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target := hd.smooth_symm.mono fun x hx => hx.1
  have e4 : ∀ t, γ.1 t ∈ e.source := fun t => ⟨by rw [e0, ← hγ]; exact C.Λ.source _ (C.Λ.loop z t), c.mem t⟩
  obtain ⟨𝒯, h₀, hh, hG, f₀, hf, hv⟩ := exists_orbitGluing_tan 𝒜 h.free (pairEnds X (.inl z)) (P := P.1) (γ := γ) (by simp) h1.free h2.free hr c (e := e) (fun x hx => hx.2) e4 hc e3 hA hE ((ZSp.par X.v₀).1 z) l1 l2
    (wtP_pos X (.inl z)) (wtP_mono X (.inl z)) (fun m => (endSystem δ X.hB).lt m z.1.1) (ℓ := 2) le_rfl X.hβ
  obtain ⟨g, hg⟩ := exists_isRep_one (show 2 ≤ 3 + 0 by omega) (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (SecSp.cen 𝒜 h X.v₀)).2)
  have hS : 1 ≤ max 𝒯.s₀ C.T.s₁ := C.T.one_le.trans (le_max_right _ _)
  refine ⟨𝒯, h₀, hh, hG, ⟨max 𝒯.s₀ C.T.s₁, fun b y hy r v => ?_⟩, max 𝒯.s₀ C.T.s₁, zero_le_one.trans hS, nearAt_of_rep (zero_le_one.trans hS) hf hg fun b y hy => ?_⟩
  · rw [linAtP_tan C _ _ ((le_max_right _ _).trans hy.le), ← e0]
    exact (hv b y ((le_max_left _ _).trans_lt hy)).2 r v
  · have hy1 : C.T.s₁ ≤ y.1 := (le_max_right _ _).trans hy.le
    have hy0 : 0 < y.1 := zero_lt_one.trans (hS.trans_lt hy)
    have a1 := (hv b y ((le_max_left _ _).trans_lt hy)).1
    have a2 := isRep_unswap _ hg (!b) hy0
    rw [Bool.not_not] at a2
    refine Eq.trans ?_ (a2.trans (halfVal_cen_iface C z (!b) hy1)).symm
    have hk : covOf X.B z.1.1 = P.1.k := by rw [covOf, hP]; rfl
    have hT : perOf X.B z.1.1 = P.1.T := by rw [perOf, hP]; rfl
    cases b
    · have a3 : f₀ false y = _ - _ := eq_sub_of_add_eq' a1
      rw [a3]
      refine Prod.ext ?_ ?_
      · change _ - (-1 * P.1.T * y.1 + ((ZSp.par X.v₀).1 z).2.1) - (0 * (-y).1 + 0) = X.B.a _ - (-1 * perOf X.B z.1.1 * y.1 + ((ZSp.par X.v₀).1 z).2.1)
        rw [hT, zero_mul, add_zero, sub_zero]; rfl
      · change C.κ z.1.1 _ - c.Φ (γ.1 ((P.1.k * (-y.2) + phY P.1.k ((ZSp.par X.v₀).1 z) 0 : ℝ) : S¹)) = C.κ z.1.1 _ - C.κ z.1.1 (X.L.γ z.1.1 (angE (pEnd z true) (ZSp.par X.v₀, y.2)))
        rw [angE_true, hk, hγ, hc]; rfl
    · have a3 : f₀ true y = _ - _ := eq_sub_of_add_eq' a1
      rw [a3]
      refine Prod.ext ?_ ?_
      · change _ - (1 * P.1.T * y.1 + ((ZSp.par X.v₀).1 z).1) - (0 * y.1 + 0) = X.B.a _ - (1 * perOf X.B z.1.1 * y.1 + ((ZSp.par X.v₀).1 z).1)
        rw [hT, zero_mul, add_zero, sub_zero]; rfl
      · change C.κ z.1.1 _ - c.Φ (γ.1 ((P.1.k * y.2 + phX ((ZSp.par X.v₀).1 z) 0 : ℝ) : S¹)) = C.κ z.1.1 _ - C.κ z.1.1 (X.L.γ z.1.1 (angE (pEnd z false) (ZSp.par X.v₀, y.2)))
        rw [angE_false, hk, hγ, hc]; rfl

/-- **`A² = -1`** near a point at which `A` is `J̃` in a chart. -/
theorem eventually_sq_of_chart {ι : Type} [Fintype ι] {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) {q₀ : Q} (hq : q₀ ∈ κ.source) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι}
    (hc : ∀ᶠ q in 𝓝 q₀, IsChartJ J κ A q) : ∀ᶠ z in 𝓝 (κ q₀), ∀ v, A z (A z v) = -v := by
  have h1 : Tendsto κ.symm (𝓝 (κ q₀)) (𝓝 q₀) := by
    have := κ.continuousAt_symm (κ.map_source hq)
    rwa [ContinuousAt, κ.left_inv hq] at this
  filter_upwards [h1.eventually (hc.and (κ.open_source.mem_nhds hq)), κ.open_target.mem_nhds (κ.map_source hq)] with z hz hzt v
  have h2 := hz.1
  have h3 := (hκ.chartD_symm hz.2).1 v.2
  set ξ : E := (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) κ.symm (κ (κ.symm z)) : (ι → ℝ) →L[ℝ] E) v.2
  have hv : v = (v.1, chartD (F := ι → ℝ) E κ (κ.symm z) ξ) := Prod.ext rfl h3.symm
  unfold IsChartJ at h2
  rw [κ.right_inv hzt] at h2
  conv_lhs => rw [hv, h2, h2, Prod.mk.eta, J.Jtilde_Jtilde]
  conv_rhs => rw [hv]
  exact Prod.ext rfl (map_neg _ _)

/-- The two points of a node of a floor form a node of the building. -/
lemma isNode_floor (e : FloorNode X.B) : X.B.IsNode (nodeL e) (nodeR e) := by
  obtain ⟨y, hy⟩ := X.hB.exists_isNode (nodeL_notMem e) ⟨_, node_mem e, Sym2.mem_mk_left _ _⟩
  have h1 : s(nodeL e, y) = s(nodeL e, nodeR e) := (NodedSurface.sigma X.Y).disjoint _ hy.1 _ (node_mem e) _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  rwa [Sym2.congr_right.1 h1] at hy

/-- **A node of a floor**, in the chart `κ` with an extension `A` of `J̃` which does not depend on the gluing parameter: matched trivializations, the gluing parameter `a ∈ ℂ`, and `h₀` is the reading of the centre near the ends. -/
theorem exists_nodeTriv (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (e : FloorNode X.B) {A : ℂ × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hA : ContDiff ℝ ∞ A) (hc : ∀ᶠ q in 𝓝 (X.B.u (nodeL e)), ∀ a, IsChartJ J (C.κ (nodeL e)) (fun z => A (a, z)) q) (hA0 : ∀ a z, A (a, z) = A (0, z)) (hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X (.inr e)) (Fin (finrank ℝ E))) (h₀ : (pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))) 0)
      (hh : ∀ m, h₀ ∈ range ((pairSc 3 (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (Option (Fin (finrank ℝ E)))).toBase m)),
      GluingFamily 𝒯 (univ : Set ℂ)
        (fun a => linGlued (Node.neck hA (contDiff_const (c := C.κ (nodeL e) (X.B.u (nodeL e)))) isOpen_ball contDiffOn_id hg4) (Node.crData hA (contDiff_const (c := C.κ (nodeL e) (X.B.u (nodeL e)))))
          (Node.crData hA (contDiff_const (c := C.κ (nodeL e) (X.B.u (nodeL e))))) (ℓ := 2) le_rfl (wtP X (.inr e)) (wtP_pos X (.inr e)) (wtP_mono X (.inr e)) X.hβ hh a) ∧ Matched C (.inr e) 𝒯 ∧
      ∃ S : ℝ, 0 ≤ S ∧ NearAt S h₀ (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)).2) := by
  classical
  have e0 : C.κ (nodeL e) = C.Λ.ch (.inr e) := C.Λ.ch_eq (.inr e, false)
  have hd : IsDiffeoChart E (C.κ (nodeL e)) := e0 ▸ C.Λ.diffeo (.inr e)
  have hq : X.B.u (nodeL e) ∈ (C.κ (nodeL e)).source := by
    rw [e0]
    exact C.Λ.source _ (C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e)))
  have hn := isNode_floor e
  have hn' : X.B.IsNode (nodeR e) (nodeL e) := ⟨by rw [Sym2.eq_swap]; exact hn.1, hn.2.symm⟩
  have hau := ((hB 0).nodal _ _ hn').2.2
  have hol : ∀ b, (NodedSurface.sigma X.Y).IsHolChart (X.𝓕.𝔅.chart (pairPt (B := X.B) (.inr e, b))) (pairPt (.inr e, b)) := fun b => (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (.inr e, b))).hol
  have h1 : CylEndAt (endSystem δ X.hB).free J.Jtilde X.B.a X.B.u (nodeL e) (X.𝓕.𝔅.chart (nodeL e)) 0 (X.B.a (nodeL e)) fun _ => X.B.u (nodeL e) := (IsBuilding.nodeEndAt_chart hB X.hB.finite_punct hn (nodeL_notMem e) (hol false)).free
  have h2 : CylEndAt (endSystem δ X.hB).free J.Jtilde X.B.a X.B.u (nodeR e) (X.𝓕.𝔅.chart (nodeR e)) 0 (X.B.a (nodeR e)) fun _ => X.B.u (nodeR e) := (IsBuilding.nodeEndAt_chart hB X.hB.finite_punct hn' (nodeR_notMem e) (hol true)).free
  rw [hau.1, hau.2] at h2
  have hc0 : ∀ᶠ q in 𝓝 (X.B.u (nodeL e)), IsChartJ J (C.κ (nodeL e)) (fun z => A (0, z)) q := hc.mono fun q hq => hq 0
  have hJ2 : ∀ᶠ x in 𝓝 ((0 : ℂ), C.κ (nodeL e) (X.B.u (nodeL e))), ∀ v, A x (A x v) = -v := by
    filter_upwards [(continuous_snd.tendsto ((0 : ℂ), C.κ (nodeL e) (X.B.u (nodeL e)))).eventually (eventually_sq_of_chart hd hq hc0)] with x hx v
    rw [show A x = A (0, x.2) from hA0 x.1 x.2]; exact hx v
  obtain ⟨𝒯, h₀, hh, hG, f₀, hf, hv⟩ := exists_nodeGluing_tan 𝒜 h.free (pairEnds X (.inr e)) hA h1 h2 hd hq hc0 hJ2 hA0 hg4
    (wtP_pos X (.inr e)) (wtP_mono X (.inr e)) (fun m => (δ.δ m).lt none) (ℓ := 2) le_rfl X.hβ
  obtain ⟨g, hg⟩ := exists_isRep_one (show 2 ≤ 3 + 0 by omega) (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) (SecSp.cen 𝒜 h X.v₀)).2)
  have hS : 1 ≤ max 𝒯.s₀ C.T.s₁ := C.T.one_le.trans (le_max_right _ _)
  refine ⟨𝒯, h₀, hh, hG, ⟨max 𝒯.s₀ C.T.s₁, fun b y hy r v => ?_⟩, max 𝒯.s₀ C.T.s₁, zero_le_one.trans hS, nearAt_of_rep (zero_le_one.trans hS) hf hg fun b y hy => ?_⟩
  · rw [linAtP_tan C _ _ ((le_max_right _ _).trans hy.le), ← e0]
    exact (hv b y ((le_max_left _ _).trans_lt hy)).2 r v
  · have hy1 : C.T.s₁ ≤ y.1 := (le_max_right _ _).trans hy.le
    have hy0 : 0 < y.1 := zero_lt_one.trans (hS.trans_lt hy)
    have a1 := (hv b y ((le_max_left _ _).trans_lt hy)).1
    have a2 := isRep_unswap _ hg (!b) hy0
    rw [Bool.not_not] at a2
    refine Eq.trans ?_ (a2.trans (halfVal_cen_node C e (!b) hy1)).symm
    cases b
    · have a3 : f₀ false y = _ - _ := eq_sub_of_add_eq' a1
      rw [a3]
      refine Prod.ext ?_ rfl
      change _ - (0 * y.1 + X.B.a (nodeL e)) - (0 * (-y).1 + 0) = X.B.a _ - X.B.a (nodeL e)
      rw [zero_mul, zero_mul, zero_add, add_zero, sub_zero]; rfl
    · have a3 : f₀ true y = _ - _ := eq_sub_of_add_eq' a1
      rw [a3]
      refine Prod.ext ?_ rfl
      change _ - (0 * y.1 + X.B.a (nodeL e)) - (0 * y.1 + 0) = X.B.a _ - X.B.a (nodeL e)
      rw [zero_mul, zero_add, add_zero, sub_zero]; rfl

/-! ## All pairs -/

/-- **The necks of the building**, with given trivializations. The index is the pair: an interface pair or a node of a floor. -/
def pairSystem (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))) :
    NeckSystem (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (Pr X.B) (Fin (finrank ℝ E)) where
  δ := wtP X
  h0 j := (wtP_pos X j).le
  hmono := wtP_mono X
  𝓔 := pairEnds X
  disj j k hjk b b' := X.𝓕.𝔅.disjoint_disc ((mem_pts_iff X.hB).1 (pairPt_mem_pts X _)) ((mem_pts_iff X.hB).1 (pairPt_mem_pts X _)) fun h => hjk (congrArg Prod.fst (pairPt_injective X.hB h))
  𝒯 := 𝒯

/-- **The reading of a form at the pair `j` is its reading on the neck** in the matched trivialization, for large `s`. -/
theorem formReads_of_readsPair {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} (hM : ∀ j, Matched C j (𝒯 j)) (j : Pr X.B) (s₂ : ℝ) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∀ (η : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (z : (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0),
      ReadsPair C j s₂ ((mapBundle 𝒜 h).formsFree le_rfl 0 η) z → (pairSystem (h := h) 𝒯).FormReads (B := mapBundle 𝒜 h.free) (m := 0) j S η z := by
  obtain ⟨S₁, h1⟩ := hM j
  refine ⟨max (max S₁ C.T.s₁) (max s₂ 0), fun S hS η z hz hk g hg b y hy => ?_⟩
  have hy1 : S₁ < y.1 := (((le_max_left _ _).trans (le_max_left _ _)).trans hS).trans_lt hy
  have hy2 : s₂ ≤ y.1 := ((((le_max_left _ _).trans (le_max_right _ _)).trans hS).trans_lt hy).le
  have hy3 : 0 < y.1 := (((le_max_right _ _).trans (le_max_right _ _)).trans hS).trans_lt hy
  have e1 := hz hk g hg (!b) y.1 y.2 hy2
  rw [Bool.not_not] at e1
  refine Eq.trans ?_ e1
  rw [pairSide, Bool.not_not]
  set v := (NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart (pairPt (j, !b))) (polP X j (!b) y) with hv
  have e2 : evM 𝒜 h (polP X j (!b) y) ((mapBundle 𝒜 h).formsFree le_rfl 0 η) v = (mapBundle 𝒜 h.free).ev le_rfl 0 (polP X j (!b) y) η v :=
    congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T v) ((mapBundle 𝒜 h).formsFree_ev le_rfl 0 η _)
  have hyp : polP X j (!b) y ∉ (endSystem δ X.hB).free.pts := by
    rw [EndSystem.free_pts]
    exact (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, !b))).polar_notMem hy3.le
  have e3 : 𝒜.aP (emC X.L (X.B.u (polP X j (!b) y))) ((mapBundle 𝒜 h.free).ev le_rfl 0 (polP X j (!b) y) η v) = (mapBundle 𝒜 h.free).ev le_rfl 0 (polP X j (!b) y) η v :=
    ((mapBundle 𝒜 h.free).ev_mem_forms η).1.proj hyp v
  obtain ⟨r, w, hw⟩ := 𝒜.exists_tv_of e3
  refine congrArg₂ (fun (c : ℝ) (x : SFT.Orbit.Tgt (Fin (finrank ℝ E))) => c • x) rfl ?_
  refine (congrArg _ hw).trans ((h1 b y hy1 r w).trans ?_)
  exact (congrArg (linAtP C j (polP X j (!b) y)) (hw.symm.trans e2.symm))

end SFT.Filler
