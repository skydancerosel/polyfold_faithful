import SFT.Building.FilledNecksSystem

/-!
# A projection onto the sections with the linear conditions which does not change the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.5.

The unknowns of the filled section are the elements `k` of `ker conOp`, the sections which satisfy the linear conditions of the slice and of the constraints.  The conditions use the values off the discs only.  Hence there is an sc-projection
`Φ` of the space of all sections onto `ker conOp` which changes a section only off the ends of the necks: `Φ ξ` has the parameters of `ξ`, and its values at the points of the necks with `s ≥ 2`.
So the variables `(b, c, x)` of the patching can be chosen freely on the necks, and be mapped to `((r, a, Φ ξ(b, c, x)), v)`.

* **`exists_neckProj`**: the projection `Φ`.
* **`rd_iface_congr`**, **`rd_node_congr`**: two sections with the same parameters and the same values on the necks for `s ≥ S` have the same readings for `s > S`; this holds for `ξ` and `Φ ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-- **The multiplication by a cut-off function**, `(n, v) ↦ (0, f v)`: `f = 1` off the discs of the necks, and `f = 0` on the necks for `s ≥ 2`. -/
theorem exists_cutSec (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))) :
    ∃ T : ScOperator (SecSp 𝒜 h) (SecSp 𝒜 h), (∀ ξ, SecSp.par (T 0 ξ) = 0) ∧
      (∀ ξ, ∀ y ∉ X.B.punct, (∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, y ∉ X.𝓕.𝔅.disc z) → SecSp.val (T 0 ξ) y = SecSp.val ξ y) ∧
      ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (T 0 ξ) (polP X j b p) = 0 := by
  classical
  have : Finite (Pr X.B) := inferInstance
  have := Fintype.ofFinite (Pr X.B)
  let 𝒮 := pairSystem (h := h) 𝒯
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  set f : (NodedSurface.sigma X.Y).S → ℝ := 𝒮.coreFn 1 with hf
  have f1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f := 𝒮.contMDiff_coreFn h01
  have f2 : ∀ x ∈ (endSystem δ X.hB).pts, ∀ᶠ y in 𝓝 x, f y = f x := fun x hx => 𝒮.coreFn_const h01 (by rw [EndSystem.free_pts]; exact hx)
  have f3 : ∀ j b (p : ℝ × ℝ), 2 ≤ p.1 → f (polP X j b p) = 0 := fun j b p hp => by
    have h1 := 𝒮.coreFn_polar h01 j (!b) (p := p) (by linarith)
    rw [cutAt_one (by linarith), sub_self] at h1
    change f (polP X j (!(!b)) p) = 0 at h1
    rwa [Bool.not_not] at h1
  have f4 : ∀ q : Pr X.B × Bool, f (pairPt q) = 0 := fun q => by
    obtain ⟨s, hs⟩ := (((tendsto_polP q.1 q.2 0).eventually (f2 _ (pairPt_mem_pts X q))).and (eventually_ge_atTop 2)).exists
    rw [← hs.1]; exact f3 _ _ _ hs.2
  have f5 : ∀ x y, s(x, y) ∈ (endSystem δ X.hB).D → f x = f y := fun x y hxy => by
    have key : ∀ z ∈ s(x, y), f z = 0 := fun z hz => by
      let e : FloorNode X.B := ⟨s(x, y), hxy⟩
      have h1 : z ∈ s(nodeL e, nodeR e) := (node_mk e).symm ▸ hz
      rcases Sym2.mem_iff.1 h1 with rfl | rfl
      exacts [f4 (.inr e, false), f4 (.inr e, true)]
    rw [key x (Sym2.mem_mk_left _ _), key y (Sym2.mem_mk_right _ _)]
  have f6 : ∀ y ∉ X.B.punct, (∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, y ∉ X.𝓕.𝔅.disc z) → f y = 1 := fun y hy hd => by
    have hy1 : ∀ j b (p : ℝ × ℝ), 0 ≤ p.1 → y ≠ polP X j b p := fun j b p hp e => hd _ ((mem_pts_iff X.hB).1 (pairPt_mem_pts X (j, b))) (e ▸ polar_mem_disc _ hp)
    refine 𝒮.coreFn_off h01 (fun hy2 => ?_) fun j b p hp => hy1 j (!b) p hp.le
    rw [EndSystem.free_pts] at hy2
    exact hd y ((mem_pts_iff X.hB).1 hy2) (X.𝓕.𝔅.mem_disc ((mem_pts_iff X.hB).1 hy2))
  have hM := isMatched_mapBundle 𝒜 h
  obtain ⟨T₁, hT₁⟩ := EndSystem.exists_mulOp (endSystem δ X.hB) (ℝ × (Fin X.N → ℝ)) (ℓ := 3) (Nat.le_succ 2) f1 f2 f5
  obtain ⟨I₁, hI₁⟩ := EndBundle.exists_secIncl hM (ℓ := 3) (Nat.le_succ 2)
  obtain ⟨S₁, hS₁⟩ := EndBundle.exists_toSec hM (ℓ := 3) (Nat.le_succ 2)
  let U := S₁.comp (T₁.comp I₁)
  have hU : ∀ v y, sev hM (Nat.le_succ 2) 0 y (U 0 v) = f y • sev hM (Nat.le_succ 2) 0 y v := fun v y => by
    refine (hS₁ 0 _ y).trans ?_
    refine (congrArg ((mapBundle 𝒜 h).P y) ((hT₁ 0 _ y).trans (congrArg (f y • ·) (hI₁ 0 v y)))).trans ?_
    rw [map_smul, sev_proj]
  let _ := X.hB.fintypeFree
  let T : ScOperator (SecSp 𝒜 h) (SecSp 𝒜 h) :=
    { lvl := fun m => (0 : NPar X.B × (sec hM 3 (Nat.le_succ 2)) m →L[ℝ] NPar X.B).prod ((U m).comp (ContinuousLinearMap.snd ℝ (NPar X.B) ((sec hM 3 (Nat.le_succ 2)) m)))
      incl_comm := fun m x => Prod.ext rfl (U.incl_comm m x.2) }
  have hT : ∀ ξ y, SecSp.val (T 0 ξ) y = f y • SecSp.val ξ y := fun ξ y => hU _ y
  refine ⟨T, fun _ => rfl, fun ξ y h1 h2 => ?_, fun ξ j b p hp => ?_⟩
  · rw [hT, f6 y h1 h2, one_smul]
  · rw [hT, f3 j b p hp, zero_smul]

/-- **The projection onto `ker conOp`** which keeps the parameters and the values on the necks for `s ≥ 2`. -/
theorem exists_neckProj (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))) :
    ∃ Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h), (∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) ∧ (∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ) ∧
      ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_cutSec (𝒜 := 𝒜) (h := h) 𝒯
  let q : ∀ m, (SecSp 𝒜 h) m →L[ℝ] (SecSp 𝒜 h) m := fun m => ContinuousLinearMap.id ℝ _ - (T m).comp (ContinuousLinearMap.id ℝ _ - (kerIncl X 𝒜 h m).comp (kerProj X 𝒜 h m))
  let q' : ScOperator (SecSp 𝒜 h) (SecSp 𝒜 h) :=
    { lvl := q
      incl_comm := fun m x => by
        change (SecSp 𝒜 h).incl m (x - T (m + 1) (x - kerIncl X 𝒜 h (m + 1) (kerProj X 𝒜 h (m + 1) x))) = (SecSp 𝒜 h).incl m x - T m ((SecSp 𝒜 h).incl m x - kerIncl X 𝒜 h m (kerProj X 𝒜 h m ((SecSp 𝒜 h).incl m x)))
        rw [map_sub, T.incl_comm, map_sub, (kerIncl X 𝒜 h).incl_comm, (kerProj X 𝒜 h).incl_comm] }
  have hq : ∀ ξ, q' 0 ξ = ξ - T 0 (ξ - kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 ξ)) := fun _ => rfl
  have hk : ∀ ξ, conMap 𝒜 h X.K (q' 0 ξ) = 0 := fun ξ => by
    rw [hq, map_sub, conMap_congr X.anchorsOff X.K fun y a b => h2 _ y a b, map_sub, conMap_kerIncl, sub_zero, sub_self]
  have hi : ∀ ξ, kerIncl X 𝒜 h 0 ((kerProj X 𝒜 h).comp q' 0 ξ) = q' 0 ξ := fun ξ => kerIncl_proj (hk ξ)
  refine ⟨(kerProj X 𝒜 h).comp q', fun k => ?_, fun ξ => ?_, fun ξ j b p hp => ?_⟩
  · change kerProj X 𝒜 h 0 (q' 0 _) = k
    rw [hq, kerProj_incl, sub_self, map_zero, sub_zero, kerProj_incl]
  · rw [hi, hq]
    change SecSp.par ξ - SecSp.par (T 0 _) = _
    rw [h1, sub_zero]
  · rw [hi, hq]
    change SecSp.valL 𝒜 h _ (ξ - T 0 _) = _
    rw [map_sub]
    change SecSp.val ξ _ - SecSp.val (T 0 _) _ = _
    rw [h3 _ j b p hp, sub_zero]

/-! ## The readings of sections which agree near the ends -/

variable (C : SecCoord X 𝒜 h)

/-- **At an interface pair** the reading for `s > S` depends only on the parameters and on the values for `s ≥ S`. -/
theorem rd_iface_congr (z : IfacePair X.B) {ξ ξ' : (SecSp 𝒜 h) 0} (hp : SecSp.par ξ = SecSp.par ξ') {S : ℝ} (hS : C.T.s₁ ≤ S)
    (hv : ∀ b (p : ℝ × ℝ), S ≤ p.1 → SecSp.val ξ (polP X (.inl z) b p) = SecSp.val ξ' (polP X (.inl z) b p)) :
    (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).1 = (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ').1 ∧
      NearAt S (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2)
        (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ').2) := by
  refine ⟨by rw [C.T.rd_par, C.T.rd_par, hp], ?_⟩
  obtain ⟨g, hg⟩ := exists_isRep_one (show 2 ≤ 3 + 0 by omega) (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2)
  obtain ⟨g', hg'⟩ := exists_isRep_one (show 2 ≤ 3 + 0 by omega) (unswapSc (finrank ℝ E) (wtP X (.inl z)) (wtP_pos X (.inl z)).le (wtP_mono X (.inl z)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ').2)
  have hS0 : 0 < S := zero_lt_one.trans_le (C.T.one_le.trans hS)
  refine nearAt_of_rep hS0.le hg hg' fun b y hy => ?_
  have a1 := isRep_unswap _ hg (!b) (hS0.trans hy)
  have a2 := isRep_unswap _ hg' (!b) (hS0.trans hy)
  rw [Bool.not_not] at a1 a2
  refine a1.trans (Eq.trans (sub_eq_zero.1 ?_) a2.symm)
  refine (halfVal_sub_iface C z (!b) ξ ξ' (hS.trans hy.le)).trans ?_
  rw [hv _ y hy.le, sub_self, map_zero]

/-- **At a node** the value and the reading for `s > S` depend only on the values for `s ≥ S`. -/
theorem rd_node_congr (e : FloorNode X.B) {ξ ξ' : (SecSp 𝒜 h) 0} {S : ℝ} (hS : C.T.s₁ ≤ S)
    (hv : ∀ b (p : ℝ × ℝ), S ≤ p.1 → SecSp.val ξ (polP X (.inr e) b p) = SecSp.val ξ' (polP X (.inr e) b p)) :
    (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).1 = (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ').1 ∧
      NearAt S (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2)
        (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ').2) := by
  have h0 : SecSp.val ξ (nodeL e) = SecSp.val ξ' (nodeL e) := by
    have h1 := ((continuous_secVal ξ).tendsto _).comp (tendsto_polP (X := X) (.inr e) false 0)
    have h2 := ((continuous_secVal ξ').tendsto _).comp (tendsto_polP (X := X) (.inr e) false 0)
    exact tendsto_nhds_unique (h1.congr' (by filter_upwards [eventually_ge_atTop S] with s hs; exact hv false (s, 0) hs)) h2
  refine ⟨by rw [rd_node_fst, rd_node_fst, h0], ?_⟩
  obtain ⟨g, hg⟩ := exists_isRep_one (show 2 ≤ 3 + 0 by omega) (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2)
  obtain ⟨g', hg'⟩ := exists_isRep_one (show 2 ≤ 3 + 0 by omega) (unswapSc (finrank ℝ E) (wtP X (.inr e)) (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ').2)
  have hS0 : 0 < S := zero_lt_one.trans_le (C.T.one_le.trans hS)
  refine nearAt_of_rep hS0.le hg hg' fun b y hy => ?_
  have a1 := isRep_unswap _ hg (!b) (hS0.trans hy)
  have a2 := isRep_unswap _ hg' (!b) (hS0.trans hy)
  rw [Bool.not_not] at a1 a2
  refine a1.trans (Eq.trans (sub_eq_zero.1 ?_) a2.symm)
  refine (halfVal_sub_node C e (!b) h0 (hS.trans hy.le)).trans ?_
  rw [hv _ y hy.le, sub_self, map_zero]

end SFT.Filler
