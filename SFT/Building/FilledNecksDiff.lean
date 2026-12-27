import SFT.Filler.SectionFilled
import SFT.Building.FilledNecksRead

/-!
# The readings of the sections on the necks of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3.

The reading `rd_j ξ` of a section `ξ` at the pair `j` is the difference of the map `ũ₀ + ξ`, in the chart `κ_j`, from the standard map at an interface pair, and from the value at the node at a nodal pair.  For large `s` it is
affine in the values of `ξ`, with the linear part `Λ_y = 1 ⊕ Dκ_j(u₀(y))`, and at an interface pair it does not depend on the parameters `(c^x, c^y, m, ϑ)` of `ξ`.

* `halfVal`: the values on the two half-cylinders.  `isRep_unswap`: they are the functions which represent the element of the pair space.
* `linAtP`: the map `Λ_y`.
* **`halfVal_sub_iface`**: `rd_z ξ - rd_z ξ' = Λ_y (ξ(y) - ξ'(y))`, for all parameters of `ξ`, `ξ'`.
* **`rd_node_fst`**, **`halfVal_sub_node`**: the value at the node, and the same formula for sections with the same value at the node.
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

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

/-! ## 1. The elements of the pair space -/

/-- The values of an element of `H^{3,δ}(D, ℝ × ℝᵈ)` on the half-cylinder `b`: `(s, t) ↦ h^x(s, t)` for `b = false`, `(s, t) ↦ h^y(-s, -t)` for `b = true`. -/
def halfVal {d : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (w : (orbitSc d δ h0 hmono) 0) (b : Bool) (p : ℝ × ℝ) : SFT.Orbit.Tgt (Fin d) :=
  SFT.idProd (toRN d).symm.toContinuousLinearMap (if b then valN w (dnP p) else valP w (upP p))

/-- **The functions which represent the element of the pair space.** -/
theorem isRep_unswap {d : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (w : (orbitSc d δ h0 hmono) 0) {hk : 2 ≤ 3 + 0} {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt (Fin d)} (hg : IsRep hk (unswapSc d δ h0 hmono 0 w) g)
    (b : Bool) {p : ℝ × ℝ} (hp : 0 < p.1) : g (!b) p = halfVal w b p := by
  obtain ⟨u, v, rfl⟩ := exists_reps w
  have h1 : IsRep hk (unswapSc d δ h0 hmono 0 (swapSc d δ h0 hmono 0 (pairMk 0 u v))) (repF hk u v) := isRep_repF hk u v
  rw [hg.eq_on h1 (!b) hp]
  have key : ∀ (x : ℝ × RN d) (f : Option (Fin d) → ℝ), (∀ i, crd i x = f i) → SFT.Orbit.vecE (Fin d) f = SFT.idProd (toRN d).symm.toContinuousLinearMap x := fun x f hf => by
    have e : f = fun i => crd i x := (funext hf).symm
    subst e
    rw [SFT.idProd_apply]
    exact Prod.ext rfl (funext fun _ => rfl)
  cases b
  · refine key _ _ fun i => ?_
    rw [if_neg (by simp), valP_mk]
    have e : (upP p).1.1 = p.1 := max_eq_left hp.le
    rw [e]; rfl
  · refine key _ _ fun i => ?_
    rw [if_pos rfl, valN_mk]
    have e : (dnP p).1.1 = -p.1 := by simp [dnP, clampN, hp.le]
    rw [e]; rfl

/-! ## 2. The differences of the readings -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-- The point of the half-cylinder `b` of the pair `j`. -/
abbrev polP (X : ChartData δ) (j : Pr X.B) (b : Bool) (p : ℝ × ℝ) : (NodedSurface.sigma X.Y).S := (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) p

/-- **The linear part `Λ_y = 1 ⊕ Dκ_j(u₀(y))` of the reading.** -/
def linAtP (j : Pr X.B) (y : (NodedSurface.sigma X.Y).S) : ℝ × (Fin X.N → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E)) := SFT.idProd (C.Λ.Θ j (emC X.L (X.B.u y)))

lemma kn_sub (j : Pr X.B) (y : (NodedSurface.sigma X.Y).S) (w w' : ℝ × (Fin X.N → ℝ)) :
    SFT.idProd (toRN (finrank ℝ E)).symm.toContinuousLinearMap (kn C.Λ (toRN (finrank ℝ E)) j y w - kn C.Λ (toRN (finrank ℝ E)) j y w') = linAtP C j y (w - w') := by
  rw [linAtP, SFT.idProd_apply, SFT.idProd_apply]
  refine Prod.ext (add_sub_add_left_eq_sub _ _ _) ?_
  change (toRN (finrank ℝ E)).symm (toRN _ _ - toRN _ _) = _
  rw [map_sub, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, add_sub_add_left_eq_sub, ← map_sub]; rfl

/-- The points of the necks are no punctures, and `u₀` is in the set where `κ_j` is defined. -/
lemma near_K (j : Pr X.B) (b : Bool) {p : ℝ × ℝ} (hp : C.T.s₁ ≤ p.1) : X.B.u (polP X j b p) ∈ C.Λ.K j := C.Λ.sub (j, b) (C.T.near (j, b) p hp).2.1

lemma sub_aux {G : Type*} [AddCommGroup G] {x y k k' v v' : G} (e1 : k + x = v + (k - k')) (e2 : k' + y = v') : x - y = v - v' := by
  rw [← e2, eq_sub_of_add_eq' e1]; abel

/-- **The reading at an interface pair**: the difference depends on the values of the sections only, and not on their parameters. -/
theorem halfVal_sub_iface (z : IfacePair X.B) (b : Bool) (ξ ξ' : (SecSp 𝒜 h) 0) {p : ℝ × ℝ} (hp : C.T.s₁ ≤ p.1) :
    halfVal (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2 b p - halfVal (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ').2 b p =
      linAtP C (.inl z) (polP X (.inl z) b p) (SecSp.val ξ (polP X (.inl z) b p) - SecSp.val ξ' (polP X (.inl z) b p)) := by
  have h1 : 1 ≤ p.1 := C.T.one_le.trans hp
  -- the map is the sum of the standard map and of the element of the space
  have h2 : ∀ ξ : (SecSp 𝒜 h) 0, hlf C.Λ (toRN (finrank ℝ E)) (.inl z) b (C.T.rd (.inl z) ξ) p = kStd C.Λ (toRN (finrank ℝ E)) z b ((SecSp.par ξ).1 z) p +
      (if b then valN (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2 (dnP p) else valP (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) ξ).2 (upP p)) := fun ξ => by
    rw [← C.T.rd_par]
    cases b <;> rfl
  have h3 := (h2 ξ).symm.trans (C.T.hlf_rd (.inl z) b ξ p hp)
  have h4 := (h2 ξ').symm.trans (C.T.hlf_rd (.inl z) b ξ' p hp)
  have h5 : C.D.fld 𝒜 (SecSp.par ξ) (polP X (.inl z) b p) = C.D.fld 𝒜 (SecSp.par ξ') (polP X (.inl z) b p) +
      kL C.Λ (toRN (finrank ℝ E)) 𝒜 (.inl z) (polP X (.inl z) b p) (kStd C.Λ (toRN (finrank ℝ E)) z b ((SecSp.par ξ).1 z) p - kStd C.Λ (toRN (finrank ℝ E)) z b ((SecSp.par ξ').1 z) p) := by
    have := fld_sub (Λ := C.Λ) (c := toRN (finrank ℝ E)) (𝒜 := 𝒜) z b (SecSp.par ξ') (SecSp.par ξ) (zero_le_one.trans h1)
    rw [Real.smoothTransition.one_of_one_le h1, one_smul] at this
    exact (sub_eq_iff_eq_add'.1 this)
  have h6 : kn C.Λ (toRN (finrank ℝ E)) (.inl z) (polP X (.inl z) b p) (SecSp.tot C.D ξ (polP X (.inl z) b p)) = kn C.Λ (toRN (finrank ℝ E)) (.inl z) (polP X (.inl z) b p) (C.D.fld 𝒜 (SecSp.par ξ') (polP X (.inl z) b p) + SecSp.val ξ (polP X (.inl z) b p)) +
      (kStd C.Λ (toRN (finrank ℝ E)) z b ((SecSp.par ξ).1 z) p - kStd C.Λ (toRN (finrank ℝ E)) z b ((SecSp.par ξ').1 z) p) := by
    rw [SecSp.tot, h5, add_right_comm]
    exact kn_add_kL (near_K C (.inl z) b hp) _ _
  rw [halfVal, halfVal, ← map_sub]
  rw [h6] at h3
  refine (congrArg _ (sub_aux h3 h4)).trans ((kn_sub C _ _ _ _).trans ?_)
  rw [SecSp.tot, add_sub_add_left_eq_sub]

/-- The limit of a point of a half-cylinder. -/
lemma tendsto_polP (j : Pr X.B) (b : Bool) (t : ℝ) : Tendsto (fun s : ℝ => polP X j b (s, t)) atTop (𝓝 (pairPt (j, b))) :=
  (X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).hol.tendsto_polar t

/-- The values of a section are continuous. -/
lemma continuous_secVal (ξ : (SecSp 𝒜 h) 0) : Continuous (SecSp.val ξ) := by
  have h1 := (EndSystem.continuous_ev_prod (endSystem δ X.hB) (ℝ × (Fin X.N → ℝ)) (Nat.le_succ 2)).comp
    (Continuous.prodMk (continuous_const (y := incS (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (SecSp.sect ξ))) continuous_id)
  exact h1

/-- **The value at the node** is the value of the section there, in the chart. -/
theorem rd_node_fst (e : FloorNode X.B) (ξ : (SecSp 𝒜 h) 0) :
    (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).1 = kn C.Λ (toRN (finrank ℝ E)) (.inr e) (nodeL e) (SecSp.val ξ (nodeL e)) := by
  refine tendsto_nhds_unique (node_lim _) ?_
  have h1 : Tendsto (fun s : ℝ => polP X (.inr e) false (s, 0)) atTop (𝓝 (nodeL e)) := tendsto_polP (.inr e) false 0
  obtain ⟨ha, hu⟩ := X.hB.continuousAt (nodeL_notMem e)
  have h2 : ContinuousAt (fun y => emC X.L (X.B.u y)) (nodeL e) := ((crdN X.N).continuous.comp X.L.smooth.continuous).continuousAt.comp hu
  have h3 : ContinuousAt (fun y => kn C.Λ (toRN (finrank ℝ E)) (.inr e) y (SecSp.val ξ y)) (nodeL e) :=
    (ha.add (continuous_fst.comp (continuous_secVal ξ)).continuousAt).prodMk ((toRN (finrank ℝ E)).continuous.continuousAt.comp
      (((C.Λ.smooth_ext (.inr e)).continuous.continuousAt.comp h2).add (((C.Λ.smooth_Θ (.inr e)).continuous.continuousAt.comp h2).clm_apply (continuous_snd.comp (continuous_secVal ξ)).continuousAt)))
  refine (h3.tendsto.comp h1).congr' ?_
  filter_upwards [eventually_ge_atTop C.T.s₁] with s hs
  have h4 := C.T.hlf_rd (.inr e) false ξ (s, 0) hs
  rw [SecSp.tot, fld_node e false _ (polar_mem_disc _ (zero_le_one.trans (C.T.one_le.trans hs))), zero_add] at h4
  exact h4.symm

/-- **The reading at a node**, for sections with the same value at the node. -/
theorem halfVal_sub_node (e : FloorNode X.B) (b : Bool) {ξ ξ' : (SecSp 𝒜 h) 0} (h0 : SecSp.val ξ (nodeL e) = SecSp.val ξ' (nodeL e)) {p : ℝ × ℝ} (hp : C.T.s₁ ≤ p.1) :
    halfVal (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2 b p - halfVal (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ').2 b p =
      linAtP C (.inr e) (polP X (.inr e) b p) (SecSp.val ξ (polP X (.inr e) b p) - SecSp.val ξ' (polP X (.inr e) b p)) := by
  have h1 : 0 ≤ p.1 := zero_le_one.trans (C.T.one_le.trans hp)
  have h2 : ∀ ξ : (SecSp 𝒜 h) 0, hlf C.Λ (toRN (finrank ℝ E)) (.inr e) b (C.T.rd (.inr e) ξ) p = (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).1 +
      (if b then valN (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2 (dnP p) else valP (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from C.T.rd (.inr e) ξ).2 (upP p)) := fun ξ => by
    cases b <;> rfl
  have h3 : ∀ ξ : (SecSp 𝒜 h) 0, SecSp.tot C.D ξ (polP X (.inr e) b p) = SecSp.val ξ (polP X (.inr e) b p) := fun ξ => by rw [SecSp.tot, fld_node e b _ (polar_mem_disc _ h1), zero_add]
  have h4 := (h2 ξ).symm.trans (C.T.hlf_rd (.inr e) b ξ p hp)
  have h5 := (h2 ξ').symm.trans (C.T.hlf_rd (.inr e) b ξ' p hp)
  rw [h3] at h4 h5
  rw [rd_node_fst, h0, ← rd_node_fst C e ξ'] at h4
  rw [halfVal, halfVal, ← map_sub]
  exact (congrArg _ (sub_aux (k' := _) (by rw [sub_self, add_zero]; exact h4) h5)).trans (kn_sub C _ _ _ _)

end SFT.Filler
