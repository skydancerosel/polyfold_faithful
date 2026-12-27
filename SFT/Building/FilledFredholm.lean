import SFT.Building.FilledFredholmBase
import SFT.Building.FilledFredholmConst
import SFT.Building.BuildingContractionOver
import SFT.Building.BuildingOneNeighbourhood

/-!
# The Fredholm property of the filled section near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The last step: the estimates on the core and on the necks give the form of a basic germ.

* `exists_scPlus_of_split`: for a projection `r` onto an sc-subspace with a complement of finite dimension in the smooth points, `1 - i r` raises the level.
* `exists_kernelSpace`: the kernel of a bounded linear map to a space of finite dimension, with such a projection.
* `filN_level`: the values at the centre with `x = 0` do not depend on the level.
* **`exists_hasDerivAt_filN`**: the derivative of the values at the centre is `D + Z`, `D` the linearized operator on the sections which vanish at all ends, `Z` an sc⁺-operator, which comes from `Φ - 1`.
* **`exists_isConjugateToBasicGerm_filE`**: from the estimates on the core and on the necks, in the form used in `NeckSystem.exists_constFamilyOver`, the filled section is conjugate to a basic germ.

**The linear conditions.** `filN m` is defined for all `(c, x)`; it uses a projection `Φ` onto the subspace `ker conOp` of the pairs `(n, x)` with the linear conditions, and does not see the kernel of `Φ`, a space of finite
dimension. So the estimates are made on the space of all `(c, x)`, where the linearized operator has the kernel of `Φ` in its kernel, and the source of the filled section is the subspace `E'` of the pairs `(c, x)` with the conditions.
`Φ - 1` has a range of finite dimension in the smooth points, so it changes the linearized operator by an sc⁺-operator; and the parametrices restrict to `E'` (`HasParametrices.restrict`). The theorem is stated for every
`i : E' → {(c, x)}` with a left inverse modulo operators which raise the level, so for `E'` and also for the whole space; `exists_isConjugateToBasicGerm_ker` is the case of the kernel of a map to a space of finite dimension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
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

/-! ## 1. Projections onto subspaces of finite codimension -/

/-- **`1 - i r` raises the level**, for every sc-operator `r` with `r i = 1`, `i` the inclusion of an sc-subspace with a complement of finite dimension in the smooth points. -/
theorem exists_scPlus_of_split {G : ScBanach} {K Y : Submodule ℝ (G 0)} (hs : G.IsScSplitting K Y) [FiniteDimensional ℝ K] (hK : K ≤ G.smooth) (r : ScOperator G (G.ofSubspace hs.2.1)) (hr : ∀ k, r 0 (hs.2.1.inclOp 0 k) = k) :
    ∃ Z : ScPlus G G, ∀ m x, G.incl m (Z m x) = x - hs.2.1.inclOp m (r m x) := by
  let i := hs.2.1.inclOp
  have hr' : ∀ m k, r m (i m k) = k := fun m k => ScScale.toBase_injective _ m (by rw [ScOperator.toBase_comm, ScOperator.toBase_comm]; exact hr _)
  let R : ScOperator G G := ScOperator.id G + smulSc (-1) (i.comp r)
  have hR : ∀ m x, R m x = x - i m (r m x) := fun m x => by
    change x + (-1 : ℝ) • i m (r m x) = _
    rw [neg_one_smul, sub_eq_add_neg]
  let z : ∀ m, G m →L[ℝ] G (m + 1) := fun m => (R (m + 1)).comp ((ScBanach.liftB hK (m + 1)).comp ((ContinuousLinearMap.fst ℝ K ((G.ofSubspace hs.2.1) m)).comp (ScBanach.splitScIso hK hs m).toContinuousLinearMap))
  have hz : ∀ m x, G.incl m (z m x) = x - i m (r m x) := fun m x => by
    set q := ScBanach.splitScIso hK hs m x with hq
    have h1 : i m q.2 + ScBanach.liftB hK m q.1 = x := (add_comm _ _).trans ((ScBanach.splitScIso hK hs m).symm_apply_apply x)
    have h2 : G.incl m (ScBanach.liftB hK (m + 1) q.1) = ScBanach.liftB hK m q.1 := ScScale.toBase_injective _ m (by rw [← ScScale.toBase_succ, ScBanach.toBase_liftB, ScBanach.toBase_liftB])
    change G.incl m (R (m + 1) (ScBanach.liftB hK (m + 1) q.1)) = _
    rw [R.incl_comm, h2, ← hR]
    conv_rhs => rw [← h1, map_add, hR m (i m q.2), hr', sub_self, zero_add]
  exact ⟨⟨z, fun m x => ScScale.incl_injective _ m (by
    change G.incl m (G.incl (m + 1) (z (m + 1) x)) = G.incl m (z m (G.incl m x))
    rw [hz, hz, map_sub, i.incl_comm, r.incl_comm])⟩, hz⟩

/-- **The kernel of a bounded linear map to a space of finite dimension**, as an sc-Banach space `Y` with inclusion `i`, projection `r`, and `1 - i r` raising the level. -/
theorem exists_kernelSpace {G : ScBanach} {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] (A : G 0 →L[ℝ] R) :
    ∃ (Y : ScBanach) (i : ScOperator Y G) (r : ScOperator G Y) (Z : ScPlus G G), (∀ m x, r m (i m x) = x) ∧ (∀ m x, G.incl m (Z m x) = x - i m (r m x)) ∧
      ∀ m x, x ∈ range (i m) ↔ A (G.toBase m x) = 0 := by
  obtain ⟨K, hK, hfd, hs⟩ := ScBanach.exists_split_ker (G := G) A
  obtain ⟨Z, hZ⟩ := exists_scPlus_of_split hs hK hs.symm.projOp fun k => hs.symm.proj_apply_left 0 k.2
  exact ⟨G.ofSubspace hs.2.1, hs.2.1.inclOp, hs.symm.projOp, Z, fun m x => hs.symm.proj_apply_left m x.2, hZ, fun m x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩⟩

/-! ## 2. The values at the centre -/

variable {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} {x₀ : ∀ m, secF 𝒜 h m}
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hx₀ : ∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m) (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j))
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂)
  (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)

lemma toBase_all (m : ℕ) (b : PV X) (x : CV X 𝒜 h × secF 𝒜 h m) : (AllS 𝒜 h).toBase m (b, x) = (b, (x.1, (secFS 𝒜 h).toBase m x.2)) := by
  rw [ScBanach.paramProd_toBase]
  exact Prod.ext rfl ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) rfl))

include hx₀ hχ hf hΦ in
/-- The values of `filN` on the level `m` are those of `filE`, near the centre. -/
theorem eventually_ev_filN (m : ℕ) : ∃ ε > 0, ∀ x : CV X 𝒜 h × secF 𝒜 h m, ‖x‖ < ε → ∀ y, (mapBundle 𝒜 h.free).ev le_rfl m y (filN M χ x₀ Φ f m (pv₀ X) x) =
    (mapBundle 𝒜 h.free).ev le_rfl 0 y (filE M Φ χ x₀ f (0, (x.1, (secFS 𝒜 h).toBase m x.2))) := by
  obtain ⟨ε, hε, h1⟩ := eventually_filN M Φ hx₀ hχ hf hΦ m
  refine ⟨ε, hε, fun x hx y => ?_⟩
  have h2 := (h1.self_of_nhds x hx).2
  rw [toBase_all] at h2
  exact ((mapBundle 𝒜 h.free).ev_base (hℓ := le_rfl) _ y).symm.trans (congrArg ((mapBundle 𝒜 h.free).ev le_rfl 0 y) h2)

include hx₀ hχ hf hΦ in
/-- **The values at the centre for `x = 0` do not depend on the level.** -/
theorem filN_level (m : ℕ) : ∃ ε > 0, ∀ c : CV X 𝒜 h, ‖c‖ < ε → ∀ y ∉ (endSystem δ X.hB).free.pts,
    (mapBundle 𝒜 h.free).ev le_rfl (m + 1) y (filN M χ x₀ Φ f (m + 1) (pv₀ X) (c, 0)) = (mapBundle 𝒜 h.free).ev le_rfl m y (filN M χ x₀ Φ f m (pv₀ X) (c, 0)) := by
  obtain ⟨ε, hε, h1⟩ := eventually_ev_filN M hx₀ hχ hf hΦ m
  obtain ⟨ε', hε', h2⟩ := eventually_ev_filN M hx₀ hχ hf hΦ (m + 1)
  have hn : ∀ (k : ℕ) (c : CV X 𝒜 h), ‖((c, 0) : CV X 𝒜 h × secF 𝒜 h k)‖ = ‖c‖ := fun k c => by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  refine ⟨min ε ε', lt_min hε hε', fun c hc y _ => ?_⟩
  rw [h2 (c, 0) (by rw [hn]; exact hc.trans_le (min_le_right _ _)), h1 (c, 0) (by rw [hn]; exact hc.trans_le (min_le_left _ _)), map_zero, map_zero]

variable (𝒜 h) in
/-- The inclusion `x ↦ (0, x)` of the sections which vanish at all ends. -/
def incF : ScOperator (secFS 𝒜 h) (SecSp 𝒜 h) where
  lvl m := (ContinuousLinearMap.inr ℝ (NPar X.B) (secM 𝒜 h m)).comp ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (mapBundle 𝒜 h).nodVal (secF 𝒜 h m)))
  incl_comm m x := Prod.ext rfl ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)).incl_comm m (0, x))

variable (𝒜 h) in
/-- The projection `(n, x) ↦ x`. -/
def sndF : ScOperator (SecSp 𝒜 h) (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) := ⟨fun m => ContinuousLinearMap.snd ℝ (NPar X.B) (secM 𝒜 h m), fun _ _ => rfl⟩

include hχ in
/-- On the line `t ↦ (0, (0, t x))` the points are `lineK`. -/
theorem srcE_line (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (C : SecCoord X 𝒜 h) (x : secF 𝒜 h 0) (t : ℝ) : srcE M χ x₀ Φ (0, (0, t • x)) = lineK (Φ 0 (incF 𝒜 h 0 x)) t := by
  have h1 : shF M χ x₀ 0 (0 : CV X 𝒜 h) (t • x) = t • x := by
    refine Eq.trans (congrArg (fun w : secF 𝒜 h 0 => HSub.hSub (α := secF 𝒜 h 0) (β := secF 𝒜 h 0) w (x₀ 0)) ?_) (add_sub_cancel_right (t • x) (x₀ 0))
    have h2 : thB (0 : CV X 𝒜 h) = 0 := funext fun j => by cases j <;> rfl
    rw [h2]
    exact ((pairSystem (h := h) 𝒯).linAction_secShear M hχ).zero 0 _
  have h3 : mkM 𝒜 h 0 (nL ((0 : PV X), (0 : CV X 𝒜 h)), secV M χ x₀ 0 (0 : CV X 𝒜 h) (t • x)) = t • incF 𝒜 h 0 x := by
    rw [← map_smul]
    refine Prod.ext (map_zero nL) ?_
    change splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (0, shF M χ x₀ 0 (0 : CV X 𝒜 h) (t • x)) = _
    rw [h1]; rfl
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  change Φ 0 (SecSp.cen 𝒜 h X.v₀ + mkM 𝒜 h 0 (nL ((0 : PV X), (0 : CV X 𝒜 h)), secV M χ x₀ 0 (0 : CV X 𝒜 h) (t • x))) = (kcen X 𝒜 h).1.2.2 + t • Φ 0 (incF 𝒜 h 0 x)
  rw [h3, map_add, map_smul, proj_cen C hΦ]; rfl

/-- The sum of two sc⁺-operators. -/
def addPlus {G G' : ScBanach} (Z Z' : ScPlus G G') : ScPlus G G' :=
  ⟨fun m => Z m + Z' m, fun m x => by
    rw [_root_.add_apply, _root_.add_apply, map_add]
    exact congrArg₂ (· + ·) (Z.incl_comm m x) (Z'.incl_comm m x)⟩

lemma addPlus_apply {G G' : ScBanach} (Z Z' : ScPlus G G') (m : ℕ) (x : G m) : (addPlus Z Z').toScOperator m x = Z.toScOperator m x + Z'.toScOperator m x :=
  map_add (G'.incl m) (Z m x) (Z' m x)

variable (X 𝒜 h) in
/-- The centre is a smooth point. -/
theorem kcen_smooth : kcen X 𝒜 h ∈ (KSrc X 𝒜 h).smooth := by
  have h1 : (cen X 𝒜 h : (PSrc X 𝒜 h) 0) ∈ (PSrc X 𝒜 h).smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun m => ⟨((0, 0, (ZSp.par X.v₀, 0)), 0), ?_⟩
    refine (ScBanach.prod_toBase _ _ m _).trans (Prod.ext ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _)
      ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) (map_zero _))))))) (ScBanach.const_toBase _ m _))
  exact (isScSmooth_projK 0).mem_smooth (mem_univ _) h1

set_option maxHeartbeats 1000000 in
include hx₀ hχ hf hΦ in
/-- **The derivative of the values at the centre** in the direction of the sections is `D + Z`; `D` is the linearized operator on the sections which vanish at all ends, and `Z` is an sc⁺-operator. -/
theorem exists_hasDerivAt_filN (hpar : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hb : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth)
    {D₀ : ScOperator (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)}
    (hD : ∀ m v y, (mapBundle 𝒜 h.free).ev le_rfl m y (D₀ m v) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m z v) y) :
    ∃ Z : ScPlus (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl), ∀ m (x : secF 𝒜 h m), ∀ y ∉ (endSystem δ X.hB).free.pts,
      HasDerivAt (fun t : ℝ => (mapBundle 𝒜 h.free).ev le_rfl m y (filN M χ x₀ Φ f m (pv₀ X) (0, t • x))) ((mapBundle 𝒜 h.free).ev le_rfl m y (D₀ m x + Z.toScOperator m x)) 0 := by
  obtain ⟨T, hT⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) le_rfl
  obtain ⟨R, hR⟩ := exists_scPlus_of_split (splitting_con X 𝒜 h) (conCompl_le X 𝒜 h) Φ hΦ
  let I : ScIso ((mapBundle 𝒜 h.free).sp 2 le_rfl) ((mapBundle 𝒜 h).sp 2 le_rfl) := (mapBundle 𝒜 h).formsFree le_rfl
  let A : ScOperator (SecSp 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl) := I.symm.toScOperator.comp (T.comp (sndF 𝒜 h))
  let Z : ScPlus (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl) :=
    ⟨fun m => -((A (m + 1)).comp ((R m).comp (incF 𝒜 h m))), fun m x => by
      change ((mapBundle 𝒜 h.free).sp 2 le_rfl).incl (m + 1) (-(A (m + 1 + 1) (R (m + 1) (incF 𝒜 h (m + 1) x)))) = -(A (m + 1) (R m (incF 𝒜 h m ((secFS 𝒜 h).incl m x))))
      rw [map_neg, A.incl_comm, ← (incF 𝒜 h).incl_comm]
      exact congrArg (fun w => -(A (m + 1) w)) (R.incl_comm m _)⟩
  have evA : ∀ m ξ y, (mapBundle 𝒜 h.free).ev le_rfl m y (A m ξ) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (sndF 𝒜 h m ξ)) y := fun m ξ y => by
    have h1 := (mapBundle 𝒜 h).formsFree_ev le_rfl m (A m ξ) y
    have h2 : (mapBundle 𝒜 h).formsFree le_rfl m (A m ξ) = T m (sndF 𝒜 h m ξ) := (I m).apply_symm_apply _
    rw [h2, hT] at h1
    exact h1.symm
  have hD' : ∀ m x, D₀ m x = A m (incF 𝒜 h m x) := fun m x => EndBundle.ev_inj (B := mapBundle 𝒜 h.free) fun y => by
    rw [hD, evA]
    refine (cr_free (B := mapBundle 𝒜 h) _ _ y).trans ?_
    refine congrArg (fun g => (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) g y) (funext fun z => ?_)
    refine Eq.symm ((splitNodes_sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m 0 x z).trans ?_)
    rw [map_zero]; exact add_zero _
  have hsum : ∀ m x, D₀ m x + Z.toScOperator m x = A m (kerIncl X 𝒜 h m (Φ m (incF 𝒜 h m x))) := fun m x => by
    have h1 : Z.toScOperator m x = -(A m (incF 𝒜 h m x - kerIncl X 𝒜 h m (Φ m (incF 𝒜 h m x)))) := by
      change ((mapBundle 𝒜 h.free).sp 2 le_rfl).incl m (-(A (m + 1) (R m (incF 𝒜 h m x)))) = _
      rw [map_neg, A.incl_comm, hR]; rfl
    rw [hD', h1, map_sub]; abel
  -- the term of order zero from the value at the centre
  obtain ⟨Z₁, hZ₁⟩ := hf.exists_hasDerivAt_line hs hb
  let N : ScOperator (secFS 𝒜 h) (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) := (sndF 𝒜 h).comp ((kerIncl X 𝒜 h).comp (Φ.comp (incF 𝒜 h)))
  let Z₂ : ScPlus (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl) :=
    ⟨fun m => (I.symm.toScOperator (m + 1)).comp ((Z₁ m).comp (N m)), fun m x => by
      change ((mapBundle 𝒜 h.free).sp 2 le_rfl).incl (m + 1) (I.symm.toScOperator (m + 1 + 1) (Z₁ (m + 1) (N (m + 1) x))) = I.symm.toScOperator (m + 1) (Z₁ m (N m ((secFS 𝒜 h).incl m x)))
      rw [I.symm.toScOperator.incl_comm, ← N.incl_comm]
      exact congrArg (I.symm.toScOperator (m + 1)) (Z₁.incl_comm m _)⟩
  refine ⟨addPlus Z Z₂, fun m x y hy => ?_⟩
  have hy' : y ∉ (endSystem δ X.hB).pts := fun h1 => hy ((EndSystem.free_pts (endSystem δ X.hB)).symm ▸ h1)
  set k := Φ 0 (incF 𝒜 h 0 ((secFS 𝒜 h).toBase m x)) with hk
  have hkm : (kerSp X 𝒜 h).toBase m (Φ m (incF 𝒜 h m x)) = k := by rw [Φ.toBase_comm, (incF 𝒜 h).toBase_comm]
  have h1 := hZ₁ k ((hpar _).trans rfl) y hy'
  have e0 : (mapBundle 𝒜 h.free).ev le_rfl m y (D₀ m x + Z.toScOperator m x) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val (kerIncl X 𝒜 h 0 k)) y := by
    rw [hsum, evA]
    refine congrArg (fun g => (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) g y) (funext fun z => ?_)
    rw [← hkm, ← (kerIncl X 𝒜 h).toBase_comm, SecSp.val]
    refine (sev_base (isMatched_mapBundle 𝒜 h) (hℓ := Nat.le_succ 2) (sndF 𝒜 h m (kerIncl X 𝒜 h m (Φ m (incF 𝒜 h m x)))) z).symm.trans ?_
    exact congrArg (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 z) ((sndF 𝒜 h).toBase_comm m _)
  have e2 : (mapBundle 𝒜 h.free).ev le_rfl m y (Z₂.toScOperator m x) = (mapBundle 𝒜 h).ev le_rfl 1 y (Z₁ 0 (SecSp.sect (kerIncl X 𝒜 h 0 k))) := by
    have a0 : (mapBundle 𝒜 h.free).ev le_rfl m y (Z₂.toScOperator m x) = (mapBundle 𝒜 h.free).ev le_rfl (m + 1) y (Z₂ m x) :=
      ((mapBundle 𝒜 h.free).ev_base (m := m) _ y).symm.trans ((mapBundle 𝒜 h.free).ev_base (m := m + 1) (Z₂ m x) y)
    have a1 : (mapBundle 𝒜 h.free).ev le_rfl (m + 1) y (Z₂ m x) = (mapBundle 𝒜 h).ev le_rfl (m + 1) y (Z₁ m (N m x)) :=
      ((mapBundle 𝒜 h).formsFree_ev le_rfl (m + 1) _ y).symm.trans (congrArg ((mapBundle 𝒜 h).ev le_rfl (m + 1) y) ((I (m + 1)).apply_symm_apply _))
    have a2 : (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).toBase m (N m x) = SecSp.sect (kerIncl X 𝒜 h 0 k) := N.toBase_comm m x
    have a3 : ((mapBundle 𝒜 h).sp 2 le_rfl).toBase (m + 1) (Z₁ m (N m x)) = ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (Z₁ 0 (SecSp.sect (kerIncl X 𝒜 h 0 k))) := by
      rw [← a2, ← Z₁.toBase_comm]; exact ((mapBundle 𝒜 h).sp 2 le_rfl).shift_toBase m _
    rw [a0, a1, ← (mapBundle 𝒜 h).ev_base, a3, (mapBundle 𝒜 h).ev_base]
  have e1 : (mapBundle 𝒜 h.free).ev le_rfl m y (D₀ m x + (Z.toScOperator m x + Z₂.toScOperator m x)) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (SecSp.val (kerIncl X 𝒜 h 0 k)) y +
      (mapBundle 𝒜 h).ev le_rfl 1 y (Z₁ 0 (SecSp.sect (kerIncl X 𝒜 h 0 k))) := by
    rw [← add_assoc, map_add, e0, e2]
  rw [addPlus_apply, e1]
  refine h1.congr_of_eventuallyEq ?_
  obtain ⟨ε, hε, h2⟩ := eventually_ev_filN M hx₀ hχ hf hΦ m
  have h3 : Tendsto (fun t : ℝ => ‖((0, t • x) : CV X 𝒜 h × secF 𝒜 h m)‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => ‖((0, t • x) : CV X 𝒜 h × secF 𝒜 h m)‖ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h3.eventually_lt_const hε] with t ht
  rw [h2 _ ht y]
  have h4 : filE M Φ χ x₀ f (0, (0, (secFS 𝒜 h).toBase m (t • x))) = (I 0).symm (f (lineK k t)) := by
    rw [map_smul, filE, srcE_line M hχ hΦ C]
    have h5 : -thB (0 : CV X 𝒜 h) = 0 := funext fun j => by cases j <;> exact neg_zero
    exact (congrArg (fun l => (pairSystem (h := h) 𝒯).formShear M χ l 0 ((I 0).symm (f (lineK k t)))) h5).trans (((pairSystem (h := h) 𝒯).linAction_formShear M hχ).zero 0 _)
  change (mapBundle 𝒜 h.free).ev le_rfl 0 y (filE M Φ χ x₀ f (0, (0, (secFS 𝒜 h).toBase m (t • x)))) = _
  rw [h4]
  exact ((mapBundle 𝒜 h).formsFree_ev le_rfl 0 _ y).symm.trans (congrArg (evM 𝒜 h y) ((I 0).apply_symm_apply _))

/-! ## 3. The assembly -/

variable {V : Pr X.B → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)] {Ct : ∀ j, Set (V j)}
  {L : ∀ j, V j → ScOperator (pairSc (2 + 1) ((pairSystem (h := h) 𝒯).δ j) ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j) (Option (Fin (finrank ℝ E))))
    (pairSc 2 ((pairSystem (h := h) 𝒯).δ j) ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j) (Option (Fin (finrank ℝ E))))}
  {e : PV X →L[ℝ] ∀ j, V j}

/-- A linear map between spaces of finite dimension as an sc-operator. -/
def cOp {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (l : V →L[ℝ] W) : ScOperator (ScBanach.const V) (ScBanach.const W) := ⟨fun _ => l, fun _ _ => rfl⟩

/-- The restriction to a subspace `i : E' → {(c, x)}`, with the parameters. -/
def withPar {E' : ScBanach} (i : ScOperator E' (VarS 𝒜 h)) : ScOperator (ScBanach.paramProd (PV X) E') (AllS 𝒜 h) :=
  ⟨fun m => (ContinuousLinearMap.id ℝ (PV X)).prodMap (i m), fun m x => Prod.ext rfl (i.incl_comm m x.2)⟩

/-- The section `c ↦ -Sh_{-ϑ} w`, for a fixed form `w`. -/
def shP (χ : Pr X.B → ℝ → ℝ) (w : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (c : CV X 𝒜 h) : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 :=
  -(pairSystem (h := h) 𝒯).formShear M χ (-thB c) 0 (((mapBundle 𝒜 h).formsFree le_rfl 0).symm w)

theorem filE_const (w : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (q : (AllS 𝒜 h) 0) : filE M Φ χ x₀ (fun _ => w) q = -shP M χ w q.2.1 := (neg_neg _).symm

include hχ in
theorem isScSmooth_shP {w : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hw : w ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth) :
    IsScSmooth (E := ScBanach.const (CV X 𝒜 h)) (F := (mapBundle 𝒜 h.free).sp 2 le_rfl) univ (shP M χ w) := by
  let I : ScIso ((mapBundle 𝒜 h.free).sp 2 le_rfl) ((mapBundle 𝒜 h).sp 2 le_rfl) := (mapBundle 𝒜 h).formsFree le_rfl
  have hd := isScDomain_univ (ScBanach.const (CV X 𝒜 h))
  have hw' : (I 0).symm w ∈ ((mapBundle 𝒜 h.free).sp 2 le_rfl).smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨z, hz⟩ := (ScScale.mem_smooth_iff _).1 hw m
    exact ⟨(I m).symm z, by rw [I.symm_toBase_comm, hz]⟩
  have h1 := isScSmooth_family_comp hd isOpen_univ ((pairSystem (h := h) 𝒯).linAction_formShear M hχ).fam ((cOp (-(thL (X := X) (𝒜 := 𝒜) (h := h)))).isScSmooth hd) (isScSmooth_const_of_mem_smooth (G := ScBanach.const (CV X 𝒜 h)) hd hw') fun _ _ => mem_univ _
  exact IsScSmooth.comp hd (isScDomain_univ _) ((smulSc (-1) (ScOperator.id ((mapBundle 𝒜 h.free).sp 2 le_rfl))).isScSmooth (isScDomain_univ _)) h1 (fun _ _ => mem_univ _) |>.congr hd fun c _ => neg_one_smul ℝ _

set_option maxHeartbeats 1000000 in
include hx₀ hχ hf hΦ in
/-- **From the estimates to the basic germ.** Let `f` satisfy the conditions `IsReadSection`, let the building be one of every class of the weight sequence, and let `Φ` be a projection
onto `ker conOp` which keeps the parameters. If on every level `filN m` has the estimate on the core, and on every neck the form `NeckEstimateOver`, for some `σ ≥ σ₀`, then for every sc-operator `i : E' → {(c, x)}` with
a left inverse `r`, `1 - i r` raising the level, and for every smooth point `w`, the filled section of `f - w`, `(b, z) ↦ filE f (b, i z) - filE w (b, i z)`, minus its value at the centre is near the centre conjugate to a basic germ.
With `w = f(kcen)` the value at the centre is `0`. -/
theorem exists_isConjugateToBasicGerm_filE (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hpar : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
    (hG : ∀ j, GluingFamily ((pairSystem (h := h) 𝒯).𝒯 j) (Ct j) (L j)) (he : ∀ b ∈ pvQ X, e b ∈ univ.pi Ct) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → (∀ m, (pairSystem (h := h) 𝒯).CoreEstimate (hℓ := le_rfl) (mapBundle 𝒜 h).isMatched_free (pv₀ X) σ m (filN M χ x₀ Φ f m)) →
      (∀ m j, (pairSystem (h := h) 𝒯).NeckEstimateOver M Ct L he (pv₀ X) σ m j (filN M χ x₀ Φ f m)) →
      ∀ {E' : ScBanach} (i : ScOperator E' (VarS 𝒜 h)) (r : ScOperator (VarS 𝒜 h) E'), (∀ m x, r m (i m x) = x) → ∀ Z : ScPlus (VarS 𝒜 h) (VarS 𝒜 h), (∀ m x, (VarS 𝒜 h).incl m (Z m x) = x - i m (r m x)) →
        ∀ w ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth, ∃ O : Set ((ScBanach.paramProd (PV X) E') 0), IsOpen O ∧ (0 : (ScBanach.paramProd (PV X) E') 0) ∈ O ∧
          IsConjugateToBasicGerm (withPar i 0 ⁻¹' domE M Φ χ x₀ W ∩ O) fun u => (filE M Φ χ x₀ f (withPar i 0 u) - filE M Φ χ x₀ (fun _ => w) (withPar i 0 u)) - (filE M Φ χ x₀ f 0 - filE M Φ χ x₀ (fun _ => w) 0) := by
  have hA := isZeroOrder_mapTerm 𝒜 h.free
  obtain ⟨D₀, hD⟩ := exists_crOp (B := mapBundle 𝒜 h.free) (mapBundle 𝒜 h).isMatched_free hA le_rfl
  have hho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u := IsBuilding.hasOrbitEnds hB _
  have hF := (isScFredholm_of_ends (mapBundle 𝒜 h).isMatched_free hA le_rfl (isAsymptotic_free 𝒜 h hho) hD).1
  obtain ⟨Z₀, hZ₀⟩ := exists_hasDerivAt_filN M hx₀ hχ hf hΦ hpar (rest_smooth hB) ((hf.smooth 0).mem_smooth ⟨hf.cen_mem, fun _ => le_refl (0 : ℝ)⟩ (kcen_smooth X 𝒜 h)) hD
  have h00 : (0 : PV X) ∈ pvQ X := (pv₀ X).2
  obtain ⟨σ₀, hσ₀⟩ := (pairSystem (h := h) 𝒯).exists_constFamilyOver (C := CV X 𝒜 h) M he hG isPartialQuadrant_pvQ D₀ Z₀ (pv₀ X) rfl
  refine ⟨σ₀, fun σ hσ hcore hneck E' i r hri Z hZ w hw => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := hσ₀ σ hσ (fun m => filN M χ x₀ Φ f m) (filN_level M hx₀ hχ hf hΦ) hZ₀ hcore hneck
  obtain ⟨O₁, hO₁, hO₁0, hpm⟩ := (pairSystem (h := h) 𝒯).exists_hasParametrices le_rfl M hG hD hF (mem_free_Γ _)
  have hpm' : HasParametrices (fun b : ↥(pvQ X) => ((pairSystem (h := h) 𝒯).necks M L).op D₀ 0 (e b)) {b | b.1 ∈ e ⁻¹' O₁} := HasParametrices.of_forall fun q hq =>
    (hpm.mono (V' := {NeckSystem.baseMap Ct he q}) (singleton_subset_iff.2 hq)).comap (θ := NeckSystem.baseMap Ct he) (NeckSystem.continuous_baseMap Ct he).continuousAt (Eventually.of_forall fun _ => rfl)
  have hdom := isRelOpen_domE M Φ hx₀ hχ hf.isOpen
  have hc : Continuous (withPar i 0) := (withPar i 0).continuous
  have hU : IsRelOpenInQuadrant (ScBanach.paramProd (PV X) E') (pvQ X ×ˢ univ) (withPar i 0 ⁻¹' domE M Φ χ x₀ W) := by
    obtain ⟨O, hO, hUO⟩ := hdom.relOpen
    exact ⟨isPartialQuadrant_pvQ.prod_univ _, _, hO.preimage hc, by rw [hUO, preimage_inter]; rfl⟩
  have hsm : IsScSmooth (E := ScBanach.paramProd (PV X) E') (F := (mapBundle 𝒜 h.free).sp 2 le_rfl) (withPar i 0 ⁻¹' domE M Φ χ x₀ W) fun u => filE M Φ χ x₀ f (withPar i 0 u) :=
    IsScSmooth.comp hU.isScDomain hdom.isScDomain (isScSmooth_filE M Φ hx₀ hχ hf) ((withPar i).isScSmooth hU.isScDomain) fun _ hu => hu
  have h0U : (0 : (ScBanach.paramProd (PV X) E') 0) ∈ withPar i 0 ⁻¹' domE M Φ χ x₀ W := by
    obtain ⟨ε, hε, h1⟩ := eventually_filN M Φ hx₀ hχ hf hΦ 0
    have h2 := (h1.self_of_nhds 0 (by rw [norm_zero]; exact hε)).1
    rw [mem_preimage, map_zero]; exact h2
  let p := shP M χ w
  have hp := isScSmooth_shP M hχ hw
  have hwp : ∀ q : (AllS 𝒜 h) 0, filE M Φ χ x₀ (fun _ => w) q = -p q.2.1 := filE_const M w
  let fst' : ScOperator (ScBanach.paramProd (PV X) E') (ScBanach.const (CV X 𝒜 h)) := (ScBanach.fstOp (ScBanach.const (CV X 𝒜 h)) (secFS 𝒜 h)).comp (i.comp ⟨fun m => ContinuousLinearMap.snd ℝ (PV X) (E' m), fun _ _ => rfl⟩)
  have hsm' : IsScSmooth (E := ScBanach.paramProd (PV X) E') (F := (mapBundle 𝒜 h.free).sp 2 le_rfl) (withPar i 0 ⁻¹' domE M Φ χ x₀ W) fun u => filE M Φ χ x₀ f (withPar i 0 u) - filE M Φ χ x₀ (fun _ => w) (withPar i 0 u) :=
    (hsm.add hU.isScDomain (IsScSmooth.comp hU.isScDomain (isScDomain_univ _) hp (fst'.isScSmooth hU.isScDomain) fun _ _ => mem_univ _)).congr hU.isScDomain fun u _ => by
      rw [hwp, sub_neg_eq_add]; rfl
  have key := hk1.isConjugateToBasicGerm_of_subspace_add isPartialQuadrant_pvQ h00 (hO₁.preimage e.continuous) (by rw [mem_preimage, map_zero]; exact hO₁0) hpm' hp i r hri (fun m => Z m) hZ hU h0U hsm'
    (fun m => filN M χ x₀ Φ f m) hk2 fun m => ?_
  · obtain ⟨O, h1, h2, h3⟩ := key
    refine ⟨O, h1, h2, ?_⟩
    rwa [map_zero] at h3
  · obtain ⟨ε, hε, h1⟩ := eventually_filN M Φ hx₀ hχ hf hΦ m
    have h2 : Tendsto (fun x : E' m => ‖i m x‖) (𝓝 0) (𝓝 0) := by simpa using ((i m).continuous.norm).tendsto 0
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually_lt_const hε)
    refine ⟨ρ, hρ, h1.mono fun b hb x hx => levelMap_eq_of_toBase_eq ?_⟩
    have h4 := (hb (i m x) (h3 (by rw [dist_zero_right]; exact hx))).2.trans (congrArg (filE M Φ χ x₀ f) ((withPar i).toBase_comm m (b.1, x)))
    have h5 : ((mapBundle 𝒜 h.free).sp 2 le_rfl).toBase m (levelMap (E := ScBanach.const (CV X 𝒜 h)) (F := (mapBundle 𝒜 h.free).sp 2 le_rfl) p m (i m x).1) = p (i m x).1 :=
      ((hp 1).isSc0.toBase_levelMap (x := ((i m x).1 : (ScBanach.const (CV X 𝒜 h)) m)) (mem_univ _)).trans (congrArg p (ScBanach.const_toBase _ m _))
    have h6 : (withPar i 0 ((ScBanach.paramProd (PV X) E').toBase m (b.1, x))).2.1 = (i m x).1 := by
      rw [← (withPar i).toBase_comm m (b.1, x)]
      exact congrArg (fun q : (AllS 𝒜 h) 0 => q.2.1) (toBase_all m b.1 (i m x))
    refine (map_add (((mapBundle 𝒜 h.free).sp 2 le_rfl).toBase m) _ _).trans ?_
    refine (congrArg₂ (· + ·) h4 h5).trans ?_
    refine (sub_neg_eq_add _ _).symm.trans (congrArg (filE M Φ χ x₀ f (withPar i 0 ((ScBanach.paramProd (PV X) E').toBase m (b.1, x))) - ·) ?_)
    exact (congrArg (fun c => -p c) h6).symm.trans (hwp _).symm

set_option maxHeartbeats 1000000 in
include hx₀ hχ hf hΦ in
/-- **The case of a kernel.** `A` is a bounded linear map on the space of all `(c, x)` to a space of finite dimension, for example the linear conditions. The kernel of `A` is the image of an sc-Banach space `E'`, and under the conditions of
`exists_isConjugateToBasicGerm_filE` the filled section of `f - w` on `E'` minus its value at the centre is near the centre conjugate to a basic germ. -/
theorem exists_isConjugateToBasicGerm_ker (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hpar : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
    (hG : ∀ j, GluingFamily ((pairSystem (h := h) 𝒯).𝒯 j) (Ct j) (L j)) (he : ∀ b ∈ pvQ X, e b ∈ univ.pi Ct) {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] (A : (VarS 𝒜 h) 0 →L[ℝ] R) :
    ∃ (E' : ScBanach) (i : ScOperator E' (VarS 𝒜 h)) (σ₀ : ℝ), (∀ m, Injective (i m)) ∧ (∀ m x, x ∈ range (i m) ↔ A ((VarS 𝒜 h).toBase m x) = 0) ∧ ∀ σ, σ₀ ≤ σ →
      (∀ m, (pairSystem (h := h) 𝒯).CoreEstimate (hℓ := le_rfl) (mapBundle 𝒜 h).isMatched_free (pv₀ X) σ m (filN M χ x₀ Φ f m)) →
      (∀ m j, (pairSystem (h := h) 𝒯).NeckEstimateOver M Ct L he (pv₀ X) σ m j (filN M χ x₀ Φ f m)) →
        ∀ w ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth, ∃ O : Set ((ScBanach.paramProd (PV X) E') 0), IsOpen O ∧ (0 : (ScBanach.paramProd (PV X) E') 0) ∈ O ∧
          IsConjugateToBasicGerm (withPar i 0 ⁻¹' domE M Φ χ x₀ W ∩ O) fun u => (filE M Φ χ x₀ f (withPar i 0 u) - filE M Φ χ x₀ (fun _ => w) (withPar i 0 u)) - (filE M Φ χ x₀ f 0 - filE M Φ χ x₀ (fun _ => w) 0) := by
  obtain ⟨E', i, r, Z, h1, h2, h3⟩ := exists_kernelSpace A
  obtain ⟨σ₀, h4⟩ := exists_isConjugateToBasicGerm_filE M hx₀ hχ hf hΦ hB hpar hG he
  exact ⟨E', i, σ₀, fun m => LeftInverse.injective (g := r m) (h1 m), h3, fun σ hσ h5 h6 => h4 σ hσ h5 h6 i r h1 Z h2⟩

end SFT.Filler
