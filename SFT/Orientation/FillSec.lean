import SFT.Orientation.NeckChoice

/-!
# The linearization of the filled section near a building, on the sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 1.1.15 and 3.1.11.

The filled section `f` has the variables `(r, a, k, v)`. In the variables of the patching it is, up to a contraction, the operator `D + ∑_n η'_n (L_n(b_n) - L_n(0)) ρ_n` on the sections which vanish at all ends.

* `secJ Φ`: the inclusion `x ↦ ((0, 0, Φ(0, x)), 0)` of these sections; `finiteDimensional_secJ`, `finiteDimensional_secRest`: it is inverse to the restriction `secRest` up to operators of finite rank.
* `pvL`: the parameters `(r, (c^x, c^y), a)` of the necks of a point.
* **`tendsto_scDeriv_secJ`**: at points `v → 0` with the twists of the building, `Df(v) J` is near the patched operator with the parameters `pvL v`, in the operator norm.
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

open SFT SFT.Orientation BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-! ## 1. The inclusion of the sections -/

/-- **The inclusion of the sections which vanish at all ends**, for a projection `Φ` onto the kernel of the linear conditions. -/
def secJ (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) : secF 𝒜 h 0 →L[ℝ] (KSrc X 𝒜 h) 0 := kIn X 𝒜 h ∘L Φ 0 ∘L incF 𝒜 h 0

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

theorem kerIncl_of_con (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) {ξ : (SecSp 𝒜 h) 0} (hξ : conMap 𝒜 h X.K ξ = 0) : kerIncl X 𝒜 h 0 (Φ 0 ξ) = ξ := by
  have h1 := kerIncl_proj hξ
  conv_lhs => rw [← h1, hΦ]
  exact h1

/-- On the sections which satisfy the linear conditions, `secRest` is a left inverse of `J`. -/
theorem secRest_secJ (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) {x : secF 𝒜 h 0} (hx : conMap 𝒜 h X.K (incF 𝒜 h 0 x) = 0) : secRest X 𝒜 h (secJ Φ x) = x := by
  change ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (kerIncl X 𝒜 h 0 (Φ 0 (incF 𝒜 h 0 x))).2).2 = x
  rw [kerIncl_of_con hΦ hx]
  exact congrArg Prod.snd ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm_apply_apply (0, x))

/-- An operator which vanishes on the kernel of a map to a space of finite dimension has finite rank. -/
theorem finiteDimensional_range_of_ker {V₁ V₂ K : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (R : V₁ →ₗ[ℝ] V₂) (ρ : V₁ →ₗ[ℝ] K) (h : ∀ x, ρ x = 0 → R x = 0) :
    FiniteDimensional ℝ (LinearMap.range R) := by
  have : FiniteDimensional ℝ (V₁ ⧸ LinearMap.ker ρ) := ρ.quotKerEquivRange.symm.finiteDimensional
  refine Module.Finite.of_surjective ((LinearMap.ker ρ).liftQ R.rangeRestrict fun x hx => Subtype.ext (h x hx)) ?_
  rintro ⟨_, x, rfl⟩
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem finiteDimensional_secRest (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) :
    FiniteDimensional ℝ (LinearMap.range ((ContinuousLinearMap.id ℝ (secF 𝒜 h 0) - secRest X 𝒜 h ∘L secJ Φ : secF 𝒜 h 0 →L[ℝ] secF 𝒜 h 0) : secF 𝒜 h 0 →ₗ[ℝ] secF 𝒜 h 0)) := by
  refine finiteDimensional_range_of_ker _ (conMap 𝒜 h X.K ∘L incF 𝒜 h 0).toLinearMap fun x hx => ?_
  change x - secRest X 𝒜 h (secJ Φ x) = 0
  rw [secRest_secJ hΦ hx, sub_self]

variable (𝒜 h) in
/-- The parameters and the values at the nodes. -/
def nodPart : (SecSp 𝒜 h) 0 →L[ℝ] NPar X.B × (mapBundle 𝒜 h).nodVal :=
  (ContinuousLinearMap.fst ℝ (NPar X.B) (secM 𝒜 h 0)).prod (ContinuousLinearMap.fst ℝ (mapBundle 𝒜 h).nodVal (secF 𝒜 h 0) ∘L ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm : _ →L[ℝ] _) ∘L ContinuousLinearMap.snd ℝ (NPar X.B) (secM 𝒜 h 0))

variable (X 𝒜 h) in
/-- The variables of finite dimension `(r, a, v)`, `n`, and the values at the nodes. -/
def finPart : (KSrc X 𝒜 h) 0 →ₗ[ℝ] ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × X.𝓕.DefPar) × (NPar X.B × (mapBundle 𝒜 h).nodVal) where
  toFun p := ((p.1.1, p.1.2.1, p.2), nodPart 𝒜 h (kerIncl X 𝒜 h 0 p.1.2.2))
  map_add' p q := Prod.ext rfl (map_add (nodPart 𝒜 h ∘L kerIncl X 𝒜 h 0) p.1.2.2 q.1.2.2)
  map_smul' c p := Prod.ext rfl (map_smul (nodPart 𝒜 h ∘L kerIncl X 𝒜 h 0) c p.1.2.2)

theorem secJ_secRest (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) {p : (KSrc X 𝒜 h) 0} (hp : finPart X 𝒜 h p = 0) : secJ Φ (secRest X 𝒜 h p) = p := by
  obtain ⟨⟨r, a, k⟩, v⟩ := p
  obtain rfl : r = 0 := congrArg (fun q => q.1.1) hp
  obtain rfl : a = 0 := congrArg (fun q => q.1.2.1) hp
  obtain rfl : v = 0 := congrArg (fun q => q.1.2.2) hp
  have h1 : (kerIncl X 𝒜 h 0 k).1 = 0 := congrArg (fun q => q.2.1) hp
  have h2 : ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (kerIncl X 𝒜 h 0 k).2).1 = 0 := congrArg (fun q => q.2.2) hp
  have h3 : incF 𝒜 h 0 (secRest X 𝒜 h ((0, 0, k), 0)) = kerIncl X 𝒜 h 0 k := by
    refine Prod.ext h1.symm ?_
    have h4 : (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (kerIncl X 𝒜 h 0 k).2 = (0, secRest X 𝒜 h ((0, 0, k), 0)) := Prod.ext h2 rfl
    exact ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm_apply_eq.1 h4).symm
  change (((0 : Fin X.B.top → ℝ), (0 : FloorNode X.B → ℂ), Φ 0 (incF 𝒜 h 0 (secRest X 𝒜 h ((0, 0, k), 0)))), (0 : X.𝓕.DefPar)) = _
  rw [h3, hΦ]

theorem finiteDimensional_secJ (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) :
    FiniteDimensional ℝ (LinearMap.range ((ContinuousLinearMap.id ℝ ((KSrc X 𝒜 h) 0) - secJ Φ ∘L secRest X 𝒜 h : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0) : (KSrc X 𝒜 h) 0 →ₗ[ℝ] (KSrc X 𝒜 h) 0)) := by
  refine finiteDimensional_range_of_ker _ (finPart X 𝒜 h) fun x hx => ?_
  change x - secJ Φ (secRest X 𝒜 h x) = 0
  rw [secJ_secRest hΦ hx, sub_self]

/-! ## 2. The parameters of the necks -/

variable (X 𝒜 h) in
/-- **The parameters of the necks** `(r, (c^x, c^y), a)` of a point. -/
def pvL (v : (KSrc X 𝒜 h) 0) : PV X := (v.1.1, ((fun z => (((kerIncl X 𝒜 h 0 v.1.2.2).1.1 z).1, ((kerIncl X 𝒜 h 0 v.1.2.2).1.1 z).2.1)), v.1.2.1))

variable (X 𝒜 h) in
/-- The twist of a point at an interface pair. -/
def twL (v : (KSrc X 𝒜 h) 0) (z : IfacePair X.B) : ℝ := ((kerIncl X 𝒜 h 0 v.1.2.2).1.1 z).2.2.2

/-! ## 3. The comparison -/

variable {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} {x₀ : ∀ m, secF 𝒜 h m}
  (hx₀ : ∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m) (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)

include hχ in
/-- Without a twist there is no shear. -/
theorem shF_of_thB {c : CV X 𝒜 h} (hc : thB c = 0) (x : secF 𝒜 h 0) : shF M χ x₀ 0 c x = x := by
  refine sub_eq_iff_eq_add.2 ?_
  rw [hc]
  exact ((pairSystem (h := h) 𝒯).linAction_secShear M hχ).zero 0 _

include hχ in
theorem secV_add_line {c : CV X 𝒜 h} (hc : thB c = 0) (x y : secF 𝒜 h 0) (t : ℝ) :
    secV M χ x₀ 0 c (x + t • y) = secV M χ x₀ 0 c x + t • splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (0, y) := by
  rw [secV, secV, shF_of_thB M hχ hc, shF_of_thB M hχ hc, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext ?_ rfl)
  change _ = c.2.2.2 + t • (0 : (mapBundle 𝒜 h).nodVal)
  rw [smul_zero, add_zero]

theorem mkM_add_line (m : NPar X.B) (a : secM 𝒜 h 0) (y : secF 𝒜 h 0) (t : ℝ) :
    mkM 𝒜 h 0 (m, a + t • splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (0, y)) = mkM 𝒜 h 0 (m, a) + t • incF 𝒜 h 0 y := by
  have e : ((m, a + t • splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (0, y)) : NPar X.B × secM 𝒜 h 0) = (m, a) + t • ((0, splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 (0, y)) : NPar X.B × secM 𝒜 h 0) := by
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  rw [e, map_add, map_smul]
  rfl

theorem kSrc_add_line (r : Fin X.B.top → ℝ) (a : FloorNode X.B → ℂ) (k k' : (kerSp X 𝒜 h) 0) (v : X.𝓕.DefPar) (t : ℝ) : (((r, a, k + t • k'), v) : (KSrc X 𝒜 h) 0) = ((r, a, k), v) + t • kIn X 𝒜 h k' := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_
  · change r = r + t • (0 : Fin X.B.top → ℝ); rw [smul_zero, add_zero]
  · change a = a + t • (0 : FloorNode X.B → ℂ); rw [smul_zero, add_zero]
  · change v = v + t • (0 : X.𝓕.DefPar); rw [smul_zero, add_zero]

include hχ in
/-- **A line in the direction of a section** is a line in `KSrc`, if the twists are zero. -/
theorem srcE_add_line (b : PV X) {c : CV X 𝒜 h} (hc : thB c = 0) (x y : secF 𝒜 h 0) (t : ℝ) : srcE M χ x₀ Φ (b, (c, x + t • y)) = srcE M χ x₀ Φ (b, (c, x)) + t • secJ Φ y := by
  have e2 : Φ 0 (SecSp.cen 𝒜 h X.v₀ + mkM 𝒜 h 0 (nL (b, c), secV M χ x₀ 0 c (x + t • y))) = Φ 0 (SecSp.cen 𝒜 h X.v₀ + mkM 𝒜 h 0 (nL (b, c), secV M χ x₀ 0 c x)) + t • Φ 0 (incF 𝒜 h 0 y) := by
    rw [secV_add_line M hχ hc, mkM_add_line, ← add_assoc, map_add, map_smul]
  exact (congrArg (fun k => (((b.1, b.2.2, k), c.2.2.1) : (KSrc X 𝒜 h) 0)) e2).trans (kSrc_add_line _ _ _ _ _ t)

variable (𝒜 h) in
/-- The forms with and without the values at the nodes. -/
def frI : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := (mapBundle 𝒜 h).formsFree le_rfl 0

include hχ in
theorem f_srcE {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (b : PV X) {c : CV X 𝒜 h} (hc : thB c = 0) (x : secF 𝒜 h 0) :
    f (srcE M χ x₀ Φ (b, (c, x))) = frI 𝒜 h (filE M Φ χ x₀ f (b, (c, x))) := by
  have e : filE M Φ χ x₀ f (b, (c, x)) = (frI 𝒜 h).symm (f (srcE M χ x₀ Φ (b, (c, x)))) := by
    change (pairSystem (h := h) 𝒯).formShear M χ (-thB c) 0 _ = _
    rw [hc, neg_zero]
    exact ((pairSystem (h := h) 𝒯).linAction_formShear M hχ).zero 0 _
  rw [e]
  exact ((frI 𝒜 h).apply_symm_apply _).symm

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

set_option maxHeartbeats 1000000 in
include hx₀ hχ hΦ in
/-- **The derivative at a point, on the sections.** -/
theorem norm_scDeriv_secJ_le (hf : IsReadSection Fc D f W s₂) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (hUW : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W)
    {S : ↥(pvQ X) → secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0} {k₀ : CV X 𝒜 h →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0}
    (hct : Contracts (filN M χ x₀ Φ f 0) (fun b => k₀.coprod (S b)) (pv₀ X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ b in 𝓝 (pv₀ X), ∀ (c : CV X 𝒜 h) (x : secF 𝒜 h 0), ‖(c, x)‖ < r → thB c = 0 → ∀ v : (KSrc X 𝒜 h) 1, (KSrc X 𝒜 h).toBase 1 v ∈ U → kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v = srcE M χ x₀ Φ (b.1, (c, x)) →
      ‖scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) v ∘L secJ Φ - (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L S b‖ ≤ ‖(frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0)‖ * ε := by
  obtain ⟨r₁, hr₁, h1⟩ := hct ε hε
  obtain ⟨r₂, hr₂, h2⟩ := eventually_filN M Φ hx₀ hχ hf hΦ 0
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  filter_upwards [h1, h2] with b hb1 hb2 c x hcx hc v hv hvs
  have hg := (hf.isScSmooth_tr hU hUW).isSc1
  set I : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := (frI 𝒜 h).toContinuousLinearMap
  set L := scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) v
  have key : ∀ y₁ : (secFS 𝒜 h) 1, ‖(L ∘L secJ Φ - I ∘L S b) ((secFS 𝒜 h).toBase 1 y₁)‖ ≤ ‖I‖ * ε * ‖(secFS 𝒜 h).toBase 1 y₁‖ := fun y₁ => by
    set y : secF 𝒜 h 0 := (secFS 𝒜 h).toBase 1 y₁ with hy
    let w : (KSrc X 𝒜 h) 1 := ((0, 0, Φ 1 (incF 𝒜 h 1 y₁)), 0)
    have ew : (KSrc X 𝒜 h).toBase 1 w = secJ Φ y := by
      refine (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) ?_)))) (ScBanach.const_toBase _ 1 _))
      exact (Φ.toBase_comm 1 _).trans (congrArg (Φ 0) ((incF 𝒜 h).toBase_comm 1 _))
    have el : ∀ t : ℝ, kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v + t • w) = srcE M χ x₀ Φ (b.1, (c, x + t • y)) := fun t => by
      rw [map_add, map_smul, ew, srcE_add_line M hχ b.1 hc, ← add_assoc, hvs]
    have hl : ∀ᶠ t in 𝓝 (0 : ℝ), (KSrc X 𝒜 h).toBase 1 (v + t • w) ∈ U := by
      obtain ⟨G, hG, e⟩ := hU.relOpen
      have hv' : (KSrc X 𝒜 h).toBase 1 v ∈ G ∩ kquad X 𝒜 h := e ▸ hv
      have c1 : Continuous fun t : ℝ => (KSrc X 𝒜 h).toBase 1 (v + t • w) := ((KSrc X 𝒜 h).toBase 1).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have c2 := c1.tendsto 0
      rw [zero_smul, add_zero] at c2
      filter_upwards [c2.eventually (hG.mem_nhds hv'.1)] with t ht
      rw [e]
      refine ⟨ht, fun m => ?_⟩
      have e3 : (KSrc X 𝒜 h).toBase 1 (v + t • w) = (KSrc X 𝒜 h).toBase 1 v + t • secJ Φ y := by rw [map_add, map_smul, ew]
      rw [e3]
      change 0 ≤ ((KSrc X 𝒜 h).toBase 1 v).1.1 m + t * 0
      rw [mul_zero, add_zero]
      exact hv'.2 m
    have hd := hasDerivAt_scDeriv hg hv w hl
    rw [ew] at hd
    simp only [el] at hd
    have hd2 := hd.sub ((hasDerivAt_id (0 : ℝ)).smul_const (I (S b y)))
    rw [one_smul] at hd2
    refine hd2.le_of_lip' (by positivity) ?_
    have c3 : Tendsto (fun t : ℝ => ‖((c, x + t • y) : CV X 𝒜 h × secF 𝒜 h 0)‖) (𝓝 0) (𝓝 ‖(c, x)‖) := by
      have : Continuous fun t : ℝ => ‖((c, x + t • y) : CV X 𝒜 h × secF 𝒜 h 0)‖ := (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))).norm
      have h3 := this.tendsto 0
      rwa [zero_smul, add_zero] at h3
    filter_upwards [c3.eventually_lt_const hcx] with t ht
    have e4 : ∀ x' : secF 𝒜 h 0, ‖(c, x')‖ < r₂ → f (srcE M χ x₀ Φ (b.1, (c, x'))) = I (filN M χ x₀ Φ f 0 b (c, x')) := fun x' hx' => by
      exact (f_srcE M hχ (f := f) b.1 hc x').trans (congrArg I (hb2 (c, x') hx').2.symm)
    have e5 := hb1 (c, x + t • y) (c, x) (ht.trans_le (min_le_left _ _)) (hcx.trans_le (min_le_left _ _))
    have e6 : ((c, x + t • y) : CV X 𝒜 h × secF 𝒜 h 0) - (c, x) = (0, t • y) := Prod.ext (sub_self c) (add_sub_cancel_left x _)
    have e7 : ‖((0, t • y) : CV X 𝒜 h × secF 𝒜 h 0)‖ = |t| * ‖y‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs]
    rw [e6, e7, ContinuousLinearMap.coprod_apply, map_zero, zero_add, map_smul] at e5
    have e8 : f (srcE M χ x₀ Φ (b.1, (c, x + t • y))) - t • I (S b y) - (f (srcE M χ x₀ Φ (b.1, (c, x + (0 : ℝ) • y))) - (0 : ℝ) • I (S b y)) = I (filN M χ x₀ Φ f 0 b (c, x + t • y) - filN M χ x₀ Φ f 0 b (c, x) - t • S b y) := by
      rw [zero_smul, zero_smul, add_zero, sub_zero, e4 _ (ht.trans_le (min_le_right _ _)), e4 _ (hcx.trans_le (min_le_right _ _)), map_sub, map_sub, map_smul]
      abel
    refine (le_of_eq (congrArg norm e8)).trans ((I.le_opNorm _).trans ((mul_le_mul_of_nonneg_left e5 (norm_nonneg _)).trans (le_of_eq ?_)))
    rw [sub_zero, Real.norm_eq_abs]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  refine DenseRange.induction_on (p := fun y => ‖(L ∘L secJ Φ - I ∘L S b) y‖ ≤ ‖I‖ * ε * ‖y‖) ((secFS 𝒜 h).denseRange_inclK 0 1) y ?_ key
  exact isClosed_le (ContinuousLinearMap.continuous _).norm (continuous_const.mul continuous_norm)

theorem kerIncl_kcen_add (C : SecCoord X 𝒜 h) (v : (KSrc X 𝒜 h) 0) : kerIncl X 𝒜 h 0 (kcen X 𝒜 h + v).1.2.2 - SecSp.cen 𝒜 h X.v₀ = kerIncl X 𝒜 h 0 v.1.2.2 := by
  have h1 : kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 = SecSp.cen 𝒜 h X.v₀ := congrArg (fun p : (PSrc X 𝒜 h) 0 => p.1.2.2) (inclK_kcen C)
  have h2 : kerIncl X 𝒜 h 0 (kcen X 𝒜 h + v).1.2.2 = kerIncl X 𝒜 h 0 (kcen X 𝒜 h).1.2.2 + kerIncl X 𝒜 h 0 v.1.2.2 := map_add _ _ _
  rw [h2, h1, add_sub_cancel_left]

/-- The parameters of the variables of the point `kcen + v`. -/
theorem invE_kcen_fst (C : SecCoord X 𝒜 h) (v : (KSrc X 𝒜 h) 0) : (invE M χ x₀ (kcen X 𝒜 h + v)).1 = pvL X 𝒜 h v := by
  refine Prod.ext (zero_add _) (Prod.ext (funext fun z => ?_) (zero_add _))
  exact congrArg (fun ξ : (SecSp 𝒜 h) 0 => ((ξ.1.1 z).1, (ξ.1.1 z).2.1)) (kerIncl_kcen_add C v)

theorem thB_invE_kcen (C : SecCoord X 𝒜 h) (v : (KSrc X 𝒜 h) 0) (hv : ∀ z, twL X 𝒜 h v z = 0) : thB (invE M χ x₀ (kcen X 𝒜 h + v)).2.1 = 0 := by
  refine funext fun j => ?_
  cases j with
  | inl z => exact (congrArg (fun ξ : (SecSp 𝒜 h) 0 => (ξ.1.1 z).2.2.2) (kerIncl_kcen_add C v)).trans (hv z)
  | inr e => rfl

set_option maxHeartbeats 1000000 in
include hx₀ hχ hΦ in
/-- **The derivative of the filled section at the points near the building, on the sections**, is near the patched operator with the parameters of the point. The points converge in the level `0`, and their twists are those of the building. -/
theorem tendsto_scDeriv_secJ (hf : IsReadSection Fc D f W s₂) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (hUW : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W)
    {S : PV X → secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0} {k₀ : CV X 𝒜 h →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0}
    (hct : Contracts (filN M χ x₀ Φ f 0) (fun b => k₀.coprod (S b.1)) (pv₀ X)) {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 1} (hv0 : Tendsto (fun i => (KSrc X 𝒜 h).toBase 1 (v i)) l (𝓝 0))
    (hvU : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 (v i) ∈ U) (htw : ∀ᶠ i in l, ∀ z, twL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)) z = 0) :
    Tendsto (fun i => ‖scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) (v i) ∘L secJ Φ -
      (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L S (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)))‖) l (𝓝 0) := by
  have hQ : ∀ᶠ i in l, pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)) ∈ pvQ X := by
    obtain ⟨G, hG, e⟩ := hU.relOpen
    filter_upwards [hvU] with i hi
    exact (e ▸ hi : _ ∈ G ∩ kquad X 𝒜 h).2
  have hc : Continuous fun w : (KSrc X 𝒜 h) 0 => invE M χ x₀ (kcen X 𝒜 h + w) := (continuous_of_isScSmooth (isScSmooth_invE M hx₀ hχ)).comp (continuous_const.add continuous_id)
  have hz : invE M χ x₀ (kcen X 𝒜 h + 0) = 0 := by
    rw [add_zero, ← srcE_zero M hχ hΦ C]
    exact invE_srcE M hχ hΦ C (map_zero _)
  have ht : Tendsto (fun i => invE M χ x₀ (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))) l (𝓝 0) := by
    have := (hc.tendsto 0).comp hv0
    rwa [hz] at this
  have ht1 : Tendsto (fun i => pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i))) l (𝓝 0) := by
    have := (continuous_fst.tendsto _).comp ht
    exact this.congr fun i => invE_kcen_fst M C _
  have ht2 : Tendsto (fun i => ‖(invE M χ x₀ (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))).2‖) l (𝓝 0) := by
    have := ((continuous_snd.norm).tendsto _).comp ht
    rwa [show ‖(0 : (AllS 𝒜 h) 0).2‖ = 0 from norm_zero] at this
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simp only [sub_zero, norm_norm]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set cI := ‖(frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0)‖
  have hcI : 0 ≤ cI := norm_nonneg _
  obtain ⟨r, hr, h1⟩ := norm_scDeriv_secJ_le (S := fun b => S b.1) M hx₀ hχ hΦ hf hU hUW hct (ε := ε / (cI + 1)) (by positivity)
  rw [nhds_subtype_eq_comap, eventually_comap] at h1
  filter_upwards [ht1.eventually h1, ht2.eventually_lt_const hr, hvU, htw, hQ] with i i1 i2 i3 i4 i5
  have i6 := i1 ⟨_, i5⟩ rfl (invE M χ x₀ (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))).2.1 (invE M χ x₀ (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))).2.2 i2 (thB_invE_kcen M (χ := χ) (x₀ := x₀) C _ i4) (v i) i3 ?_
  · rw [dist_zero_right, norm_norm]
    refine i6.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  · have := srcE_invE M (x₀ := x₀) hχ hΦ (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))
    refine this.symm.trans (congrArg (srcE M χ x₀ Φ) (Prod.ext (invE_kcen_fst M C _) rfl))

end SFT.Filler
