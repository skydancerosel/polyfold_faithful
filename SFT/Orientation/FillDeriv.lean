import SFT.Orientation.FillPoint

/-!
# The linearization of the filled section near a building, with its values in the glued bundle

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, §18.3, §18.4.

The filled section `f` has its values in the fibres of the glued bundle; `g = Θ'f` is the section after the change of the target, for which the estimates near a building are proved. In the direction of a section the gluing parameters do not change, so `Df(p) = Θ(p) Dg(p)` there.

* `aK_add_secJ`, `scDeriv_tgt`: these two facts.
* **`tendsto_deriv_fillLim`**: for points `p_i → α` with positive gluing parameters `Df(p_i)`, on the sections, is near `(1 + ∑_n Q_n)(D₀ + Z₀ + ∑_n A_n)`.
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

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-! ## 1. The direction of a section -/

/-- The gluing parameters depend only on `r`, `a` and on the parameters of the section. -/
theorem aK_congr {p q : (KSrc X 𝒜 h) 0} (h1 : p.1.1 = q.1.1) (h2 : p.1.2.1 = q.1.2.1) (h3 : SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2) = SecSp.par (kerIncl X 𝒜 h 0 q.1.2.2)) (j : Pr X.B) : aK C j p = aK C j q := by
  cases j with
  | inr e => exact congrFun h2 e
  | inl z =>
    have h4 : (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1 = (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) q).1 :=
      (C.T.rd_par z _).trans ((congrArg (fun ξ => ξ.1 z) h3).trans (C.T.rd_par z _).symm)
    change parGl (perOf X.B z.1.1) (p.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1) = parGl (perOf X.B z.1.1) (q.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) q).1)
    rw [h1, h4]

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hpar : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)

include hpar in
/-- **The gluing parameters do not change in the direction of a section.** -/
theorem aK_add_secJ (p : (KSrc X 𝒜 h) 0) (y : secF 𝒜 h 0) (j : Pr X.B) : aK C j (p + secJ Φ y) = aK C j p := by
  refine aK_congr (add_zero _) (add_zero _) ?_ j
  have h1 : kerIncl X 𝒜 h 0 (p + secJ Φ y).1.2.2 = kerIncl X 𝒜 h 0 p.1.2.2 + kerIncl X 𝒜 h 0 (Φ 0 (incF 𝒜 h 0 y)) := map_add _ _ _
  have h2 : (kerIncl X 𝒜 h 0 (Φ 0 (incF 𝒜 h 0 y))).1 = 0 := hpar (incF 𝒜 h 0 y)
  rw [h1]
  change (kerIncl X 𝒜 h 0 p.1.2.2).1 + (kerIncl X 𝒜 h 0 (Φ 0 (incF 𝒜 h 0 y))).1 = _
  rw [h2, add_zero]
  rfl

/-- The direction of a section in the level `1`. -/
theorem exists_toBase_secJ (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (y₁ : (secFS 𝒜 h) 1) : ∃ w : (KSrc X 𝒜 h) 1, (KSrc X 𝒜 h).toBase 1 w = secJ Φ ((secFS 𝒜 h).toBase 1 y₁) := by
  refine ⟨((0, 0, Φ 1 (incF 𝒜 h 1 y₁)), 0), ?_⟩
  refine (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) ?_)))) (ScBanach.const_toBase _ 1 _))
  exact (Φ.toBase_comm 1 _).trans (congrArg (Φ 0) ((incF 𝒜 h).toBase_comm 1 _))

/-- Lines in the direction of a section stay in `{r ≥ 0}`. -/
theorem line_secJ_mem {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) {v w : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ U) {y : secF 𝒜 h 0} (ew : (KSrc X 𝒜 h).toBase 1 w = secJ Φ y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (KSrc X 𝒜 h).toBase 1 (v + t • w) ∈ U := by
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

/-- `Df(x_i) w → Df(x) w` if `x_i → x` in the level `1`. -/
theorem tendsto_scDeriv_apply {E₀ F₀ : ScBanach} {U : Set (E₀ 0)} {φ : E₀ 0 → F₀ 0} (hφ : IsSc1 U φ) {x : E₀ 1} (hx : E₀.toBase 1 x ∈ U) {I : Type*} {l : Filter I} {v : I → E₀ 1} (hv : Tendsto v l (𝓝 x)) (hvU : ∀ᶠ i in l, E₀.toBase 1 (v i) ∈ U) (w : E₀ 0) :
    Tendsto (fun i => scDeriv U φ (v i) w) l (𝓝 (scDeriv U φ x w)) := by
  have h1 := hφ.isSc1With_scDeriv.continuousOn_deriv (x, w) hx
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv.prodMk_nhds tendsto_const_nhds, hvU⟩)

include hpar in
/-- **`Df = Θ Dg` on the sections**, if `f = Θ g`. -/
theorem scDeriv_tgt (G : GaugeOps Fc) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (hf : IsSc1 (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v))
    (hg : IsSc1 (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => g (kcen X 𝒜 h + v)) (hfg : ∀ v ∈ U, f (kcen X 𝒜 h + v) = G.tgt (kcen X 𝒜 h + v) 0 (g (kcen X 𝒜 h + v))) {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ U) :
    scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) v ∘L secJ Φ =
      G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v) 0 ∘L scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => g (kcen X 𝒜 h + v)) v ∘L secJ Φ := by
  refine ContinuousLinearMap.ext fun y => ?_
  refine congrFun (DenseRange.equalizer ((secFS 𝒜 h).denseRange_inclK 0 1) (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun y₁ => ?_)) y
  obtain ⟨w, hw⟩ := exists_toBase_secJ Φ y₁
  have hl := line_secJ_mem hU hv hw
  have d1 := hasDerivAt_scDeriv hf hv w hl
  have d2 := (G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v) 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_scDeriv hg hv w hl)
  rw [hw] at d1 d2
  refine d1.unique (d2.congr_of_eventuallyEq ?_)
  filter_upwards [hl] with t ht
  refine (hfg _ ht).trans ?_
  have e : ∀ j, aK C j (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v + t • w)) = aK C j (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v) := fun j => by
    rw [map_add, map_smul, hw, ← map_smul, ← add_assoc]
    exact aK_add_secJ hpar _ _ j
  have e2 : G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v + t • w)) = G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v) := by
    rw [GaugeOps.tgt, GaugeOps.tgt]
    exact congrArg (patchFam G.R G.T) (funext fun j => by rw [GaugeOps.dif, GaugeOps.dif, e j])
  rw [e2]
  rfl

/-! ## 2. The comparison -/

section Compare

variable (S : ∀ j, NeckChoice C g j) (M : AllMaps (h := h) fun j => (S j).𝒯)

/-- The filled operators in the necks for the chosen data. -/
abbrev chFam : AllFam X := fun j b => linGlued (S j).N (S j).Dx (S j).Dy (ℓ := 2) le_rfl (wtP X j) (wtP_pos X j) (wtP_mono X j) X.hβ (S j).hh ((S j).α b)

/-- The operators of order zero in the necks, at the parameters `b`. -/
def ordB (b : ∀ j, VP X j) (j : Pr X.B) : secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 :=
  ordS (pairSystem (h := h) fun j => (S j).𝒯) 0 j (M j) X.hβ (S j).N (S j).Dx (S j).Dy (wtP_pos X j) ((S j).α (b j))

/-- The changes of the values in the necks, at the parameters `b`. -/
def chgB (b : ∀ j, VP X j) (j : Pr X.B) : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 :=
  chgS (pairSystem (h := h) fun j => (S j).𝒯) 0 j (M j) X.hβ ((S j).N.a ((S j).α (b j)))

/-- The change of the target, at the parameters `b`. -/
def tgtB (b : ∀ j, VP X j) : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 :=
  tgtS (𝒮 := pairSystem (h := h) fun j => (S j).𝒯) (m := 0) M X.hβ fun j => (S j).N.a ((S j).α (b j))

variable {S M} {D₀ : ScOperator (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)} (hD : ∀ m v y, (mapBundle 𝒜 h.free).ev le_rfl m y (D₀ m v) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (mapBundle 𝒜 h).isMatched_free (le_rfl.trans (Nat.le_succ 2)) m z v) y)
  (Z₀ : ScPlus (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)) {I : Type*} {l : Filter I} {b : I → ∀ j, VP X j} (hb : Tendsto b l (𝓝 0)) (hv : ∀ᶠ i in l, ∀ j, b i j ∈ rayP X j)

include hb hv in
theorem eventually_neck (j : Pr X.B) : ∀ᶠ i in l, (S j).α (b i j) ∈ (S j).N.D ∩ (S j).N.C ∧ (S j).N.a ((S j).α (b i j)) ≠ 0 ∧ (∀ i' k t, (S j).N.Xx.B i' k ((S j).α (b i j), t) = (S j).N.Xx.B i' k (0, t)) ∧
    (∀ i' k t, (S j).N.Yx.B i' k ((S j).α (b i j), t) = (S j).N.Yx.B i' k (0, t)) ∧ ∃ k : ℤ, glTwist ((S j).N.a ((S j).α (b i j))) = (S j).T.ϑ₁ + (S j).T.ϑ₂ + k := by
  filter_upwards [((continuous_apply j).tendsto _ |>.comp hb).eventually (S j).ray, hv] with i h1 h2 using h1 (h2 j)

include hD hb hv in
/-- The patched operator after the change of the target. -/
theorem tendsto_tgtB : Tendsto (fun i => ‖tgtB S M (b i) ∘L (HAdd.hAdd (α := secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (((pairSystem (h := h) fun j => (S j).𝒯).necks M (chFam S)).op D₀ 0 (b i) 0) (Z₀.toScOperator 0)) -
    fillLim (D₀ 0 + Z₀.toScOperator 0) (ordB S M (b i)) (chgB S M (b i))‖) l (𝓝 0) := by
  classical
  exact tendsto_tgt_op (𝒮 := pairSystem (h := h) fun j => (S j).𝒯) (m := 0) M X.hβ (N := fun j => (S j).N) (Dx := fun j => (S j).Dx) (Dy := fun j => (S j).Dy) (wtP_pos X) (fun j => (S j).cr) (fun j => (S j).zero_mem) (fun j => (S j).a_zero) (fun j => (S j).hh) (fun j => (S j).α) hD
    (mem_free_Γ _) (fun j => by
      obtain ⟨σ₀, hσ⟩ := (S j).glue.family
      obtain ⟨O, -, h1, h2⟩ := hσ σ₀ le_rfl
      exact (h2 ⟨0, (S j).glue.zero_mem⟩ h1).isLocal) (Z₀.isCompactOperator 0) hb fun j => (eventually_neck hb hv j).mono fun i hi => ⟨hi.1, hi.2.1⟩

end Compare

/-! ## 3. The linearization of the filled section -/

section Main

variable {S : ∀ j, NeckChoice C g j} {M : AllMaps (h := h) fun j => (S j).𝒯} (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
  {D₀ : ScOperator (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)} (hD : ∀ m v y, (mapBundle 𝒜 h.free).ev le_rfl m y (D₀ m v) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (mapBundle 𝒜 h).isMatched_free (le_rfl.trans (Nat.le_succ 2)) m z v) y)
  {Z₀ : ScPlus (secFS 𝒜 h) ((mapBundle 𝒜 h.free).sp 2 le_rfl)} (G : GaugeOps Fc) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (h0 : 0 ∈ U)
  (hf : IsSc1 (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v)) (hg : IsSc1 (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => g (kcen X 𝒜 h + v))
  (hfg : ∀ v ∈ U, f (kcen X 𝒜 h + v) = G.tgt (kcen X 𝒜 h + v) 0 (g (kcen X 𝒜 h + v)))
  (hT : ∀ v ∈ U, ∀ x, G.tgt (kcen X 𝒜 h + v) 0 (frI 𝒜 h x) = frI 𝒜 h (tgtS (𝒮 := pairSystem (h := h) fun j => (S j).𝒯) (m := 0) M X.hβ (fun j => aK C j (kcen X 𝒜 h + v)) x))
  (hR : ∀ {I : Type} {l : Filter I} {v : I → (KSrc X 𝒜 h) 1}, Tendsto (fun i => (KSrc X 𝒜 h).toBase 1 (v i)) l (𝓝 0) → (∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 (v i) ∈ U) → (∀ᶠ i in l, ∀ z, twL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)) z = 0) →
    Tendsto (fun i => ‖scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => g (kcen X 𝒜 h + v)) (v i) ∘L secJ Φ -
      (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L patOp M (chFam S) D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)))‖) l (𝓝 0))

/-- The linearization `Df(v)`. -/
abbrev dF (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (U : Set ((KSrc X 𝒜 h) 0)) (v : (KSrc X 𝒜 h) 1) : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 :=
  scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) v

theorem pvL_zero : pvL X 𝒜 h 0 = 0 := by
  have h1 : (kerIncl X 𝒜 h 0 (0 : (KSrc X 𝒜 h) 0).1.2.2) = 0 := map_zero (kerIncl X 𝒜 h 0)
  exact Prod.ext rfl (Prod.ext (funext fun z => by change (((kerIncl X 𝒜 h 0 (0 : (KSrc X 𝒜 h) 0).1.2.2).1.1 z).1, ((kerIncl X 𝒜 h 0 (0 : (KSrc X 𝒜 h) 0).1.2.2).1.1 z).2.1) = 0; rw [h1]; rfl) rfl)

theorem twL_zero (z : IfacePair X.B) : twL X 𝒜 h 0 z = 0 := by
  have h1 : (kerIncl X 𝒜 h 0 (0 : (KSrc X 𝒜 h) 0).1.2.2) = 0 := map_zero (kerIncl X 𝒜 h 0)
  change ((kerIncl X 𝒜 h 0 (0 : (KSrc X 𝒜 h) 0).1.2.2).1.1 z).2.2.2 = 0
  rw [h1]; rfl

theorem patOp_zero (L : AllFam X) {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} (M : AllMaps (h := h) 𝒯) : patOp M L D₀ Z₀ 0 = HAdd.hAdd (α := secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (D₀ 0) (Z₀.toScOperator 0) := by
  have e : ((pairSystem (h := h) 𝒯).necks M L).op D₀ 0 (evN X 0) = D₀ := by rw [map_zero]; exact Necks.op_self _ _ _
  rw [patOp, e]

include hpar hU h0 hf hg hfg hR in
/-- **At the building** `Df(0)` on the sections is `D₀ + Z₀`. -/
theorem dF_zero_secJ (x : secF 𝒜 h 0) : dF f U 0 (secJ Φ x) = frI 𝒜 h ((HAdd.hAdd (α := secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (D₀ 0) (Z₀.toScOperator 0)) x) := by
  have z1 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have h1 := scDeriv_tgt hpar G hU hf hg hfg (v := 0) (by rw [z1]; exact h0)
  have h2 : dF f U 0 (secJ Φ x) = dF g U 0 (secJ Φ x) := by
    refine (congrArg (fun T => T x) h1).trans ?_
    change G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0) 0 _ = _
    rw [z1, add_zero]
    exact (G.tgt_kcen 0 _).1
  have h3 := hR (I := Unit) (l := ⊤) (v := fun _ => 0) (by rw [z1]; exact tendsto_const_nhds) (Eventually.of_forall fun _ => by rw [z1]; exact h0) (Eventually.of_forall fun _ z => by rw [z1]; exact twL_zero z)
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  rw [z1, pvL_zero, patOp_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h4
  exact h2.trans (congrArg (fun T => T x) h4)

variable {I : Type} {l : Filter I} {v : I → (KSrc X 𝒜 h) 1} (hv0 : Tendsto v l (𝓝 0)) (hvU : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 (v i) ∈ U) (htw : ∀ᶠ i in l, ∀ z, twL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)) z = 0)
  (hray : ∀ᶠ i in l, ∀ j, evN X (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i))) j ∈ rayP X j)

/-- The parameters of the necks at the point `v`. -/
abbrev nkP (v : (KSrc X 𝒜 h) 1) : ∀ j, VP X j := evN X (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 v))

include hv0 in
theorem tendsto_nkP : Tendsto (fun i => nkP (v i)) l (𝓝 0) := by
  have h1 : Continuous fun v : (KSrc X 𝒜 h) 0 => pvL X 𝒜 h v := by
    have k1 : Continuous fun v : (KSrc X 𝒜 h) 0 => (kerIncl X 𝒜 h 0 v.1.2.2) := (kerIncl X 𝒜 h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have k2 : ∀ z, Continuous fun v : (KSrc X 𝒜 h) 0 => (kerIncl X 𝒜 h 0 v.1.2.2).1.1 z := fun z => (continuous_apply z).comp (continuous_fst.comp (continuous_fst.comp k1))
    exact (continuous_fst.comp continuous_fst).prodMk ((continuous_pi fun z => (continuous_fst.comp (k2 z)).prodMk (continuous_fst.comp (continuous_snd.comp (k2 z)))).prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  have h2 := ((evN X).continuous.comp (h1.comp ((KSrc X 𝒜 h).toBase 1).continuous)).tendsto 0
  have h3 : ((evN X) ∘ ((fun v => pvL X 𝒜 h v) ∘ ((KSrc X 𝒜 h).toBase 1))) 0 = 0 := by
    change evN X (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 0)) = 0
    rw [map_zero, pvL_zero, map_zero]
  rw [h3] at h2
  exact h2.comp hv0

include hpar hU hf hg hfg hT hR hv0 hvU htw in
/-- **`Df(v_i)` on the sections** is near the patched operator after the change of the target. -/
theorem tendsto_dF_secJ : Tendsto (fun i => ‖dF f U (v i) ∘L secJ Φ - (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L
    (tgtB S M (nkP (v i)) ∘L patOp M (chFam S) D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i))))‖) l (𝓝 0) := by
  classical
  have hb := tendsto_nkP hv0
  have hvb : Tendsto (fun i => (KSrc X 𝒜 h).toBase 1 (v i)) l (𝓝 0) := by
    have := (((KSrc X 𝒜 h).toBase 1).continuous.tendsto 0).comp hv0
    rwa [map_zero] at this
  obtain ⟨K, hK⟩ := exists_tgtS_bound (𝒮 := pairSystem (h := h) fun j => (S j).𝒯) (m := 0) M X.hβ (N := fun j => (S j).N) (fun j => (S j).zero_mem) (v := fun i j => (S j).α (nkP (v i) j)) (l := l) fun j => by
    have := ((S j).α.continuous.tendsto 0).comp (((continuous_apply j).tendsto _).comp hb)
    rwa [map_zero] at this
  have t1 := (hR hvb hvU htw).const_mul (‖(frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0)‖ * (|K| * ‖((frI 𝒜 h).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)‖))
  rw [mul_zero] at t1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t1
  filter_upwards [hK, hvU, htw] with i hi h1 h2
  have e1 : ∀ y, G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i)) 0 (frI 𝒜 h y) = frI 𝒜 h (tgtB S M (nkP (v i)) y) := fun y => by
    refine (hT _ h1 y).trans ?_
    have : (fun j => aK C j (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))) = fun j => (S j).N.a ((S j).α (nkP (v i) j)) := funext fun j => (aK_kcen_add C _ h2 j).trans ((S j).gl _).symm
    rw [this]; rfl
  have e2 : dF f U (v i) ∘L secJ Φ - (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L (tgtB S M (nkP (v i)) ∘L patOp M (chFam S) D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)))) =
      ((frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L tgtB S M (nkP (v i)) ∘L ((frI 𝒜 h).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)) ∘L
        (dF g U (v i) ∘L secJ Φ - (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L patOp M (chFam S) D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i)))) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have a1 := congrArg (fun T => T x) (scDeriv_tgt hpar G hU hf hg hfg h1)
    have a2 : dF f U (v i) (secJ Φ x) = G.tgt (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i)) 0 (dF g U (v i) (secJ Φ x)) := a1
    change dF f U (v i) (secJ Φ x) - frI 𝒜 h (tgtB S M (nkP (v i)) (patOp M (chFam S) D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i))) x)) =
      frI 𝒜 h (tgtB S M (nkP (v i)) ((frI 𝒜 h).symm (dF g U (v i) (secJ Φ x) - frI 𝒜 h (patOp M (chFam S) D₀ Z₀ (pvL X 𝒜 h ((KSrc X 𝒜 h).toBase 1 (v i))) x))))
    rw [a2, map_sub (frI 𝒜 h).symm, (frI 𝒜 h).symm_apply_apply, map_sub (tgtB S M (nkP (v i))), map_sub (frI 𝒜 h), ← e1 ((frI 𝒜 h).symm _), (frI 𝒜 h).apply_symm_apply]
  rw [e2]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hi.trans (le_abs_self K)) (norm_nonneg _))

include hf hv0 hvU h0 in
/-- `Df(v_i) w → Df(0) w` for each `w`. -/
theorem tendsto_dF_apply (w : (KSrc X 𝒜 h) 0) : Tendsto (fun i => dF f U (v i) w) l (𝓝 (dF f U 0 w)) :=
  tendsto_scDeriv_apply hf (by rw [map_zero]; exact h0) hv0 hvU w

variable [∀ j, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (S j).T.S.1)]
  {C₁ : ∀ j, (S j).T.Φ₁.EndCut} {C₂ : ∀ j, (S j).T.Φ₂.EndCut} (c₁ : ∀ j, (C₁ j).χ.χ (S j).T.Φ₁.x = 1) (c₂ : ∀ j, (C₂ j).χ.χ (S j).T.Φ₂.x = 1) {d : Pr X.B → ℝ} {hd : ∀ j, 0 ≤ d j}
  (T₁ : ∀ j, EndTriple (S j).T.Φ₁ (C₁ j) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (hd j)) (T₂ : ∀ j, EndTriple (S j).T.Φ₂ (C₂ j) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (hd j))
  (Q₁ : ∀ j, EndRes (S j).T.Φ₁ (C₁ j) (le_refl 2) 0 (hd j)) (Q₂ : ∀ j, EndRes (S j).T.Φ₂ (C₂ j) (le_refl 2) 0 (hd j))

/-- The operators of order zero of the necks on the space `KSrc`. -/
def ordK (S : ∀ j, NeckChoice C g j) (M : AllMaps (h := h) fun j => (S j).𝒯) (v : (KSrc X 𝒜 h) 1) (j : Pr X.B) : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 :=
  (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L ordB S M (nkP v) j ∘L secRest X 𝒜 h

/-- The changes of the values in the necks on the forms along the building. -/
def chgK (S : ∀ j, NeckChoice C g j) (M : AllMaps (h := h) fun j => (S j).𝒯) (v : (KSrc X 𝒜 h) 1) (j : Pr X.B) : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 :=
  (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L chgB S M (nkP v) j ∘L ((frI 𝒜 h).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)

/-- Half the length of the necks at the point `v`. -/
def lenK (S : ∀ j, NeckChoice C g j) (v : (KSrc X 𝒜 h) 1) (j : Pr X.B) : ℝ := glLength ((S j).N.a ((S j).α (nkP v j))) / 2

include hv0 hray in
theorem eventually_nkP (j : Pr X.B) : ∀ᶠ i in l, (S j).α (nkP (v i) j) ∈ (S j).N.D ∩ (S j).N.C ∧ (S j).N.a ((S j).α (nkP (v i) j)) ≠ 0 ∧ (∀ i' k t, (S j).N.Xx.B i' k ((S j).α (nkP (v i) j), t) = (S j).N.Xx.B i' k (0, t)) ∧
    (∀ i' k t, (S j).N.Yx.B i' k ((S j).α (nkP (v i) j), t) = (S j).N.Yx.B i' k (0, t)) ∧ ∃ k : ℤ, glTwist ((S j).N.a ((S j).α (nkP (v i) j))) = (S j).T.ϑ₁ + (S j).T.ϑ₂ + k :=
  eventually_neck (tendsto_nkP hv0) hray j

theorem tendsto_α (hv0 : Tendsto v l (𝓝 0)) (j : Pr X.B) : Tendsto (fun i => (S j).α (nkP (v i) j)) l (𝓝 0) := by
  have := ((S j).α.continuous.tendsto 0).comp (((continuous_apply j).tendsto _).comp (tendsto_nkP hv0))
  rwa [map_zero] at this

include hv0 hray in
/-- The necks become infinitely long. -/
theorem tendsto_lenK (j : Pr X.B) : Tendsto (fun i => lenK S (v i) j) l atTop := by
  refine Tendsto.atTop_div_const two_pos (tendsto_glLength_of ((eventually_nkP hv0 hray j).mono fun i hi => hi.2.1) ?_)
  have c : ContinuousAt (S j).N.a 0 := (S j).N.smooth_a.continuousOn.continuousAt ((S j).N.isOpen_D.mem_nhds (S j).zero_mem.1)
  have := c.tendsto.comp (tendsto_α (S := S) hv0 j)
  rwa [(S j).a_zero] at this

set_option maxHeartbeats 1000000 in
include c₁ c₂ hD hv0 hray in
theorem fillNecks_sec [DecidableEq (Pr X.B)] : FillNecks (HAdd.hAdd (α := secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (D₀ 0) (Z₀.toScOperator 0))
    (fun j => modL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (2 + 0) (hd j) (S j).T.S.2.1 (S j).T.S.2.2)
    (fun j R => loc R (nN (k := 2 + 0) (hδ := hd j) (neckMatrix_cut X.hβ) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (S j).T.S.2.2 ((S j).𝔏.lamF (2 + 0 + 1) (by omega) (hd j))))
    (fun j => cutE (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + 1) (hd j) isEndCut_endCut) (fun j => cutE (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0) (hd j) isEndCut_endCut)
    (fun j => (T₁ j).pairE (T₂ j)) (fun j => (T₁ j).pairF (T₂ j)) (fun j => (T₁ j).pairR (T₂ j)) (fun j => (Q₁ j).pairQ (Q₂ j)) l (fun i j => lenK S (v i) j) (fun i => ordB S M (nkP (v i))) fun i => chgB S M (nkP (v i)) :=
  fillNecks_sections (𝒮 := pairSystem (h := h) fun j => (S j).𝒯) (m := 0) (fun j => (S j).T) c₁ c₂ T₁ T₂ Q₁ Q₂ M X.hβ (N := fun j => (S j).N) (Dx := fun j => (S j).Dx) (Dy := fun j => (S j).Dy) (wtP_pos X) (fun j => (S j).cr) (fun j => (S j).coef) (fun j => (S j).𝔏)
    (fun j => (S j).lim) hD (v := fun i j => (S j).α (nkP (v i) j)) (fun j => (S j).zero_mem.1) (fun j => (S j).a_zero) (fun j => tendsto_α hv0 j) (fun j => eventually_nkP hv0 hray j) (Z₀.isCompactOperator 0)

include hpar hU h0 hf hg hfg hR in
theorem isCompact_dF (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) : IsCompactOperator (dF f U 0 - (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L
    (HAdd.hAdd (α := secF 𝒜 h 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (D₀ 0) (Z₀.toScOperator 0)) ∘L secRest X 𝒜 h) := by
  have i1 := finiteDimensional_secJ hΦ
  exact isCompactOperator_sub_lift (dF_zero_secJ hpar G hU h0 hf hg hfg hR)

set_option maxHeartbeats 1000000 in
include c₁ c₂ hD hv0 hray hpar hU h0 hf hg hfg hR hΦ in
/-- **`FillNecks` for `Df(0)`** along points `v_i → 0` with positive gluing parameters. -/
theorem fillNecks_dF (hoff : ∀ j u, OffDiscs ((T₁ j).pairE (T₂ j) u)) : FillNecks (dF f U 0)
    (fun j => modL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (2 + 0) (hd j) (S j).T.S.2.1 (S j).T.S.2.2)
    (fun j R => loc R (nN (k := 2 + 0) (hδ := hd j) (neckMatrix_cut X.hβ) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (S j).T.S.2.2 ((S j).𝔏.lamF (2 + 0 + 1) (by omega) (hd j))))
    (fun j => cutE (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0 + 1) (hd j) isEndCut_endCut) (fun j => cutE (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (2 + 0) (hd j) isEndCut_endCut)
    (fun j => secJ Φ ∘L (T₁ j).pairE (T₂ j)) (fun j => (frI 𝒜 h : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0) ∘L (T₁ j).pairF (T₂ j)) (fun j => (T₁ j).pairR (T₂ j) ∘L secRest X 𝒜 h)
    (fun j => (Q₁ j).pairQ (Q₂ j) ∘L ((frI 𝒜 h).symm : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)) l (fun i j => lenK S (v i) j) (fun i => ordK S M (v i)) fun i => chgK S M (v i) := by
  classical
  exact (fillNecks_sec (M := M) (Z₀ := Z₀) hD hv0 hray c₁ c₂ T₁ T₂ Q₁ Q₂).lift (secJ Φ) (secRest X 𝒜 h) (frI 𝒜 h) (fun j u => secRest_secJ hΦ (conMap_incF (hoff j u))) (isCompact_dF hpar G hU h0 hf hg hfg hR hΦ)

set_option maxHeartbeats 1000000 in
include hD hv0 hvU htw hray hpar hU h0 hf hg hfg hT hR hΦ in
/-- **The linearization at `v_i`** is near `(1 + ∑_n Q_n)(Df(0) + ∑_n A_n)` in the operator norm. -/
theorem tendsto_dF_fillLim : Tendsto (fun i => ‖dF f U (v i) - fillLim (dF f U 0) (ordK S M (v i)) (chgK S M (v i))‖) l (𝓝 0) := by
  classical
  have i1 := finiteDimensional_secJ hΦ
  have i2 := finiteDimensional_secRest hΦ
  have hb := tendsto_nkP hv0
  have hbd : ∃ K : ℝ, ∀ᶠ i in l, ∀ j, ‖chgB S M (nkP (v i)) j‖ ≤ K := by
    choose K hK hK' using fun j => exists_chgOp_bound (ℓ := 2) X.hβ (S j).N (wtP_pos X j).le (wtP_mono X j) (S j).zero_mem.1 0
    refine ⟨∑ j, ‖(M j).η' 0‖ * (K j * ‖(M j).ρ' 0‖), (eventually_all.2 fun j => (tendsto_α (S := S) hv0 j).eventually (hK' j)).mono fun i hi j => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ‖(M j).η' 0‖ * (K j * ‖(M j).ρ' 0‖)) (fun j _ => mul_nonneg (norm_nonneg _) (mul_nonneg (hK j).le (norm_nonneg _))) (Finset.mem_univ j))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hi j) (norm_nonneg _))) (norm_nonneg _))
  refine tendsto_fillLim_lift (J := secJ Φ) (q := secRest X 𝒜 h) (i := frI 𝒜 h) (dF_zero_secJ hpar G hU h0 hf hg hfg hR) (tendsto_dF_secJ hpar G hU hf hg hfg hT hR hv0 hvU htw) (tendsto_tgtB hD Z₀ hb hray) (tendsto_dF_apply h0 hf hv0 hvU) (fun j y => ?_) hbd fun j y => ?_
  · exact tendsto_ordS (𝒮 := pairSystem (h := h) fun j => (S j).𝒯) (m := 0) M X.hβ (wtP_pos X) (fun j => (S j).cr) (fun j => (S j).zero_mem) (fun j => (S j).a_zero) (fun j => (S j).hh) j (tendsto_α hv0 j) ((eventually_nkP hv0 hray j).mono fun i hi => ⟨hi.1, hi.2.1⟩) y
  · have h2 := (tendsto_chgOp (ℓ := 2) X.hβ (S j).N (wtP_pos X j).le (wtP_mono X j) (S j).zero_mem.1 (S j).a_zero 0 ((M j).ρ' 0 y)).comp (tendsto_α (S := S) hv0 j)
    have h3 := (((M j).η' 0).continuous.tendsto 0).comp h2
    rwa [map_zero] at h3

end Main

end SFT.Filler
