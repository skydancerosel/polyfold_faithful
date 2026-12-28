import SFT.Invariance.SphereChartMap
import SFT.Building.BundleTransitionLift
import SFT.Building.CRBuilding

/-!
# The forms which are zero on an open and closed set

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10.4, 14.5 and 18.3.

Let `C` be an open and closed set of the surface at the centre of a chart, without punctures and nodal points. The multiplication with the function which is `0` on `C` and `1` off `C` is a linear operator on the space of forms of the chart, for all levels, and it does not depend on the parameters.

* **`IsFreePart.cutF`**: this operator; `ev_cutF`.
* `IsFreePart.hatRho_cutF`: it preserves the forms with `ρ_a ξ = ξ`, for all gluing parameters `a`, as `C` does not meet the discs at the nodal points.
* **`IsFreePart.cutF_mem`**: it maps the fibre of the bundle over `x` to the fibre over `x'`, if the glued maps of `x` and `x'` are equal off `C` and the gluing parameters are the same. Here `x'` may belong to another map `(a', u')` on the same surface.
* **`IsFreePart.fibreEquiv_cutF`**: for the forms along the glued buildings it is the map which sets a form to `0` on `C` and does not change it off `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff glLength)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

/-! ## 1. Forms on a surface -/

section Bundle

variable {S : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {W : EndSystem S} {C : Set S.S}

open Classical in
/-- A form of a level which is replaced by `0` on an open and closed set without points of `W` is a form of the same level. -/
theorem forms_cut (hC : IsClopen C) {ℓ m : ℕ} {ξ : S.S → E2 →L[ℝ] F} (h : ξ ∈ (EndBundle.const W J₀ hJ).forms ℓ m) : (fun y => (if y ∈ C then (0 : ℝ) else 1) • ξ y) ∈ (EndBundle.const W J₀ hJ).forms ℓ m := by
  have h0 := ((EndBundle.const W J₀ hJ).forms ℓ m).zero_mem
  have n1 : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, (if z ∈ C then (0 : ℝ) else 1) • ξ z = (0 : S.S → E2 →L[ℝ] F) z := fun y hy => by
    filter_upwards [hC.isOpen.mem_nhds hy] with z hz; rw [if_pos hz, zero_smul]; rfl
  have n2 : ∀ y ∉ C, ∀ᶠ z in 𝓝 y, (if z ∈ C then (0 : ℝ) else 1) • ξ z = ξ z := fun y hy => by
    filter_upwards [hC.compl.isOpen.mem_nhds hy] with z hz; rw [if_neg hz, one_smul]
  refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · change (_ : ℝ) • ξ y (S.j.J y v) = -J₀ ((_ : ℝ) • ξ y v)
    rw [map_smul, ← smul_neg]
    exact congrArg _ (h.1.anti y hy v)
  · simp only [h.1.zero y hy, smul_zero]
  · by_cases hxC : x ∈ C
    · obtain ⟨φ, hφ, h1⟩ := h0.2.1 x hx
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (n1 x hxC)
      exact ⟨φ, hφ, h1.congr (s₁ := s) fun p hp => (congrArg (fun T : E2 →L[ℝ] F => T _) (hs p hp).2).symm⟩
    · obtain ⟨φ, hφ, h1⟩ := h.2.1 x hx
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (n2 x hxC)
      exact ⟨φ, hφ, h1.congr (s₁ := s) fun p hp => (congrArg (fun T : E2 →L[ℝ] F => T _) (hs p hp).2).symm⟩
  · by_cases hxC : x ∈ C
    · obtain ⟨φ, hφ, h1⟩ := h0.2.2 x hx
      exact ⟨φ, hφ, NodedSurface.hloc_congr h1 ((n1 x hxC).mono fun z hz => (congrArg (fun T : E2 →L[ℝ] F => T (S.vec φ z 1)) hz).symm)⟩
    · obtain ⟨φ, hφ, h1⟩ := h.2.2 x hx
      exact ⟨φ, hφ, NodedSurface.hloc_congr h1 ((n2 x hxC).mono fun z hz => (congrArg (fun T : E2 →L[ℝ] F => T (S.vec φ z 1)) hz).symm)⟩

open Classical in
/-- **The multiplication with the function which is `0` on `C` and `1` off `C`** is an operator on the space of forms. -/
theorem exists_cutForm (hC : IsClopen C) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator ((EndBundle.const W J₀ hJ).sp ℓ hℓ) ((EndBundle.const W J₀ hJ).sp ℓ hℓ),
    ∀ m v y, (EndBundle.const W J₀ hJ).ev hℓ m y (T m v) = (if y ∈ C then (0 : ℝ) else 1) • (EndBundle.const W J₀ hJ).ev hℓ m y v := by
  obtain ⟨T, hT⟩ := (EndBundle.const W J₀ hJ).exists_opForm (hℓ := hℓ) (fun y => (if y ∈ C then (0 : ℝ) else 1) • (EndBundle.const W J₀ hJ).ev hℓ 0 y) fun m v => by
    simp only [_root_.smul_apply, EndBundle.ev_base]
    exact forms_cut hJ hC (EndBundle.ev_mem_forms (EndBundle.const W J₀ hJ) v)
  exact ⟨T, fun m v y => by rw [hT, _root_.smul_apply, EndBundle.ev_base]⟩

variable {I : Type} [Fintype I] (N : W.Necks I) {ι : Type} [Fintype ι] (e : F ≃L[ℝ] (ι → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The condition `ρ_a ξ = ξ` depends only on the values of `ξ` on the discs.** -/
theorem hatOp_eq_self_of_disc {a : I → ℂ} (ha : a ∈ polydisc I) {ξ ξ' : ((EndBundle.const W J₀ hJ).sp 2 le_rfl) 0} (hd : ∀ q, ∀ y ∈ N.disc q, (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ' = (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ)
    (h : N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ = ξ) : N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ' = ξ' := by
  rw [N.fixed_iff hJ e hβ ha] at h ⊢
  have key : ∀ (i : I) (b : Bool) (p : ℝ × ℝ), 0 ≤ p.1 → (EndBundle.const W J₀ hJ).ev le_rfl 0 (S.polar (N.φ (i, b)) p) ξ' = (EndBundle.const W J₀ hJ).ev le_rfl 0 (S.polar (N.φ (i, b)) p) ξ := fun i b p hp =>
    hd (i, b) _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))))
  have kP : ∀ i (p : ℝ × ℝ), 0 ≤ p.1 → N.sideP hJ e i ξ' p = N.sideP hJ e i ξ p := fun i p hp => congrArg (fun T : E2 →L[ℝ] F => e (T _)) (key i true p hp)
  have kN : ∀ i (p : ℝ × ℝ), 0 ≤ p.1 → N.sideN hJ e i ξ' p = N.sideN hJ e i ξ p := fun i p hp => congrArg (fun T : E2 →L[ℝ] F => -e (T _)) (key i false p hp)
  intro i hi
  have hR := EndSystem.ten_lt ha hi
  refine ⟨fun s t hs => ?_, fun s t h0 h1 => ?_⟩
  · have h0 : 0 ≤ s := by linarith
    rw [kP i (s, t) h0, kN i (s, t) h0]; exact (h i hi).1 s t hs
  · have h2 : 0 ≤ glLength (a i) - s := by linarith
    rw [kP i (s, t) h0, kN i (s, t) h0, kP i (_, _) h2, kN i (_, _) h2]; exact (h i hi).2 s t h0 h1

end Bundle

/-! ## 2. The operator in a chart -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

namespace IsFreePart

variable {C : Set (NodedSurface.sigma Y).S} (hC : IsFreePart B C) (hB : B.IsBuilding 3 (δ.δ 0).δ)

variable (N) in
include hC in
/-- **The forms are set to `0` on `C`.** -/
def cutF : ScOperator (formSc N δ hB) (formSc N δ hB) := (exists_cutForm (W := endSystem δ hB) (mulI_mulI (V := RN N)) hC.clopen le_rfl).choose

open Classical in
theorem ev_cutF (m : ℕ) (ξ : (formSc N δ hB) m) (y : (NodedSurface.sigma Y).S) : evF m y (hC.cutF N hB m ξ) = (if y ∈ C then (0 : ℝ) else 1) • evF m y ξ :=
  (exists_cutForm (W := endSystem δ hB) (mulI_mulI (V := RN N)) hC.clopen le_rfl).choose_spec m ξ y

theorem ev_cutF_mem (m : ℕ) (ξ : (formSc N δ hB) m) {y : (NodedSurface.sigma Y).S} (hy : y ∈ C) : evF m y (hC.cutF N hB m ξ) = 0 := by
  classical rw [hC.ev_cutF, if_pos hy, zero_smul]

theorem ev_cutF_notMem (m : ℕ) (ξ : (formSc N δ hB) m) {y : (NodedSurface.sigma Y).S} (hy : y ∉ C) : evF m y (hC.cutF N hB m ξ) = evF m y ξ := by
  classical rw [hC.ev_cutF, if_neg hy, one_smul]

/-- A form which is `0` on `C` does not change. -/
theorem cutF_eq_self {ξ : (formSc N δ hB) 0} (h : ∀ y ∈ C, evF 0 y ξ = 0) : hC.cutF N hB 0 ξ = ξ := evF_ext fun y _ => by
  by_cases hy : y ∈ C
  · rw [hC.ev_cutF_mem hB 0 ξ hy, h y hy]
  · exact hC.ev_cutF_notMem hB 0 ξ hy

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B)

include hC in
theorem disjoint_neck (q : (NodedSurface.sigma Y).nodes × Bool) : Disjoint ((𝔅.necks hB).disc q) C := hC.disjoint_disc 𝔅 (Or.inr (nodePt_nodal hB q))

/-- **The operator preserves the forms with `ρ_a ξ = ξ`.** -/
theorem hatRho_cutF {a : (NodedSurface.sigma Y).nodes → ℂ} (ha : a ∈ polydisc (NodedSurface.sigma Y).nodes) {ξ : (formSc N δ hB) 0} (h : hatRho 𝔅 hB hβ a 0 ξ = ξ) : hatRho 𝔅 hB hβ a 0 (hC.cutF N hB 0 ξ) = hC.cutF N hB 0 ξ :=
  hatOp_eq_self_of_disc mulI_mulI (𝔅.necks hB) (crdCx N) hβ ha (fun q y hy => hC.ev_cutF_notMem hB 0 ξ (disjoint_left.1 (hC.disjoint_neck hB 𝔅 q) hy)) h

/-! ## 3. The fibres -/

section Fibre

variable (L : BaseLoops B N) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)}
  (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q) (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) {x x' : (GSp δ hB N) 0}

/-- **The operator maps the fibre over `x` to the fibre over `x'`**, if `x` and `x'` have the same gluing parameters and the glued maps are equal off `C`. -/
theorem cutF_mem (hx : x ∈ hatDom hB) (ha : hatPar x' = hatPar x) (hw : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → y ∉ C → wAt 𝔅 L hB hk x' β y = wAt 𝔅 L hB hk x β y)
    {ξ : (formSc N δ hB) 0} (h : ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x) : hC.cutF N hB 0 ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x' := by
  refine ⟨by rw [ha]; exact hC.hatRho_cutF hB hβ 𝔅 (hatPar_mem hx) h.1, fun y hy hyk v => ?_⟩
  rw [ha] at hyk
  by_cases hyC : y ∈ C
  · rw [hC.ev_cutF_mem hB 0 ξ hyC]; exact map_zero _
  · rw [hC.ev_cutF_notMem hB 0 ξ hyC, hw y hy hyk hyC]
    exact h.2 y hy hyk v

omit hC in
/-- The fibres do not depend on the map of the building at the centre. -/
theorem gluedFib_withMaps (x : (GSp δ hB N) 0) : gluedFib hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk Pr x = gluedFib hβ 𝔅 L hB hk Pr x := by
  have h1 : glueMap (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk x = glueMap β 𝔅 L hk x := glueMap_withMaps a' u' hB hB' 𝔅 L hk x
  have h2 : ∀ y, wAt (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk x β y = wAt 𝔅 L hB hk x β y := fun y => congrArg (fun f => (f (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2) h1
  ext ξ
  refine and_congr Iff.rfl (forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hyk => forall_congr' fun v => ?_)
  rw [h2 y]
  exact Iff.rfl

variable (hx : x ∈ hatDom hB) (hx' : x' ∈ hatDom hB) (hkg : IsGoodStructure B k) (hkg' : IsGoodStructure (B.withMaps a' u') k) (h : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ)
  (h' : (glueBuilding (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk x').IsBuilding 3 (δ.δ 0).δ) (hΦ : IsProperEmbedding E L.emb) (hP : IsCxProj J.Jtilde L.emb Pr)
  (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb)
  (hA' : ∀ y ∉ (endSystem δ hB').pts, y ∈ ((𝔅.withMaps a' u').necks hB').kept (hatPar (hB := hB') x') → wAt (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk x' β y ∈ range L.emb)

/-- **The operator on the forms along the glued buildings**: at the points of `C` the new form is `0`, and off `C` it is the given form. Here `[y]` is the point of the glued surface which belongs to `y`, for the points `y` with `s < R/2 + 1`, whose images cover the surface. -/
theorem fibreEquiv_cutF (ha : hatPar x' = hatPar x) (hw : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → y ∉ C → wAt 𝔅 L hB hk x' β y = wAt 𝔅 L hB hk x β y)
    (hl : (gluedB 𝔅 L hB hk h).IsLevel δ 0) (hl' : (gluedB (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk h').IsLevel δ 0)
    (ξ : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) 0) (ξ' : (formSc N δ hB').levelSub (gluedFib hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk Pr x') 0) (hξ : ξ'.1 = hC.cutF N hB 0 ξ.1)
    {y : (NodedSurface.sigma Y).S} (hy : y ∈ (𝔅.necks hB).mid (hatPar x)) (v : E2) :
    (y ∈ C → (fibreEquiv hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk hx' hkg' h' hΦ hP hA' hl' (Nat.zero_le 1) ξ').1 (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x') hk y v) = 0) ∧
    (y ∉ C → (fibreEquiv hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk hx' hkg' h' hΦ hP hA' hl' (Nat.zero_le 1) ξ').1 (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x') hk y v) =
      (fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl (Nat.zero_le 1) ξ).1 (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)) := by
  have h1 := fibreEquiv_apply hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl (Nat.zero_le 1) ξ hy v
  have h2 := fibreEquiv_apply hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' hk hx' hkg' h' hΦ hP hA' hl' (Nat.zero_le 1) ξ' (y := y) (ha ▸ hy) v
  rw [hξ] at h2
  constructor
  · intro hyC
    refine embC_injective hΦ _ _ (h2.trans ?_)
    exact (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T _) (hC.ev_cutF_mem hB 0 ξ.1 hyC)).trans (map_zero _).symm
  · intro hyC
    have h3 : evF 0 y (hC.cutF N hB 0 ξ.1) = evF 0 y ξ.1 := hC.ev_cutF_notMem hB 0 ξ.1 hyC
    have h2' := h2.trans (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v)) h3)
    by_cases hyp : y ∈ (endSystem δ hB).pts
    · have h4 : evF 0 y ξ.1 = 0 := (EndBundle.ev_mem_forms _ ξ.1).1.zero y hyp
      rw [h4] at h1 h2'
      exact (embC_injective hΦ _ _ (h2'.trans (map_zero _).symm)).trans (embC_injective hΦ _ _ (h1.trans (map_zero _).symm)).symm
    · have hyk : y ∈ (𝔅.necks hB).kept (hatPar x) := mid_subset_kept 𝔅 hB hx hy
      have hA1 := hA y hyp hyk
      have hA2 := hA' y hyp (ha ▸ hyk)
      have e1 := emb_glueQ hk hA1
      have e2 := emb_glueQ (𝔅 := 𝔅.withMaps a' u') (L := L.withMaps a' u') (hB := hB') hk hA2
      have e3 : wAt (𝔅.withMaps a' u') (L.withMaps a' u') hB' (k := k) hk x' β y = wAt 𝔅 L hB hk x' β y := congrArg (fun f => (f (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk y)).2) (glueMap_withMaps a' u' hB hB' 𝔅 L hk x')
      have e4 : glueQ β (𝔅.withMaps a' u') (L.withMaps a' u') hk x' (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk y) = glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) :=
        hΦ.injective (e2.trans (e3.trans ((hw y hyp hyk hyC).trans e1.symm)))
      refine embC_injective hΦ _ _ ((congrArg (fun q' => embC L.emb J.Jtilde q' _) e4).symm.trans (h2'.trans h1.symm))

end Fibre

end IsFreePart

end SFT
