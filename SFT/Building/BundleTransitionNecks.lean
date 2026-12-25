import SFT.Building.BundleTransitionCore
import SFT.Building.BundleTransitionEnds

/-!
# The rules for the transported forms at the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

* `exists_neckRel`: at a neck of `S'` with parameter `0` at `t₀` the isomorphisms `Φ_t⁻¹` have the form `z ↦ z exp(A(θ) + U(θ, z, c'/z))` in the coordinates of a neck of `S`, and `c = c' exp(B(θ))`.
* `TransRel.val_polar`: the values of the transported form on `∂_s` in polar coordinates.
* **`isLocalRule_neck`**: the rule at a nodal point of `S'` with parameter `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ}

/-! ## 1. The necks of the surface and of its pieces -/

/-- The discs and the parameter at a point of a neck, on the piece which contains it. -/
theorem neck_piece (q : X.Srf.nodes × Bool) {c : X.I} (x : nodalPts (X.Y c)) (h : X.Nk.pt q = ⟨c, x.1⟩) :
    (∀ z, (X.Nk.φ q).symm z = inPiece X.Y c ((X.disks c).pt x z)) ∧ ∀ p ∈ X.O, (gpar p c).toPlumbing.at' x = gluingConst (hatPar p.1 q.1) := by
  have hf : (⟨c, x.1⟩ : X.Srf.S) ∉ X.B.neg ∪ X.B.pos := fun h => Set.disjoint_left.1 X.hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)
  refine ⟨fun z => ?_, fun p hp => ?_⟩
  · have h1 : X.Nk.φ q = sigmaChart c ((X.𝓕.𝔅.𝒟 c).chart x) := (congrArg X.𝓕.𝔅.chart h).trans (chart_nodal' x hf)
    rw [h1, sigmaChart_symm, X.𝓕.discs c]; rfl
  · have h2 : (gpar p c).1 (nodeOf x) = hatPar p.1 q.1 := by
      rw [gpar_eq hp]
      have h3 : Sym2.map (Sigma.mk c) (nodeOf x).1 = q.1.1 := by
        have h4 : (⟨c, x.1⟩ : X.Srf.S) ∈ q.1.1 := h ▸ nodePt_mem X.hB q
        have h5 : Sym2.map (Sigma.mk c) (nodeOf x).1 = s((⟨c, x.1⟩ : X.Srf.S), ⟨c, (partner x).1⟩) := by rw [nodeOf_eq]; rfl
        rw [h5]
        exact X.Srf.disjoint _ (mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩) _ q.1.2 _ (Sym2.mem_mk_left _ _) h4
      exact congrArg (glPar p.1) h3
    exact congrArg gluingConst h2

theorem exists_neck_eq {y : X.Srf.S} (hy : y ∈ X.Srf.nodalPts) : ∃ q, X.Nk.pt q = y := by
  obtain ⟨i, hi, h⟩ := hy
  have h1 := necks_pair X.hB X.𝓕.𝔅 ⟨i, hi⟩
  change i = _ at h1
  rw [h1, Sym2.mem_iff] at h
  rcases h with h | h
  · exact ⟨_, h.symm⟩
  · exact ⟨_, h.symm⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {T : Type*} [TopologicalSpace T] {θ : T → P} {p : T → X.Sp 0} {p' : T → X'.Sp 0}
  {t₀ : T} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}

/-- **The normal form at a neck of `S'` with parameter `0`** in the coordinates of the necks of the buildings. -/
theorem exists_neckRel (hΦ : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (q' : X'.Srf.nodes × Bool) (h0 : hatPar (p' t₀).1 q'.1 = 0) :
    ∃ (q : X.Srf.nodes × Bool) (A Bf : P → ℂ) (U : P × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ A w) ∧ (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ Bf w) ∧
      (∀ᶠ z in 𝓝 (θ t₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧ (∀ w, U (w, 0) = 0) ∧ hatPar (p t₀).1 q.1 = 0 ∧ isoRel Φ t₀ (X.Nk.pt q) (X'.Nk.pt q') ∧
      ∀ᶠ t in 𝓝 t₀, gluingConst (hatPar (p t).1 q.1) = gluingConst (hatPar (p' t).1 q'.1) * Complex.exp (Bf (θ t)) ∧
        ∀ z : ℂ, ‖z‖ < ρ → (gluingConst (hatPar (p' t).1 q'.1) ≠ 0 → ‖gluingConst (hatPar (p' t).1 q'.1)‖ / ρ < ‖z‖) →
          isoRel Φ t ((X.Nk.φ q).symm (neckFactor A U (θ t) (gluingConst (hatPar (p' t).1 q'.1)) z)) ((X'.Nk.φ q').symm z) := by
  have h' := (smoothFamilyAt_iff (hp := hp) (hp' := hp') (Φ := Φ)).1 hΦ
  obtain ⟨e, h1, h2⟩ := h'
  obtain ⟨c', y, hy⟩ : ∃ c', ∃ y : nodalPts (X'.Y c'), X'.Nk.pt q' = ⟨c', y.1⟩ := by
    have h3 : X'.Nk.pt q' ∈ X'.Srf.nodalPts := nodePt_nodal X'.hB q'
    exact ⟨_, ⟨_, mem_nodalPts_sigma.1 h3⟩, rfl⟩
  obtain ⟨c, rfl⟩ := e.surjective c'
  obtain ⟨a1, a2⟩ := neck_piece q' y hy
  obtain ⟨x, h3, -⟩ := (h2 c).nodes' y ((a2 _ (hp' t₀)).trans (by rw [h0, gluingConst_zero]))
  obtain ⟨q, hq⟩ := exists_neck_eq (X := X) (y := ⟨c, x.1⟩) (mem_nodalPts_sigma.2 x.2)
  obtain ⟨b1, b2⟩ := neck_piece q x hq
  have h4 := h3.node
  obtain ⟨A, Bf, U, ρ, d1, d2, d3, d4, d5, d6, d7, d8⟩ := h3
  have key : ∀ t, (∀ c, MapsPiece (Φ t) c (e c)) → ∀ u v, pieceMap (Φ t).symm (e c) c (pj (p' t) (e c) v) = pj (p t) c u → isoRel Φ t (inPiece X.Y c u) (inPiece X'.Y (e c) v) := fun t ht u v h =>
    apply_eq_of_symm ((MapsPiece.symm ht c).eq_iff.1 h)
  refine ⟨q, A, Bf, U, ρ, d1, d2, d3, d4, d5, d6, gluingConst_eq_zero_iff.1 ((b2 _ (hp t₀)).symm.trans d8.self_of_nhds.1 |>.trans (by rw [d7, zero_mul])), ?_, ?_⟩
  · rw [hq, hy]; exact key t₀ h1.self_of_nhds _ _ h4
  · filter_upwards [h1, d8] with t c1 c2
    rw [a2 _ (hp' t), b2 _ (hp t)] at c2
    refine ⟨c2.1, fun z hz hz' => ?_⟩
    rw [a1, b1]
    exact key t c1 _ _ (c2.2 z hz hz').2.2.2

/-! ## 2. Values in polar coordinates -/

/-- **The curve `r ↦ (s, t) = σ(r)`** in polar coordinates. -/
theorem hasMFDerivAt_polar_curve {S : NodedSurface} {φ : OpenPartialHomeomorph S.S ℂ} {z : S.S} (hφ : S.IsHolChart φ z) {σ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {r : ℝ} (hσ : HasDerivAt σ v r) (h : expPolar (σ r) ∈ φ.target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun r => S.polar φ (σ r)) r (ContinuousLinearMap.toSpanSingleton ℝ (v.1 • S.ds φ (S.polar φ (σ r)) + v.2 • S.j.J (S.polar φ (σ r)) (S.ds φ (S.polar φ (σ r))))) := by
  have h1 := φ.map_target h
  have e : φ (S.polar φ (σ r)) = expPolar (σ r) := φ.right_inv h
  have h2 := hφ.hasMFDerivAt_symm h1
  rw [φ.right_inv h] at h2
  have hv1 : HasDerivAt (fun r => (σ r).1) v.1 r := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := σ r)).comp_hasDerivAt r hσ
  have hv2 : HasDerivAt (fun r => (σ r).2) v.2 r := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := σ r)).comp_hasDerivAt r hσ
  have h3 : HasDerivAt (fun r => expPolar (σ r)) ((v.1 : ℂ) * (-2 * Real.pi * expPolar (σ r)) + v.2 * (Complex.I * (-2 * Real.pi * expPolar (σ r)))) r := by
    have h4 : HasDerivAt (fun r => (-2 * Real.pi * (((σ r).1 : ℂ) + ((σ r).2 : ℂ) * Complex.I) : ℂ)) (-2 * Real.pi * ((v.1 : ℂ) + v.2 * Complex.I)) r :=
      ((hv1.ofReal_comp).add ((hv2.ofReal_comp).mul_const Complex.I)).const_mul _
    refine h4.cexp.congr_deriv ?_
    simp only [expPolar]; ring
  refine (h2.comp r h3.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
  ext
  change S.vec φ (S.polar φ (σ r)) ((1 : ℝ) • ((v.1 : ℂ) * (-2 * Real.pi * expPolar (σ r)) + v.2 * (Complex.I * (-2 * Real.pi * expPolar (σ r))))) =
    (1 : ℝ) • (v.1 • S.vec φ (S.polar φ (σ r)) (-2 * Real.pi * φ (S.polar φ (σ r))) + v.2 • S.j.J (S.polar φ (σ r)) (S.vec φ (S.polar φ (σ r)) (-2 * Real.pi * φ (S.polar φ (σ r)))))
  have h1' : S.polar φ (σ r) ∈ φ.source := h1
  rw [one_smul, one_smul, hφ.J_vec h1', ← map_smul, ← map_smul, ← map_add, e, Complex.real_smul, Complex.real_smul]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F}

/-- **The values of the transported form on `∂_s`**, if `Φ⁻¹` is given by `σ` in polar coordinates and `χ = Id`, `χ' = Id` at the two points. -/
theorem TransRel.val_polar {x : X.Sp 0} {x' : X'.Sp 0} {hx : x ∈ X.O} {hx' : x' ∈ X'.O} {Ψ : Building.Iso (glued x hx) (glued x' hx')} {η : X.Srf.S → E2 →L[ℝ] F} {η' : X'.Srf.S → E2 →L[ℝ] F} (hK : TransRel J₀ Ψ η η')
    {φ : OpenPartialHomeomorph X.Srf.S ℂ} {ψ : OpenPartialHomeomorph X'.Srf.S ℂ} {z : X.Srf.S} {z' : X'.Srf.S} (hφ : X.Wt.IsDisk φ z) (hψ : X'.Wt.IsDisk ψ z') {σ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hq : 0 ≤ q.1) (hσq : 0 ≤ (σ q).1) (h1 : ∀ v, shiftJ X.Srf.j (X.strJ x.2) (X.Srf.polar φ (σ q)) v = v) (h2 : ∀ v, shiftJ X'.Srf.j (X'.strJ x'.2) (X'.Srf.polar ψ q) v = v)
    (hm : X.Srf.polar φ (σ q) ∈ X.Nk.mid (hatPar x.1)) (hm' : X'.Srf.polar ψ q ∈ X'.Nk.mid (hatPar x'.1)) (h : ∀ᶠ r in 𝓝 q, Ψ.φ.φ (pr x (X.Srf.polar φ (σ r))) = pr x' (X'.Srf.polar ψ r)) :
    η' (X'.Srf.polar ψ q) (X'.Srf.ds ψ (X'.Srf.polar ψ q)) = conjMul J₀ ⟨(fderiv ℝ σ q (1, 0)).1, (fderiv ℝ σ q (1, 0)).2⟩ (η (X.Srf.polar φ (σ q)) (X.Srf.ds φ (X.Srf.polar φ (σ q)))) := by
  obtain ⟨s, t⟩ := q
  have a1 : HasDerivAt (fun r : ℝ => ((r, t) : ℝ × ℝ)) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have a2 : HasDerivAt (fun r : ℝ => σ (r, t)) (fderiv ℝ σ (s, t) (1, 0)) s := ((hσ.differentiable (by simp) (s, t)).hasFDerivAt).comp_hasDerivAt s a1
  have b1 := hasMFDerivAt_polar_curve hφ.hol a2 (hφ.expPolar_mem hσq)
  have b2 := hasMFDerivAt_polar_curve hψ.hol a1 (hψ.expPolar_mem hq)
  have a3 : Tendsto (fun r : ℝ => ((r, t) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, t)) := a1.continuousAt
  have c := Corr.of_curve (Φ := Ψ) b1 b2 (mid_subset_dom hx hm) (mid_subset_dom hx' hm') (a3.eventually h)
  have d := hK.val _ (hφ.polar_notMem hσq) hm _ hm' _ _ c
  rw [h1, h2, one_smul, zero_smul, add_zero, map_add, map_smul, map_smul, hK.anti] at d
  rw [d, conjMul_apply, smul_neg, sub_eq_add_neg]

/-! ## 3. Points of the discs -/

/-- Points of the disc of a neck with parameter `0` are used for the glued surface. -/
theorem mem_below_of_zero {a : X.Srf.nodes → ℂ} {q : X.Srf.nodes × Bool} (h0 : a q.1 = 0) {h : X.Srf.nodes → ℝ} (hh : ∀ i, a i ≠ 0 → 0 ≤ h i) {z : ℂ} (hz : ‖z‖ ≤ 1) : (X.Nk.φ q).symm z ∈ X.Nk.below a h := fun i hi b hb => by
  have hne : q ≠ (i, b) := fun e => hi (by rw [← h0, e])
  exact Set.disjoint_left.1 (X.Nk.disj q (i, b) hne) ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩ (image_mono (closedBall_subset_closedBall (Necks.exp_le_one (hh i hi))) hb)

theorem pt_eq_symm (q : X.Srf.nodes × Bool) : X.Nk.pt q = (X.Nk.φ q).symm 0 := by
  have h := (X.Nk.disk q).hol
  rw [← h.2.1, (X.Nk.φ q).left_inv h.1]

theorem polar_mem_mid {x : X.Sp 0} (hx : x ∈ X.O) {q : X.Srf.nodes × Bool} {r : ℝ × ℝ} (h0 : 0 ≤ r.1) (h : hatPar x.1 q.1 ≠ 0 → r.1 < glLength (hatPar x.1 q.1) / 2 + 1) : X.Srf.polar (X.Nk.φ q) r ∈ X.Nk.mid (hatPar x.1) := by
  have h1 := Necks.NeckGluing.mid_pos (hatPar_mem (mem_hatDom hx))
  by_cases h2 : hatPar x.1 q.1 = 0
  · exact mem_below_of_zero h2 h1 (by rw [GWMemoir.norm_expPolar]; exact Necks.exp_le_one h0)
  · exact (Necks.polar_mem_below (N := X.Nk) h2 q.2 h0 h1).2 (h h2)

/-- `χ_v = Id` on the discs of the necks. -/
theorem shiftJ_neck {x : X.Sp 0} (hx : x ∈ X.O) (q : X.Srf.nodes × Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) (v : E2) : shiftJ X.Srf.j (X.strJ x.2) ((X.Nk.φ q).symm z) v = v := by
  have h3 : X.Nk.pt q ∈ X.Srf.nodalPts := nodePt_nodal X.hB q
  obtain ⟨c, y, hy⟩ : ∃ c, ∃ y : nodalPts (X.Y c), X.Nk.pt q = ⟨c, y.1⟩ := ⟨_, ⟨_, mem_nodalPts_sigma.1 h3⟩, rfl⟩
  rw [(neck_piece q y hy).1, ← withK_str hx]
  refine shiftJ_eq_id (j := (X.Y c).j) (κ := X.str x c) ?_ v
  have h4 := X.𝓕.agrees_parO x c
  rw [X.𝓕.discs c] at h4
  exact h4 y _ (SmallDiskStructure.pt_mem_cdisk hz hz)

/-- The weights at corresponding points are equal. -/
theorem weight_eq (D : X.FormData) (D' : X'.FormData) {x : X.Sp 0} {x' : X'.Sp 0} {hx : x ∈ X.O} {hx' : x' ∈ X'.O} (Ψ : Building.Iso (glued x hx) (glued x' hx')) {y : X.Srf.S} {y' : X'.Srf.S}
    (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) (hy' : y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar x'.1)) (h : Ψ.φ.φ (pr x y) = pr x' y') (hyp : y ∈ X.Wt.pts) (m : ℕ) : X'.Wt.w m y' = X.Wt.w m y := by
  have n1 := neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO x) (mem_hatDom hx) (D.good x hx).free (isBuilding hx)
  have n2 := neckGluing_building X'.𝓕.𝔅 X'.L X'.hB (X'.𝓕.agrees_parO x') (mem_hatDom hx') (D'.good x' hx').free (isBuilding hx')
  have hyp' := (pts_iff D D' Ψ hy hy' h).1 hyp
  rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hx)] at hy
  rw [← below_eq_dom X'.𝓕.𝔅 X'.hB (mem_hatDom hx')] at hy'
  have h1 := (Ψ.isoAlong (d := δ)).w m (pr x y) ((n1.pts y hy).2 hyp)
  rw [h] at h1
  exact (n2.weight y' hy' hyp' m).symm.trans (h1.trans (n1.weight y hy hyp m))

end ChartData

end SFT
