import SFT.Building.CREndForms
import SFT.Building.ModelBundle
import SFT.Building.GluedForms

/-!
# The Cauchy–Riemann operator on the building before gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 11.1 to 11.3 and §18.3.

The maps are `ũ = q_n + h`, `z = (n, h)` in the space `ZSp`, with values in `ℝ × ℝᴺ`; the operator has values in the fixed space `formSc` of the `(0,1)`-forms with values in
`(ℝ × ℝᴺ) ⊗ ℂ`, on the surface before gluing.

* `IsCRField L 𝒥`: a smooth family `𝒥 : ℝᴺ → End(ℝ × ℝᴺ)` for which the trivial cylinders over the orbits at the punctures are solutions. The extension of `J̃`
  has this property (`exists_isCRField` in `CRFibre.lean`).
* `rawCR`: the values of the operator: a combination, with weights of sum `1`, of the form `(½ Dũ g, ½ Dũ g j)` and, on the discs, the anti-linear form with the value
  `(½ [∂_s ũ + 𝒥 ∂_t ũ], 0)` on `∂_s`.
* **`exists_unglued`**: the operator is sc-smooth in `z` and in finitely many parameters `v`, on which the endomorphisms `g_v` of the tangent spaces depend smoothly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-! ## 1. The endomorphisms of the target -/

/-- **A smooth family `𝒥 : ℝᴺ → End(ℝ × ℝᴺ)` for which the trivial cylinders at the punctures are solutions**: `(T, 0) + 𝒥(γ̂) (0, k γ̂') = 0`, `γ̂ = Φ ∘ γ`, for the loops `γ` of `L`. -/
structure IsCRField (L : BaseLoops B N) (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) : Prop where
  smooth : ContDiff ℝ ∞ 𝒥
  hol : ∀ z ∈ B.punct, ∀ u : ℝ, ((perOf B z, 0) : Tgt N) + 𝒥 (L.emb (L.γ z u)) (0, (covOf B z : ℝ) • deriv (fun u : ℝ => L.emb (L.γ z u)) u) = 0

/-- The coordinates of `ℝ × ℝᴺ` used in the operators at the ends. -/
def crdT (N : ℕ) : Tgt N ≃L[ℝ] SFT.Orbit.Tgt (Fin N) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (crdN N)

lemma crdT_apply (v : Tgt N) : crdT N v = (v.1, crdN N v.2) := rfl

/-- `𝒥` in these coordinates, with parameters. -/
def JCrd (P : Type) (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) (q : P × (Fin N → ℝ)) : SFT.Orbit.Tgt (Fin N) →L[ℝ] SFT.Orbit.Tgt (Fin N) :=
  (crdT N : Tgt N →L[ℝ] SFT.Orbit.Tgt (Fin N)) ∘L 𝒥 ((crdN N).symm q.2) ∘L ((crdT N).symm : SFT.Orbit.Tgt (Fin N) →L[ℝ] Tgt N)

lemma contDiff_JCrd (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] {𝒥 : RN N → Tgt N →L[ℝ] Tgt N} (h : ContDiff ℝ ∞ 𝒥) : ContDiff ℝ ∞ (JCrd P 𝒥) :=
  contDiff_const.clm_comp ((h.comp ((crdN N).symm.contDiff.comp contDiff_snd)).clm_comp contDiff_const)

/-! ## 2. The derivatives of the maps -/

section Deriv

include hB in
lemma pts_of_punct {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) : y ∉ B.punct := fun h => hy ((mem_pts_iff hB).2 (Or.inl h))

/-- The rest of the map is differentiable. -/
lemma mdiff_rest {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (u : ((endSystem δ hB).sp F 3 (Nat.le_succ 2)) 0) {y : (NodedSurface.sigma Y).S}
    (hy : y ∉ (endSystem δ hB).pts) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => (endSystem δ hB).ev F (Nat.le_succ 2) 0 z u) y :=
  NodedSurface.mdiff_of_hloc (k := 3) le_rfl ((EndSystem.eventually_notMem hy).mono fun _ hz => EndSystem.hloc_of_mem (EndSystem.ev_mem u) hz)

/-- `ũ` is differentiable off the punctures and nodal points. -/
lemma mdiff_mapOf (v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, Tgt N) (mapOf δ 𝔅 L hB v) y := by
  let _ := hB.fintypeFree
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Tgt N) ∞ (fun y => stdMap 𝔅 L (ZSp.par v) y) y :=
    ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (I' := 𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) y
      (contMDiffAt_stdMap hB (𝔅 := 𝔅) (L := L) (q := (ZSp.par v, y)) (pts_of_punct hB hy)) (contMDiffAt_const.prodMk contMDiffAt_id)
  have h2 := (mdiff_rest hB (ZSp.rest v) hy).add (h1.mdifferentiableAt (by simp))
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun x => mapOf_eq hB v x)

/-- The derivatives of a map in polar coordinates are its values on `∂_s` and `j ∂_s`. -/
lemma fderiv_polar {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {f : X.S → F}
    {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) (h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f (X.polar φ p)) :
    fderiv ℝ (fun q => f (X.polar φ q)) p (1, 0) = X.d f (X.polar φ p) (X.ds φ (X.polar φ p)) ∧
    fderiv ℝ (fun q => f (X.polar φ q)) p (0, 1) = X.d f (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) := by
  have h1 : X.polar φ p ∈ φ.source := φ.map_target hp
  have h2 : φ (X.polar φ p) = expPolar p := φ.right_inv hp
  have h3 : HasFDerivAt (fun q => f (X.polar φ q)) _ p := NodedSurface.d_polar hφ hp h
  rw [h3.fderiv, NodedSurface.ds, hφ.J_vec h1, h2]
  constructor
  · refine congrArg (fun c : ℂ => X.d f (X.polar φ p) (X.vec φ (X.polar φ p) c)) ?_
    simp [areaPLin_apply]; ring
  · refine congrArg (fun c : ℂ => X.d f (X.polar φ p) (X.vec φ (X.polar φ p) c)) ?_
    simp [areaPLin_apply]; ring

end Deriv

/-! ## 3. The operators at the ends -/

section Ends

variable {𝒥 : RN N → Tgt N →L[ℝ] Tgt N}

/-- The value `½ [∂_s w + 𝒥(w) ∂_t w]` at the point `y` of a disc. -/
def dsVal (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) (w : (NodedSurface.sigma Y).S → Tgt N) (φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (y : (NodedSurface.sigma Y).S) : Tgt N :=
  (1 / 2 : ℝ) • ((NodedSurface.sigma Y).d w y ((NodedSurface.sigma Y).ds φ y) +
    𝒥 (w y).2 ((NodedSurface.sigma Y).d w y ((NodedSurface.sigma Y).j.J y ((NodedSurface.sigma Y).ds φ y))))

/-- The inclusion `v ↦ v ⊗ 1`. -/
abbrev inlC (N : ℕ) : Tgt N →L[ℝ] Cx (RN N) := ContinuousLinearMap.inl ℝ (Tgt N) (Tgt N)

lemma hasDerivAt_punctLoop (e : PEnd B) (m : NPar B) (t : ℝ) (hd : Differentiable ℝ fun u : ℝ => L.emb (L.γ e.pt u)) :
    HasDerivAt (fun t => punctLoop L e (m, t)) ((e.sgn * covOf B e.pt) • deriv (fun u : ℝ => L.emb (L.γ e.pt u)) (e.sgn * covOf B e.pt * t + e.phase m)) t := by
  have h1 : HasDerivAt (fun t : ℝ => e.sgn * covOf B e.pt * t + e.phase m) (e.sgn * covOf B e.pt) t := by
    simpa using ((hasDerivAt_id t).const_mul (e.sgn * covOf B e.pt)).add_const (e.phase m)
  exact (hd _).hasDerivAt.scomp t h1

/-- **The operator at a point with a weight**, for a map which is asymptotic to a family of solutions. -/
theorem exists_end_aux {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts)
    (D : SFT.Orbit.CRData P (Fin N)) (hDJ : D.J = JCrd P 𝒥) (par : (ZSp δ hB N) 0 → P) (hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const P) univ par)
    (T c : (ZSp δ hB N) 0 → ℝ) (hol : ∀ z, D.IsHol (T z) (par z))
    (hw : ∀ z, ∀ q : ℝ × ℝ, 1 < q.1 → crdT N (mapOf δ 𝔅 L hB z ((NodedSurface.sigma Y).polar (𝔅.chart x) q)) = (T z * q.1 + c z, D.q (par z, q.2)) +
      crdT N ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 ((NodedSurface.sigma Y).polar (𝔅.chart x) q) (ZSp.rest z) - (endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 x (ZSp.rest z))) :
    ∃ M : (ZSp δ hB N) 0 → (formSc N δ hB) 0, IsScSmooth (E := ZSp δ hB N) (F := formSc N δ hB) univ M ∧ ∀ z, ∀ y ∉ (endSystem δ hB).pts,
      evF 0 y (M z) = surfCut (farCut 1) (𝔅.chart x) y • ((endSystem δ hB).cxBundle (RN N)).antiForm (𝔅.chart x) y (inlC N (dsVal 𝒥 (mapOf δ 𝔅 L hB z) (𝔅.chart x) y)) := by
  set W := endSystem δ hB with hWd
  set φ := 𝔅.chart x with hφd
  have hd : W.IsDisk φ x := 𝔅.isDisk hB hx
  have hκ := isCut_farCut (W := W) hx zero_le_one
  obtain ⟨M, hM, hMv⟩ := exists_endForm (W.cxBundle (RN N)) hd hx hκ D (inlC N ∘L ((crdT N).symm : SFT.Orbit.Tgt (Fin N) →L[ℝ] Tgt N))
  obtain ⟨R, hR⟩ := W.exists_clmOp (Nat.le_succ 2) (crdT N : Tgt N →L[ℝ] SFT.Orbit.Tgt (Fin N))
  have hu := isScDomain_univ (ZSp δ hB N)
  have h1 := hM.isScSmooth isOpen_univ
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := W.sp (SFT.Orbit.Tgt (Fin N)) 3 (Nat.le_succ 2)) univ fun z => R 0 (ZSp.rest z) :=
    IsScSmooth.comp hu (isScDomain_univ _) (R.isScSmooth (isScDomain_univ _)) (isScSmooth_rest hB) (mapsTo_univ _ _)
  have h3 : IsScDomain ((ScBanach.const P).prod (W.sp (SFT.Orbit.Tgt (Fin N)) 3 (Nat.le_succ 2))) ((univ : Set P) ×ˢ univ) := by
    rw [univ_prod_univ]; exact isScDomain_univ _
  refine ⟨fun z => M 0 (par z, R 0 (ZSp.rest z)), IsScSmooth.comp hu h3 h1 (hpar.scPair hu h2) (fun _ _ => ⟨mem_univ _, mem_univ _⟩), fun z y hy => ?_⟩
  by_cases hyd : y ∈ φ.symm '' closedBall 0 1
  swap
  · rw [surfCut_eq_zero hκ hyd, zero_smul]
    exact (hMv 0 _ _).2 y hyd
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ (NodedSurface.sigma Y).polar φ q = y := by
    obtain ⟨ζ, hζ, rfl⟩ := hyd
    have h0 : ζ ≠ 0 := by
      rintro rfl
      have h3 := φ.left_inv hd.hol.1
      rw [hd.hol.2.1] at h3
      exact hy (h3 ▸ hx)
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hζ
    exact ⟨p, by nlinarith [Real.pi_pos], rfl⟩
  refine ((hMv 0 _ _).1 q hq).trans ?_
  have hcut : surfCut (farCut 1) φ ((NodedSurface.sigma Y).polar φ q) = farCut 1 (expPolar q) := by
    rw [surfCut, if_pos (hd.polar_mem hq), hd.apply_polar hq]
  rw [hcut, map_smul]
  by_cases hq1 : q.1 ≤ 1
  · rw [farCut_expPolar, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, zero_smul]
  rw [not_le] at hq1
  refine congrArg (farCut 1 (expPolar q) • ·) (congrArg _ ?_)
  refine congrArg (inlC N) ((crdT N).symm_apply_eq.2 ?_)
  -- the map in polar coordinates
  have h4 : ∀ q' : ℝ × ℝ, 1 < q'.1 → punctMap W (Nat.le_succ 2) φ x 1 D (T z) (c z) (par z) (R 0 (ZSp.rest z)) q' =
      crdT N (mapOf δ 𝔅 L hB z ((NodedSurface.sigma Y).polar φ q')) := fun q' hq' => by
    rw [hw z q' hq', punctMap, endRd, hR, hR, map_sub, one_mul, one_mul]
    rfl
  have h5 : (fun q' : ℝ × ℝ => punctMap W (Nat.le_succ 2) φ x 1 D (T z) (c z) (par z) (R 0 (ZSp.rest z)) q') =ᶠ[𝓝 q]
      fun q' => crdT N (mapOf δ 𝔅 L hB z ((NodedSurface.sigma Y).polar φ q')) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq1] with q' hq' using h4 q' hq'
  have h6 := mdiff_mapOf 𝔅 L hB z hy
  have ht : expPolar q ∈ φ.target := hd.expPolar_mem hq
  have h7 : ∀ v, fderiv ℝ (punctMap W (Nat.le_succ 2) φ x 1 D (T z) (c z) (par z) (R 0 (ZSp.rest z))) q v =
      crdT N (fderiv ℝ (fun q' => mapOf δ 𝔅 L hB z ((NodedSurface.sigma Y).polar φ q')) q v) := fun v => by
    have h8 : DifferentiableAt ℝ (fun q' => mapOf δ 𝔅 L hB z ((NodedSurface.sigma Y).polar φ q')) q := (NodedSurface.d_polar hd.hol ht h6).differentiableAt
    rw [h5.fderiv_eq]
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] _ => A v) ((crdT N : Tgt N →L[ℝ] SFT.Orbit.Tgt (Fin N)).hasFDerivAt.comp q h8.hasFDerivAt).fderiv
  have h9 := punctExpr_eq (Nat.le_succ 2) le_rfl hd D (c z) (hol z) (R 0 (ZSp.rest z)) (y := q) (by rw [one_mul]; exact hq)
  refine h9.trans ?_
  rw [h7, h7, h4 q hq1, (fderiv_polar hd.hol ht h6).1, (fderiv_polar hd.hol ht h6).2, hDJ, dsVal, map_smul, map_add]
  have h10 : ∀ v : Tgt N, (crdN N).symm (crdT N v).2 = v.2 := fun v => (crdN N).symm_apply_apply v.2
  simp only [JCrd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, h10]

/-- **The operator at every point with a weight.** -/
theorem exists_end (hJ : IsCRField L 𝒥) {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) :
    ∃ M : (ZSp δ hB N) 0 → (formSc N δ hB) 0, IsScSmooth (E := ZSp δ hB N) (F := formSc N δ hB) univ M ∧ ∀ z, ∀ y ∉ (endSystem δ hB).pts,
      evF 0 y (M z) = surfCut (farCut 1) (𝔅.chart x) y • ((endSystem δ hB).cxBundle (RN N)).antiForm (𝔅.chart x) y (inlC N (dsVal 𝒥 (mapOf δ 𝔅 L hB z) (𝔅.chart x) y)) := by
  let _ := hB.fintypeFree
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  by_cases hxp : x ∈ B.punct
  · -- a puncture
    obtain ⟨e, rfl⟩ := PEnd.exists_pt hxp
    let D : SFT.Orbit.CRData (NPar B) (Fin N) :=
      { J := JCrd (NPar B) 𝒥
        q := fun p => crdN N (punctLoop L e p)
        smooth_J := contDiff_JCrd _ hJ.smooth
        smooth_q := (crdN N).contDiff.comp (contDiff_punctLoop L hB e)
        periodic := fun p t => congrArg (crdN N) (punctLoop_per L e p t) }
    have hd : Differentiable ℝ fun u : ℝ => L.emb (L.γ e.pt u) := (L.contDiff hB e.pt_mem).differentiable (by simp)
    refine exists_end_aux 𝔅 L hB hx D rfl (fun z => ZSp.par z) hpar1 (fun _ => e.sgn * perOf B e.pt) (fun z => e.cst (ZSp.par z)) (fun z t => ?_) fun z q hq => ?_
    · have h1 : D.qt (ZSp.par z, t) = crdN N ((e.sgn * covOf B e.pt) • deriv (fun u : ℝ => L.emb (L.γ e.pt u)) (e.sgn * covOf B e.pt * t + e.phase (ZSp.par z))) :=
        (D.hasDerivAt_q (ZSp.par z) t).unique ((crdN N).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_punctLoop L e (ZSp.par z) t hd))
      have h2 := hJ.hol e.pt e.pt_mem (e.sgn * covOf B e.pt * t + e.phase (ZSp.par z))
      rw [h1]
      have h3 : D.J (ZSp.par z, D.q (ZSp.par z, t)) = JCrd (NPar B) 𝒥 (ZSp.par z, crdN N (punctLoop L e (ZSp.par z, t))) := rfl
      rw [h3, JCrd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      have h4 : (crdT N).symm (0, crdN N ((e.sgn * covOf B e.pt) • deriv (fun u : ℝ => L.emb (L.γ e.pt u)) (e.sgn * covOf B e.pt * t + e.phase (ZSp.par z)))) =
          e.sgn • (0, (covOf B e.pt : ℝ) • deriv (fun u : ℝ => L.emb (L.γ e.pt u)) (e.sgn * covOf B e.pt * t + e.phase (ZSp.par z))) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, crdT_apply]
        simp only [Prod.smul_mk, smul_zero, smul_smul]
      have h5 : ((e.sgn * perOf B e.pt, 0) : SFT.Orbit.Tgt (Fin N)) = crdT N (e.sgn • (perOf B e.pt, 0)) := by
        rw [crdT_apply]; simp
      have h6 : punctLoop L e (ZSp.par z, t) = L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase (ZSp.par z) : ℝ) : S1)) := rfl
      rw [h4, h5, h6, ← map_add, map_smul, ← smul_add, h2, smul_zero, map_zero]
    · have h1 : ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 e.pt (ZSp.rest z)) = 0 := (EndSystem.ev_mem (ZSp.rest z)).2.1 _ e.pt_mem
      rw [h1, sub_zero, mapOf_eq, stdMap_polar hB _ e (zero_le_one.trans hq.le), Real.smoothTransition.one_of_one_le hq.le, one_smul, map_add, add_comm]
      rfl
  · -- a nodal point inside a floor
    have hxn := ((mem_pts_iff hB).1 hx).resolve_left hxp
    let D : SFT.Orbit.CRData (RN N) (Fin N) :=
      { J := JCrd (RN N) 𝒥
        q := fun p => crdN N p.1
        smooth_J := contDiff_JCrd _ hJ.smooth
        smooth_q := (crdN N).contDiff.comp contDiff_fst
        periodic := fun p t => rfl }
    have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (RN N)) univ fun z => (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 x (restQ hB 0 (ZSp.rest z)) :=
      IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_ev _ (isScDomain_univ _)) (isScSmooth_restQ hB) (mapsTo_univ _ _)
    refine exists_end_aux 𝔅 L hB hx D rfl _ hpar (fun _ => 0) (fun z => ((endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 x (ZSp.rest z)).1) (fun z t => ?_) fun z q hq => ?_
    · have h1 : ∀ p, D.qt (p, t) = 0 := fun p => (D.hasDerivAt_q p t).unique (hasDerivAt_const t (crdN N p))
      rw [h1]
      exact (congrArg (((0, 0) : SFT.Orbit.Tgt (Fin N)) + ·) (map_zero (D.J _))).trans (add_zero _)
    · have h3 := polar_mem_disc (𝔅.chart x) (p := q) (zero_le_one.trans hq.le)
      rw [mapOf_eq, stdMap_of_notMem, add_zero, map_sub, zero_mul, zero_add, ← add_sub_assoc, eq_sub_iff_add_eq, add_comm]
      · refine congrArg (· + _) (Prod.ext rfl ?_)
        exact (congrArg (crdN N) (ev_restQ hB (ZSp.rest z) x)).symm
      · exact fun z hz h => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl hz) (Or.inr hxn) fun h => hxp (h ▸ hz)) h h3

end Ends

/-! ## 4. The core and the join -/

section Join

variable {𝒥 : RN N → Tgt N →L[ℝ] Tgt N}

/-- The sum of the cut-off functions `β(s - s₀)` of the discs. -/
def ptsCut (s₀ : ℝ) (y : (NodedSurface.sigma Y).S) : ℝ := ∑ x ∈ (endSystem δ hB).finite_pts.toFinset, surfCut (farCut s₀) (𝔅.chart x) y

lemma contMDiff_ptsCut {s₀ : ℝ} (hs : 0 ≤ s₀) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (ptsCut 𝔅 hB s₀) := contMDiff_finsetSum fun _ hx =>
  contMDiff_surfCut (𝔅.isDisk hB ((endSystem δ hB).finite_pts.mem_toFinset.1 hx)) (isCut_farCut ((endSystem δ hB).finite_pts.mem_toFinset.1 hx) hs)

/-- On a disc only one of the functions is not zero. -/
lemma ptsCut_of_mem {s₀ : ℝ} (hs : 0 ≤ s₀) {x y : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) (hy : y ∈ (𝔅.chart x).symm '' closedBall 0 1) :
    ptsCut 𝔅 hB s₀ y = surfCut (farCut s₀) (𝔅.chart x) y := by
  refine Finset.sum_eq_single x (fun x' hx' hne => ?_) fun h => absurd ((endSystem δ hB).finite_pts.mem_toFinset.2 hx) h
  have hx' := (endSystem δ hB).finite_pts.mem_toFinset.1 hx'
  exact surfCut_eq_zero (isCut_farCut hx' hs) fun h => Set.disjoint_left.1 (𝔅.disjoint_disc ((mem_pts_iff hB).1 hx) ((mem_pts_iff hB).1 hx') hne.symm) hy h

lemma ptsCut_polar {s₀ : ℝ} (hs : 0 ≤ s₀) {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) {q : ℝ × ℝ} (hq : 0 ≤ q.1) :
    ptsCut 𝔅 hB s₀ ((NodedSurface.sigma Y).polar (𝔅.chart x) q) = β₀ (q.1 - s₀) := by
  have hd := 𝔅.isDisk hB hx
  rw [ptsCut_of_mem 𝔅 hB hs hx (polar_mem_disc _ hq), surfCut, if_pos (hd.polar_mem hq), hd.apply_polar hq, farCut_expPolar]

/-- The points of the discs with `s ≥ s₀`. -/
def deep (s₀ : ℝ) : Set (NodedSurface.sigma Y).S := ⋃ x ∈ (endSystem δ hB).finite_pts.toFinset, (𝔅.chart x).symm '' closedBall 0 (Real.exp (-2 * Real.pi * s₀))

lemma isClosed_deep {s₀ : ℝ} (hs : 0 ≤ s₀) : IsClosed (deep 𝔅 hB s₀) := isClosed_biUnion_finset fun x hx =>
  (((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn ((𝔅.chart x).continuousOn_symm.mono
    ((closedBall_subset_closedBall (Necks.exp_le_one hs)).trans (𝔅.isDisk hB ((endSystem δ hB).finite_pts.mem_toFinset.1 hx)).target)))).isClosed

lemma ptsCut_of_notMem {s₀ : ℝ} {y : (NodedSurface.sigma Y).S} (hy : y ∉ deep 𝔅 hB s₀) : ptsCut 𝔅 hB s₀ y = 0 := Finset.sum_eq_zero fun x hx => by
  rw [surfCut]
  split_ifs with h
  · have h1 : Real.exp (-2 * Real.pi * s₀) < ‖𝔅.chart x y‖ := not_le.1 fun h' => hy (mem_iUnion₂.2 ⟨x, hx, _, mem_closedBall_zero_iff.2 h', (𝔅.chart x).left_inv h⟩)
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq (norm_pos_iff.1 ((Real.exp_pos _).trans h1))
    rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h1
    rw [← hp, farCut_expPolar]
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [Real.pi_pos])
  · rfl

lemma ptsCut_deep {s₀ : ℝ} (hs : 0 ≤ s₀) {y : (NodedSurface.sigma Y).S} (hy : y ∈ deep 𝔅 hB (s₀ + 1)) : ptsCut 𝔅 hB s₀ y = 1 := by
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.1 hy
  have hx := (endSystem δ hB).finite_pts.mem_toFinset.1 hx
  have hd := 𝔅.isDisk hB hx
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (Necks.exp_le_one (by linarith)) hz
  have ht := hd.target hz1
  rw [ptsCut_of_mem 𝔅 hB hs hx ⟨z, hz1, rfl⟩, surfCut, if_pos ((𝔅.chart x).map_target ht), (𝔅.chart x).right_inv ht]
  by_cases h0 : z = 0
  · rw [h0, farCut_zero]
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_exp] at hz
    rw [farCut_expPolar]
    exact Real.smoothTransition.one_of_one_le (by nlinarith [Real.pi_pos])

lemma deep_mem_nhds {s₀ : ℝ} {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) : deep 𝔅 hB s₀ ∈ 𝓝 x := by
  have hd := 𝔅.isDisk hB hx
  have h1 : (𝔅.chart x) ⁻¹' ball 0 (Real.exp (-2 * Real.pi * s₀)) ∈ 𝓝 x :=
    ((𝔅.chart x).continuousAt hd.hol.1).preimage_mem_nhds (by rw [hd.hol.2.1]; exact ball_mem_nhds _ (Real.exp_pos _))
  filter_upwards [h1, (𝔅.chart x).open_source.mem_nhds hd.hol.1] with y hy hys
  exact mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, _, ball_subset_closedBall hy, (𝔅.chart x).left_inv hys⟩

/-- **The map in the space of maps which is `ũ` off the discs `{s ≥ 2}`.** -/
theorem exists_coreMapT : ∃ c : (ZSp δ hB N) 0 → ((endSystem δ hB).sp (Tgt N) 3 (Nat.le_succ 2)) 0,
    IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (Tgt N) 3 (Nat.le_succ 2)) univ c ∧
      ∀ v, ∀ y ∉ deep 𝔅 hB 2, mapOf δ 𝔅 L hB v y = (endSystem δ hB).ev (Tgt N) (Nat.le_succ 2) 0 y (c v) := by
  let _ := hB.fintypeFree
  set W := endSystem δ hB with hW
  let χ : (NodedSurface.sigma Y).S → ℝ := fun y => 1 - ptsCut 𝔅 hB 2 y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub (contMDiff_ptsCut 𝔅 hB zero_le_two)
  have near : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = 0 := fun x hx => by
    filter_upwards [deep_mem_nhds 𝔅 hB (s₀ := 2 + 1) hx] with y hy
    simp only [χ, ptsCut_deep 𝔅 hB zero_le_two hy, sub_self]
  have hf : ContMDiffOn (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, Tgt N) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => χ q.2 • stdMap 𝔅 L q.1 q.2) (univ ×ˢ univ) := by
    rintro ⟨m, y⟩ -
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hy : y ∈ B.punct
    · have h1 : ∀ᶠ q : NPar B × (NodedSurface.sigma Y).S in 𝓝 (m, y), χ q.2 = 0 :=
        (continuous_snd.tendsto (m, y)).eventually (near y ((mem_pts_iff hB).2 (Or.inl hy)))
      refine (contMDiffAt_const (c := (0 : Tgt N))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with q hq
      rw [hq, zero_smul]
    · exact ((hχ.comp contMDiff_snd).contMDiffAt).smul (contMDiffAt_stdMap hB (𝔅 := 𝔅) (L := L) (q := (m, y)) hy)
  obtain ⟨T, hT, hT'⟩ := W.exists_family (Tgt N) (Nat.le_succ 2) isOpen_univ (f := fun m y => χ y • stdMap 𝔅 L m y) hf (N := {y | χ y = 0})
    (fun x hx => near x hx) fun p _ y hy => by rw [show χ y = 0 from hy, zero_smul]
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  refine ⟨fun v => ZSp.rest v + T (ZSp.par v), (isScSmooth_rest hB).add hu (IsScSmooth.comp hu (isScDomain_univ _) hT hpar (mapsTo_univ _ _)), fun v y hy => ?_⟩
  have h1 : χ y = 1 := by simp only [χ, ptsCut_of_notMem 𝔅 hB hy, sub_zero]
  rw [map_add, hT' _ (mem_univ _), h1, one_smul, mapOf_eq]

/-- **The values of the operator**: with `b = Σ β(s - 1)`, the form `(1 - b) (½ D g, ½ D g j)`, `D = T w`, plus `b` times the anti-linear form with the value `(½ [∂_s w + 𝒥(w) ∂_t w], 0)` on
`∂_s`. -/
def rawCR (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) (g : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2) (w : (NodedSurface.sigma Y).S → Tgt N) (y : (NodedSurface.sigma Y).S) : E2 →L[ℝ] Cx (RN N) :=
  (1 - ptsCut 𝔅 hB 1 y) • EndSystem.crForm (X := NodedSurface.sigma Y) (mulI (RN N)) (inlC N) y (g y) ((NodedSurface.sigma Y).d w y) +
    ∑ x ∈ (endSystem δ hB).finite_pts.toFinset, surfCut (farCut 1) (𝔅.chart x) y • ((endSystem δ hB).cxBundle (RN N)).antiForm (𝔅.chart x) y (inlC N (dsVal 𝒥 w (𝔅.chart x) y))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {O : Set V}

/-- **The Cauchy–Riemann operator on the building before gluing** is sc-smooth in the parameter `v` and in the map, with values in the fixed space of forms. -/
theorem exists_unglued (hJ : IsCRField L 𝒥) (hO : IsOpen O) {g : V → (NodedSurface.sigma Y).S → E2 →L[ℝ] E2} (hg : IsSmoothEnd (endSystem δ hB) O g) :
    ∃ M : V × (ZSp δ hB N) 0 → (formSc N δ hB) 0, IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := formSc N δ hB) (O ×ˢ univ) M ∧
      ∀ v ∈ O, ∀ z, ∀ y ∉ (endSystem δ hB).pts, evF 0 y (M (v, z)) = rawCR 𝔅 hB 𝒥 (g v) (mapOf δ 𝔅 L hB z) y := by
  classical
  set W := endSystem δ hB with hW
  let b : (NodedSurface.sigma Y).S → ℝ := fun y => 1 - ptsCut 𝔅 hB 1 y
  have hb : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ b := contMDiff_const.sub (contMDiff_ptsCut 𝔅 hB zero_le_one)
  have hb0 : ∀ y ∈ deep 𝔅 hB (1 + 1), b y = 0 := fun y hy => by simp only [b, ptsCut_deep 𝔅 hB zero_le_one hy, sub_self]
  have hbW : Disjoint (tsupport b) W.pts := Set.disjoint_left.2 fun x hx hxp => by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    filter_upwards [deep_mem_nhds 𝔅 hB (s₀ := 1 + 1) hxp] with y hy using hb0 y hy
  obtain ⟨M₀, hM₀, hM₀v⟩ := exists_coreForm (W := W) mulI_mulI (inlC N) hb hbW hO hg
  obtain ⟨c, hc, hcv⟩ := exists_coreMapT 𝔅 L hB
  choose! M₁ hM₁ hM₁v using fun x (hx : x ∈ W.pts) => exists_end 𝔅 L hB hJ hx
  have hU : IsScDomain ((ScBanach.const V).prod (ZSp δ hB N)) (O ×ˢ univ) := by
    have h1 := (isScDomain_univ ((ScBanach.const V).prod (ZSp δ hB N))).inter_isOpen (hO.prod isOpen_univ)
    rwa [univ_inter] at h1
  have hU' : IsScDomain ((ScBanach.const V).prod (W.sp (Tgt N) 3 (Nat.le_succ 2))) (O ×ˢ univ) := by
    have h1 := (isScDomain_univ ((ScBanach.const V).prod (W.sp (Tgt N) 3 (Nat.le_succ 2)))).inter_isOpen (hO.prod isOpen_univ)
    rwa [univ_inter] at h1
  have hfst : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := ScBanach.const V) (O ×ˢ univ) fun p => p.1 := (fstSc _ _).isScSmooth hU
  have hsnd : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := ZSp δ hB N) (O ×ˢ univ) fun p => p.2 := (sndSc _ _).isScSmooth hU
  have h1 : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := formSc N δ hB) (O ×ˢ univ) fun p => M₀ 0 (p.1, c p.2) :=
    IsScSmooth.comp hU hU' (hM₀.isScSmooth hO) (hfst.scPair hU (IsScSmooth.comp hU (isScDomain_univ _) hc hsnd (mapsTo_univ _ _))) fun p hp => ⟨hp.1, mem_univ _⟩
  have h2 : IsScSmooth (E := (ScBanach.const V).prod (ZSp δ hB N)) (F := formSc N δ hB) (O ×ˢ univ) fun p => ∑ x ∈ W.finite_pts.toFinset, M₁ x p.2 :=
    IsScSmooth.finsetSum hU _ fun x hx => IsScSmooth.comp hU (isScDomain_univ _) (hM₁ x (W.finite_pts.mem_toFinset.1 hx)) hsnd (mapsTo_univ _ _)
  refine ⟨fun p => M₀ 0 (p.1, c p.2) + ∑ x ∈ W.finite_pts.toFinset, M₁ x p.2, h1.add hU h2, fun v hv z y hy => ?_⟩
  rw [map_add, map_sum, rawCR, Finset.sum_congr rfl fun x hx => hM₁v x (W.finite_pts.mem_toFinset.1 hx) z y hy]
  congr 1
  refine (hM₀v 0 v hv _ y hy).trans ?_
  by_cases hyb : b y = 0
  · change b y • _ = b y • _
    rw [hyb, zero_smul, zero_smul]
  · have h3 : y ∉ deep 𝔅 hB 2 := fun h => hyb (hb0 y (by rwa [one_add_one_eq_two]))
    have h4 : (fun x => W.ev (Tgt N) (Nat.le_succ 2) 0 x (c z)) =ᶠ[𝓝 y] mapOf δ 𝔅 L hB z := by
      filter_upwards [(isClosed_deep 𝔅 hB zero_le_two).isOpen_compl.mem_nhds h3] with x hx using (hcv z x hx).symm
    have h5 : (NodedSurface.sigma Y).d (fun x => W.ev (Tgt N) (Nat.le_succ 2) 0 x (c z)) y = (NodedSurface.sigma Y).d (mapOf δ 𝔅 L hB z) y := h4.mfderiv_eq
    rw [h5]

end Join

end SFT
