import SFT.Orientation.CylinderMapOr
import SFT.Orientation.ConstraintUnit
import SFT.Orientation.NeckFrameModel

/-!
# The constants of a trivial cylinder, and the constraint at one point

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

The linearized operator of a trivial cylinder, with all constants at the two ends, has the kernel `{b ∂_a + λ R}` and is onto. A point `z` on the cylinder with a constraint transversal to the cylinder removes this kernel. Here the orientation of the operator which remains is computed.

* `OrbitData.IsCylinder.cutS`: a function on the cylinder which is `1` near the positive and `-1` near the negative puncture.
* `OrbitData.IsCylinder.fieldS`: the fields `b ∂_a + λ R` with a common part and a part which is opposite at the two ends.
* `OrbitData.IsCylinder.cr_fieldS`: the operator on these fields.
* **`OrbitData.IsCylinder.constrOr_eq_unitOr`**: with the complex orientation of the constants and of the constraints, the orientation `mapOr` of a trivial cylinder gives `1 ⊗ 1*` on `{constraint = 0}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold Polyfold.CylinderSobolev
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff)
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops cstLoop iStr)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

/-! ## 1. A linear family of sections with limits -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-- **A linear family of sections with given limits** is given by a linear map to the pairs (constants, sections). -/
theorem exists_lift_map {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (ξ : U →ₗ[ℝ] X.S → ℝ × (ι → ℝ)) (c : U →ₗ[ℝ] (W.Γ → ℝ × ℝ)) (hc : ∀ v, HasLimits 𝒜 D₀ (c v) (ξ v)) :
    ∃ s : U →L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, (∀ v, (s v).1 = c v) ∧ ∀ v, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (s v) (ξ v) := by
  let b := Module.finBasis ℝ U
  choose q hq1 hq2 using fun i => exists_reps_map 𝒜 h D₀ (hc (b i)) hℓ m
  have e1 : ∀ v, (b.constr ℝ q) v = ∑ i, b.repr v i • q i := fun v => b.constr_apply_fintype ℝ q v
  have e2 : ∀ {G : Type _} [AddCommGroup G] [Module ℝ G] (f : U →ₗ[ℝ] G) (v : U), f v = ∑ i, b.repr v i • f (b i) := fun f v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul f _ _
  refine ⟨LinearMap.toContinuousLinearMap (b.constr ℝ q), fun v => ?_, fun v => ?_⟩
  · refine (congrArg Prod.fst (e1 v)).trans ?_
    rw [Prod.fst_sum, e2 c v]
    exact Finset.sum_congr rfl fun i _ => by rw [Prod.smul_fst, hq1]
  · change Reps m _ _ hℓ ((b.constr ℝ q) v) _
    rw [e1, e2 ξ v]
    exact reps_sum _ fun i => (hq2 i).smul _

end Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {a : X.S → ℝ} {u : X.S → Q}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u)

namespace OrbitData

/-! ## 2. The fields -/

variable (𝒪 : OrbitData W J a u) (p n' : W.Γ)

/-- **`1 - 2β(s)`** on the cylinder: `1` near the positive and `-1` near the negative puncture. -/
def cutS (y : X.S) : ℝ := 1 - 2 * stdCutoff (SFT.cyl (𝒪.φ p y)).1

variable (Φ H u) in
/-- The field `Re ζ ∂_a + Im ζ R`. -/
def cxSec (ζ : ℂ) (y : X.S) : ℝ × (ι → ℝ) := constSec H Φ u (ζ.re, ζ.im) y

theorem cxSec_add (ζ ζ' : ℂ) (y : X.S) : cxSec H u Φ (ζ + ζ') y = cxSec H u Φ ζ y + cxSec H u Φ ζ' y := constSec_add (ζ.re, ζ.im) (ζ'.re, ζ'.im) y
theorem cxSec_smul (r : ℝ) (ζ : ℂ) (y : X.S) : cxSec H u Φ (r • ζ) y = r • cxSec H u Φ ζ y := by
  rw [cxSec, cxSec, ← constSec_smul]
  congr 1
  exact Prod.ext (by simp) (by simp)

variable (Φ) in
/-- **The fields** `w + (1 - 2β(s)) z`, `w, z ∈ ℂ = ⟨∂_a, R⟩`. -/
def fieldS : (ℂ × ℂ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ) where
  toFun v y := cxSec H u Φ (v.1 + 𝒪.cutS p y • v.2) y
  map_add' v v' := funext fun y => by
    rw [Pi.add_apply, ← cxSec_add]
    congr 1
    rw [Prod.fst_add, Prod.snd_add, smul_add]; abel
  map_smul' r v := funext fun y => by
    rw [Pi.smul_apply, RingHom.id_apply, ← cxSec_smul]
    congr 1
    rw [Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm]

theorem fieldS_apply (v : ℂ × ℂ) (y : X.S) : 𝒪.fieldS Φ p v y = cxSec H u Φ (v.1 + 𝒪.cutS p y • v.2) y := rfl

variable (D₀ : PunctChoice W J a u)

/-- **Their limits**: `w + z` at the positive and `w - z` at the negative puncture. -/
def limS : (ℂ × ℂ) →ₗ[ℝ] (W.Γ → ℝ × ℝ) where
  toFun v x := ((v.1 + 𝒪.ε x • v.2).re, (v.1 + 𝒪.ε x • v.2).im * (D₀ x).A⁻¹)
  map_add' v v' := funext fun x => Prod.ext (by simp; ring) (by simp; ring)
  map_smul' r v := funext fun x => Prod.ext (by simp; ring) (by simp; ring)

theorem limS_apply (v : ℂ × ℂ) (x : W.Γ) : 𝒪.limS D₀ v x = ((v.1 + 𝒪.ε x • v.2).re, (v.1 + 𝒪.ε x • v.2).im * (D₀ x).A⁻¹) := rfl

namespace IsCylinder

variable {𝒪 p n'} (hC : 𝒪.IsCylinder p n')
include hC

theorem target_p (q : ℝ × ℝ) : expPolar q ∈ (𝒪.φ p).target := by rw [hC.coord.target]; exact mem_univ _

theorem exists_polar_p {y : X.S} (hy : y ∉ W.pts) : ∃ q, X.polar (𝒪.φ p) q = y :=
  exists_polar_eq (𝒪.end_ p).end_ (by rw [hC.source]; exact fun e => hy (e ▸ Or.inl n'.2)) fun e => hy (e ▸ Or.inl p.2)

theorem cutS_polar (q : ℝ × ℝ) : 𝒪.cutS p (X.polar (𝒪.φ p) q) = 1 - 2 * stdCutoff q.1 := by
  rw [cutS, NodedSurface.polar, (𝒪.φ p).right_inv (hC.target_p q), cyl_expPolar_fst]

theorem smooth_cutS {y : X.S} (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (𝒪.cutS p) y := by
  have hs : y ∈ (𝒪.φ p).source := by rw [hC.source]; exact fun e => hy (e ▸ Or.inl n'.2)
  have h1 := (𝒪.end_ p).end_.hol
  exact contMDiffAt_cyl (G := fun q : ℝ × ℝ => 1 - 2 * stdCutoff q.1) (h1.smooth y hs) (fun e => hy ((𝒪.φ p).injOn hs h1.1 (e.trans h1.2.1.symm) ▸ Or.inl p.2))
    (contDiff_const.sub (contDiff_const.mul (isCutoff_stdCutoff.smooth.comp contDiff_fst))).contMDiff fun _ _ => rfl

/-- Near a puncture the function `cutS` is the sign of the puncture. -/
theorem cutS_near (x : W.Γ) : ∀ᶠ y in 𝓝[≠] x.1, 𝒪.cutS p y = 𝒪.ε x := by
  rcases hC.all x with rfl | rfl
  · refine (𝒪.end_ x).end_.hol.eventually_of_polar_ge (s := 1) fun q hq => ?_
    have h1 := isCutoff_stdCutoff.symm q.1
    rw [isCutoff_stdCutoff.one_of_le (-q.1) (by linarith)] at h1
    rw [hC.cutS_polar, hC.pos]; linarith
  · refine (𝒪.end_ x).end_.hol.eventually_of_polar_ge (s := 1) fun q hq => ?_
    rw [hC.coord.polar_neg, hC.cutS_polar, hC.neg, isCutoff_stdCutoff.one_of_le (-q).1 (by rw [Prod.fst_neg]; linarith)]; norm_num

variable {D₀}

include h in
/-- The fields have these limits. -/
theorem hasLimits_fieldS [Fintype W.Γ] (v : ℂ × ℂ) : HasLimits 𝒜 D₀ (𝒪.limS D₀ v) (𝒪.fieldS Φ p v) where
  smooth y hy := by
    have h1 := smooth_constSec 𝒜 (h.smooth y hy).2 (H := H)
    have e : 𝒪.fieldS Φ p v = fun y => cxSec H u Φ v.1 y + 𝒪.cutS p y • cxSec H u Φ v.2 y := funext fun y => by rw [fieldS_apply, cxSec_add, cxSec_smul]
    rw [e]
    exact (h1 _).add ((hC.smooth_cutS hy).smul (h1 _))
  proj y hy := proj_constSec 𝒜 _ y
  punct x k m := by
    have hA := slope_ne_zero_of_orbit 𝒪.hasOrbitEnds D₀ x
    have h2 := (D₀ x).end_sub_constSec 𝒜 h (𝒪.limS D₀ v x) k m
    have h3 := ((D₀ x).asy_field 𝒜 h (𝒪.limS D₀ v x)).cls k m
    have e3 : ((𝒪.limS D₀ v x).1, (𝒪.limS D₀ v x).2 * (D₀ x).A) = ((v.1 + 𝒪.ε x • v.2).re, (v.1 + 𝒪.ε x • v.2).im) := by
      rw [limS_apply]
      exact Prod.ext rfl (by change _ * _ * _ = _; field_simp)
    rw [e3] at h2
    obtain ⟨s, hs⟩ := (D₀ x).end_.hol.exists_polar_mem (hC.cutS_near x)
    refine (h2.add h3).congr (s₁ := s) fun q hq => ?_
    rw [fieldS_apply, (hs q hq).2, cxSec]
    abel
  node x hx hΓ := by
    rcases hC.pts x hx with rfl | rfl
    · exact absurd p.2 hΓ
    · exact absurd n'.2 hΓ
  pair x y hxy := by
    have h1 := mem_pts_left W hxy
    have h2 := W.disj _ hxy x (Sym2.mem_mk_left _ _)
    rcases hC.pts x h1 with rfl | rfl
    · exact absurd p.2 h2
    · exact absurd n'.2 h2

/-- The frame along the orbit on the first summand is `(∂_a, R)`. -/
theorem oG_cst (ζ : ℂ) (q : ℝ × ℝ) : oG 𝒜 (𝒪.P p) (𝒪.ψ p) ((𝒪.P p).k * q.2) ((SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm (ζ, 0)) = cxSec H u Φ ζ (X.polar (𝒪.φ p) q) := by
  have e1 : ((𝒪.P p).k * 0 + (𝒪.P p).k * q.2 : ℝ) = (𝒪.P p).k * q.2 := by ring
  rw [oG, SFT.Fredholm.orbG_apply 𝒜 (𝒪.end_ p).reeb (𝒪.isFor p), e1, cxSec, constSec, hC.u_eq, 𝒪.hψ, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  change SFT.Fredholm.tanMap E Φ _ (ζ.im • _ + (𝒪.ψ p).D _ (0, 0)) = ζ.im • SFT.Fredholm.tanMap E Φ _ _
  rw [show ((0 : ℝ), (0 : GWMemoir.StdE (n - 1))) = 0 from rfl, map_zero, add_zero, map_smul]

/-- **The operator on the fields**: `(∂̄ + A)(w + (1 - 2β) z)` on `∂_s` is `½ · (-2β'(s)) z`. -/
theorem cr_fieldS [Fintype W.Γ] (v : ℂ × ℂ) (q : ℝ × ℝ) : (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (𝒪.fieldS Φ p v) (X.polar (𝒪.φ p) q) (X.ds (𝒪.φ p) (X.polar (𝒪.φ p) q)) =
    (1 / 2 : ℝ) • oG 𝒜 (𝒪.P p) (𝒪.ψ p) ((𝒪.P p).k * q.2) ((-2 * deriv stdCutoff q.1) • (SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm (v.2, 0)) := by
  classical
  obtain ⟨L, c, h1, h2, h3⟩ := hC.exists_cylFrames_refl 𝒜 h
  have eφ : (L.pf.Φ p).φ = 𝒪.φ p := L.chart p
  have hy : X.polar (𝒪.φ p) q ∉ W.pts := eφ ▸ c.notMem q
  let j : ℂ →L[ℝ] SumV (GWMemoir.StdE (n - 1)) := ((SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).symm : ℂ × GWMemoir.StdE (n - 1) →L[ℝ] SumV (GWMemoir.StdE (n - 1))) ∘L .inl ℝ ℂ (GWMemoir.StdE (n - 1))
  let w : ℝ × ℝ → SumV (GWMemoir.StdE (n - 1)) := fun r => j (v.1 + (1 - 2 * stdCutoff r.1) • v.2)
  have e1 : ∀ r, 𝒪.fieldS Φ p v (X.polar (𝒪.φ p) r) = (L.pf.Φ p).Λ (X.polar (𝒪.φ p) r) (w r) := fun r => by
    rw [fieldS_apply, hC.cutS_polar, ← hC.oG_cst 𝒜]
    exact (congrArg (fun T : _ →L[ℝ] _ => T _) (h3 r)).symm
  have hβ : HasDerivAt stdCutoff (deriv stdCutoff q.1) q.1 := (isCutoff_stdCutoff.smooth.differentiable (by simp) q.1).hasDerivAt
  have d1 : HasFDerivAt (fun r : ℝ × ℝ => 1 - 2 * stdCutoff r.1) ((-2 * deriv stdCutoff q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have := ((hβ.const_mul 2).const_sub 1).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
    refine this.congr_fderiv ?_
    rw [neg_mul]
  have d2 : HasFDerivAt w (j ∘L (((-2 * deriv stdCutoff q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v.2)) q := j.hasFDerivAt.comp q ((d1.smul_const v.2).const_add v.1)
  have hm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (𝒪.fieldS Φ p v) (X.polar (L.pf.Φ p).φ q) := by
    rw [eφ]
    exact ((hC.hasLimits_fieldS 𝒜 h (D₀ := (nonempty_punctChoice h).some) v).smooth _ hy).mdifferentiableAt (by simp)
  have key := (L.pf.Φ p).cr_frame (h := 𝒪.fieldS Φ p v) (v := w) (p := q) (c.mem_p q) hm d2.differentiableAt (Eventually.of_forall fun r => by rw [eφ]; exact e1 r)
  have k1 : fderiv ℝ w q (1, 0) = (-2 * deriv stdCutoff q.1) • j v.2 := by
    rw [d2.fderiv]
    change j ((-2 * deriv stdCutoff q.1 * 1) • v.2) = _
    rw [mul_one, map_smul]
  have k2 : fderiv ℝ w q (0, 1) = 0 := by
    rw [d2.fderiv]
    change j ((-2 * deriv stdCutoff q.1 * 0) • v.2) = _
    rw [mul_zero, zero_smul, map_zero]
  have k0 : (sumSmLoop (𝒪.orb p)).1 (q.2 : S¹) (w q) = 0 := by
    refine (SFT.Fredholm.sumE (GWMemoir.StdE (n - 1))).injective ((SFT.Fredholm.sumE_sumS _ _).trans ?_)
    change ((0 : ℂ), (𝒪.orb p).1 _ ((SFT.Fredholm.sumE _) ((SFT.Fredholm.sumE _).symm (_, 0))).2) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero, map_zero]; rfl
  have k3 : (L.pf.Φ p).zo (X.polar (L.pf.Φ p).φ q) (w q) = 0 := by
    have g1 := c.zo q (w q)
    rw [h1] at g1
    exact g1.trans k0
  have k6 : ∀ x y z : L.pf.V p, y = 0 → z = 0 → x + y + z = x := fun x y z hy hz => by rw [hy, hz, add_zero, add_zero]
  have key := key.trans ((k6 _ _ _ ((congrArg (L.pf.Φ p).J₀.J k2).trans (map_zero _)) k3).trans k1)
  have k4 := BunMap.cr_proj (isZeroOrder_mapTerm 𝒜 h) (𝒪.fieldS Φ p v) (c.notMem q) (X.ds (L.pf.Φ p).φ (X.polar (L.pf.Φ p).φ q))
  rw [← (L.pf.Φ p).proj _ (c.mem_p q).2 (c.notMem q)] at k4
  have k5 := congrArg (fun x => (1 / 2 : ℝ) • (L.pf.Φ p).Λ (X.polar (L.pf.Φ p).φ q) x) key
  beta_reduce at k5
  rw [map_smul, smul_smul, k4, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at k5
  rw [eφ] at k5
  exact k5.trans (congrArg (fun T : _ →L[ℝ] _ => (1 / 2 : ℝ) • T ((-2 * deriv stdCutoff q.1) • j v.2)) (h3 q))

/-! ## 3. The constants -/

section Constants

variable [Fintype W.Γ]

variable (D₀) in
/-- **The constants at the two ends** are the pairs (common part, opposite part). -/
theorem limS_bijective : Bijective (𝒪.limS D₀) := by
  have hA := slope_ne_zero_of_orbit 𝒪.hasOrbitEnds D₀
  have fac : ∀ x (ζ : ℂ), ζ.im * (D₀ x).A⁻¹ * (D₀ x).A = ζ.im := fun x ζ => by rw [mul_assoc, inv_mul_cancel₀ (hA x), mul_one]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : ∀ x, v.1 + 𝒪.ε x • v.2 = 0 := fun x => by
      have h2 := congrFun hv x
      rw [limS_apply] at h2
      refine Complex.ext (congrArg Prod.fst h2) ?_
      have h3 := congrArg (· * (D₀ x).A) (congrArg Prod.snd h2)
      beta_reduce at h3
      rw [fac] at h3
      exact h3.trans (zero_mul _)
    have h2 := h1 p; have h3 := h1 n'
    rw [hC.pos, one_smul] at h2
    rw [hC.neg, neg_one_smul] at h3
    have h4 : v.2 = 0 := by linear_combination (h2 - h3) / 2
    exact Prod.ext (by rw [h4, add_zero] at h2; exact h2) h4
  · intro c
    let ζ : W.Γ → ℂ := fun x => ⟨(c x).1, (c x).2 * (D₀ x).A⟩
    refine ⟨((ζ p + ζ n') / 2, (ζ p - ζ n') / 2), funext fun x => ?_⟩
    have h1 : (ζ p + ζ n') / 2 + 𝒪.ε x • ((ζ p - ζ n') / 2) = ζ x := by
      rcases hC.all x with rfl | rfl
      · rw [hC.pos, one_smul]; ring
      · rw [hC.neg, neg_one_smul]; ring
    rw [limS_apply, h1]
    refine Prod.ext rfl ?_
    change (c x).2 * (D₀ x).A * (D₀ x).A⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ (hA x), mul_one]

omit hC in
/-- They are complex linear. -/
theorem limS_rot (v : ℂ × ℂ) : 𝒪.limS D₀ (Complex.I * v.1, Complex.I * v.2) = constRot D₀ (𝒪.limS D₀ v) := funext fun x => by
  have hA := slope_ne_zero_of_orbit 𝒪.hasOrbitEnds D₀ x
  rw [constRot_apply, limS_apply, limS_apply]
  refine Prod.ext ?_ ?_
  · simp; field_simp; ring
  · simp; ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S : SmLoop V}

omit hC in
/-- **The constants of `0 ⊕ S` are `ℂ`.** -/
theorem exists_kerC (h0 : (0 : ℝ) ∉ specSet (SFT.Fredholm.asymOp J₀ S.1)) : ∃ e : kerLoops (sumCS J₀) (sumSmLoop S).1 ≃L[ℝ] ℂ, (∀ k t, k.1 t = (SFT.Fredholm.sumE V).symm (e k, 0)) ∧ ∀ k, e (cstJ h0 k) = Complex.I * e k := by
  let f : kerLoops (sumCS J₀) (sumSmLoop S).1 →ₗ[ℝ] ℂ :=
    { toFun := fun k => (SFT.Fredholm.sumE V (k.1 0)).1
      map_add' := fun k k' => by
        change (SFT.Fredholm.sumE V (k.1 0 + k'.1 0)).1 = _
        rw [map_add]; rfl
      map_smul' := fun r k => by
        change (SFT.Fredholm.sumE V (r • k.1 0)).1 = _
        rw [map_smul]; rfl }
  have h1 : ∀ k t, k.1 t = (SFT.Fredholm.sumE V).symm (f k, 0) := fun k t => by
    obtain ⟨z, hz⟩ := exists_cst h0 k
    have h2 : f k = z := by
      change (SFT.Fredholm.sumE V (k.1 0)).1 = z
      rw [hz, SFT.Fredholm.sumE_cstLoop]
    rw [h2, hz]; rfl
  have hb : Bijective f := by
    refine ⟨fun k k' e => Subtype.ext (ContinuousMap.ext fun t => by rw [h1, h1, e]), fun z => ⟨⟨cstLoop V z, SFT.Fredholm.cstLoop_mem z⟩, ?_⟩⟩
    change (SFT.Fredholm.sumE V (cstLoop V z 0)).1 = z
    rw [SFT.Fredholm.sumE_cstLoop]
  refine ⟨(LinearEquiv.ofBijective f hb).toContinuousLinearEquiv, h1, fun k => ?_⟩
  change (SFT.Fredholm.sumE V ((sumCS J₀).J (k.1 0))).1 = Complex.I * (SFT.Fredholm.sumE V (k.1 0)).1
  rw [show SFT.Fredholm.sumE V ((sumCS J₀).J (k.1 0)) = _ from SFT.Fredholm.sumE_sumMap _ _ _]; rfl

omit hC in
/-- The operator on the maps `(1 - 2β) k`. -/
theorem val_antiOp {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (a : CapGap (sumCS J₀) (sumSmLoop S) δ) (hS : ∀ ν ∈ specSet (SFT.Fredholm.asymOp (sumCS J₀) (sumSmLoop S).1), |ν| ≤ δ → ν = 0) (v : kerLoops (sumCS J₀) (sumSmLoop S).1) (q : ℝ × ℝ) :
    Mdl.val hk ((antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1).1 (0, v)) q = (-2 * deriv stdCutoff q.1) • v.1 (q.2 : S¹) := by
  have e : (antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1).1 (0, v) = cutL (Mdl.bas (SumV V)) (sumCS J₀) k a.pos.le (sumSmLoop S).2.2 (isTest1_deriv_cut isCutoff_stdCutoff) (-v - v) := by
    change SFT.Fredholm.dOp k a.pos.le _ _ _ 0 + cutL (Mdl.bas (SumV V)) (sumCS J₀) k a.pos.le (sumSmLoop S).2.2 (isTest1_deriv_cut isCutoff_stdCutoff) (-v - v) = _
    rw [map_zero, zero_add]
  rw [e, Filler.val_cutL']
  change deriv stdCutoff q.1 • (-v.1 _ - v.1 _) = _
  module

end Constants

/-! ## 4. The orientation on `{constraint = 0}` -/

variable [Fintype W.Γ] {𝒜 h} {ℓ m : ℕ} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) [DecidableEq W.Γ]

variable (D₀) in
set_option maxHeartbeats 2000000 in
/-- **The orientation of a trivial cylinder with one constraint is `1 ⊗ 1*`.** The operator has all constants at the two ends as columns, with their complex orientation; the constraint is `ξ ↦ Λ (ξ (z))` at a point `z` of the cylinder, where `Λ` maps the plane `⟨∂_a, R⟩` isomorphically to `N`, and `N` has the orientation of this plane. Then the operator on `{Λ (ξ (z)) = 0}` is an isomorphism, and `mapOr` for the order (positive puncture, negative puncture) gives `1 ⊗ 1*`. -/
theorem constrOr_eq_unitOr {hℓ : 2 ≤ ℓ} (hk : 2 ≤ ℓ + m) {N V' X₁ : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] [Subsingleton V'] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {JV : V' →L[ℝ] V'} (hJV : ∀ v, JV (JV v) = -v) (B : V' →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m) {z : X.S} (hz : z ∉ W.pts) (Λ : ℝ × (ι → ℝ) →L[ℝ] N) (lN : ℂ ≃L[ℝ] N) (hl : ∀ ζ, lN ζ = Λ (cxSec H u Φ ζ z))
    {e : (V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] N} (he : ∀ w, e w = Λ (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z w.2)) (c : ConstraintCut e X₁) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)),
      constrOr c B (vcx hJV) (conjOr lN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv lN) (vcx iStr.sq)) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hC.nodup_pair hC.mem_pair)) = unitOr hI := by
  obtain ⟨δ₀, a', hS, h0, E₁, E₂, D, N₁, n0, r, r1, r2, r3, r4, r5, r6⟩ := hC.exists_mapOr (𝒜 := 𝒜) (h := h) hU (hℓ := hℓ) hk
  obtain ⟨ek, k1, k2⟩ := exists_kerC (J₀ := stdCS (n - 1)) (S := 𝒪.orb p) h0
  -- the constants
  let g : (ℂ × kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).1) ≃L[ℝ] (W.Γ → ℝ × ℝ) := ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr ek).trans (LinearEquiv.ofBijective (𝒪.limS D₀) (hC.limS_bijective D₀)).toContinuousLinearEquiv
  have hg : ∀ v, g v = 𝒪.limS D₀ (v.1, ek v.2) := fun _ => rfl
  let γ : (ℂ × kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).1) ≃L[ℝ] (V' × (W.Γ → ℝ × ℝ)) := g.trans (ContinuousLinearEquiv.equivOfInverse (.inr ℝ V' (W.Γ → ℝ × ℝ)) (.snd ℝ V' (W.Γ → ℝ × ℝ)) (fun _ => rfl) fun _ => Prod.ext (Subsingleton.elim _ _) rfl)
  have hγ : ∀ v, γ v = (0, g v) := fun _ => rfl
  -- the fields
  obtain ⟨s, s1, s2⟩ := exists_lift_map 𝒜 h D₀ hℓ m (𝒪.fieldS Φ p) (𝒪.limS D₀) fun v => hC.hasLimits_fieldS 𝒜 h v
  let β : (ℂ × kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).1) →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m := .snd ℝ _ _ ∘L s ∘L ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr ek : _ →L[ℝ] _)
  have hβ : ∀ v, (g v, β v) = s (v.1, ek v.2) := fun v => Prod.ext (s1 _).symm rfl
  -- the operator on the fields
  have op1 : ∀ v : ℂ × kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).1, (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m).1 (s (v.1, ek v.2)) = E₂ ((antiOp (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m) a'.pos.le (sumSmLoop (𝒪.orb p)).2.2 a'.pos hS (sumSmLoop (𝒪.orb p)).2.1).1 (0, v.2)) := fun v => by
    obtain ⟨L, c', -, -, -⟩ := hC.exists_cylFrames_refl 𝒜 h
    have eφ : (L.pf.Φ p).φ = 𝒪.φ p := L.chart p
    refine c'.form_ext fun q => ?_
    rw [eφ, r2, val_antiOp hk a' hS, k1, ← hC.cr_fieldS 𝒜 h (v.1, ek v.2) q]
    exact congrArg (fun T : E2 →L[ℝ] _ => T _) ((s2 (v.1, ek v.2)).crFull (isZeroOrder_mapTerm 𝒜 h) _)
  have hop : ∀ w x k, B (γ (w, k)).1 + (constCol 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (γ (w, k)).2 + (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m).1 (E₁ x + β (w, k))) = E₂ ((antiOp (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m) a'.pos.le (sumSmLoop (𝒪.orb p)).2.2 a'.pos hS (sumSmLoop (𝒪.orb p)).2.1).1 (x, k)) := fun w x k => by
    have e1 : constCol 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (g (w, k)) + (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m).1 (β (w, k)) = _ := (floorMapOp_eq 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (g (w, k), β (w, k))).symm.trans ((congrArg (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m).1 (hβ (w, k))).trans (op1 (w, k)))
    rw [hγ, map_zero, zero_add, map_add, r3, r4 (x, k), map_add, ← e1]
    exact add_left_comm _ _ _
  have he' : ∀ w, e ((γ (w, 0)).1, ((γ (w, 0)).2, β (w, 0))) = lN w := fun w => by
    rw [he, hl, hγ]
    refine congrArg Λ ((congrArg _ (hβ (w, 0))).trans ((s2 _ z hz).trans ?_))
    rw [fieldS_apply, map_zero, smul_zero, add_zero]
  have hκ : conjOr γ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv γ) (sumK (vcx iStr.sq) (cstOr h0)) = sumK (vcx hJV) (vcx (constRot_sq 𝒪.hasOrbitEnds D₀)) := by
    rw [show cstOr h0 = vcx (cstJ_sq h0) from rfl, sumK_vcx, sumK_vcx]
    refine conjOr_vcx _ _ γ (fun v => Prod.ext (Subsingleton.elim _ _) ?_) _
    change 𝒪.limS D₀ (Complex.I * v.1, ek (cstJ h0 v.2)) = constRot D₀ (𝒪.limS D₀ (v.1, ek v.2))
    rw [k2]
    exact limS_rot (v.1, ek v.2)
  rw [r5]
  exact ⟨_, constrOr_constSplit (isIso_antiOp (b := Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (k := ℓ + m) (hδ := a'.pos.le) (sumSmLoop (𝒪.orb p)).2.2 a'.pos hS (sumSmLoop (𝒪.orb p)).2.1) N₁ n0 γ β (constCol 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m) B (floorMapOp_eq 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m) hop c lN he' r6 hκ⟩

end IsCylinder

end OrbitData

end SFT
