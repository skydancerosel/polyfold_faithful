import SFT.Building.CylRegularTransfer
import SFT.Building.CylRegularConst
import SFT.Building.CylRegularKernel

/-!
# The linearized operator at a trivial cylinder is onto

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and §18.3. The trivial cylinder `(s, t) ↦ (T s, γ(k t))` over a
non-degenerate periodic orbit `P` of covering number `k`, on the sphere with the punctures `0`, `∞`, with admissible weights at both punctures. The operator is the one of the linearization at a building,
with all asymptotic constants `(b_x, λ_x)`, `x ∈ {0, ∞}`, and any choice of coordinates at the punctures.

* `exists_sub_fields`: a field which is `b ∂_a + λ R` near every puncture differs from the asymptotic constants by a section which decays.
* **`cyl_regular`**: the operator is onto, its kernel has dimension `2` and consists of the fields `b ∂_a + λ R`, `b, λ ∈ ℝ`: the shift in `ℝ` and the phase.
* **`index_full_cyl`**, `sum_mu_add_c1_cyl`, **`c1_cyl`**: its index is `2`, and `c₁ = 0` for the trivial cylinder, if the same trivialization is taken at both punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap trivCyl₂ AsymMap AsymMap₂ isCx_crop)
open SFT.Orbit (vecE)
open GWMemoir.Neck (isCutoff_stdCutoff)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. Fields which are constant near the punctures -/

section Fields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q}

/-- **A field which is `b_x ∂_a + λ_x R` near every puncture `x` differs from the asymptotic constants `(b_x, λ_x / A_x)` by a section of every level.** -/
theorem exists_sub_fields (h : W.IsSmoothCylMap J.Jtilde a u) (hN : W.D = ∅) [Fintype W.Γ] (D : PunctChoice W J a u) {v : X.S → ℝ × (ι → ℝ)}
    (hv : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ v y) (hp : ∀ y ∉ W.pts, 𝒜.aP (Φ (u y)) (v y) = v y) (c z : W.Γ → ℝ × ℝ)
    (hc : ∀ x : W.Γ, ∀ᶠ y in 𝓝[≠] x.1, v y = constSec H Φ u (c x) y) (hz : ∀ x, c x = ((z x).1, (z x).2 * (D x).A)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ r ∈ (mapBundle 𝒜 h).secs ℓ hℓ m, ∀ y ∉ W.pts, r y = v y - (D.fields 𝒜 h).X z y := by
  classical
  obtain ⟨r, e, e0⟩ : ∃ r : X.S → ℝ × (ι → ℝ), (∀ y ∉ W.pts, r y = v y - (D.fields 𝒜 h).X z y) ∧ ∀ y ∈ W.pts, r y = 0 :=
    ⟨fun y => if y ∈ W.pts then 0 else v y - (D.fields 𝒜 h).X z y, fun y hy => if_neg hy, fun y hy => if_pos hy⟩
  have hpt : ∀ x ∈ W.pts, x ∈ W.Γ := by
    rintro x (hx | ⟨p, hp, _⟩)
    · exact hx
    · rw [hN] at hp; exact hp.elim
  refine ⟨r, mem_secs_of_smooth hN (fun y hy => ?_) (fun y hy => ?_) e0 (fun x hx => ?_) hℓ m, e⟩
  · refine ((hv y hy).sub ((D.fields 𝒜 h).smooth z y hy)).congr_of_eventuallyEq ?_
    filter_upwards [EndSystem.eventually_notMem hy] with y' hy' using e y' hy'
  · rw [e y hy, map_sub, (D.fields 𝒜 h).proj z y hy, mapBundle_P, hp y hy]
  · let x' : W.Γ := ⟨x, hpt x hx⟩
    refine ⟨(D x').φ, (D x').end_.hol, fun k m => ?_⟩
    obtain ⟨s, hs⟩ := (D x').end_.hol.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and ((hc x').and (nhdsWithin_le_nhds (D.fields_near 𝒜 h z x'))))
    refine ((D x').end_sub_constSec 𝒜 h (z x') k m).congr (s₁ := s) fun p hp => ?_
    obtain ⟨-, e1, e2, e3⟩ := hs p hp
    rw [e _ e1, e2, e3, hz x']

end Fields

/-! ## 2. The bundle and the operator of the trivial cylinder on the sphere -/

namespace CylEnd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {δm δp : ℕ → ℝ} (w : Weights δm δp)

/-- Anti-linear maps on the tangent space with the same value on `∂_s` are equal. -/
lemma anti_ext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : F →L[ℝ] F} {f g : E2 →L[ℝ] F} {y : Sp.S} (hy : y ∉ (sphEnd w).pts)
    (hf : ∀ v, f (Sp.j.J y v) = -K (f v)) (hg : ∀ v, g (Sp.j.J y v) = -K (g v)) (h : f (dsz y) = g (dsz y)) : f = g := by
  obtain ⟨p, rfl⟩ := exists_pt w hy
  have h0 : zt (pt p) ≠ 0 := by rw [zt_pt]; exact expPolar_ne_zero p
  ext1 v
  have h1 : (-2 * Real.pi * zt (pt p) : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) h0
  obtain ⟨c, hc⟩ : ∃ c : ℂ, v = Sp.vec zt (pt p) (c * (-2 * Real.pi * zt (pt p))) := by
    refine ⟨EndSystem.EndBundle.lam zt (pt p) v, ?_⟩
    conv_lhs => rw [← hz.vec_dφ (pt_zs p) v]
    congr 1
    simp only [EndSystem.EndBundle.lam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    field_simp
  rw [hc, EndSystem.EndBundle.anti_mul hf hz (pt_zs p), EndSystem.EndBundle.anti_mul hg hz (pt_zs p)]
  have h' : f (Sp.vec zt (pt p) (-2 * Real.pi * zt (pt p))) = g (Sp.vec zt (pt p) (-2 * Real.pi * zt (pt p))) := h
  rw [h']

lemma cylU_pt (p : ℝ × ℝ) : cylU P γ (pt p) = coverCurve γ P.k p.2 := by
  rw [pt, cylU_sp, zetaS_symm_apply, per_cyl (G := fun q => coverCurve γ P.k q.2) (fun _ _ => coverCurve_add_one _ _ _)]

lemma cylA_pt (p : ℝ × ℝ) : cylA P (pt p) = P.T * p.1 := by rw [pt, cylA_sp, zetaS_symm_apply, cyl_expPolar_fst]

variable (Φ P γ) in
/-- The limit loop. -/
def loopE (t : ℝ) : ι → ℝ := Φ (coverCurve γ P.k t)

variable (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps)

include 𝒜 hP hγ w in
/-- The equations of the trivial cylinder. -/
theorem loopE_facts : ContDiff ℝ ∞ (loopE Φ P γ) ∧ (∀ t, 𝒜.aP (loopE Φ P γ t) (0, deriv (loopE Φ P γ) t) = (0, deriv (loopE Φ P γ) t)) ∧
    (∀ t, ((P.T, 0) : ℝ × (ι → ℝ)) + 𝒜.A (loopE Φ P γ t) (0, deriv (loopE Φ P γ) t) = 0) ∧ ∀ t, deriv (loopE Φ P γ) t = P.T • tanMap E Φ (coverCurve γ P.k t) (H.reeb (coverCurve γ P.k t)) := by
  have h1 := cyl_end_pos (J := J) (h0 := w.posa 0) (hmono := w.monoa) (hlt := w.lta) hP hγ
  have e : (fun t : ℝ => γ.1 ((1 * P.k * t : ℝ) : S¹)) = coverCurve γ P.k := funext fun t => by rw [one_mul, coverCurve]
  rw [e, one_mul] at h1
  exact ⟨h1.smooth_loop 𝒜, h1.tan_deriv 𝒜, h1.eq_amb 𝒜, h1.deriv_eq 𝒜⟩

include 𝒜 hP hγ w in
/-- The derivatives of the trivial cylinder. -/
theorem d_ambMap (p : ℝ × ℝ) : Sp.d (ambMap Φ (cylA P) (cylU P γ)) (pt p) (dsz (pt p)) = (P.T, 0) ∧
    Sp.d (ambMap Φ (cylA P) (cylU P γ)) (pt p) (Sp.j.J (pt p) (dsz (pt p))) = (0, deriv (loopE Φ P γ) p.2) := by
  have hs := isSmoothCylMap_cyl (J := J) (h0 := w.posa 0) (hmono := w.monoa) (hlt := w.lta) hP hγ
  have hy : pt p ∉ (cylSys δm (w.posa 0) w.monoa w.lta).pts := by
    have := pt_notMem w p
    rw [cylSys_pts]; rwa [pts_eq] at this
  obtain ⟨-, h2, h3⟩ := hasFDerivAt_pt ((smooth_ambMap 𝒜 (hs.smooth _ hy).1 (hs.smooth _ hy).2).mdifferentiableAt (by simp))
  have e : (fun q => ambMap Φ (cylA P) (cylU P γ) (pt q)) = fun q : ℝ × ℝ => (P.T * q.1, loopE Φ P γ q.2) := funext fun q => by rw [ambMap, cylA_pt, cylU_pt]; rfl
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => P.T * q.1) _ p := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul P.T
  have h5 := ((loopE_facts 𝒜 w hP hγ).1.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h6 : HasFDerivAt (fun q : ℝ × ℝ => (P.T * q.1, loopE Φ P γ q.2)) _ p := h4.prodMk h5
  rw [← h2, ← h3, e, h6.fderiv]
  constructor <;> ext <;> simp

include hP hγ w in
/-- The term of order zero on `∂_s`. -/
theorem mapTerm_cyl (p : ℝ × ℝ) (v : ℝ × (ι → ℝ)) : mapTerm 𝒜 (cylA P) (cylU P γ) (pt p) v (dsz (pt p)) = 𝒜.zB (loopE Φ P γ p.2) ((P.T, 0), (0, deriv (loopE Φ P γ) p.2)) v := by
  have h1 := congrArg (fun L : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) => L v) (apply_mapTerm 𝒜 (a := cylA P) (u := cylU P γ) (pt p) (dsz (pt p)))
  obtain ⟨h2, h3⟩ := d_ambMap 𝒜 w hP hγ p
  refine h1.trans ?_
  beta_reduce
  rw [h2, h3, cylU_pt]; rfl

variable (h : (sphEnd w).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ))

include hP hγ in
/-- **The fields `b ∂_a + λ R` are solutions.** -/
theorem cr_constSec (c : ℝ × ℝ) (y : Sp.S) : (mapBundle 𝒜 h).cr (mapTerm 𝒜 (cylA P) (cylU P γ)) (constSec H Φ (cylU P γ) c) y = 0 := by
  by_cases hy : y ∈ (sphEnd w).pts
  · exact EndSystem.EndBundle.cr_pt _ _ hy
  have hy0 := hy
  obtain ⟨p, rfl⟩ := exists_pt w hy
  have hA := isZeroOrder_mapTerm 𝒜 h
  refine anti_ext w hy (K := (mapBundle 𝒜 h).K (pt p)) (fun v => ?_) (fun v => by simp) ?_
  · rw [EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, _root_.add_apply, ((mapBundle 𝒜 h).isForm_dbar _).anti _ hy, hA.anti _ hy, map_add, neg_add]
  · obtain ⟨g1, g2, g3, g4⟩ := loopE_facts 𝒜 w hP hγ
    have g1' : ContDiff ℝ ∞ (deriv (loopE Φ P γ)) := (contDiff_infty_iff_deriv.1 g1).2
    have hT : P.T ≠ 0 := P.T_pos.ne'
    have e : (fun q => constSec H Φ (cylU P γ) c (pt q)) = fun q : ℝ × ℝ => (c.1, (c.2 / P.T) • deriv (loopE Φ P γ) q.2) := funext fun q => by
      rw [constSec, cylU_pt, g4, smul_smul, div_mul_cancel₀ _ hT]
    obtain ⟨-, h2, h3⟩ := hasFDerivAt_pt ((smooth_constSec 𝒜 (h.smooth _ hy).2 c).mdifferentiableAt (by simp))
    have h6 : HasFDerivAt (fun q : ℝ × ℝ => (c.1, (c.2 / P.T) • deriv (loopE Φ P γ) q.2)) _ p :=
      (hasFDerivAt_const c.1 p).prodMk ((((g1'.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).const_smul (c.2 / P.T))
    have h7 := 𝒜.zB_loop (γ := coverCurve γ P.k) (g := loopE Φ P γ) (fun _ => rfl) g1 g2 g3 c.1 (c.2 / P.T) p.2
    have e' := congrFun e p
    beta_reduce at e'
    rw [EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, EndSystem.EndBundle.dbar_apply _ _ hy, mapTerm_cyl 𝒜 w hP hγ, ← h2, ← h3, e, h6.fderiv, e', _root_.zero_apply, ← h7,
      mapBundle_K, mapBundle_P, cylU_pt]
    congr 2
    have e1 : ∀ L : ℝ × ℝ →L[ℝ] ℝ × (ι → ℝ), L (1, 0) = 0 → 𝒜.aP (Φ (coverCurve γ P.k p.2)) (L (1, 0)) = 0 := fun L hL => by rw [hL, map_zero]
    rw [e1 _ (by ext <;> simp), zero_add]
    congr 1
    ext <;> simp

/-- **The slope of `a` at the punctures is not zero.** -/
theorem slope_ne_zero {x : Sp.S} (hx : x ∈ (sphEnd w).Γ) (D : PunctData (sphEnd w) J (cylA P) (cylU P γ) x) : D.A ≠ 0 := by
  intro hA
  obtain ⟨φ, ε, hφ, hε, hpa⟩ : ∃ (φ : OpenPartialHomeomorph Sp.S ℂ) (ε : ℝ), Sp.IsHolChart φ x ∧ |ε| = 1 ∧ ∀ p, cylA P (Sp.polar φ p) = ε * (P.T * p.1) := by
    have hx' : x ∈ (sphEnd w).pts := Or.inl hx
    rcases ne_pt w hx' with rfl | rfl
    · exact ⟨zt, 1, hz, abs_one, fun p => by rw [polar_z, cylA_pt, one_mul]⟩
    · exact ⟨et, -1, he, by simp, fun p => by rw [polar_e, cylA_pt, Prod.fst_neg]; ring⟩
  have h1 := tendsto_of_end le_rfl ((sphEnd w).w_pos 0 x) (D.end_.a_cls 2 0)
  obtain ⟨t, ht, h2⟩ := (h1.eventually (ball_mem_nhds (0 : ℝ) one_pos)).exists_mem
  obtain ⟨t', ht', h3⟩ := mem_comap.1 ht
  obtain ⟨s, hs⟩ := mem_atTop_sets.1 ht'
  have h4 : ∀ᶠ y in 𝓝[≠] x, |cylA P y - D.c| < 1 := D.end_.hol.eventually_of_polar_ge (s := s) fun p hp => by
    have h5 := h2 p (h3 (hs p.1 hp))
    rw [hA, zero_mul, zero_add, dist_zero_right, Real.norm_eq_abs] at h5
    exact h5
  obtain ⟨s', hs'⟩ := hφ.exists_polar_mem h4
  have hT := P.T_pos
  have h6 : |cylA P (Sp.polar φ (max s' ((|D.c| + 2) / P.T), 0)) - D.c| < 1 := (hs' (max s' ((|D.c| + 2) / P.T), 0) (le_max_left _ _)).2
  rw [hpa] at h6
  have h7 : |D.c| + 2 ≤ P.T * max s' ((|D.c| + 2) / P.T) := by
    have := mul_le_mul_of_nonneg_left (le_max_right s' ((|D.c| + 2) / P.T)) hT.le
    rwa [mul_div_cancel₀ _ hT.ne'] at this
  have h8 : |ε * (P.T * max s' ((|D.c| + 2) / P.T))| = P.T * max s' ((|D.c| + 2) / P.T) := by
    rw [abs_mul, hε, one_mul, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ |D.c| + 2).trans h7)]
  have h9 := abs_sub_abs_le_abs_sub (ε * (P.T * max s' ((|D.c| + 2) / P.T))) D.c
  rw [h8] at h9
  linarith

/-- The constants `z = (z₊, z₋) ∈ ℂ ⊕ ℂ` on the cylinder and the constants at the two punctures. -/
theorem exists_constEquiv [Fintype (sphEnd w).Γ] (D : PunctChoice (sphEnd w) J (cylA P) (cylU P γ)) : ∃ σ : (ℂ × ℂ) ≃ₗ[ℝ] ((sphEnd w).Γ → ℝ × ℝ),
    ∀ (z : ℂ × ℂ) (x : (sphEnd w).Γ), (x.1 = p0 → z.1 = ⟨(σ z x).1, (σ z x).2 * (D x).A⟩) ∧ (x.1 = pI → z.2 = ⟨(σ z x).1, (σ z x).2 * (D x).A⟩) := by
  classical
  have hA : ∀ x : (sphEnd w).Γ, (D x).A ≠ 0 := fun x => slope_ne_zero w x.2 (D x)
  have h0 : p0 ∈ (sphEnd w).Γ := Or.inl rfl
  have h1 : pI ∈ (sphEnd w).Γ := Or.inr rfl
  let f : (ℂ × ℂ) →ₗ[ℝ] ((sphEnd w).Γ → ℝ × ℝ) :=
    { toFun := fun z x => if x.1 = p0 then (z.1.re, z.1.im / (D x).A) else (z.2.re, z.2.im / (D x).A)
      map_add' := fun z z' => funext fun x => by
        simp only [Pi.add_apply]; split_ifs <;> simp [add_div]
      map_smul' := fun r z => funext fun x => by
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [mul_div_assoc] }
  have f0 : ∀ (z : ℂ × ℂ) (x : (sphEnd w).Γ), x.1 = p0 → f z x = (z.1.re, z.1.im / (D x).A) := fun z x hx => if_pos hx
  have f1 : ∀ (z : ℂ × ℂ) (x : (sphEnd w).Γ), x.1 = pI → f z x = (z.2.re, z.2.im / (D x).A) := fun z x hx => if_neg fun h => p0_ne_pI (h.symm.trans hx)
  have key : ∀ (z : ℂ × ℂ) (x : (sphEnd w).Γ), (x.1 = p0 → z.1 = ⟨(f z x).1, (f z x).2 * (D x).A⟩) ∧ (x.1 = pI → z.2 = ⟨(f z x).1, (f z x).2 * (D x).A⟩) := fun z x =>
    ⟨fun hx => by rw [f0 z x hx]; exact Complex.ext rfl (div_mul_cancel₀ _ (hA x)).symm, fun hx => by rw [f1 z x hx]; exact Complex.ext rfl (div_mul_cancel₀ _ (hA x)).symm⟩
  refine ⟨LinearEquiv.ofBijective f ⟨fun z z' h => ?_, fun c => ?_⟩, key⟩
  · refine Prod.ext ?_ ?_
    · rw [(key z ⟨p0, h0⟩).1 rfl, (key z' ⟨p0, h0⟩).1 rfl, h]
    · rw [(key z ⟨pI, h1⟩).2 rfl, (key z' ⟨pI, h1⟩).2 rfl, h]
  · refine ⟨(⟨(c ⟨p0, h0⟩).1, (c ⟨p0, h0⟩).2 * (D ⟨p0, h0⟩).A⟩, ⟨(c ⟨pI, h1⟩).1, (c ⟨pI, h1⟩).2 * (D ⟨pI, h1⟩).A⟩), funext fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    rcases ne_pt w (Or.inl hx) with rfl | rfl
    · rw [f0 _ _ rfl]; exact Prod.ext rfl (mul_div_cancel_right₀ _ (hA _))
    · rw [f1 _ _ rfl]; exact Prod.ext rfl (mul_div_cancel_right₀ _ (hA _))

variable {φ : StdCoord J} (hφ : φ.IsFor P) (hφγ : φ.loop = γ.1) (hm : StrictMono δm) (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi)
  (am : ∀ m, IsAdmissibleWeight J P (δm m)) (ap : ∀ m, IsAdmissibleWeight J P (δp m))

include hφγ in
lemma triv_v (p : ℝ × ℝ) : (trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).v p = coverCurve γ P.k p.2 := by
  change φ.loop ((P.k * p.2 + 0 : ℝ) : S¹) = _
  rw [add_zero, hφγ, coverCurve]

include hP hγ hφγ w in
/-- The term of order zero of the operator on the cylinder is the term of order zero of the linearization. -/
theorem mapTerm_eq_cylZero (p : ℝ × ℝ) (v : Option ι → ℝ) (hv : 𝒜.aP (loopE Φ P γ p.2) (vecE ι v) = vecE ι v) :
    mapTerm 𝒜 (cylA P) (cylU P γ) (pt p) (vecE ι v) (dsz (pt p)) =
      vecE ι (cylZero w (isCx_crop (trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).toAsymMap 𝒜) (pt p) v (dsz (pt p))) := by
  obtain ⟨g1, g2, g3, g4⟩ := loopE_facts 𝒜 w hP hγ
  let u := trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P
  have hv0 : ∀ p, u.v p = coverCurve γ P.k p.2 := triv_v 𝒜 hφγ am ap
  have hu : u.hat = fun q : ℝ × ℝ => (P.T * q.1, loopE Φ P γ q.2) := funext fun q => by
    rw [AsymMap.hat, hv0]; rfl
  have h5 := (g1.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => P.T * q.1) _ p := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul P.T
  have h6 : HasFDerivAt (fun q : ℝ × ℝ => (P.T * q.1, loopE Φ P γ q.2)) _ p := h4.prodMk h5
  have h7 : fderiv ℝ u.hat p (0, 1) = (0, deriv (loopE Φ P γ) p.2) := by rw [hu, h6.fderiv]; ext <;> simp
  -- the derivative of the projection
  have hTP : ∀ q (v : Option ι → ℝ), (u.crop 𝒜).P q v = (vecE ι).symm (𝒜.aP (loopE Φ P γ q.2) (vecE ι v)) := fun q v => by
    change (vecE ι).symm (𝒜.aP (Φ (u.v q)) (vecE ι v)) = _
    rw [hv0]; rfl
  have h8 : fderiv ℝ (u.crop 𝒜).P p (0, 1) v = (vecE ι).symm (𝒜.dP (loopE Φ P γ p.2) (0, deriv (loopE Φ P γ) p.2) (vecE ι v)) := by
    have k1 := ((isCoefL_facts (u.crop 𝒜).coef_P).1.differentiable (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    have k2 : HasFDerivAt (fun q : ℝ × ℝ => 𝒜.aP (loopE Φ P γ q.2)) _ p := HasFDerivAt.comp (g := 𝒜.aP) (f := fun q : ℝ × ℝ => loopE Φ P γ q.2) p (𝒜.hasFDerivAt_aP (loopE Φ P γ p.2)) h5
    have k3 := ((vecE ι).symm : ℝ × (ι → ℝ) →L[ℝ] (Option ι → ℝ)).hasFDerivAt.comp p (k2.clm_apply (hasFDerivAt_const (vecE ι v) p))
    have k4 : (fun q => (u.crop 𝒜).P q v) = (((vecE ι).symm : ℝ × (ι → ℝ) →L[ℝ] (Option ι → ℝ)) ∘ fun q : ℝ × ℝ => 𝒜.aP (loopE Φ P γ q.2) (vecE ι v)) := funext fun q => hTP q v
    rw [k4] at k1
    have k5 := congrArg (fun L : ℝ × ℝ →L[ℝ] (Option ι → ℝ) => L (0, 1)) (k1.unique k3)
    simpa [Ambient.dP_apply] using k5
  have hT0 : 𝒜.aP (Φ (coverCurve γ P.k p.2)) ((P.T, 0) : ℝ × (ι → ℝ)) = (P.T, 0) := by
    have h3 := 𝒜.aP_tv (q := coverCurve γ P.k p.2) P.T (0 : E)
    rwa [Ambient.tv, map_zero] at h3
  have e1 := 𝒜.zB_eq (q := coverCurve γ P.k p.2) (T := ((P.T, 0) : ℝ × (ι → ℝ))) (w := (0, deriv (loopE Φ P γ) p.2)) (h := vecE ι v) hT0 (g2 p.2) (g3 p.2) hv
  rw [mapTerm_cyl 𝒜 w hP hγ, cylZero_ds]
  refine e1.trans ?_
  have e2 : (u.crop 𝒜).c p v = (vecE ι).symm (𝒜.dA (loopE Φ P γ p.2) (vecE ι v) (0, deriv (loopE Φ P γ) p.2)) := by
    change (vecE ι).symm (fderiv ℝ 𝒜.A (Φ (u.v p)) (vecE ι v).2 (fderiv ℝ u.hat p (0, 1))) = _
    rw [h7, hv0]; rfl
  have e3 : ∀ z, (u.crop 𝒜).j p z = (vecE ι).symm (𝒜.A (loopE Φ P γ p.2) (vecE ι z)) := fun z => by
    change (vecE ι).symm (𝒜.A (Φ (u.v p)) (vecE ι z)) = _
    rw [hv0]; rfl
  have e4 : zc (u.crop 𝒜) p v = (1 / 2 : ℝ) • ((u.crop 𝒜).c p v + (u.crop 𝒜).j p (fderiv ℝ (u.crop 𝒜).P p (0, 1) v)) := rfl
  rw [hTP p, e4, e2, h8, e3, 𝒜.zA_apply]
  simp only [map_smul, map_add, ContinuousLinearEquiv.apply_symm_apply]
  rw [add_comm]; rfl

include hP hγ hφγ hm hp hm2 hp2 am ap in
/-- **The operator at the trivial cylinder on the sphere** with weights which may be different at the two punctures: it is onto, its kernel has dimension `2`, and consists of the
fields `b ∂_a + λ R`. -/
theorem cyl_regular_sphEnd [Fintype (sphEnd w).Γ] (D : PunctChoice (sphEnd w) J (cylA P) (cylU P γ)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    Surjective ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) ∧
      finrank ℝ (LinearMap.ker ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) = 2 ∧
      ∀ x : ((ScBanach.const ((sphEnd w).Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m,
        (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x = 0 ↔ ∃ c : ℝ × ℝ, ∀ y ∉ (sphEnd w).pts,
          EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + (D.fields 𝒜 h).X x.1 y = constSec H Φ (cylU P γ) c y := by
  have hφ : φ.IsFor P := ⟨γ, hγ, hφγ⟩
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  let u := trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P
  let hT := isCx_crop u.toAsymMap 𝒜
  have hv0 : ∀ p, u.v p = coverCurve γ P.k p.2 := triv_v 𝒜 hφγ am ap
  let Z := cylFields w hT (u.contDiff_fieldL 𝒜) (Fredholm.per_fieldL u.toAsymMap) (Fredholm.proj_fieldL u.toAsymMap 𝒜) (u.asymAt 𝒜 hP hP hφ hφ hm hp)
  have hA : ∀ x : (sphEnd w).Γ, (D x).A ≠ 0 := fun x => slope_ne_zero w x.2 (D x)
  obtain ⟨σ, hσ⟩ := exists_constEquiv w D
  -- the bundles
  have b1 : ∀ y ∉ (sphEnd w).pts, ∀ v, (mapBundle 𝒜 h).P y (vecE ι v) = vecE ι ((cylBundle w hT).P y v) := fun y hy v => by
    obtain ⟨p, rfl⟩ := exists_pt w hy
    rw [P_pt, mapBundle_P, cylU_pt]
    change _ = vecE ι ((vecE ι).symm (𝒜.aP (Φ (u.v p)) (vecE ι v)))
    rw [hv0, ContinuousLinearEquiv.apply_symm_apply]
  have b2 : ∀ y ∉ (sphEnd w).pts, ∀ v, (mapBundle 𝒜 h).K y (vecE ι v) = vecE ι ((cylBundle w hT).K y v) := fun y hy v => by
    obtain ⟨p, rfl⟩ := exists_pt w hy
    rw [K_pt, mapBundle_K, cylU_pt]
    change _ = vecE ι ((vecE ι).symm (𝒜.A (Φ (u.v p)) (vecE ι ((vecE ι).symm (𝒜.aP (Φ (u.v p)) (vecE ι v))))))
    rw [hv0, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have b3 : ∀ y ∉ (sphEnd w).pts, ∀ v v', (cylBundle w hT).P y v = v → mapTerm 𝒜 (cylA P) (cylU P γ) y (vecE ι v) v' = vecE ι (cylZero w hT y v v') := fun y hy v v' hv => by
    refine congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L v') (anti_ext w hy (K := (mapBundle 𝒜 h).K y) (f := mapTerm 𝒜 (cylA P) (cylU P γ) y (vecE ι v))
      (g := (vecE ι : (Option ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) ∘L cylZero w hT y v) (fun v' => (isZeroOrder_mapTerm 𝒜 h).anti y hy _ _) (fun v' => ?_) ?_)
    · change vecE ι (cylZero w hT y v (Sp.j.J y v')) = -(mapBundle 𝒜 h).K y (vecE ι (cylZero w hT y v v'))
      rw [b2 y hy, (isZeroOrder_cyl w hT).anti y hy, map_neg]
    · obtain ⟨p, rfl⟩ := exists_pt w hy
      have h1 := b1 _ hy v
      rw [hv, mapBundle_P, cylU_pt] at h1
      exact mapTerm_eq_cylZero 𝒜 w hP hγ hφγ am ap p v h1
  -- the constants
  have b4 : ∀ (z : ℂ × ℂ) p, vecE ι (Z.X z (pt p)) = constSec H Φ (cylU P γ) ((AsymMap.cutZ z p).re, (AsymMap.cutZ z p).im) (pt p) := fun z p => by
    have h1 : Z.X z (pt p) = u.fieldL z p := pull_pt (Fredholm.per_fieldL u.toAsymMap z) p
    rw [h1]
    change vecE ι ((vecE ι).symm (u.field z p)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, AsymMap.field, hv0, constSec, cylU_pt, map_smul]
  obtain ⟨S, T, h1, h2⟩ := Z.exists_transfer (isMatched_cyl w hT) (isMatched_mapBundle 𝒜 h) (isZeroOrder_cyl w hT) (isZeroOrder_mapTerm 𝒜 h) (D.fields 𝒜 h) (vecE ι) σ b1 b2 b3 hℓ m fun z => by
    refine exists_sub_fields 𝒜 h rfl D (v := fun y => vecE ι (Z.X z y)) (fun y hy => ((vecE ι).contDiff.contMDiff.contMDiffAt).comp y (Z.smooth z y hy))
      (fun y hy => by have := b1 y hy (Z.X z y); rw [Z.proj z y hy] at this; exact this) (fun x => ((σ z x).1, (σ z x).2 * (D x).A)) (σ z) (fun x => ?_) (fun x => rfl) hℓ' m
    obtain ⟨x, hx⟩ := x
    rcases ne_pt w (Or.inl hx) with rfl | rfl
    · refine hz.eventually_of_polar_ge (s := 3) fun p hp' => ?_
      have k1 : AsymMap.cutZ z p = z.1 := by
        rw [AsymMap.cutZ, isCutoff_stdCutoff.one_of_le _ (by linarith : 1 - p.1 ≤ -1), Fredholm.stdCutoff_zero (by linarith), one_smul, zero_smul, add_zero]
      rw [polar_z, b4, k1, (hσ z ⟨p0, hx⟩).1 rfl]
    · refine he.eventually_of_polar_ge (s := 3) fun p hp' => ?_
      have k1 : AsymMap.cutZ z (-p) = z.2 := by
        rw [AsymMap.cutZ, Prod.fst_neg, isCutoff_stdCutoff.one_of_le _ (by linarith : 1 + -p.1 ≤ -1), Fredholm.stdCutoff_zero (by linarith), one_smul, zero_smul, zero_add]
      rw [polar_e, b4, k1, (hσ z ⟨pI, hx⟩).2 rfl]
  obtain ⟨r1, r2⟩ := trivCyl₂_sphere_regular 𝒜 hP hφ hm hp am ap hm2 hp2 hℓ m
  let L := (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m
  let L₀ := Z.crFull (isMatched_cyl w hT) (isZeroOrder_cyl w hT) hℓ m
  have r3 : finrank ℝ (LinearMap.ker L.toLinearMap) = 2 := by
    have e1 : (LinearMap.ker L₀.toLinearMap).map (S.toLinearEquiv : _ →ₗ[ℝ] _) = LinearMap.ker L.toLinearMap := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (h1 v).trans ((congrArg T hv).trans (map_zero T))
      · intro hx
        refine ⟨S.symm x, T.injective ?_, S.apply_symm_apply x⟩
        have := h1 (S.symm x)
        rw [S.apply_symm_apply] at this
        exact this.symm.trans ((show L x = 0 from hx).trans (map_zero T).symm)
    rw [← e1]
    exact (S.toLinearEquiv.submoduleMap (LinearMap.ker L₀.toLinearMap)).finrank_eq.symm.trans r2
  refine ⟨fun y => ?_, r3, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := r1 (T.symm y)
    exact ⟨S x, (h1 x).trans ((congrArg T hx).trans (T.apply_symm_apply y))⟩
  -- the constants are solutions
  have k0 : ∀ c : ℝ × ℝ, ∀ x : ((ScBanach.const ((sphEnd w).Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) hℓ')) m,
      (∀ y ∉ (sphEnd w).pts, EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) hℓ' m y x.2 + (D.fields 𝒜 h).X x.1 y = constSec H Φ (cylU P γ) c y) → L x = 0 := fun c x hx => by
    refine (mapBundle 𝒜 h).ev_inj fun y => ?_
    refine ((D.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x.1 x.2 y).trans (Eq.trans ?_ (map_zero _).symm)
    by_cases hy : y ∈ (sphEnd w).pts
    · exact EndSystem.EndBundle.cr_pt _ _ hy
    · rw [← cr_constSec 𝒜 w hP hγ h c y]
      have q1 : (fun y => EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) hℓ' m y x.2 + (D.fields 𝒜 h).X x.1 y) =ᶠ[𝓝 y] constSec H Φ (cylU P γ) c :=
        (EndSystem.eventually_notMem hy).mono hx
      have q2 : Sp.d (fun y => EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) hℓ' m y x.2 + (D.fields 𝒜 h).X x.1 y) y = Sp.d (constSec H Φ (cylU P γ) c) y := q1.mfderiv_eq
      rw [EndSystem.EndBundle.cr_off _ _ hy, EndSystem.EndBundle.cr_off _ _ hy, EndSystem.EndBundle.dbar, EndSystem.EndBundle.dbar, if_neg hy, if_neg hy, q2, hx y hy]
  have k1 : ∀ c : ℝ × ℝ, ∃ x : ((ScBanach.const ((sphEnd w).Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) hℓ')) m,
      x.1 = (fun x => (c.1, c.2 / (D x).A)) ∧ ∀ y ∉ (sphEnd w).pts, EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) hℓ' m y x.2 + (D.fields 𝒜 h).X x.1 y = constSec H Φ (cylU P γ) c y := fun c => by
    obtain ⟨r, hr1, hr2⟩ := exists_sub_fields 𝒜 h rfl D (v := constSec H Φ (cylU P γ) c) (fun y hy => smooth_constSec 𝒜 (h.smooth y hy).2 c) (fun y _ => proj_constSec 𝒜 c y)
      (fun _ => c) (fun x => (c.1, c.2 / (D x).A)) (fun _ => Eventually.of_forall fun _ => rfl) (fun x => Prod.ext rfl (div_mul_cancel₀ _ (hA x)).symm) hℓ' m
    obtain ⟨v, hv⟩ := EndSystem.EndBundle.exists_sec (isMatched_mapBundle 𝒜 h) hr1
    exact ⟨(fun x => (c.1, c.2 / (D x).A), v), rfl, fun y hy => by rw [hv, hr2 y hy, sub_add_cancel]⟩
  refine ⟨fun hx => ?_, fun ⟨c, hc⟩ => k0 c x hc⟩
  obtain ⟨x₁, a1, a2⟩ := k1 (1, 0)
  obtain ⟨x₂, b1', b2'⟩ := k1 (0, 1)
  let v : Fin 2 → LinearMap.ker L.toLinearMap := ![⟨x₁, k0 _ x₁ a2⟩, ⟨x₂, k0 _ x₂ b2'⟩]
  have hv : LinearIndependent ℝ v := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have c1 := congrFun (congrArg (fun y : LinearMap.ker L.toLinearMap => y.1.1) hst) ⟨p0, Or.inl rfl⟩
    change s • x₁.1 ⟨p0, Or.inl rfl⟩ + t • x₂.1 ⟨p0, Or.inl rfl⟩ = 0 at c1
    rw [a1, b1'] at c1
    have c2 := congrArg Prod.fst c1
    have c3 := congrArg Prod.snd c1
    simp at c2 c3
    exact ⟨c2, c3.resolve_right (hA _)⟩
  have hsp := hv.span_eq_top_of_card_eq_finrank (by rw [r3]; rfl)
  have hx' : (⟨x, hx⟩ : LinearMap.ker L.toLinearMap) ∈ Submodule.span ℝ (Set.range v) := by rw [hsp]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union, Submodule.mem_span_pair] at hx'
  obtain ⟨s, t, hst⟩ := hx'
  have c1 : s • x₁ + t • x₂ = x := congrArg Subtype.val hst
  refine ⟨(s, t), fun y hy => ?_⟩
  have c2 : x.1 = s • x₁.1 + t • x₂.1 := (congrArg Prod.fst c1).symm
  have c3 : x.2 = s • x₁.2 + t • x₂.2 := (congrArg Prod.snd c1).symm
  have c4 : ((s, t) : ℝ × ℝ) = s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ) := by simp
  rw [c4, constSec_add, constSec_smul, constSec_smul, ← a2 y hy, ← b2' y hy, c2, c3]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add]
  abel

end CylEnd

/-! ## 3. The trivial cylinder with the weights of its orbit -/

section Trivial

open CylEnd (Weights sphEnd p0 pI)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {hlt : ∀ m, δ m < 2 * Real.pi}

local notation "Wc" => cylSys δ h0 hmono hlt

lemma weights_diag (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ m, δ m < 2 * Real.pi) : Weights δ δ := ⟨fun m => h0.trans_le (hmono.monotone (Nat.zero_le m)), fun m => h0.trans_le (hmono.monotone (Nat.zero_le m)), hmono, hmono, hlt, hlt⟩

lemma cylSys_eq : Wc = sphEnd (weights_diag h0 hmono hlt) := by
  have h1 : ∀ (m : ℕ) (x : CylEnd.Sp.S), (sphEnd (weights_diag h0 hmono hlt)).w m x = δ m := fun m x => ite_self _
  have h2 : (Wc).w = (sphEnd (weights_diag h0 hmono hlt)).w := funext fun m => funext fun x => (h1 m x).symm
  unfold cylSys CylEnd.sphEnd at *
  congr 1

/-- The statement for a system of ends which is the one of the sphere with weights. -/
theorem cyl_regular_of_eq {w : Weights δ δ} {W : EndSystem CylEnd.Sp} (hW : W = sphEnd w) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m))
    (h : W.IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ)) [Fintype W.Γ] (D : PunctChoice W J (cylA P) (cylU P γ)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    Surjective ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) ∧
      finrank ℝ (LinearMap.ker ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) = 2 ∧
      ∀ x : ((ScBanach.const (W.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m,
        (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x = 0 ↔ ∃ c : ℝ × ℝ, ∀ y ∉ W.pts,
          EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + (D.fields 𝒜 h).X x.1 y = constSec H Φ (cylU P γ) c y := by
  subst hW
  obtain ⟨φ, hφ⟩ := lemma_18_13_std (J := J) hP γ hγ
  exact CylEnd.cyl_regular_sphEnd 𝒜 w hP hγ h hφ w.monoa w.monob w.lta w.ltb ha ha D hℓ m

/-- **The linearized operator at the trivial cylinder over a non-degenerate periodic orbit, which may be multiply covered, is onto**, on every level, with all asymptotic constants and with admissible
weights at the positive and at the negative puncture. **Its kernel has dimension `2` and consists of the constants** `b ∂_a + λ R(γ(k t))`: the infinitesimal shift in `ℝ` and the infinitesimal change of
the phase. The operator is the one of the linearization at a building, for every choice of coordinates and cut-off functions at the punctures. -/
theorem cyl_regular (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (h : (Wc).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ)) [Fintype (Wc).Γ]
    (D : PunctChoice Wc J (cylA P) (cylU P γ)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    Surjective ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) ∧
      finrank ℝ (LinearMap.ker ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) = 2 ∧
      ∀ x : ((ScBanach.const ((Wc).Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m,
        (D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x = 0 ↔ ∃ c : ℝ × ℝ, ∀ y ∉ (Wc).pts,
          EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + (D.fields 𝒜 h).X x.1 y = constSec H Φ (cylU P γ) c y :=
  cyl_regular_of_eq 𝒜 cylSys_eq hP hγ ha h D hℓ m

/-- **The index at the trivial cylinder is `2`.** -/
theorem index_full_cyl (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (h : (Wc).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ)) [Fintype (Wc).Γ]
    (D : PunctChoice Wc J (cylA P) (cylU P γ)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) = 2 := by
  obtain ⟨h1, h2, -⟩ := cyl_regular 𝒜 hP hγ ha h D hℓ m
  have h3 := LinearMap.range_eq_top.2 h1
  have h4 : finrank ℝ (_ ⧸ LinearMap.range ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) = 0 := by
    have : Subsingleton (_ ⧸ LinearMap.range ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m).toLinearMap) := Submodule.Quotient.subsingleton_iff.2 h3
    exact finrank_zero_of_subsingleton
  exact (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) h2 h4).trans (by norm_num)

/-- **`Σ_x ε_x μ(P_x) + 2 c₁ = 0` for the trivial cylinder**, for all trivializations at the two punctures. -/
theorem sum_mu_add_c1_cyl (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (h : (Wc).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ)) [Fintype (Wc).Γ]
    (𝒪 : OrbitData Wc J (cylA P) (cylU P γ)) : ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.c1 𝒜 h = 0 := by
  obtain ⟨D⟩ := nonempty_punctChoice h
  have h2 := (𝒪.index_full_all 𝒜 h D (ℓ := 2) le_rfl 0).2
  rw [index_full_cyl 𝒜 hP hγ ha h D le_rfl 0] at h2
  have hne : (sp () zeroS : (spheres Unit).S) ≠ sp () inftyS := fun h => zeroS_ne_inftyS (sp_inj.1 h).2
  have e1 : (Wc).Γ.ncard = 2 := ncard_pair hne
  have e2 : (Wc).D.ncard = 0 := ncard_empty _
  have e3 : ((spheres Unit).conn.nodes.ncard : ℤ) - (spheres Unit).conn.arithGenus = 0 := by
    have := (spheres Unit).chi_conn
    rw [genus_sphere] at this
    push_cast at this; linarith
  have e4 : ((spheres Unit).conn.nodes.ncard : ℤ) = (spheres Unit).conn.arithGenus := by linarith
  rw [e1, e2, e4] at h2
  push_cast at h2
  linarith

open Classical in
/-- **`c₁ = 0` for the trivial cylinder**, with the same trivialization `ψ` of the contact planes along the orbit at both punctures; `exists_orbitData_cyl` gives such data for every `ψ`. -/
theorem c1_cyl (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (h : (Wc).IsSmoothCylMap J.Jtilde (cylA P) (cylU P γ)) [Fintype (Wc).Γ]
    (𝒪 : OrbitData Wc J (cylA P) (cylU P γ)) {ψ : SpecialCoord J (stdCS (n - 1))} (h1 : ∀ x, 𝒪.P x = P) (h2 : ∀ x, 𝒪.ψ x = ψ) (h3 : ∀ x : (Wc).Γ, 𝒪.ε x = if x.1 = sp () zeroS then 1 else -1) :
    𝒪.c1 𝒜 h = 0 := by
  have h4 := sum_mu_add_c1_cyl 𝒜 hP hγ ha h 𝒪
  have hne : (sp () inftyS : (spheres Unit).S) ≠ sp () zeroS := fun h => zeroS_ne_inftyS (sp_inj.1 h).2.symm
  have hmu : ∀ x y, 𝒪.mu x = 𝒪.mu y := fun x y => by
    have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (ψ₁ ψ₂ : SpecialCoord J (stdCS (n - 1))) (e : P₁ = P₂) (e' : ψ₁ = ψ₂) (a1 : IsReebOrbit H P₁) (a2 : IsReebOrbit H P₂) (b1 : ψ₁.IsFor P₁) (b2 : ψ₂.IsFor P₂)
        (c1 : P₁.IsNondegenerate H) (c2 : P₂.IsNondegenerate H), orbitIndex a1 b1 c1 = orbitIndex a2 b2 c2 := by
      rintro P₁ _ ψ₁ _ rfl rfl _ _ _ _ _ _; rfl
    exact key _ _ _ _ ((h1 x).trans (h1 y).symm) ((h2 x).trans (h2 y).symm) _ _ _ _ _ _
  let x₀ : (Wc).Γ := ⟨sp () zeroS, Or.inl rfl⟩
  let x₁ : (Wc).Γ := ⟨sp () inftyS, Or.inr rfl⟩
  have h5 : (Finset.univ : Finset (Wc).Γ) = {x₀, x₁} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact x.2.imp Subtype.ext Subtype.ext
  have h6 : x₀ ≠ x₁ := fun h => hne (congrArg Subtype.val h).symm
  have e0 : 𝒪.sgn x₀ = 1 := by rw [OrbitData.sgn, h3, if_pos rfl]; simp
  have e1 : 𝒪.sgn x₁ = -1 := by rw [OrbitData.sgn, h3, if_neg hne]; simp
  rw [h5, Finset.sum_pair h6, e0, e1, hmu x₀ x₁] at h4
  linarith

end Trivial

end SFT
