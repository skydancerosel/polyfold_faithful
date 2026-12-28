import SFT.Examples.MappingTorusFlow
import SFT.SpecialCoordinatesExist
import SFT.Index.OrbitIndexExample
import SFT.SectionIndex.ParityIndex

/-!
# The Conley–Zehnder index on the mapping torus of a hyperbolic matrix

On the mapping torus `Q_A` of a hyperbolic matrix `A ∈ SL(2, ℤ)` the vectors `e^{μt} e_U`, `e^{-μt} e_S` form a global unitary frame of `ξ = ker dt`. In this frame the linearized Reeb flow along every periodic orbit is `diag(e^{-μs}, e^{μs})`, so every periodic orbit, with every cover, has the Conley–Zehnder index `0`. Since `n = 2`, all orbits have the parity `0 + 2 - 3`, that is, they are odd, and no orbit is bad (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Definitions 18.12, 18.18 and 18.22).

* `EigenBasis.frame`: the frame, as a map `Q_A → Hom(ℝ², ℝ³)`.
* **`EigenBasis.exists_frameCoord`**: every representative of a periodic orbit has special coordinates whose tangent map along the orbit is this frame.
* **`EigenBasis.IsFrameCoord.orbitIndex_eq_zero`**: in these coordinates the index is `0`.
* **`EigenBasis.czParity_eq_one`**, **`EigenBasis.not_isBad`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff MatrixGroups RealInnerProductSpace

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

/-- `ℝ²` with the standard structure. -/
local notation "P2" => GWMemoir.StdE 1

noncomputable section

namespace SFT

open MulAction QuotientMfd E3 MappingTorus

variable {A : SL(2, ℤ)}

/-- **The projection `ℝ³ → Q_A` is smooth.** -/
theorem MappingTorus.contMDiff_proj : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (proj (DeckGroup A) : E3 → MappingTorus A) := fun v => by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (proj_lift (proj (DeckGroup A) v))
  have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (chartAt E3 (proj (DeckGroup A) v)).symm (g • v) := by
    rw [hg]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E3)) (n := ∞) (x := proj (DeckGroup A) v)).contMDiffAt ((chartAt E3 (proj (DeckGroup A) v)).open_target.mem_nhds (mem_chart_target E3 _))
  have h2 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun x : E3 => g • x) v := ((IsSmoothAction.contDiff_smul g).contDiffAt).contMDiffAt
  exact (ContMDiffAt.comp v h1 h2).congr_of_eventuallyEq (Eventually.of_forall fun x => (proj_smul g x).symm.trans (chart_symm _ _).symm)

/-- `(a, b) ↦ (a, -b)`. -/
def sig : P2 →L[ℝ] P2 := mat 1 0 0 (-1)

theorem sig_zero (v : P2) : sig v i0 = v i0 := by rw [sig, mat_zero]; ring
theorem sig_one (v : P2) : sig v i1 = -v i1 := by rw [sig, mat_one]; ring

namespace EigenBasis

variable (e : EigenBasis A)

/-- The coordinates of `ℝ²`. -/
def co (i : Fin 1 × Fin 2) : P2 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- **The frame on `ℝ³`**: `v ↦ v₀ e^{μr} e_U + v₁ e^{-μr} e_S` at a point with `t = r`. -/
def fr (r : ℝ) : P2 →L[ℝ] E3 := Real.exp (e.μ * r) • (co i0).smulRight e.eU + Real.exp (-(e.μ * r)) • (co i1).smulRight e.eS

theorem fr_apply (r : ℝ) (v : P2) : e.fr r v = (Real.exp (e.μ * r) * v i0) • e.eU + (Real.exp (-(e.μ * r)) * v i1) • e.eS := by
  change Real.exp (e.μ * r) • (v i0 • e.eU) + Real.exp (-(e.μ * r)) • (v i1 • e.eS) = _
  rw [smul_smul, smul_smul]

theorem t_fr (r : ℝ) (v : P2) : t (e.fr r v) = 0 := by
  rw [fr_apply]; change _ * t e.eU + _ * t e.eS = 0; rw [e.t_eU, e.t_eS]; ring

theorem U_fr (r : ℝ) (v : P2) : e.U (e.fr r v) = Real.exp (e.μ * r) * v i0 := by
  rw [fr_apply, map_add, map_smul, map_smul, U_eU, U_eS]; simp

theorem S_fr (r : ℝ) (v : P2) : e.S (e.fr r v) = Real.exp (-(e.μ * r)) * v i1 := by
  rw [fr_apply, map_add, map_smul, map_smul, S_eU, S_eS]; simp

theorem fr_injective (r : ℝ) {v : P2} (h : e.fr r v = 0) : v = 0 := by
  have h1 := congrArg e.U h
  have h2 := congrArg e.S h
  rw [U_fr, map_zero] at h1
  rw [S_fr, map_zero] at h2
  exact plane_ext ((mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne') ((mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')

/-- `A^k` maps the frame at `r` to the frame at `r + k`. -/
theorem map_fr (k : ℤ) (r : ℝ) (v : P2) : mapL (A ^ k) (e.fr r v) = e.fr (r + k) v := by
  rw [fr_apply, fr_apply, map_add, map_smul, map_smul, map_zpow_eU, map_zpow_eS, smul_smul, smul_smul]
  have h1 : Real.exp (e.μ * (r + k)) = Real.exp (e.μ * r) * Real.exp (k * e.μ) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(e.μ * (r + k))) = Real.exp (-(e.μ * r)) * Real.exp (-(k * e.μ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  congr 2 <;> ring

/-- The frame is complex linear. -/
theorem JE_fr (p : E3) (v : P2) : e.JE p (e.fr (t p) v) = e.fr (t p) ((stdCS 1).J v) := by
  rw [JE_apply, U_fr, S_fr, fr_apply, stdCS_zero, stdCS_one]
  have h1 : Real.exp (-(2 * e.μ * t p)) * Real.exp (e.μ * t p) = Real.exp (-(e.μ * t p)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (2 * e.μ * t p) * Real.exp (-(e.μ * t p)) = Real.exp (e.μ * t p) := by rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, ← mul_assoc, h1, h2, mul_neg, neg_smul]; abel

/-- The frame is isometric. -/
theorem om_fr (r : ℝ) (v w : P2) : stdOm 1 ![e.fr r v, e.fr r ((stdCS 1).J w)] = ⟪v, w⟫ := by
  have h : Real.exp (e.μ * r) * Real.exp (-(e.μ * r)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [stdOm_eq_US, U_fr, U_fr, S_fr, S_fr, stdCS_zero, stdCS_one, inner_plane]
  linear_combination (v i0 * w i0 + v i1 * w i1) * h

/-- **The global unitary frame of `ξ`** on the mapping torus: at a point `(t, X)` it is `e^{μt} e_U`, `e^{-μt} e_S`. -/
def frame (q : MappingTorus A) : P2 →L[ℝ] E3 := e.fr (t (lift q))

/-! ## 1. The coordinates -/

theorem hasDerivAt_exp_mul (a r : ℝ) : HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * r)) r := by
  have := ((hasDerivAt_id r).const_mul a).exp
  simpa [mul_comm] using this

theorem hasDerivAt_fr (r : ℝ) (v : P2) : HasDerivAt (fun s => e.fr s v) (e.μ • e.fr r (sig v)) r := by
  have h1 := ((hasDerivAt_exp_mul e.μ r).mul_const (v i0)).smul_const e.eU
  have h2 := ((hasDerivAt_exp_mul (-e.μ) r).mul_const (v i1)).smul_const e.eS
  refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [fr_apply, sig_zero, sig_one, smul_add, smul_smul, smul_smul, ← neg_mul]
    congr 2 <;> ring
  · change e.fr s v = _; rw [fr_apply, ← neg_mul]; rfl

theorem contDiff_fr : ContDiff ℝ ∞ e.fr :=
  ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).smul contDiff_const)

/-- The coordinates on `ℝ³` around the line `p + ℝ ∂_t`: `(s, v) ↦ p + τs ∂_t + fr(v)`. -/
def cyl (p : E3) (τ : ℝ) (y : ℝ × P2) : E3 := p + (τ * y.1) • dt + e.fr (t p + τ * y.1) y.2

theorem contDiff_cyl (p : E3) (τ : ℝ) : ContDiff ℝ ∞ (e.cyl p τ) := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ × P2 => τ * y.1 := contDiff_const.mul contDiff_fst
  exact (contDiff_const.add (h1.smul contDiff_const)).add ((e.contDiff_fr.comp (contDiff_const.add h1)).clm_apply contDiff_snd)

/-- The derivative of these coordinates. -/
theorem fderiv_cyl (p : E3) (τ : ℝ) (y w : ℝ × P2) :
    fderiv ℝ (e.cyl p τ) y w = (τ * w.1) • dt + e.fr (t p + τ * y.1) (w.2 + (w.1 * τ * e.μ) • sig y.2) := by
  have h0 : HasFDerivAt (e.cyl p τ) (fderiv ℝ (e.cyl p τ) y) y := ((e.contDiff_cyl p τ).differentiable (by simp) y).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => e.cyl p τ (y.1 + s * w.1, y.2 + s • w.2)) (fderiv ℝ (e.cyl p τ) y w) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => ((y.1 + s * w.1, y.2 + s • w.2) : ℝ × P2)) w 0 := by
      have a1 : HasDerivAt (fun s : ℝ => y.1 + s * w.1) w.1 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add y.1
      have a2 : HasDerivAt (fun s : ℝ => y.2 + s • w.2) w.2 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w.2).const_add y.2
      exact a1.prodMk a2
    have h3 : ((y.1 + 0 * w.1, y.2 + (0 : ℝ) • w.2) : ℝ × P2) = y := by simp
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h3]; exact h0) h2
  have h4 : HasDerivAt (fun s : ℝ => τ * (y.1 + s * w.1)) (τ * w.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add y.1).const_mul τ
  have h5 : HasDerivAt (fun s : ℝ => t p + τ * (y.1 + s * w.1)) (τ * w.1) 0 := h4.const_add _
  have h6 : HasDerivAt (fun s : ℝ => e.fr (t p + τ * (y.1 + s * w.1)) y.2) ((τ * w.1) • (e.μ • e.fr (t p + τ * y.1) (sig y.2))) 0 := by
    have b1 := e.hasDerivAt_fr (t p + τ * (y.1 + 0 * w.1)) y.2
    have b2 := HasDerivAt.scomp (0 : ℝ) b1 h5
    rw [zero_mul, add_zero] at b2
    exact b2
  have h7 : HasDerivAt (fun s : ℝ => e.fr (t p + τ * (y.1 + s * w.1)) (s • w.2)) (e.fr (t p + τ * y.1) w.2) 0 := by
    have c1 : HasDerivAt (fun s : ℝ => e.fr (t p + τ * (y.1 + s * w.1)) w.2) ((τ * w.1) • (e.μ • e.fr (t p + τ * y.1) (sig w.2))) 0 := by
      have b1 := e.hasDerivAt_fr (t p + τ * (y.1 + 0 * w.1)) w.2
      have b2 := HasDerivAt.scomp (0 : ℝ) b1 h5
      rw [zero_mul, add_zero] at b2
      exact b2
    have c2 := (hasDerivAt_id (0 : ℝ)).smul c1
    refine (c2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => map_smul _ _ _)
    simp
  have h8 := ((h4.smul_const dt).const_add p).add (h6.add h7)
  refine h1.unique ((h8.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  · rw [map_add, map_smul, smul_smul, add_comm (e.fr _ w.2)]; congr 3; ring
  · change p + _ + e.fr _ (y.2 + s • w.2) = p + _ + (_ + _)
    rw [map_add]

/-- `Ψ(s, v) = [p + τs ∂_t + fr(v)]`. -/
def tub (p : E3) (τ : ℝ) (y : ℝ × P2) : MappingTorus A := proj _ (e.cyl p τ y)

theorem contMDiff_tub (p : E3) (τ : ℝ) : ContMDiff 𝓘(ℝ, ℝ × P2) 𝓘(ℝ, E3) ∞ (e.tub p τ) :=
  contMDiff_proj.comp (e.contDiff_cyl p τ).contMDiff

theorem mapD_tub (p : E3) (τ : ℝ) (y : ℝ × P2) : ∃ g : DeckGroup A, lift (e.tub p τ y) = g • e.cyl p τ y ∧
    ∀ w : ℝ × P2, mapD E3 (e.tub p τ) y w = (τ * w.1) • dt + e.fr (t p + τ * y.1 + g.k) (w.2 + (w.1 * τ * e.μ) • sig y.2) := by
  obtain ⟨g, h0, h1⟩ := exists_hasMFDerivAt_proj (A := A) (e.cyl p τ y)
  refine ⟨g, h0, fun w => ?_⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × P2) 𝓘(ℝ, E3) (e.cyl p τ) y (fderiv ℝ (e.cyl p τ) y) := (((e.contDiff_cyl p τ).differentiable (by simp) y).hasFDerivAt).hasMFDerivAt
  have h3 : mapD E3 (e.tub p τ) y = (mapL (A ^ g.k)).comp (fderiv ℝ (e.cyl p τ) y) := (HasMFDerivAt.comp y h1 h2).mfderiv
  rw [h3]
  change mapL (A ^ g.k) (fderiv ℝ (e.cyl p τ) y w) = _
  rw [fderiv_cyl, map_add, map_smul, mapL_dt, map_fr]

theorem bijective_mapD_tub (p : E3) {τ : ℝ} (hτ : τ ≠ 0) (y : ℝ × P2) : Injective (mapD E3 (e.tub p τ) y) := by
  obtain ⟨g, -, h⟩ := e.mapD_tub p τ y
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [h] at hw
  have h1 : t ((τ * w.1) • dt + e.fr (t p + τ * y.1 + g.k) (w.2 + (w.1 * τ * e.μ) • sig y.2)) = 0 := congrArg t hw
  change (τ * w.1) * t dt + t (e.fr _ _) = 0 at h1
  rw [t_dt, t_fr, mul_one, add_zero] at h1
  have h2 : w.1 = 0 := (mul_eq_zero.1 h1).resolve_left hτ
  rw [h2, mul_zero, zero_smul, zero_add, zero_mul, zero_mul, zero_smul, add_zero] at hw
  exact Prod.ext h2 (e.fr_injective _ hw)

/-- **Special coordinates in the global frame.** Every loop `γ` with `γ' = τ R(γ)` has special coordinates whose tangent map along the loop is the global frame of `ξ`; in them `τR` is the linear field `∂_s - τμ diag(1, -1)`. -/
theorem exists_frameCoord {γ : S¹ → MappingTorus A} {τ : ℝ} (hτ : 0 < τ) (hγ : SolvesReeb (mappingTorusSH A) γ τ) (hinj : Injective γ) :
    ∃ φ : SpecialCoord e.mappingTorusJ (stdCS 1), φ.loop = γ ∧ (∀ (s : ℝ) (v : P2), φ.D (s, 0) (0, v) = e.frame (γ s) v) ∧
      ∀ y ∈ φ.dom, φ.field τ y = (1, -(τ * e.μ) • sig y.2) := by
  let p : E3 := lift (γ 0)
  have hline : ∀ s : ℝ, γ s = proj _ (p + (τ * s) • dt) := eq_line hτ hγ
  have h0 : ∀ s : ℝ, e.tub p τ (s, 0) = γ s := fun s => by
    rw [hline]
    change proj _ (p + (τ * s) • dt + e.fr _ 0) = _
    rw [map_zero, add_zero]
  obtain ⟨g, hg⟩ : ∃ g : DeckGroup A, g • p = p + τ • dt := by
    refine proj_eq_iff.1 ?_
    have h1 := hline 1
    have h2 := hline 0
    rw [mul_one] at h1
    rw [mul_zero, zero_smul, add_zero] at h2
    rw [← h1, ← h2, AddCircle.coe_period, AddCircle.coe_zero]
  have hgk : (g.k : ℝ) = τ := by
    have h1 : t p + g.k = t p + τ * t dt := congrArg t hg
    rw [t_dt] at h1; linarith
  have hper : ∀ y, e.tub p τ (y + (1, 0)) = e.tub p τ y := fun y => by
    have h1 : e.cyl p τ (y + (1, 0)) = g • e.cyl p τ y := by
      have h2 : g • e.cyl p τ y = g • (p + (τ * y.1) • dt) + mapL (A ^ g.k) (e.fr (t p + τ * y.1) y.2) := by
        rw [DeckGroup.smul_def, DeckGroup.smul_def, cyl, map_add (mapL (A ^ g.k)) (p + _)]; abel
      rw [h2, map_fr, smul_add_dt, hg, hgk]
      change p + (τ * (y.1 + 1)) • dt + e.fr (t p + τ * (y.1 + 1)) (y.2 + 0) = _
      rw [add_zero, mul_add, mul_one, add_smul, ← add_assoc (t p)]; abel
    rw [tub, h1, proj_smul]; rfl
  have hbij : ∀ y, Bijective (mapD E3 (e.tub p τ) y) := fun y => by
    have h1 := e.bijective_mapD_tub p hτ.ne' y
    have h2 : finrank ℝ (ℝ × P2) = finrank ℝ E3 := by simp [GWMemoir.StdE]
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2 (f := (mapD E3 (e.tub p τ) y).toLinearMap)).1 h1⟩
  obtain ⟨φ, hφ1, hφ2, hφ3⟩ := exists_tubular hper (fun s => Eventually.of_forall fun y => e.contMDiff_tub p τ y) (fun s => hbij (s, 0)) fun s s' h => by
    rw [h0, h0] at h; exact hinj h
  have hlift : liftMap φ = e.tub p τ := funext hφ2
  have hφ0 : ∀ s : ℝ, φ.symm ((s : S¹), 0) = γ (s : S¹) := fun s => (hφ2 (s, 0)).trans (h0 s)
  have hφD : ∀ y, liftD E3 φ y = mapD E3 (e.tub p τ) y := fun y => by rw [liftD, hlift]; rfl
  have hax : ∀ (s : ℝ) (v : P2), liftD E3 φ (s, 0) (0, v) = e.fr (t (lift (γ (s : S¹)))) v := fun s v => by
    obtain ⟨g', h1, h2⟩ := e.mapD_tub p τ (s, 0)
    rw [h0] at h1
    have h3 : t (lift (γ (s : S¹))) = t p + τ * s + g'.k := by
      have h4 : t (lift (γ (s : S¹))) = t p + (τ * s) * t dt + t (e.fr (t p + τ * s) 0) + g'.k := congrArg t h1
      rw [t_fr, t_dt] at h4; linarith
    rw [hφD, h2, h3, mul_zero, zero_smul, zero_add, zero_mul, zero_mul, zero_smul, add_zero]
  let φ' : SpecialCoord e.mappingTorusJ (stdCS 1) := ⟨φ, hφ1, fun y _ => by rw [hlift]; exact e.contMDiff_tub p τ y,
    fun y _ => by rw [hφD]; exact hbij y,
    fun s v => by rw [hφ0, hax]; exact (mem_xi_mappingTorusSH A).2 (e.t_fr _ _),
    fun s v => by rw [hφ0, hax, hax]; exact e.JE_fr _ v,
    fun s v w => by
      rw [hφ0, hax, hax]
      exact (congrArg (fun z => stdOm 1 ![e.fr (t (lift (γ (s : S¹)))) v, z]) (e.JE_fr _ w)).trans (e.om_fr _ v w)⟩
  refine ⟨φ', funext fun s => ?_, hax, fun y hy => ?_⟩
  · obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
    exact hφ0 s
  · refine (φ'.bij y hy).1 ((φ'.D_field τ hy).trans ?_)
    obtain ⟨g', -, h2⟩ := e.mapD_tub p τ y
    refine Eq.trans ?_ (((congrArg (fun L : ℝ × P2 →L[ℝ] E3 => L (1, -(τ * e.μ) • sig y.2)) (hφD y)).trans (h2 _)).symm)
    rw [mappingTorusSH_reeb, mul_one, one_mul, neg_smul, neg_add_cancel, map_zero, add_zero]

/-! ## 2. The index -/

/-- **The special coordinates `φ` are adapted to the global frame** along the orbit with the simple period `τ`. -/
structure IsFrameCoord (φ : SpecialCoord e.mappingTorusJ (stdCS 1)) (τ : ℝ) : Prop where
  /-- the tangent map along the loop is the global frame of `ξ` -/
  frame : ∀ (s : ℝ) (v : P2), φ.D (s, 0) (0, v) = e.frame (φ.loop s) v
  /-- the Reeb field in the coordinates -/
  field : ∀ y ∈ φ.dom, φ.field τ y = (1, -(τ * e.μ) • sig y.2)

/-- Every representative of every periodic orbit has such coordinates. -/
theorem exists_isFrameCoord {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) {γ : EmbeddedLoop E3 (MappingTorus A)} (hγ : γ ∈ P.reps) :
    ∃ φ : SpecialCoord e.mappingTorusJ (stdCS 1), φ.loop = γ.1 ∧ e.IsFrameCoord φ P.minPeriod := by
  obtain ⟨φ, h1, h2, h3⟩ := e.exists_frameCoord P.minPeriod_pos (hP γ hγ) γ.2.inj
  exact ⟨φ, h1, fun s v => by rw [h2, h1], h3⟩

variable {e}

/-- The loop `B^φ` is the constant `-τμ diag(1, -1)`. -/
theorem IsFrameCoord.B_eq {φ : SpecialCoord e.mappingTorusJ (stdCS 1)} {τ : ℝ} (h : e.IsFrameCoord φ τ) (s : ℝ) : φ.B τ (s : S¹) = -(τ * e.μ) • sig := by
  have h1 : HasFDerivAt (fun y : ℝ × P2 => ((1 : ℝ), -(τ * e.μ) • sig y.2)) ((0 : ℝ × P2 →L[ℝ] ℝ).prod (-(τ * e.μ) • sig.comp (ContinuousLinearMap.snd ℝ ℝ P2))) (s, 0) :=
    (hasFDerivAt_const _ _).prodMk (-(τ * e.μ) • sig.comp (ContinuousLinearMap.snd ℝ ℝ P2)).hasFDerivAt
  have h2 := h1.congr_of_eventuallyEq (f₁ := φ.field τ) (by
    filter_upwards [φ.isOpen_dom.mem_nhds (φ.axis_mem s)] with y hy using h.field y hy)
  have h3 := (φ.hasFDerivAt_field τ s).unique h2
  ext1 v
  rw [φ.B_coe, h3]; rfl

/-- **The index of every periodic orbit, with every cover, is `0`** in the global frame of `ξ`. -/
theorem IsFrameCoord.orbitIndex_eq_zero {P : PeriodicOrbit E3 (MappingTorus A)} {φ : SpecialCoord e.mappingTorusJ (stdCS 1)} (h : e.IsFrameCoord φ P.minPeriod)
    (hP : IsReebOrbit (mappingTorusSH A) P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate (mappingTorusSH A)) : orbitIndex hP hφ hn = 0 := by
  let a : ℝ := -(P.k * (P.minPeriod * e.μ))
  have hk : (0 : ℝ) < P.k := by exact_mod_cast P.one_le
  have ha : a ≠ 0 := neg_ne_zero.2 (mul_pos hk (mul_pos P.minPeriod_pos e.pos)).ne'
  let X : ℝ → P2 →L[ℝ] P2 := fun s => Real.cosh (a * s) • (1 : P2 →L[ℝ] P2) + Real.sinh (a * s) • sig
  have hX0 : X 0 = 1 := by change Real.cosh (a * 0) • (1 : P2 →L[ℝ] P2) + Real.sinh (a * 0) • sig = 1; simp
  have hX : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X ((coverLoop P.k (φ.B P.minPeriod) (s : S¹)).comp (X s)) (Icc 0 1) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
    have h2 := ((h1.cosh).smul_const (1 : P2 →L[ℝ] P2)).add ((h1.sinh).smul_const sig)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [coverLoop_coe, h.B_eq]
    ext1 v
    change (Real.sinh (a * s) * a) • v + (Real.cosh (a * s) * a) • sig v = (P.k : ℝ) • (-(P.minPeriod * e.μ) • sig (Real.cosh (a * s) • v + Real.sinh (a * s) • sig v))
    have h3 : sig (sig v) = v := isReflection_diag.sq v
    rw [map_add, map_smul, map_smul, h3, smul_smul, show (P.k : ℝ) * -(P.minPeriod * e.μ) = a by simp [a]]
    module
  have h4 := orbitArc_spec hP hφ hn
  rw [orbitIndex, ← cz_hypArc isReflection_diag a ha]
  congr 1
  exact SpArc.ext fun s => Subtype.ext (h4.eq hX0 hX s)

variable (e)

/-- **All periodic orbits are odd**: the parity of `μ + n - 3 = 0 + 2 - 3`. -/
theorem czParity_eq_one (P : orbits (mappingTorusSH A)) : czParity e.mappingTorusJ P = 1 := by
  obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
  obtain ⟨φ, h1, h2⟩ := e.exists_isFrameCoord P.2 hγ
  have hn : P.1.IsNondegenerate (mappingTorusSH A) := e.isNondegenerate P.1 P.2
  have hφ : φ.IsFor P.1 := ⟨γ, hγ, h1⟩
  refine (czParity_eq (φ := φ) hφ hn).trans ?_
  change ((orbitIndex P.2 hφ hn + ((2 : ℕ) : ℤ) - 3 : ℤ) : ZMod 2) = 1
  rw [h2.orbitIndex_eq_zero P.2 hφ hn]
  decide

include e in
/-- **No periodic orbit is bad.** -/
theorem not_isBad {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) : ¬ IsBad (mappingTorusSH A) P := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  obtain ⟨φ, h1, h2⟩ := e.exists_isFrameCoord hP hγ
  have hφ : φ.IsFor P := ⟨γ, hγ, h1⟩
  have hn : P.IsNondegenerate (mappingTorusSH A) := e.isNondegenerate P hP
  have hm : P.prime.minPeriod = P.minPeriod := by simp [PeriodicOrbit.minPeriod, PeriodicOrbit.prime]
  rw [isBad_iff_parity hP hφ hn, not_not, h2.orbitIndex_eq_zero hP hφ hn, IsFrameCoord.orbitIndex_eq_zero (P := P.prime) (by rw [hm]; exact h2) hP.prime hφ (hP.nondegenerate_prime hn)]

end EigenBasis

end SFT
