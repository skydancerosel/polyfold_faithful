import SFT.Fredholm.OrbitTube
import SFT.Filler.FilledCauchyRiemann

/-!
# The filled Cauchy–Riemann operator near a periodic orbit of a stable Hamiltonian structure

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11, Definition 18.21 and §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.6;
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, for a node.

All coefficients come from one map `Φ = c.Φ : U ⊂ Q → ℝ^ι` and one extension `𝐉` of `J̃`:

* **`OrbitChart.dataAt`**: the data `CRData` of the Cauchy–Riemann operator, `𝐉` and the loops `t ↦ γ̂(kt + μ(v))`, `γ̂ = Φ ∘ γ`; `μ = m` on the half-cylinder
  with the coordinate `t`, `μ = m + kϑ` on the one with the coordinate `t'`.
* **`OrbitChart.neck`**: the data `NeckData` of the splicing and of the filler, from the loops `OrbitChart.loops`; **`neck_J`, `neck_S`, `neck_X`**: their
  matrices are those of `𝐉(q̄)`, of `S v = (D𝐉(q̄) v̄)(0, ∂_t q̄)` and of `(1, 0)`, `(0, k⁻¹ ∂_t q̄)` for `q̄` in `dataAt`.
* **`isFilledVersion_orbit`**: the filled Cauchy–Riemann operator is a filled version, for a given `Φ` and `𝐉`.
* **`exists_isFilledVersion_orbit`**: for every periodic orbit and every weight sequence such `Φ`, `𝐉` exist, `dim Q = 2n - 1 ≥ 3`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. The coefficients -/

section Coeff

variable {γ : S¹ → Q} (c : OrbitChart E γ ι) (hγ : IsEmbeddedLoop E γ) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A)

/-- **The data of the Cauchy–Riemann operator**: `𝐉(v, x) = 𝐉(x)`, `q̄(v, t) = γ̂(kt + μ(v))`. -/
def OrbitChart.dataAt (k : ℕ) {μ : ℝ × Par4 → ℝ} (hμ : ContDiff ℝ ∞ μ) : CRData (ℝ × Par4) ι :=
  orbitData (J := fun x : (ℝ × Par4) × (ι → ℝ) => A x.2) (hA.comp contDiff_snd) (c.contDiff_hat hγ) c.hat_add_one k hμ

variable {k : ℕ} (hk : k ≠ 0) (T : ℝ) (p₀ : Par4)

/-- **The data of the splicing and of the filler**, from the same `Φ` and `𝐉`. -/
def OrbitChart.neck : NeckData (ℝ × Par4) (Option ι) (Fin 2) := orbitNeck (c.loops hγ hA k) (k := (k : ℤ)) (by exact_mod_cast hk) T p₀

theorem loops_J_eq {μ : ℝ × Par4 → ℝ} (hμ : ContDiff ℝ ∞ μ) (i j : Option ι) (v : ℝ × Par4) (t : ℝ) :
    (c.loops hγ hA k).J i j (((k : ℤ) : ℝ) * t + μ v) = (crMatJ (c.dataAt hγ hA k hμ)).B i j (v, t) := by
  rw [Int.cast_natCast]; rfl

theorem loops_S_eq {μ : ℝ × Par4 → ℝ} (hμ : ContDiff ℝ ∞ μ) (i j : Option ι) (v : ℝ × Par4) (t : ℝ) :
    (c.loops hγ hA k).S i j (((k : ℤ) : ℝ) * t + μ v) = (crMatS (c.dataAt hγ hA k hμ)).B i j (v, t) := by
  change entry (c.zeroS A k (((k : ℤ) : ℝ) * t + μ v)) i j = entry ((c.dataAt hγ hA k hμ).zeroOrd (v, t)) i j
  rw [Int.cast_natCast]
  congr 1
  refine ContinuousLinearMap.ext fun x => ?_
  have hqt : (c.dataAt hγ hA k hμ).qt (v, t) = (k : ℝ) • deriv c.hat (k * t + μ v) := orbitData_qt _ (c.contDiff_hat hγ) c.hat_add_one k _ v t
  have h1 : HasFDerivAt (fun x : (ℝ × Par4) × (ι → ℝ) => A x.2)
      ((fderiv ℝ A (c.hat (k * t + μ v))).comp (ContinuousLinearMap.snd ℝ (ℝ × Par4) (ι → ℝ))) (v, c.hat (k * t + μ v)) :=
    HasFDerivAt.comp (v, c.hat (k * t + μ v)) (hA.differentiable (by simp) _).hasFDerivAt hasFDerivAt_snd
  have h2 : fderiv ℝ (c.dataAt hγ hA k hμ).J (v, (c.dataAt hγ hA k hμ).q (v, t)) = _ := h1.fderiv
  rw [CRData.zeroOrd_apply, hqt, h2]; rfl

include hk in
theorem loops_X_eq {μ : ℝ × Par4 → ℝ} (hμ : ContDiff ℝ ∞ μ) (i : Option ι) (j : Fin 2) (v : ℝ × Par4) (t : ℝ) :
    (c.loops hγ hA k).X i j (((k : ℤ) : ℝ) * t + μ v) = (crMatX (c.dataAt hγ hA k hμ) k).B i j (v, t) := by
  have hqt : (c.dataAt hγ hA k hμ).qt (v, t) = (k : ℝ) • deriv c.hat (k * t + μ v) := orbitData_qt _ (c.contDiff_hat hγ) c.hat_add_one k _ v t
  change (vecE ι).symm (c.vecX (((k : ℤ) : ℝ) * t + μ v) j) i = (vecE ι).symm (crX (c.dataAt hγ hA k hμ) k (v, t) j) i
  rw [Int.cast_natCast, crX, hqt, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hk), one_smul]; rfl

/-- **The matrices `J` of the splicing data are those of `𝐉(q̄)`**, on both half-cylinders. -/
theorem OrbitChart.neck_J (i j : Option ι) (x : (ℝ × Par4) × ℝ) :
    (c.neck hγ hA hk T p₀).Jx.B i j x = (crMatJ (c.dataAt hγ hA k (contDiff_phX p₀))).B i j x ∧
      (c.neck hγ hA hk T p₀).Jy.B i j x = (crMatJ (c.dataAt hγ hA k (contDiff_phY k p₀))).B i j x :=
  ⟨loops_J_eq c hγ hA (contDiff_phX p₀) i j x.1 x.2, loops_J_eq c hγ hA (contDiff_phY k p₀) i j x.1 x.2⟩

/-- **The matrices `S` of the splicing data are those of the zeroth order term** `CRData.zeroOrd`, on both half-cylinders. -/
theorem OrbitChart.neck_S (i j : Option ι) (x : (ℝ × Par4) × ℝ) :
    (c.neck hγ hA hk T p₀).Sx.B i j x = (crMatS (c.dataAt hγ hA k (contDiff_phX p₀))).B i j x ∧
      (c.neck hγ hA hk T p₀).Sy.B i j x = (crMatS (c.dataAt hγ hA k (contDiff_phY k p₀))).B i j x :=
  ⟨loops_S_eq c hγ hA (contDiff_phX p₀) i j x.1 x.2, loops_S_eq c hγ hA (contDiff_phY k p₀) i j x.1 x.2⟩

/-- **The columns `X₁`, `X₂` of the splicing data are `(1, 0)` and `(0, k⁻¹ ∂_t q̄)`**, on both half-cylinders. -/
theorem OrbitChart.neck_X (i : Option ι) (j : Fin 2) (x : (ℝ × Par4) × ℝ) :
    (c.neck hγ hA hk T p₀).Xx.B i j x = (crMatX (c.dataAt hγ hA k (contDiff_phX p₀)) k).B i j x ∧
      (c.neck hγ hA hk T p₀).Xy.B i j x = (crMatX (c.dataAt hγ hA k (contDiff_phY k p₀)) k).B i j x :=
  ⟨loops_X_eq c hγ hA hk (contDiff_phX p₀) i j x.1 x.2, loops_X_eq c hγ hA hk (contDiff_phY k p₀) i j x.1 x.2⟩

end Coeff

/-! ## 2. The equation of the orbit cylinder -/

section Hol

variable [T2Space Q] {P : PeriodicOrbit E Q}

/-- **The orbit cylinder is a solution**: `(T, 0) + 𝐉(q̄) (0, ∂_t q̄) = 0`, `T` the period, `q̄(v, t) = γ̂(kt + μ(v))`. -/
theorem isHol_dataAt (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) {μ : ℝ × Par4 → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (v : ℝ × Par4) : (c.dataAt γ.2 hA P.k hμ).IsHol P.T v := by
  refine isHol_orbitData _ (c.contDiff_hat γ.2) c.hat_add_one P.k hμ fun u => ?_
  obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] (ι → ℝ), D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (γ.1 (u : S¹)) := ⟨_, rfl⟩
  have h1 : HasDerivAt c.hat (D (P.minPeriod • H.reeb (γ.1 (u : S¹)))) u := by
    have a1 := (hP γ hγ u (mem_univ u)).hasMFDerivAt univ_mem
    have a2 := c.hasMFDerivAt_Φ (u : S¹)
    rw [← hD] at a2
    have a3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) c.hat u
        (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (P.minPeriod • H.reeb (γ.1 (u : S¹))))) := HasMFDerivAt.comp u a2 a1
    have a4 : HasFDerivAt c.hat (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (P.minPeriod • H.reeb (γ.1 (u : S¹))))) u := a3.hasFDerivAt
    exact a4.hasDerivAt.congr_deriv (by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, _root_.one_apply_eq_self, one_smul])
  have h2 : A (c.hat u) (0, D (P.T • H.reeb (γ.1 (u : S¹)))) = ((J.Jtilde (γ.1 (u : S¹)) (0, P.T • H.reeb (γ.1 (u : S¹)))).1,
      D (J.Jtilde (γ.1 (u : S¹)) (0, P.T • H.reeb (γ.1 (u : S¹)))).2) := by rw [hD]; exact hE _ (c.mem _) 0 _
  have h3 : J.Jtilde (γ.1 (u : S¹)) (0, P.T • H.reeb (γ.1 (u : S¹))) = (-P.T, 0) := by
    rw [show ((0 : ℝ), P.T • H.reeb (γ.1 (u : S¹))) = P.T • ((0 : ℝ), H.reeb (γ.1 (u : S¹))) by simp, map_smul]
    exact (congrArg (P.T • ·) (J.toCylJ.apply_reeb _)).trans (by simp)
  rw [h1.deriv, ← map_smul, smul_smul, P.k_mul_minPeriod, h2, h3]
  simp

/-- **The two half-cylinders match** for `r > 0`: `q̄^x(t) = q̄^y(t - ϑ(a))` for the gluing parameter `a` of the splicing data.  With
`SFT.Orbit.glueZ_crGlue` and `isHol_dataAt`, the operator `crSec` is the Cauchy–Riemann operator of the glued map. -/
theorem matching_dataAt {γ : S¹ → Q} (c : OrbitChart E γ ι) (hγ : IsEmbeddedLoop E γ) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι}
    (hA : ContDiff ℝ ∞ A) {k : ℕ} (hk : k ≠ 0) {T : ℝ} (p₀ : Par4) {v : ℝ × Par4} (hv : v ∈ (c.neck hγ hA hk T p₀).D) (hr : 0 < v.1) :
    Matching (c.dataAt hγ hA k (contDiff_phX p₀)) (c.dataAt hγ hA k (contDiff_phY k p₀)) v (glTwist ((c.neck hγ hA hk T p₀).a v)) where
  J_eq _ := rfl
  q_eq t := by
    obtain ⟨n, hn⟩ := phase_match (T := T) (k : ℤ) p₀ hv hr
    have h1 : Function.Periodic c.hat 1 := c.hat_add_one
    have h2 := h1.int_mul n
    rw [mul_one] at h2
    have h3 := hn t
    rw [Int.cast_natCast] at h3
    change c.hat (k * t + phX p₀ v) = c.hat (k * (t - glTwist (coreGl T (cenPar p₀ v))) + phY k p₀ v)
    rw [h3]; exact h2 _

end Hol

/-! ## 3. The filled version -/

section Filled

variable [T2Space Q] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) {P : PeriodicOrbit E Q}

/-- The point `v = 0` belongs to `D ∩ C`, `C = {r ≥ 0}`. -/
theorem zero_mem_neck {γ : S¹ → Q} (c : OrbitChart E γ ι) (hγ : IsEmbeddedLoop E γ) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι}
    (hA : ContDiff ℝ ∞ A) {k : ℕ} (hk : k ≠ 0) {T : ℝ} (hT : 0 < T) (p₀ : Par4) :
    (0 : ℝ × Par4) ∈ (c.neck hγ hA hk T p₀).D ∧ (0 : ℝ × Par4) ∈ (c.neck hγ hA hk T p₀).C := zero_mem_orbitNeck _ _ hT p₀

/-- At `v = 0` the projection of the splicing is the identity. -/
theorem projOp_neck_zero {γ : S¹ → Q} (c : OrbitChart E γ ι) (hγ : IsEmbeddedLoop E γ) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι}
    (hA : ContDiff ℝ ∞ A) {k : ℕ} (hk : k ≠ 0) (T : ℝ) (p₀ : Par4) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ' : 2 ≤ ℓ)
    (h₀ : (pairSc ℓ δ h0 hmono (Option ι)) 0) : (c.neck hγ hA hk T p₀).projOp hℓ' δ h0 hmono hβ 0 0 h₀ = h₀ :=
  (c.neck hγ hA hk T p₀).projOp_of_zero hℓ' hβ (p := 0) (coreGl_zero T (p₀ + 0)) 0 h₀

/-- The covering number is positive. -/
theorem k_ne_zero (P : PeriodicOrbit E Q) : P.k ≠ 0 := by have := P.one_le; omega

/-- **The filled Cauchy–Riemann operator near a periodic orbit**, for a given map `Φ` near `γ` and a given extension `𝐉` of `J̃`: the coefficients of the
operator (`dataAt`) and those of the splicing and of the filler (`neck`) are both defined by `Φ` and `𝐉` (`neck_J`, `neck_S`, `neck_X`).  The parameters are
`v = (r, (c^x, c^y, m, ϑ))`, centred at `(0, p₀)`, in the partial quadrant `r ≥ 0`; the gluing parameter is `coreGl T`, `T` the period.  The point `(0, h₀)`, with
any `p₀` and any smooth `h₀`, is an arbitrary smooth point with `r = 0`.  The weights are those of a weight sequence (Definition 18.21). -/
theorem isFilledVersion_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι)
    (hι : Fintype.card ι = finrank ℝ E) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A)
    (w : WeightSequence J) (p₀ : Par4) :
    let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, hP⟩)
    let h0 : 0 < δ 0 := (w.δ 0).pos _
    let hmono : StrictMono δ := w.strictMono _
    let N := c.neck γ.2 hA (k_ne_zero P) P.T p₀
    ∃ hF : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ v,
      ∀ {V : Set ((ℝ × Par4) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0)} (hV : IsOpen V) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0}
        (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (hm : ((0 : ℝ × Par4), h₀) ∈ V),
        IsFilledVersion (SpliceFiller.relOpen (S := N.spliceFiller hℓ δ h0 hmono hβ hF) h₀ isPartialQuadrant_nonneg hV)
          ((N.spliceFiller hℓ δ h0 hmono hβ hF).isStrongBundleRetraction isPartialQuadrant_nonneg hV hh)
          (SpliceFiller.zero_mem (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).2 (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1 hm
            (projOp_neck_zero hβ c γ.2 hA (k_ne_zero P) P.T p₀ h0.le hmono (by omega) h₀))
          (fun x => N.crSec (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ (SpliceFiller.tr h₀ x))
          ((N.spliceFiller hℓ δ h0 hmono hβ hF).fill
            (N.crSec (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ) h₀) := by
  intro δ h0 hmono N
  refine ⟨fun v _ _ => isoAt_orbitNeck_weightSequence hℓ hβ hP hγ c hι hA hE w P.T p₀ v, fun {V} hV {h₀} hh hm => ?_⟩
  exact N.isFilledVersion_crSec _ _ hℓ δ h0 hmono hβ _ isPartialQuadrant_nonneg hV hh (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).2
    (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1 hm (projOp_neck_zero hβ c γ.2 hA (k_ne_zero P) P.T p₀ h0.le hmono (by omega) h₀)

end Filled

/-! ## 4. Existence -/

section Exists

variable [T2Space Q] {P : PeriodicOrbit E Q}

/-- **Near every periodic orbit the Cauchy–Riemann operator has a filled version.**  Let `H` be a stable Hamiltonian structure on the Hausdorff manifold `Q`,
`dim Q = 2n - 1 ≥ 3`, `J` a compatible complex structure on `ξ`, `w` a weight sequence, `([γ], T, k)` a periodic orbit, `γ` a representative, and `card ι = dim Q`.
(The existence of `w` implies that the orbits are non-degenerate; if they are, `w` exists.)  There are

* a map `Φ = c.Φ`, a diffeomorphism from a neighbourhood `c.U` of `γ(S¹)` onto an open subset of `ℝ^ι`, and
* a smooth `𝐉 : ℝ^ι → End(ℝ × ℝ^ι)`, defined everywhere, which extends `J̃|_U`,

such that for all `ℓ ≥ 2`, all cut-offs `β`, all `p₀ = (c^x, c^y, m, ϑ)` and all smooth `h₀` the filled operator is a filled version of the Cauchy–Riemann operator
at the point with `r = 0` and the coordinates `p₀`, `h₀`.  The operator (`c.dataAt`) and the splicing with its filler (`c.neck`) have the coefficients of the same
`Φ` and `𝐉`; the orbit cylinder is a solution for them, and they match over `r > 0`. -/
theorem exists_isFilledVersion_orbit (hn : 2 ≤ n) (w : WeightSequence J) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps)
    (hι : Fintype.card ι = finrank ℝ E) :
    ∃ (c : OrbitChart E (γ.1 : S¹ → Q) ι) (e : OpenPartialHomeomorph Q (ι → ℝ)) (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι) (hA : ContDiff ℝ ∞ A),
      e.source = c.U ∧ ⇑e = c.Φ ∧ ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target ∧ c.Extends J A ∧
      ∀ p₀ : Par4,
        let Dx := c.dataAt γ.2 hA P.k (contDiff_phX p₀)
        let Dy := c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)
        let N := c.neck γ.2 hA (k_ne_zero P) P.T p₀
        (∀ v, Dx.IsHol P.T v ∧ Dy.IsHol P.T v) ∧ (∀ v ∈ N.D, 0 < v.1 → Matching Dx Dy v (glTwist (N.a v))) ∧
        ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β),
          let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, hP⟩)
          let h0 : 0 < δ 0 := (w.δ 0).pos _
          let hmono : StrictMono δ := w.strictMono _
          ∃ hF : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ v,
            ∀ {V : Set ((ℝ × Par4) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0)} (hV : IsOpen V) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0}
              (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (hm : ((0 : ℝ × Par4), h₀) ∈ V),
              IsFilledVersion (SpliceFiller.relOpen (S := N.spliceFiller hℓ δ h0 hmono hβ hF) h₀ isPartialQuadrant_nonneg hV)
                ((N.spliceFiller hℓ δ h0 hmono hβ hF).isStrongBundleRetraction isPartialQuadrant_nonneg hV hh)
                (SpliceFiller.zero_mem (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).2 (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1 hm
                  (projOp_neck_zero hβ c γ.2 hA (k_ne_zero P) P.T p₀ h0.le hmono (by omega) h₀))
                (fun x => N.crSec Dx Dy hℓ δ h0 hmono hβ (SpliceFiller.tr h₀ x)) ((N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀) := by
  obtain ⟨c, e, A, h1, h2, h3, hA, hE⟩ := exists_orbitTube hn J hP hγ hι
  refine ⟨c, e, A, hA, h1, h2, h3, hE, fun p₀ => ⟨fun v => ⟨isHol_dataAt hP hγ c hA hE _ v, isHol_dataAt hP hγ c hA hE _ v⟩,
    fun v hv hr => matching_dataAt c γ.2 hA (k_ne_zero P) p₀ hv hr, fun {ℓ} hℓ {β} hβ => ?_⟩⟩
  exact isFilledVersion_orbit hℓ hβ hP hγ c hι hA hE w p₀

end Exists

end SFT.Fredholm
