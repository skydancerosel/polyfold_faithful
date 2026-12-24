import SFT.Filler.GluedLinearization
import SFT.Building.CRNodes
import SFT.Fredholm.OrbitFillerExample

/-!
# The linearization at the glued curve: periodic orbits and nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4–4.5, for a node.

The conditions `IsCRNeck` of `SFT.Filler.GluedLinearization` hold for the data at a periodic orbit and for the data at a node.

* `isKer_of_tangent`: a loop `X = (b, λ ∂_t q̄)` with constants `b`, `λ` is in the kernel of `J ∂_t + S` over an orbit cylinder: this is the derivative of the equation `(T, 0) + J(q̄)(0, ∂_t q̄) = 0`.
* **`isCRNeck_orbit`**: the data at a periodic orbit, for every orbit, every covering number and every period; `linGlued_close_orbit`, `fill_contraction_glued_orbit`.
* **`isCRNeck_node`**: the data at a node; `linGlued_close_node`.
* `exists_isCRNeck_ell`, `isCRNeck_exNode`: examples, the orbits of an irrational ellipsoid with every covering number and a node in `ℝ × ℝ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev SFT.Fredholm GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

/-! ## 1. Tangent loops -/

section Tangent

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The loops `(b, λ ∂_t q̄)` are in the kernel** of the operator `J ∂_t + S` over an orbit cylinder. -/
theorem isKer_of_tangent {D : CRData P ι} {X : LoopMat P (Option ι) κ} {p : P} {T : ℝ} (hq : D.IsHol T p)
    (hX : ∀ j, ∃ b μ : ℝ, ∀ t, colV X j (p, t) = (b, μ • D.qt (p, t))) : IsKer D X p := fun j t => by
  obtain ⟨b, μ, hb⟩ := hX j
  -- the second derivative of the loop
  have h1 : HasDerivAt (fun t => D.qt (p, t)) (fderiv ℝ D.qt (p, t) (0, 1)) t := by
    have g : HasDerivAt (fun t : ℝ => (p, t)) ((0 : P), (1 : ℝ)) t := (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
    exact ((D.smooth_qt.differentiable (by simp)) (p, t)).hasFDerivAt.comp_hasDerivAt t g
  set q' := fderiv ℝ D.qt (p, t) (0, 1)
  have h2 : colT X j (p, t) = (0, μ • q') := by
    have g : HasDerivAt (fun t => colV X j (p, t)) ((0 : ℝ), μ • q') t := by
      simp only [hb]; exact (hasDerivAt_const t b).prodMk (h1.const_smul μ)
    exact (hasDerivAt_colV X j p t).unique g
  -- the derivative of the equation
  have h3 : HasDerivAt (fun t => D.J (p, D.q (p, t))) (fderiv ℝ D.J (p, D.q (p, t)) (0, D.qt (p, t))) t :=
    ((D.smooth_J.differentiable (by simp)) (p, D.q (p, t))).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t p).prodMk (D.hasDerivAt_q p t))
  have h4 := (h3.clm_apply ((hasDerivAt_const t (0 : ℝ)).prodMk h1)).const_add ((T, 0) : SFT.Orbit.Tgt ι)
  have h5 : (fun t => ((T, 0) : SFT.Orbit.Tgt ι) + D.J (p, D.q (p, t)) (0, D.qt (p, t))) = fun _ => 0 := funext hq
  rw [h5] at h4
  have h6 := h4.unique (hasDerivAt_const t (0 : SFT.Orbit.Tgt ι))
  rw [h2, hb, CRData.zeroOrd_apply]
  have e1 : ((0 : ℝ), μ • q') = μ • ((0 : ℝ), q') := by simp
  have e2 : ((0 : P), μ • D.qt (p, t)) = μ • ((0 : P), D.qt (p, t)) := by simp
  rw [e1, e2, map_smul, map_smul, _root_.smul_apply, ← smul_add, add_comm, h6, smul_zero]

end Tangent

/-! ## 2. Periodic orbits -/

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PeriodicOrbit E Q}

/-- **The conditions hold at every periodic orbit**, for the operator and the splicing which are defined by the same `Φ` and `𝐉`. -/
theorem isCRNeck_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) ι)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (p₀ : Par4) :
    IsCRNeck (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) P.T where
  matching v hv ha := by
    have h1 : 0 ≤ v.1 := hv.2
    refine matching_dataAt c γ.2 hA (k_ne_zero P) p₀ hv.1 (h1.lt_of_ne fun h2 => ha ?_)
    have h3 : v = (0, v.2) := Prod.ext h2.symm rfl
    rw [h3]; exact coreGl_zero P.T (p₀ + v.2)
  isHol v _ _ := isHol_dataAt hP hγ c hA hE _ v
  ker v _ _ := by
    refine isKer_of_tangent (isHol_dataAt hP hγ c hA hE _ v) fun j => ?_
    have h1 : ∀ t, colV (c.neck γ.2 hA (k_ne_zero P) P.T p₀).Xx j (v, t) = crX (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) P.k (v, t) j := fun t => by
      have h2 : (fun i => (c.neck γ.2 hA (k_ne_zero P) P.T p₀).Xx.B i j (v, t)) = (vecE ι).symm (crX (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) P.k (v, t) j) :=
        funext fun i => (c.neck_X γ.2 hA (k_ne_zero P) P.T p₀ i j (v, t)).1
      rw [colV, h2, ContinuousLinearEquiv.apply_symm_apply]
    by_cases hj : j = 0
    · exact ⟨1, 0, fun t => by rw [h1, crX, if_pos hj, zero_smul]⟩
    · exact ⟨0, (P.k : ℝ)⁻¹, fun t => by rw [h1, crX, if_neg hj]⟩

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The two families of linear filled operators at a periodic orbit**: `‖𝓛_v - 𝓛'_v‖_m → 0` for `v = (r, p) → 0`, `r ≥ 0`, on every level `m`, at every smooth `h₀`, for every orbit, every
covering number and all weights. -/
theorem linGlued_close_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) ι)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (p₀ : Par4)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let N := c.neck γ.2 hA (k_ne_zero P) P.T p₀
    let Dx := c.dataAt γ.2 hA P.k (contDiff_phX p₀)
    let Dy := c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)
    ∃ r > 0, ∀ v ∈ N.D ∩ N.C, ‖v‖ < r → ∀ k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m,
      ‖linFill N Dx Dy hℓ δ h0 hmono hβ hh v m k - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k‖ ≤ ε * ‖k‖ :=
  linGlued_close hℓ δ h0 hmono hβ hh (isCRNeck_orbit hP hγ c hA hE p₀) (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1 (coreGl_zero P.T (p₀ + 0)) m hε

/-- **The contraction estimate at a periodic orbit with the family `𝓛'_v`.** -/
theorem fill_contraction_glued_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S1 → Q) ι)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (p₀ : Par4)
    (hF : ∀ v ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D ∩ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).C, (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a v ≠ 0 →
      (c.neck γ.2 hA (k_ne_zero P) P.T p₀).IsoAt hℓ δ h0.le hmono hβ v)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let N := c.neck γ.2 hA (k_ne_zero P) P.T p₀
    let Dx := c.dataAt γ.2 hA P.k (contDiff_phX p₀)
    let Dy := c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)
    let ff := (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀
    ∃ r > 0, ∀ v ∈ N.D ∩ N.C, ‖v‖ < r → ∀ k k' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, ‖k‖ < r → ‖k'‖ < r →
      ∃ e : (pairSc ℓ δ h0.le hmono (Option ι)) m, ‖e‖ ≤ ε * ‖k - k'‖ ∧
        ff (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k) - ff (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k') =
          linGlued N Dx Dy hℓ δ h0 hmono hβ hh v 0 ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m (k - k')) + (pairSc ℓ δ h0.le hmono (Option ι)).toBase m e :=
  fill_contraction_glued hℓ δ h0 hmono hβ hh (isCRNeck_orbit hP hγ c hA hE p₀) hF (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1 (coreGl_zero P.T (p₀ + 0)) m hε

end Orbit

/-! ## 3. Nodes -/

section Node

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [DecidableEq ι]
  {J : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b)
  {a : P → ℂ} {O : Set P} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (ha4 : ∀ p ∈ O, ‖a p‖ < 1 / 4)

/-- **The conditions hold at every node.** -/
theorem isCRNeck_node : IsCRNeck (Node.neck hJ hb hO ha ha4) (Node.crData hJ hb) (Node.crData hJ hb) 0 where
  matching v _ _ := Node.matching_crData hJ hb v _
  isHol v _ _ := Node.isHol_crData hJ hb v
  ker v _ _ := fun j t => by
    have h1 : colT (Node.neck hJ hb hO ha ha4).Xx j (v, t) = 0 :=
      (hasDerivAt_colV (Node.neck hJ hb hO ha ha4).Xx j v t).unique (hasDerivAt_const t (vecE ι fun i => (1 : Matrix (Option ι) (Option ι) ℝ) i j))
    have h2 : ((0 : ℝ), (0 : ι → ℝ)) = 0 := rfl
    rw [h1, map_zero, zero_add, CRData.zeroOrd_apply, Node.crData_qt, h2, map_zero]

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The two families of linear filled operators at a node**: `‖𝓛_v - 𝓛'_v‖_m → 0` for `v → 0`, on every level `m`. -/
theorem linGlued_close_node {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
    (hO0 : (0 : P) ∈ O) (ha0 : a 0 = 0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v ∈ O, ‖v‖ < r → ∀ k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m,
      ‖linFill (Node.neck hJ hb hO ha ha4) (Node.crData hJ hb) (Node.crData hJ hb) hℓ δ h0 hmono hβ hh v m k -
        linGlued (Node.neck hJ hb hO ha ha4) (Node.crData hJ hb) (Node.crData hJ hb) hℓ δ h0 hmono hβ hh v m k‖ ≤ ε * ‖k‖ := by
  obtain ⟨r, hr, h⟩ := linGlued_close hℓ δ h0 hmono hβ hh (isCRNeck_node hJ hb hO ha ha4) hO0 ha0 m hε
  exact ⟨r, hr, fun v hv => h v ⟨hv, mem_univ v⟩⟩

end Node

/-! ## 4. Examples -/

section Example

open SFT.Ellipsoid

/-- **The orbits of an irrational ellipsoid**: the conditions hold for the orbit `z₂ = 0` with the covering number `k`, any `k ≥ 1`. -/
theorem exists_isCRNeck_ell {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c : OrbitChart R3 (circ b) (Fin 3)) (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3)) (hA : ContDiff ℝ ∞ A), c.Extends (ellCJ hb) A ∧
      ∀ p₀ : Par4, IsCRNeck (c.neck (isEmbeddedLoop_circ hb) hA (k_ne_zero (circOrb hb k hk)) (circOrb hb k hk).T p₀)
        (c.dataAt (isEmbeddedLoop_circ hb) hA (circOrb hb k hk).k (contDiff_phX p₀))
        (c.dataAt (isEmbeddedLoop_circ hb) hA (circOrb hb k hk).k (contDiff_phY (circOrb hb k hk).k p₀)) (circOrb hb k hk).T := by
  obtain ⟨-, c, A, hA, hE, -⟩ := exists_isFilledVersion_ell hb hirr k hk
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ (circOrb hb k hk).reps := rfl
  exact ⟨c, A, hA, hE, fun p₀ => isCRNeck_orbit (J := ellCJ hb) (isReebOrbit_circle hb k hk) hγ c hA hE p₀⟩

/-- `b = √2`, `k = 2`. -/
example := exists_isCRNeck_ell (Real.one_le_sqrt.2 (by norm_num) : (1 : ℝ) ≤ √2) irrational_sqrt_two 2 one_le_two

/-- **A node in `ℝ × ℝ`** with `J(r, x) = (-x, r)` and the gluing parameter `a(p) = p`, `|p| < 1/4`. -/
theorem isCRNeck_exNode : IsCRNeck
    (Node.neck (P := ℂ) (ι := Fin 1) (J := fun _ => Node.exJ) contDiff_const (b := fun _ => 0) contDiff_const Metric.isOpen_ball (a := id) contDiffOn_id
      (fun p (hp : p ∈ Metric.ball (0 : ℂ) (1 / 4)) => mem_ball_zero_iff.1 hp))
    (Node.crData (P := ℂ) (ι := Fin 1) (J := fun _ => Node.exJ) contDiff_const (b := fun _ => 0) contDiff_const)
    (Node.crData (P := ℂ) (ι := Fin 1) (J := fun _ => Node.exJ) contDiff_const (b := fun _ => 0) contDiff_const) 0 :=
  isCRNeck_node _ _ _ _ _

end Example

end SFT.Filler
