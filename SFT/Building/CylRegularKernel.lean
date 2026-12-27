import SFT.Building.EndCylinderIndex
import SFT.Fredholm.ConstantKernel

/-!
# The operator at the trivial cylinder with two weights is onto

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and §18.3. The trivial cylinder over a periodic orbit, which may be
multiply covered, with admissible weights `δ₋_m`, `δ₊_m` at the two ends.

* `eq_zero_of_op₂`: a solution of `D (h + X_z) = 0` is zero if the constant `z₊` is zero.
* **`trivCyl₂_sphere_regular`**: on the sphere with weights at two points the operator with asymptotic constants is onto, and its kernel has dimension `2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General SFT.Fredholm SFT.Orbit

noncomputable section

namespace SFT.CylEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {δm δp : ℕ → ℝ}
  [T2Space Q] {φ : StdCoord J} {P : PeriodicOrbit E Q} (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hm : StrictMono δm) (hp : StrictMono δp)
  (am : ∀ m, IsAdmissibleWeight J P (δm m)) (ap : ∀ m, IsAdmissibleWeight J P (δp m))

/-- An operator with index `2` and a kernel of dimension at most `2` is onto. -/
theorem surjective_of_index {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {L : V →L[ℝ] V'} {d : ℕ} (h1 : HasFiniteIndex L.toLinearMap)
    (h2 : fredholmIndex L = d) (h3 : finrank ℝ (LinearMap.ker L.toLinearMap) ≤ d) : Surjective L ∧ finrank ℝ (LinearMap.ker L.toLinearMap) = d := by
  rw [fredholmIndex] at h2
  have := h1.2
  have e : finrank ℝ (V' ⧸ LinearMap.range L.toLinearMap) = 0 := by
    have h2' : ((finrank ℝ (LinearMap.ker L.toLinearMap) : ℤ) - (finrank ℝ (V' ⧸ LinearMap.range L.toLinearMap) : ℤ)) = d := h2
    omega
  refine ⟨fun y => ?_, ?_⟩
  · have h4 := Module.finrank_zero_iff.1 e
    have h5 : LinearMap.range L.toLinearMap = ⊤ := Submodule.Quotient.subsingleton_iff.1 h4
    exact LinearMap.range_eq_top.1 h5 y
  · have h2' : ((finrank ℝ (LinearMap.ker L.toLinearMap) : ℤ) - (finrank ℝ (V' ⧸ LinearMap.range L.toLinearMap) : ℤ)) = d := h2
    omega

set_option maxHeartbeats 1600000 in
/-- A solution of `D (h + X_z) = 0` is zero if `z₊ = 0`. -/
theorem eq_zero_of_op₂ (k m : ℕ) (x : ((trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).crop 𝒜).Tan₂ (k + 1) (am m).1.le (ap m).1.le × (ℂ × ℂ))
    (h : (trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).op₂ 𝒜 hP hP hφ hφ hm hp k m x = 0) (h0 : x.2.1 = 0) : x = 0 := by
  obtain ⟨v, z⟩ := x
  have hadm : ∀ m, IsAdmissibleWeight J P (min (δm m) (δp m)) := fun m => (am m).mono (lt_min (am m).1 (ap m).1) (min_le_left _ _)
  let u := trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P
  have h1 := u.inc₂_op₂ 𝒜 hP hP hφ hφ hm hp k m v z
  rw [h, map_zero] at h1
  obtain ⟨h2, h3⟩ := (trivCyl_ker 𝒜 hP hφ (strictMono_min hm hp) hadm k m ((u.crop 𝒜).inc₂ (k + 1) (am m).1.le (ap m).1.le v) z).1 h1.symm
  have hz : z = 0 := Prod.ext h0 (h2.symm.trans h0)
  subst hz
  refine Prod.ext ((u.crop 𝒜).inc₂_injective (Eq.trans ?_ (map_zero _).symm)) rfl
  refine Subtype.ext (vl_ext ?_)
  filter_upwards [h3, vl_zero (ν := Option ι) (k := k + 1) (hd := (hadm m).1.le)] with x e1 e2
  have e3 : (trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).field 0 x = 0 := congrArg (fun f => vecE ι (f x)) ((trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).fieldL.map_zero) |>.trans (map_zero _) |> fun e => by
    simpa [AsymMap.fieldL] using e
  rw [e3, add_zero] at e1
  exact ((vecE ι).injective (by rw [e1, map_zero]; simp)).trans e2.symm

set_option maxHeartbeats 1600000 in
/-- **At the trivial cylinder over a periodic orbit, which may be multiply covered, the operator with asymptotic constants is onto and its kernel has
dimension `2`**, on the sphere with admissible weights at the two points, which may be different. -/
theorem trivCyl₂_sphere_regular (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    Surjective ((trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).opSphere 𝒜 hP hP hφ hφ hm hp hm2 hp2 hℓ m) ∧
      finrank ℝ (LinearMap.ker ((trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).opSphere 𝒜 hP hP hφ hφ hm hp hm2 hp2 hℓ m).toLinearMap) = 2 := by
  have h2 := trivCyl₂_index_sphere 𝒜 hP hφ hm hp hm2 hp2 am ap hℓ m
  obtain ⟨h1, -, -⟩ := AsymMap₂.index_sphere (trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P) 𝒜 hP hP hφ hφ hm hp hm2 hp2 am ap hℓ m
  let u := trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P
  obtain ⟨α, β, h3⟩ := exists_compare (u.weights hm hp hm2 hp2) (isCx_crop u.toAsymMap 𝒜) (u.contDiff_fieldL 𝒜) (per_fieldL u.toAsymMap)
    (proj_fieldL u.toAsymMap 𝒜) (u.asymAt 𝒜 hP hP hφ hφ hm hp) (u.smoothW_field 𝒜 hP hP hφ hφ (strictMono_min hm hp)) hℓ m
  let L := (u.opSphere 𝒜 hP hP hφ hφ hm hp hm2 hp2 hℓ m)
  have h4 : ∀ x, L x = 0 → (α x).2.1 = 0 → x = 0 := fun x hx h0 =>
    α.injective ((eq_zero_of_op₂ 𝒜 hP hφ hm hp am ap (ℓ + m) m (α x) ((h3 x).trans ((congrArg β hx).trans (map_zero β))) h0).trans (map_zero α).symm)
  let g : LinearMap.ker L.toLinearMap →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℂ ℂ ∘ₗ LinearMap.snd ℝ _ _) ∘ₗ α.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.ker L.toLinearMap).subtype
  have hg : Injective g := (injective_iff_map_eq_zero g).2 fun x hx => Subtype.ext (h4 x.1 x.2 hx)
  have h5 : finrank ℝ (LinearMap.ker L.toLinearMap) ≤ 2 := (LinearMap.finrank_le_finrank_of_injective hg).trans Complex.finrank_real_complex.le
  exact surjective_of_index h1 h2 h5

end SFT.CylEnd
