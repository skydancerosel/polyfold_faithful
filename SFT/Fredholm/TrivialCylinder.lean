import SFT.Fredholm.MapIndex
import SFT.EllipsoidOrbits
import SFT.Orbit.OrbitManifold

/-!
# The trivial cylinder over a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §6.3 and §18.3.  Let `P = ([γ], T, k)` be a periodic orbit.  The trivial cylinder is
`ũ(s, t) = (T s, γ(k t))`.

* `trivCyl`: the trivial cylinder as a map which is asymptotic to `P` at both ends, for every sequence of positive weights.
* `trivTriv`: the trivialization of `v^* ξ` given by the special coordinates of `P`; here `β_± = 1`.
* **`trivCyl_index`**: if `P` is non-degenerate and the weights are admissible, the index of `(h, z) ↦ D_u(h + X_z)` is `2`.
* **`exists_trivCyl`**: for every stable Hamiltonian structure with a weight sequence, on a manifold with a proper embedding, all hypotheses of the index
  theorem hold for the trivial cylinder over every periodic orbit.
* **`ellipsoid_trivCyl`**: the ellipsoids `E(1, b)`, `b ≥ 1` irrational.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {δ : ℕ → ℝ}

theorem contMDiff_loop (φ : SpecialCoord J J₀) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => φ.loop (t : S¹) := fun t =>
  ContMDiffAt.comp (g := φ.lift) (f := fun t : ℝ => (t, (0 : F))) t (φ.lift_smooth (φ.axis_mem t)) (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt

theorem loop_add_nat (φ : SpecialCoord J J₀) (k : ℕ) (t : ℝ) : φ.loop ((k * (t + 1) + 0 : ℝ) : S¹) = φ.loop ((k * t + 0 : ℝ) : S¹) := by
  congr 1
  rw [show (k * (t + 1) + 0 : ℝ) = (k * t + 0) + (k : ℕ) • (1 : ℝ) by simp; ring, AddCircle.coe_add, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- **The trivial cylinder** `(T s, γ(k t))`. -/
def trivCyl (hΦ : IsProperEmbedding E Φ) (hδ : ∀ m, 0 < δ m) (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) : AsymMap Φ δ φ P φ P where
  a x := P.T * x.1
  v x := φ.loop ((P.k * x.2 + 0 : ℝ) : S¹)
  smooth_a := contDiff_const.mul contDiff_fst
  smooth_v := (contMDiff_loop φ).comp ((contDiff_const.mul contDiff_snd).add contDiff_const).contMDiff
  per_a _ _ := rfl
  per_v _ t := loop_add_nat φ P.k t
  rm := 0
  rp := 0
  θm := 0
  θp := 0
  lim_ap := (EndLim.const hδ (0 : ℝ)).congr (funext fun x => by ring) rfl
  lim_am := (EndLim.const hδ (0 : ℝ)).congr (funext fun x => by ring) rfl
  lim_vp := EndLim.of_t hδ (hΦ.contMDiff.comp ((contMDiff_loop φ).comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff)).contDiff
  lim_vm := EndLim.of_t hδ (hΦ.contMDiff.comp ((contMDiff_loop φ).comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff)).contDiff

/-- The limit of the trivialization is smooth. -/
theorem contDiff_trivEnd (hΦ : IsProperEmbedding E Φ) (φ : SpecialCoord J J₀) (k : ℕ) : ContDiff ℝ ∞ fun t : ℝ =>
    (tanMap E Φ (φ.loop ((k * t + 0 : ℝ) : S¹))).comp ((φ.D (k * t + 0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)) := by
  have h : (fun t : ℝ => (tanMap E Φ (φ.loop ((k * t + 0 : ℝ) : S¹))).comp ((φ.D (k * t + 0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F))) =
      fun t : ℝ => (fderiv ℝ (hΦ.orbitChart φ.loop).psi (k * t + 0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F) := funext fun t => ContinuousLinearMap.ext fun w =>
    ((hΦ.orbitChart φ.loop).fderiv_psi ((hΦ.orbitChart φ.loop).axis_mem _) _).symm
  rw [h]
  have h1 : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ (hΦ.orbitChart φ.loop).psi (k * t + 0, 0) := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := fderiv ℝ (hΦ.orbitChart φ.loop).psi) (f := fun t : ℝ => ((k * t + 0 : ℝ), (0 : F))) t
      (((hΦ.orbitChart φ.loop).contDiffAt_psi ((hΦ.orbitChart φ.loop).axis_mem _)).fderiv_right (by simp))
      (((contDiff_const.mul contDiff_id).add contDiff_const).prodMk contDiff_const).contDiffAt
  exact h1.clm_comp contDiff_const

/-- **The trivialization given by the special coordinates**, `e(s, t) = Tφ⁻¹(kt, 0)(0, ·)`. -/
def trivTriv (hΦ : IsProperEmbedding E Φ) (hδ : ∀ m, 0 < δ m) {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) :
    (trivCyl hΦ hδ φ P).Triv where
  e x := (φ.D (P.k * x.2 + 0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)
  mem x w := φ.xi _ w
  inj x w w' h := by
    have := (φ.bij _ (φ.axis_mem (P.k * x.2 + 0))).1 h
    exact (Prod.ext_iff.1 this).2
  surj x η hη := by
    obtain ⟨⟨h, w⟩, e⟩ := (φ.bij _ (φ.axis_mem (P.k * x.2 + 0))).2 η
    have e1 : φ.D (P.k * x.2 + 0, 0) (h, w) = η := e
    rw [SpecialCoord.D_apply (hφ.solves hP)] at e1
    have h1 : H.lam (φ.loop ((P.k * x.2 + 0 : ℝ) : S¹)) ![η] = 0 := H.mem_xi.1 hη
    have h2 : H.lam (φ.loop ((P.k * x.2 + 0 : ℝ) : S¹)) ![φ.D (P.k * x.2 + 0, 0) (0, w)] = 0 := H.mem_xi.1 (φ.xi _ w)
    rw [← e1, H.lam_add, H.lam_smul, H.lam_reeb, h2, mul_one, add_zero] at h1
    rw [h1, zero_smul, zero_add] at e1
    exact ⟨w, e1⟩
  complex x w := (φ.complex _ w)
  per s t := by
    have h : ∀ (k : ℕ) (r : ℝ), φ.D (r + k, 0) = φ.D (r, 0) := fun k => by
      induction k with
      | zero => intro r; simp
      | succ k ih => intro r; rw [Nat.cast_succ, ← add_assoc, ← ih r, ← φ.D_add_one (φ.axis_mem (r + k)), Prod.mk_add_mk, add_zero]
    simp only
    rw [show (P.k * (t + 1) + 0 : ℝ) = (P.k * t + 0) + P.k by ring, h]
  βm := UnitaryLoop.one J₀
  βp := UnitaryLoop.one J₀
  smooth_m := UnitaryLoop.isSmooth_one
  smooth_p := UnitaryLoop.isSmooth_one
  lim_p := EndLim.of_t hδ (contDiff_trivEnd hΦ φ P.k)
  lim_m := EndLim.of_t hδ (contDiff_trivEnd hΦ φ P.k)

/-- **The index of the trivial cylinder is `2`.** -/
theorem trivCyl_index [T2Space Q] {φ : StdCoord J} (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hmono : StrictMono δ) (h2 : ∀ m, δ m < 2 * Real.pi)
    (hadm : ∀ m, IsAdmissibleWeight J P (δ m)) (ℓ m : ℕ) :
    fredholmIndex ((trivCyl 𝒜.emb (fun m => (hadm m).1) φ P).op 𝒜 hP hP hφ hφ hmono (ℓ + m) m) = 2 := by
  rw [AsymMap.index_of_extends 𝒜 hP hP hφ hφ (trivTriv 𝒜.emb (fun m => (hadm m).1) hP hφ) rfl rfl hmono h2 hadm hadm ℓ m]; ring

/-- **All hypotheses hold for the trivial cylinder over every periodic orbit** of a non-degenerate structure with a weight sequence `δ` in the sense of
Definition 18.21: there are special coordinates and the trivialization, and the index is `2` on all
levels.  The data `𝒜` exist by `exists_ambient`. -/
theorem exists_trivCyl [T2Space Q] (𝒜 : Ambient J Φ) (P : orbits H) (d : WeightSequence J) :
    ∃ (φ : StdCoord J) (hφ : φ.IsFor P.1) (u : AsymMap Φ (fun m => (d.δ m).δ (some P)) φ P.1 φ P.1) (𝓉 : u.Triv),
      (∀ x, u.a x = P.1.T * x.1 ∧ u.v x = φ.loop ((P.1.k * x.2 : ℝ) : S¹)) ∧ 𝓉.βm = UnitaryLoop.one _ ∧ 𝓉.βp = UnitaryLoop.one _ ∧
        ∀ ℓ m : ℕ, fredholmIndex (u.op 𝒜 P.2 P.2 hφ hφ (d.strictMono (some P)) (ℓ + m) m) = 2 := by
  obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
  obtain ⟨φ, hφ'⟩ := lemma_18_13_std (J := J) P.2 γ hγ
  have hφ : φ.IsFor P.1 := ⟨γ, hγ, hφ'⟩
  have hadm : ∀ m, IsAdmissibleWeight J P.1 ((d.δ m).δ (some P)) := fun m => (d.δ m).admissible P
  refine ⟨φ, hφ, trivCyl 𝒜.emb (fun m => (hadm m).1) φ P.1, trivTriv 𝒜.emb (fun m => (hadm m).1) P.2 hφ, fun x => ⟨rfl, ?_⟩, rfl, rfl, fun ℓ m => ?_⟩
  · change φ.loop ((P.1.k * x.2 + 0 : ℝ) : S¹) = _; rw [add_zero]
  · exact trivCyl_index 𝒜 P.2 hφ (d.strictMono (some P)) (fun m => (d.δ m).lt _) hadm ℓ m

/-- **The ellipsoids** `E(1, b)`, `b ≥ 1` irrational: there are a proper embedding of `S³` and weight sequences, and for every periodic orbit the trivial
cylinder satisfies the hypotheses and has index `2`; there are periodic orbits (`Ellipsoid.isReebOrbit_circle`). -/
theorem ellipsoid_trivCyl {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : (orbits (ellSH hb)).Nonempty ∧
    ∃ (N : ℕ) (Φ : S3 → Fin N → ℝ) (d : WeightSequence (ellCJ hb)) (𝒜 : Ambient (ellCJ hb) Φ), ∀ P : orbits (ellSH hb),
      ∃ (φ : StdCoord (ellCJ hb)) (hφ : φ.IsFor P.1) (u : AsymMap Φ (fun m => (d.δ m).δ (some P)) φ P.1 φ P.1) (_ : u.Triv),
        (∀ x, u.a x = P.1.T * x.1 ∧ u.v x = φ.loop ((P.1.k * x.2 : ℝ) : S¹)) ∧
          ∀ ℓ m : ℕ, fredholmIndex (u.op 𝒜 P.2 P.2 hφ hφ (d.strictMono (some P)) (ℓ + m) m) = 2 := by
  refine ⟨⟨_, Ellipsoid.isReebOrbit_circle hb 1 le_rfl⟩, ?_⟩
  obtain ⟨N, e, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, R3)) (M := S3)
  have hΦ := (IsProperEmbedding.of_compactSpace h1 h2.injective h3).linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ)
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (Ellipsoid.isNondegenerate_ell hb hirr)
  obtain ⟨𝒜⟩ := exists_ambient (ellCJ hb) hΦ
  refine ⟨N, _, d, 𝒜, fun P => ?_⟩
  obtain ⟨φ, hφ, u, 𝓉, h1, -, -, h2⟩ := exists_trivCyl 𝒜 P d
  exact ⟨φ, hφ, u, 𝓉, h1, h2⟩

end SFT.Fredholm
