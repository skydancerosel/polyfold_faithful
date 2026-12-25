import SFT.Building.BuildingContraction
import SFT.Filler.ShearOrbit

/-!
# The estimate on the neck of an interface pair

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28, §11 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11.

This supplies the hypothesis `NeckEstimate` of `NeckSystem.exists_constFamily` at a pair at a periodic orbit.  The gluing parameters are `b = (r, c^x, c^y)`, `r ≥ 0`; the phase `m` and the angle `ϑ` are variables.

* `NeckSection`: a family of maps `g_b(c', x)` on one neck, over the gluing parameters of this neck, with the estimate for the family `(c', x) ↦ K_b c' + L(b) x`.
* `NeckSection.of_fill`: an estimate with the family `linFill` over all parameters gives one with the family `linGlued` over the gluing parameters.  By `linGlued_close` the norm of the difference of the two families tends to `0` on the whole
  neck, for `b → 0` in the partial quadrant, on every level; no part of the neck has to be cut off.
* `isShearDir_orbit_of`: the direction of `ϑ` satisfies `IsShearDir`, for any index set of the coordinates.
* **`neckSection_orbit`**: the filled section at a periodic orbit after the shear, on every level, for every orbit, every covering number and all weights.
* **`NeckSystem.neckEstimate_of_section`**: a map which is read as `g` for `s ≥ σ + 3` satisfies `NeckEstimate`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler
open SFT.Orbit (CRData)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Families of maps on one neck -/

section Section

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The estimate for a family of maps `g_b(c', x)` on one neck** on the level `m`, `b ∈ C̃` near `0`, with the linear family `(c', x) ↦ K_b c' + L(b) x`, `K` strongly continuous. -/
def NeckSection {V : Type} [NormedAddCommGroup V] (Ct : Set V) (hz : (0 : V) ∈ Ct) (L : V → ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))) (m : ℕ) {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    (g : ↥Ct → C' × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m → (pairSc ℓ δ h0 hmono (Option ι)) m) : Prop :=
  ∃ K : ↥Ct → C' →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m, StrongAt K ⟨0, hz⟩ ∧ Contracts g (fun b => (K b).coprod (L b m)) ⟨0, hz⟩

end Section

section Fill

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {T : ℝ} (hC : IsCRNeck N Dx Dy T)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0}
  (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (h1 : (0 : P) ∈ N.D) (ha : N.a 0 = 0)

include hC h1 ha in
/-- **From `linFill` to `linGlued`**: the estimate over all parameters `v` near `0` with the family `linFill` gives the estimate over the gluing parameters `b ∈ C̃`, `v = j b`, with the family `linGlued`. -/
theorem NeckSection.of_fill {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ct : Set V} (hz : (0 : V) ∈ Ct) (j : V →L[ℝ] P) (hj : ∀ b ∈ Ct, j b ∈ N.C) {m : ℕ} {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    {g : P → C' × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m → (pairSc ℓ δ h0.le hmono (Option ι)) m} {K : P → C' →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m} (hK : StrongAt K 0)
    (hg : Contracts g (fun v => (K v).coprod (linFill N Dx Dy hℓ δ h0 hmono hβ hh v m)) 0) :
    NeckSection Ct hz (fun b => linGlued N Dx Dy hℓ δ h0 hmono hβ hh (j b)) m fun b => g (j b) := by
  have hc : ContinuousAt (fun b : ↥Ct => j b) ⟨0, hz⟩ := (j.continuous.comp continuous_subtype_val).continuousAt
  have e0 : j ((⟨0, hz⟩ : ↥Ct) : V) = 0 := map_zero j
  have ht : Tendsto (fun b : ↥Ct => j b) (𝓝 ⟨0, hz⟩) (𝓝 0) := by have := hc.tendsto; rwa [e0] at this
  refine ⟨fun b => K (j b), hK.comap hc e0, (hg.comap ht).perturb ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, h2⟩ := linGlued_close hℓ δ h0 hmono hβ hh hC h1 ha m (half_pos hε)
  filter_upwards [ht.eventually (N.isOpen_D.mem_nhds h1), ht.eventually (Metric.ball_mem_nhds 0 hr)] with b b1 b2
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt (half_lt_self hε)
  have e : ((K (j b)).coprod (linGlued N Dx Dy hℓ δ h0 hmono hβ hh (j b) m) - (K (j b)).coprod (linFill N Dx Dy hℓ δ h0 hmono hβ hh (j b) m)) x =
      -(linFill N Dx Dy hℓ δ h0 hmono hβ hh (j b) m x.2 - linGlued N Dx Dy hℓ δ h0 hmono hβ hh (j b) m x.2) := by
    simp only [_root_.sub_apply, ContinuousLinearMap.coprod_apply]; abel
  rw [e, norm_neg]
  exact (h2 (j b) ⟨b1, hj b b.2⟩ (mem_ball_zero_iff.1 b2) x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (half_pos hε).le)

end Fill

/-! ## 2. The interface -/

section Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The direction of `ϑ` at a periodic orbit**, for any index set of the coordinates. -/
theorem isShearDir_orbit_of {γ : EmbeddedLoop E Q} (c : OrbitChart E (γ.1 : S¹ → Q) ι) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (p₀ : Par4) :
    IsShearDir (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) dirϑ where
  a v w := coreGl_dir P.T p₀ v w
  Dx_J _ _ _ := rfl
  Dx_q v w t := congrArg (fun s => c.hat (P.k * t + s)) (phX_dir p₀ v w)
  Dy := { J := fun _ _ _ => rfl
          q := fun v w t => congrArg c.hat (by change P.k * t + phY P.k p₀ (v + w • dirϑ) = P.k * (t + w) + phY P.k p₀ v; rw [phY_dir]; push_cast; ring) }
  Jx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).J j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Sx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).S j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Xx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).X j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Yx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).Y j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Jy j i v w t := congrArg ((c.loops γ.2 hA P.k).J j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)
  Sy j i v w t := congrArg ((c.loops γ.2 hA P.k).S j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)
  Xy j i v w t := congrArg ((c.loops γ.2 hA P.k).X j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)
  Yy j i v w t := congrArg ((c.loops γ.2 hA P.k).Y j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (P) in
/-- **The filled section at a periodic orbit after the shear**, on the level `m`: `g_b((w, θ), x) = Sh_{-θ} 𝐟((r, c^x, c^y, m₀ + w, ϑ₀ + θ), Sh_θ(h₀ + x))`, `b = (r, c^x, c^y)`. -/
def orbSection {γ : EmbeddedLoop E Q} (c : OrbitChart E (γ.1 : S¹ → Q) ι) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (p₀ : Par4) (χ : ℝ → ℝ) (m : ℕ) (k₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
    (v : ℝ × Par4) (x : (ℝ × ℝ) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  pairShear ℓ δ h0.le hmono (Option ι) χ (-x.1.2) m (fillLvl (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ m
    (v + phaseDir x.1.1 + x.1.2 • dirϑ) (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ x.1.2 m (k₀ + x.2)))

/-- **The estimate at an interface**: the filled section after the shear, over `b = (r, c^x, c^y)`, `r ≥ 0`, with the phase and the angle as variables, has the estimate with the family `linGlued` of `IsGluingNeck.orbit`. -/
theorem neckSection_orbit (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι) {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) (p₀ : Par4)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) {χ : ℝ → ℝ} (hχ : IsShearProfile χ) {R : ℝ} (hR : ∀ s ≤ -R, χ s = 1) (m : ℕ) :
    NeckSection {b : ℝ × ℝ × ℝ | 0 ≤ b.1} (le_refl (0 : ℝ))
      (fun b => linGlued (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh (orbGl b)) m
      fun b => orbSection P hℓ h0 hmono hβ c hA p₀ χ m (hh m).choose (orbGl b) := by
  have h1 := (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1
  have h2 : (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a 0 = 0 := coreGl_zero P.T (p₀ + 0)
  obtain ⟨K, hK, hc⟩ := contracts_shear_vars hℓ hβ (isShearDir_orbit_of (P := P) c hA p₀) hχ hR h1 (eventually_length_ge _ h1 h2 R) phaseDir (fun v w => a_add_phase P.T p₀ v w)
    (contracts_fillLvl _ _ _ hℓ δ h0 hmono hβ hh h1 h2 m)
  exact NeckSection.of_fill (isCRNeck_orbit hP hγ c hA hE p₀) hℓ h0 hmono hβ hh h1 h2 _ orbGl (fun b hb => hb) hK hc

end Orbit

/-! ## 3. The hypothesis on the neck of a surface -/

namespace NeckSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ} (𝒮 : NeckSystem B A 𝒩 ι) {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))
  {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] (Ct : ∀ n, Set (V n))
  (L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι))) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **`NeckEstimate` from the estimate on one neck**: for `s ≥ σ + 3` and `(c, x)` near `0`, the map `f_b(c, x)` is read on the neck `n` as `g_{b_n}(r c + (0, ρ_n x))`, and `g` satisfies `NeckSection`. -/
theorem neckEstimate_of_section {n : 𝒩} (hG : GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) {b₀ : ↥(univ.pi Ct)} (hb₀ : b₀.1 = 0) {σ : ℝ} {m : ℕ} {f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] {g : ↥(Ct n) → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hg : NeckSection (Ct n) hG.zero_mem (L n) m g) (r : C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ (hk : 2 ≤ ℓ + m) u v, IsRep hk ((M n).ρ' m (f b x)) u →
      IsRep hk (g ⟨b.1 n, b.2 n (mem_univ n)⟩ (r x.1 + (0, (M n).ρ m x.2))) v → ∀ s (y : ℝ × ℝ), σ + 3 ≤ y.1 → u s y = v s y) :
    𝒮.NeckEstimate M Ct L b₀ σ m n f := by
  obtain ⟨b₀, hb⟩ := b₀
  obtain rfl : b₀ = 0 := hb₀
  obtain ⟨K, hK, hc⟩ := hg
  obtain ⟨σ₀, hσ₀⟩ := hG.family
  obtain ⟨O, -, hO, h1⟩ := hσ₀ σ₀ le_rfl
  refine 𝒮.neckEstimate_of_neck M Ct L (Z' := 0) r ?_ hK (fun z => (h1 ⟨0, hG.zero_mem⟩ hO).strongly m z) e
  simp only [add_zero]
  exact hc

end NeckSystem

end SFT
