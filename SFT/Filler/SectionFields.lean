import SFT.Filler.SectionChart
import SFT.Filler.SectionStd
import SFT.Filler.SectionCenter
import SFT.Building.EndConstants

/-!
# The fields along a building given by the parameters at the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.20.

`e_y` are the maps of `SectionChart` along a building `ũ₀ = (a, u)`, and `v₀ = (n₀, h₀)` is the building as an element of the space of maps. A change of the parameters `n₀ → n` moves the periodic orbits at the
punctures. In the coordinates `e_y` it is given by a field `E_n(y)` along `ũ₀`.

* **`FibreAdd.exists_globalInverse`**: the inverse of `w ↦ e(c, Φ q, w)`, as a smooth map on the whole space.
* `exists_loopFam`: families with given asymptotic loops in a vector space. `loop_mem`: the limit loops at a puncture are in every closed set which contains the values of `u` near the puncture.
* **`ParField`**: the data of the field, and `ParField.fld`: `E_n(y) = β(s) (c - c₀, Θ'_x(Φ u(y)) (κ_x γ_x(ε k t + m) - κ_x γ_x(ε k t + m₀)))` in the disc at the puncture `x`, where `Θ'_x(Φ q)` is the inverse
  of `Dκ_x(q)` on `DΦ(T_q Q)`. `exists_parField`.
* `ParField.fld_zero`, `fld_proj`, `fld_polar`, **`ParField.eventually_small`**: the field is zero for `n = n₀`, a section of `ũ₀^* T(ℝ × Q)`, and uniformly small for `n` near `n₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. The inverse on the whole space -/

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {ι : Type} [Fintype ι] {Φ : Q → ι → ℝ} {I : Type} [Fintype I]

/-- **A smooth inverse of `w ↦ e(c, Φ q, w)` on the whole space**, for `(c, q)` in a compact set, `w` tangent and small. -/
theorem FibreAdd.exists_globalInverse (F : FibreAdd E Φ I) (hΦ : IsProperEmbedding E Φ) {C : Set (I → ℝ)} {K : Set Q} (hC : IsCompact C) (hK : IsCompact K) :
    ∃ inv : (I → ℝ) × (ι → ℝ) × (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ inv ∧
      (∃ r > 0, ∀ c ∈ C, ∀ q ∈ K, ∀ q', ‖Φ q' - Φ q‖ < r → ∃ v : E, inv (c, Φ q, Φ q') = tanMap E Φ q v ∧ F.e (c, Φ q, tanMap E Φ q v) = Φ q') ∧
      ∃ ρ > 0, ∀ c ∈ C, ∀ q ∈ K, ∀ v : E, ‖tanMap E Φ q v‖ < ρ → inv (c, Φ q, F.e (c, Φ q, tanMap E Φ q v)) = tanMap E Φ q v := by
  obtain ⟨Ω, inv, h1, h2, h3, h4, ρ, hρ, h5⟩ := F.exists_inverse hΦ hC hK
  let T : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) → (I → ℝ) × (ι → ℝ) × (ι → ℝ) := fun p => (p.1.1, p.1.2, p.1.2 + p.2)
  have hT : Continuous T := by fun_prop
  have hCK : IsCompact (C ×ˢ (Φ '' K)) := hC.prod (hK.image hΦ.contMDiff.continuous)
  let C₀ : Set ((I → ℝ) × (ι → ℝ) × (ι → ℝ)) := (fun p : (I → ℝ) × (ι → ℝ) => (p.1, p.2, p.2)) '' (C ×ˢ (Φ '' K))
  have hC₀ : IsCompact C₀ := hCK.image (by fun_prop)
  obtain ⟨χ, O₁, c1, c2, c3, c4, c5, c6, -⟩ := exists_contDiff_cutoff hC₀.isClosed h1 (by rintro _ ⟨⟨c, _⟩, ⟨hc, q, hq, rfl⟩, rfl⟩; exact h3 c hc q hq)
  have hmem : ∀ c ∈ C, ∀ q ∈ K, (c, Φ q, Φ q) ∈ O₁ := fun c hc q hq => c3 ⟨(c, Φ q), ⟨hc, q, hq, rfl⟩, rfl⟩
  refine ⟨fun p => χ p • inv p, contDiff_cutoff_smul c1 h1 c6 h2, ?_, ?_⟩
  · obtain ⟨r, hr, h6⟩ := exists_radius hCK (c2.preimage hT) (by rintro ⟨c, _⟩ ⟨hc, q, hq, rfl⟩; change (c, Φ q, Φ q + 0) ∈ O₁; rw [add_zero]; exact hmem c hc q hq)
    refine ⟨r, hr, fun c hc q hq q' hq' => ?_⟩
    have h7 : (c, Φ q, Φ q + (Φ q' - Φ q)) ∈ O₁ := h6 (c, Φ q) ⟨hc, q, hq, rfl⟩ _ hq'
    rw [add_sub_cancel] at h7
    obtain ⟨v, h8, h9⟩ := h4 _ _ _ (c4 h7)
    exact ⟨v, by simp only [c5 _ h7, one_smul, h8], h9⟩
  · let T' : ((I → ℝ) × (ι → ℝ)) × (ι → ℝ) → (I → ℝ) × (ι → ℝ) × (ι → ℝ) := fun p => (p.1.1, p.1.2, F.e (p.1.1, p.1.2, p.2))
    have hT' : Continuous T' := (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk (F.smooth.continuous.comp (by fun_prop)))
    obtain ⟨r, hr, h6⟩ := exists_radius hCK (c2.preimage hT') (by rintro ⟨c, _⟩ ⟨hc, q, hq, rfl⟩; change (c, Φ q, F.e (c, Φ q, 0)) ∈ O₁; rw [F.zero]; exact hmem c hc q hq)
    refine ⟨min r ρ, lt_min hr hρ, fun c hc q hq v hv => ?_⟩
    have h7 : (c, Φ q, F.e (c, Φ q, tanMap E Φ q v)) ∈ O₁ := h6 (c, Φ q) ⟨hc, q, hq, rfl⟩ _ (hv.trans_le (min_le_left _ _))
    simp only [c5 _ h7, one_smul]
    exact (h5 c hc q hq v (hv.trans_le (min_le_right _ _))).2

end Inverse

open SFT BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}

/-! ## 2. Loops -/

section Loops

variable [Fintype (FreePunct B)] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The point of the circle at the end `e`. -/
def angE (e : PEnd B) (q : NPar B × ℝ) : S¹ := ((e.sgn * covOf B e.pt * q.2 + e.phase q.1 : ℝ) : S¹)

lemma angE_surj (e : PEnd B) (m : NPar B) (θ : S¹) : ∃ t : ℝ, angE e (m, t) = θ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have h1 : e.sgn * covOf B e.pt ≠ 0 := mul_ne_zero (fun h => by have := e.sgn_mul_self; rw [h, zero_mul] at this; exact zero_ne_one this) (covOf_ne_zero (B := B) _)
  refine ⟨(x - e.phase m) / (e.sgn * covOf B e.pt), ?_⟩
  rw [angE]
  change ((_ : ℝ) : S¹) = ((x : ℝ) : S¹)
  congr 1
  rw [mul_div_cancel₀ _ h1, sub_add_cancel]

include hB in
/-- **Families with given asymptotic loops** in a vector space. -/
theorem exists_loopFam {g : PEnd B → S¹ → V} (hg : ∀ e, ContDiff ℝ ∞ fun t : ℝ => g e (t : S¹)) :
    ∃ A : NPar B → (NodedSurface.sigma Y).S → V, IsStdFam 𝔅 A fun e q => g e (angE e q) := by
  let b : V ≃L[ℝ] RN (finrank ℝ V) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 := (isStdFam_loop (𝔅 := 𝔅) hB (g := fun e θ => b (g e θ)) fun e => b.contDiff.comp (hg e)).clm b.symm.toContinuousLinearMap
  refine ⟨fun m y => b.symm (loopFam 𝔅 (fun e θ => b (g e θ)) m y), ?_⟩
  have e1 : (fun (e : PEnd B) (q : NPar B × ℝ) => g e (angE e q)) = fun e q => b.symm (b (g e (angE e q))) := funext fun e => funext fun q => (b.symm_apply_apply _).symm
  rw [e1]; exact h1

/-- **The limit loop at a puncture is in every closed set which contains the values near the puncture.** -/
theorem loop_mem (h₀ : IsCenter 𝔅 L v₀) (e : PEnd B) {K : Set Q} (hK : IsCompact K) (h : ∀ᶠ y in 𝓝 e.pt, y ∉ B.punct → B.u y ∈ K) (θ : S¹) : L.γ e.pt θ ∈ K := by
  obtain ⟨t, rfl⟩ := angE_surj e (ZSp.par v₀) θ
  have hpol : Tendsto (fun s : ℝ => (NodedSurface.sigma Y).polar (𝔅.chart e.pt) (s, t)) atTop (𝓝 e.pt) := fun U hU => by
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) e.pt).exists_polar_nhds hU
    exact mem_map.2 (mem_atTop_sets.2 ⟨s, fun s' hs' => (hs (s', t) hs').2⟩)
  have h0 : (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 e.pt (ZSp.rest v₀) = 0 := (EndSystem.ev_mem _).2.1 _ e.pt_mem
  have h1 : Tendsto (fun s : ℝ => ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (s, t)) (ZSp.rest v₀)).2 +
      L.emb (L.γ e.pt (angE e (ZSp.par v₀, t)))) atTop (𝓝 (0 + L.emb (L.γ e.pt (angE e (ZSp.par v₀, t))))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have h2 := ((EndSystem.mem_maps.1 (EndSystem.ev_mem (ZSp.rest v₀))).1.tendsto e.pt).comp hpol
    rw [h0] at h2
    exact (continuous_snd.tendsto _).comp h2
  rw [zero_add] at h1
  have hcl : IsClosed (L.emb '' K) := (hK.image L.smooth.continuous).isClosed
  have h3 := hcl.mem_of_tendsto h1 (by
    obtain ⟨s₁, hs₁⟩ := (chart_hol (𝔅 := 𝔅) e.pt).exists_polar_mem (hB.eventually_punct e.pt)
    filter_upwards [hpol.eventually h, eventually_ge_atTop (max s₁ 1)] with s h4 h5
    have h6 : (NodedSurface.sigma Y).polar (𝔅.chart e.pt) (s, t) ∉ B.punct := (hs₁ (s, t) ((le_max_left _ _).trans h5)).2.1
    refine ⟨_, h4 h6, ?_⟩
    have h7 := congrArg Prod.snd (h₀.1 _ h6)
    rw [mapOf_eq, stdMap_polar hB _ e (zero_le_one.trans ((le_max_right _ _).trans h5)), Real.smoothTransition.one_of_one_le ((le_max_right _ _).trans h5), one_smul] at h7
    exact h7.symm)
  obtain ⟨q, hq, h4⟩ := h3
  exact L.embedding.injective h4 ▸ hq

end Loops

/-! ## 3. The field of the parameters -/

/-- The embedding with values in `ℝ^{Fin N}`. -/
def emC (L : BaseLoops B N) (q : Q) : Fin N → ℝ := crdN N (L.emb q)

lemma emC_center (h₀ : IsCenter 𝔅 L v₀) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : emC L (B.u y) = crdN N (mapOf δ 𝔅 L hB v₀ y).2 := by rw [h₀.1 y hy, emC]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [Fintype (FreePunct B)]

/-- The difference of the loops for the parameters `n` and `n₀` in the chart `κ_e`. -/
def loopDiff (L : BaseLoops B N) (κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F) (n₀ : NPar B) (e : PEnd B) (q : NPar B × ℝ) : F :=
  κ e.pt (L.γ e.pt (angE e q)) - κ e.pt (L.γ e.pt (angE e (n₀, q.2)))

/-- **The data of the field `E_n` along the building**: compact parts `K_e` of the domains of the charts at the punctures, the inverses `Θ'_e` of `Dκ_e` near `K_e`, and the loops cut off in the discs. -/
structure ParField (𝔅 : BuildingDisks B) (S : SectionChart E (endSystem δ hB) P (emC L) B.u κ) (v₀ : (ZSp δ hB N) 0) where
  K : PEnd B → Set Q
  K_sub : ∀ e, K e ⊆ (κ e.pt).source
  K_compact : ∀ e, IsCompact (K e)
  K_near : ∀ e, ∀ᶠ y in 𝓝 e.pt, y ∉ B.punct → B.u y ∈ K e
  K_loop : ∀ e θ, L.γ e.pt θ ∈ K e
  linear : ∀ e, ∃ ρ > 0, ∀ q ∈ K e, ∀ v : E, ‖tanMap E (emC L) q v‖ < ρ → κ e.pt q + chartD E (κ e.pt) q v ∈ (κ e.pt).target ∧
    S.F.e (S.χ e.pt, emC L q, tanMap E (emC L) q v) = emC L ((κ e.pt).symm (κ e.pt q + chartD E (κ e.pt) q v))
  link : PEnd B → (Fin N → ℝ) → F →L[ℝ] (Fin N → ℝ)
  smooth_link : ∀ e, ContDiff ℝ ∞ (link e)
  link_K : ∀ e, ∀ q ∈ K e, ∀ z, ∃ v : E, link e (emC L q) z = tanMap E (emC L) q v ∧ chartD (F := F) E (κ e.pt) q v = z
  link_chartD : ∀ e, ∀ q ∈ K e, ∀ v : E, link e (emC L q) (chartD (F := F) E (κ e.pt) q v) = tanMap E (emC L) q v
  D : NPar B → (NodedSurface.sigma Y).S → PEnd B → F
  std_D : open Classical in IsStdFam 𝔅 D fun e q => Pi.single e (loopDiff L κ (ZSp.par v₀) e q)

/-- **Existence of the field.** -/
theorem exists_parField (h₀ : IsCenter 𝔅 L v₀) (hΦ : IsProperEmbedding E (emC L)) (hκ : ∀ x ∈ P, IsDiffeoChart E (κ x)) (S : SectionChart E (endSystem δ hB) P (emC L) B.u κ) :
    Nonempty (ParField 𝔅 S v₀) := by
  classical
  have hP : ∀ e : PEnd B, e.pt ∈ P := fun e => S.sub _ (Or.inl e.pt_mem)
  choose K hK1 hK2 hK3 hK4 using fun e : PEnd B => S.near e.pt (hP e)
  have hloop : ∀ e θ, L.γ e.pt θ ∈ K e := fun e θ => loop_mem h₀ e (hK2 e) (hK3 e) θ
  choose U Θ Θ' a1 a2 a3 a4 a5 a6 a7 a8 a9 using fun e : PEnd B => exists_chartLink hΦ (hκ e.pt (hP e)) (hK2 e) (hK1 e)
  have hsm : ∀ e : PEnd B, ContDiff ℝ ∞ fun t : ℝ => κ e.pt (L.γ e.pt (t : S¹)) := fun e => by
    obtain ⟨P', γ, -, -, h1, -⟩ := L.exists_rep (z := e.pt) fun h => (hB.orbit_none _).1 h e.pt_mem
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => L.γ e.pt (t : S¹) := by rw [h1]; exact γ.2.smooth
    exact contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 ((hκ e.pt (hP e)).smooth.comp h2.contMDiffOn fun t _ => hK1 e (hloop e _)))
  obtain ⟨A, hA⟩ := exists_loopFam (hB := hB) (𝔅 := 𝔅) (V := PEnd B → F) (g := fun e θ => Pi.single e (κ e.pt (L.γ e.pt θ))) fun e =>
    (ContinuousLinearMap.single ℝ (fun _ : PEnd B => F) e).contDiff.comp (hsm e)
  refine ⟨⟨K, hK1, hK2, hK3, hloop, hK4, Θ', a5, fun e q hq z => ?_, fun e q hq v => a7 e q (a2 e hq) v, fun m y => A m y - A (ZSp.par v₀) y, ?_⟩⟩
  · obtain ⟨v, hv⟩ := a9 e q (a2 e hq) z
    exact ⟨v, hv, by rw [← a6 e q (a2 e hq), ← hv, a8 e q (a2 e hq)]⟩
  · convert hA.sub (hA.param (c := fun _ => ZSp.par v₀) contDiff_const) using 3 with e q
    rw [← Pi.single_sub]; rfl

namespace ParField

variable {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀) (𝒜 : Ambient J (emC L))

/-- `Λ(q) z = pr(q) Σ_e Θ'_e(q) z_e`. -/
def lam (q : Fin N → ℝ) (z : PEnd B → F) : Fin N → ℝ := 𝒜.pr q (∑ e, D.link e q (z e))

lemma contDiff_lam : ContDiff ℝ ∞ fun p : (Fin N → ℝ) × (PEnd B → F) => D.lam 𝒜 p.1 p.2 :=
  (𝒜.smooth_pr.comp contDiff_fst).clm_apply (ContDiff.sum fun e _ => ((D.smooth_link e).comp contDiff_fst).clm_apply ((contDiff_apply ℝ F e).comp contDiff_snd))

lemma lam_smul (q : Fin N → ℝ) (r : ℝ) (z : PEnd B → F) : D.lam 𝒜 q (r • z) = r • D.lam 𝒜 q z := by
  simp only [lam, Pi.smul_apply, map_smul, ← Finset.smul_sum]

lemma lam_zero (q : Fin N → ℝ) : D.lam 𝒜 q 0 = 0 := by simp [lam]

/-- The values are tangent. -/
lemma lam_tan (q : Q) (z : PEnd B → F) : ∃ v : E, D.lam 𝒜 (emC L q) z = tanMap E (emC L) q v := 𝒜.pr_mem q _

open Classical in
lemma lam_single {e : PEnd B} {q : Q} (hq : q ∈ D.K e) (z : F) : D.lam 𝒜 (emC L q) (Pi.single e z) = D.link e (emC L q) z := by
  rw [lam, Finset.sum_eq_single e (fun e' _ he => by rw [Pi.single_eq_of_ne he, map_zero]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]
  obtain ⟨v, hv, -⟩ := D.link_K e q hq z
  rw [hv, 𝒜.pr_tan]

/-- **The field `E_n` along the building.** -/
def fld (m : NPar B) (y : (NodedSurface.sigma Y).S) : ℝ × (Fin N → ℝ) :=
  ((stdMap 𝔅 L m y).1 - (stdMap 𝔅 L (ZSp.par v₀) y).1, D.lam 𝒜 (emC L (B.u y)) (D.D m y))

open Classical in
/-- **The field in the disc at a puncture.** -/
theorem fld_polar (m : NPar B) (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : D.fld 𝒜 m ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) =
    β₀ p.1 • (e.cst m - e.cst (ZSp.par v₀), D.lam 𝒜 (emC L (B.u ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p))) (Pi.single e (loopDiff L κ (ZSp.par v₀) e (m, p.2)))) := by
  refine Prod.ext ?_ ?_
  · change _ - _ = _
    rw [stdMap_polar hB m e hp, stdMap_polar hB _ e hp]
    simp only [stdVal, Prod.smul_fst, smul_eq_mul]
    ring
  · change D.lam 𝒜 _ _ = _
    rw [D.std_D.polar m e p hp, lam_smul]; rfl

/-- The field vanishes off the discs. -/
theorem fld_off (m : NPar B) {y : (NodedSurface.sigma Y).S} (hy : ∀ e : PEnd B, y ∉ (𝔅.chart e.pt).symm '' closedBall 0 1) : D.fld 𝒜 m y = 0 := by
  have h1 : ∀ m : NPar B, stdMap 𝔅 L m y = 0 := fun m => stdMap_of_notMem m fun z hz => by
    obtain ⟨e, rfl⟩ := PEnd.exists_pt hz
    exact hy e
  rw [fld, h1, h1, D.std_D.off m y hy, lam_zero, sub_self]; rfl

/-- **The field is zero for `n = n₀`.** -/
theorem fld_zero {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : D.fld 𝒜 (ZSp.par v₀) y = 0 := by
  classical
  rcases pt_cases (𝔅 := 𝔅) y with h5 | ⟨e, rfl | ⟨p, hp, rfl⟩⟩
  · exact D.fld_off 𝒜 _ h5
  · exact absurd e.pt_mem hy
  · rw [fld_polar D 𝒜 _ e hp, loopDiff, sub_self, sub_self, Pi.single_zero, lam_zero]
    exact smul_zero _

/-- The field is a section. -/
theorem fld_tan (m : NPar B) (y : (NodedSurface.sigma Y).S) : ∃ v : E, (D.fld 𝒜 m y).2 = tanMap E (emC L) (B.u y) v := D.lam_tan 𝒜 _ _

open Classical in
lemma lam_single' (e : PEnd B) (q : Fin N → ℝ) (z : F) : D.lam 𝒜 q (Pi.single e z) = 𝒜.pr q (D.link e q z) := by
  rw [lam, Finset.sum_eq_single e (fun e' _ he => by rw [Pi.single_eq_of_ne he, map_zero]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]

open Classical in
lemma exists_lam_bound {K : Set Q} (hK : IsCompact K) : ∃ C > 0, ∀ q ∈ K, ∀ e z, ‖D.lam 𝒜 (emC L q) (Pi.single e z)‖ ≤ C * ‖z‖ := by
  have hc : Continuous (emC L) := (crdN N).continuous.comp L.smooth.continuous
  have h1 : ∀ e : PEnd B, ∃ C, ∀ x ∈ emC L '' K, ‖(𝒜.pr x).comp (D.link e x)‖ ≤ C := fun e =>
    (hK.image hc).exists_bound_of_continuousOn (𝒜.smooth_pr.continuous.clm_comp (D.smooth_link e).continuous).continuousOn
  choose C hC using h1
  refine ⟨∑ e, |C e| + 1, by positivity, fun q hq e z => ?_⟩
  rw [lam_single']
  refine (((𝒜.pr (emC L q)).comp (D.link e (emC L q))).le_opNorm z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
  have h2 := Finset.single_le_sum (fun e _ => abs_nonneg (C e)) (Finset.mem_univ e)
  exact ((hC e _ ⟨q, hq, rfl⟩).trans (le_abs_self _)).trans (h2.trans (by linarith))

include D in
lemma contDiff_loopDiff (e : PEnd B) : ContDiff ℝ ∞ (loopDiff L κ (ZSp.par v₀) e) := by
  classical
  have h1 := (contDiff_apply ℝ F e).comp (D.std_D.loop e)
  refine (congrArg (ContDiff ℝ ∞) (funext fun q => ?_)).mp h1
  exact Pi.single_eq_same _ _

lemma loopDiff_per (n₀ : NPar B) (e : PEnd B) (m : NPar B) (t : ℝ) : loopDiff L κ n₀ e (m, t + 1) = loopDiff L κ n₀ e (m, t) := by
  have h1 : ∀ m : NPar B, angE e (m, t + 1) = angE e (m, t) := fun m => by
    simp only [angE, AddCircle.coe_add (1 : ℝ) (_ * _) _, e.isEndSign.coe_add_one]
  simp only [loopDiff, h1]

include D in
/-- The loops in the charts are uniformly close for `n` near `n₀`. -/
theorem eventually_loopDiff {r : ℝ} (hr : 0 < r) : ∀ᶠ m in 𝓝 (ZSp.par v₀), ∀ e t, ‖loopDiff L κ (ZSp.par v₀) e (m, t)‖ < r := by
  refine eventually_all.2 fun e => ?_
  have h1 : IsOpen {m : NPar B | ∀ t ∈ Icc (0 : ℝ) 1, loopDiff L κ (ZSp.par v₀) e (m, t) ∈ ball 0 r} :=
    isOpen_forall_compact isCompact_Icc isOpen_ball (h := loopDiff L κ (ZSp.par v₀) e) (D.contDiff_loopDiff e).continuous
  filter_upwards [h1.mem_nhds (fun t _ => by rw [loopDiff, sub_self]; exact mem_ball_self hr)] with m hm t
  obtain ⟨t', ht', h2⟩ := (show Function.Periodic (fun t => loopDiff L κ (ZSp.par v₀) e (m, t)) 1 from fun t => loopDiff_per _ e m t).exists_mem_Ico₀ one_pos t
  rw [show loopDiff L κ (ZSp.par v₀) e (m, t) = loopDiff L κ (ZSp.par v₀) e (m, t') from h2]
  exact mem_ball_zero_iff.1 (hm t' ⟨ht'.1, ht'.2.le⟩)

open Classical in
/-- **At the limit loops the field gives the loops for the parameter `n`.** -/
theorem loop_eq {r : ℝ} (hr : 0 < r) : ∀ᶠ m in 𝓝 (ZSp.par v₀), ∀ e t,
    ∃ v : E, D.lam 𝒜 (emC L (L.γ e.pt (angE e (ZSp.par v₀, t)))) (Pi.single e (loopDiff L κ (ZSp.par v₀) e (m, t))) = tanMap E (emC L) (L.γ e.pt (angE e (ZSp.par v₀, t))) v ∧
      ‖tanMap E (emC L) (L.γ e.pt (angE e (ZSp.par v₀, t))) v‖ < r ∧
      S.F.e (S.χ e.pt, emC L (L.γ e.pt (angE e (ZSp.par v₀, t))), tanMap E (emC L) (L.γ e.pt (angE e (ZSp.par v₀, t))) v) = emC L (L.γ e.pt (angE e (m, t))) := by
  refine eventually_all.2 fun e => ?_
  obtain ⟨ρ, hρ, h1⟩ := D.linear e
  obtain ⟨C, hC, h2⟩ := D.exists_lam_bound 𝒜 (D.K_compact e)
  have hrρ : 0 < min r ρ := lt_min hr hρ
  filter_upwards [D.eventually_loopDiff (div_pos hrρ hC)] with m hm t
  set q := L.γ e.pt (angE e (ZSp.par v₀, t)) with hq
  have hqK : q ∈ D.K e := D.K_loop e _
  obtain ⟨v, h3, h4⟩ := D.link_K e q hqK (loopDiff L κ (ZSp.par v₀) e (m, t))
  have h5 := D.lam_single 𝒜 hqK (loopDiff L κ (ZSp.par v₀) e (m, t))
  have h6 : ‖tanMap E (emC L) q v‖ < min r ρ := by
    rw [← h3, ← h5]
    refine (h2 q hqK e _).trans_lt ?_
    have := hm e t
    rw [lt_div_iff₀ hC] at this
    linarith
  refine ⟨v, h5.trans h3, h6.trans_le (min_le_left _ _), ((h1 q hqK v (h6.trans_le (min_le_right _ _))).2).trans ?_⟩
  rw [h4, loopDiff, add_sub_cancel, (κ e.pt).left_inv (D.K_sub e (D.K_loop e _))]

/-- **The field is uniformly small for `n` near `n₀`.** -/
theorem eventually_small {K : Set Q} (hK : IsCompact K) (hu : ∀ y ∉ B.punct, B.u y ∈ K) {r : ℝ} (hr : 0 < r) : ∀ᶠ m in 𝓝 (ZSp.par v₀), ∀ y ∉ B.punct, ‖(D.fld 𝒜 m y).2‖ < r := by
  classical
  obtain ⟨C, hC, h2⟩ := D.exists_lam_bound 𝒜 hK
  filter_upwards [D.eventually_loopDiff (div_pos hr hC)] with m hm y hy
  rcases pt_cases (𝔅 := 𝔅) y with h5 | ⟨e, rfl | ⟨p, hp, rfl⟩⟩
  · rw [D.fld_off 𝒜 _ h5]; simpa using hr
  · exact absurd e.pt_mem hy
  · rw [fld_polar D 𝒜 _ e hp]
    change ‖β₀ p.1 • D.lam 𝒜 _ _‖ < r
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ((h2 _ (hu _ hy) e _).trans_lt ?_)
    have := hm e p.2
    rw [lt_div_iff₀ hC] at this
    linarith

end ParField

end SFT.Filler
