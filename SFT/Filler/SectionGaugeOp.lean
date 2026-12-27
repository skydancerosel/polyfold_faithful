import SFT.Filler.SectionCR
import SFT.Filler.SectionGaugeBundle
import SFT.Building.InterfaceTransitionPair

/-!
# The change of the target on all necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.1 and 3.1.11.

On the neck of the pair `j` the target is changed by `Θ_a = 1 + D_a` (`gaugeOp`), `a = a_j(p)` the gluing parameter. It is the identity for `s ≤ R/2 - 1`, so these changes fit together to one change of the space of forms along `ũ₀`.

* `GaugeOps`: for every pair `j` an operator `R_j` which reads a form as an element of the pair space, and the insertion `T_j`; they exist (`nonempty_gaugeOps`).
* `GaugeOps.tgt`: `Θ(p) = 1 + ∑_j T_j D_{a_j(p)} R_j`; `GaugeOps.tgtInv`: `Θ'(p) = 1 - ∑_j T_j D_{a_j(p)} R_j`.
* `isScSmooth_aK`: the gluing parameters `a_j(p)` are sc-smooth, `a = 0` included; at an interface `a_j` depends on `r` and on the asymptotic constants and angles.
* **`GaugeOps.tgtInv_tgt`**, **`GaugeOps.tgt_tgtInv`**: they are inverse to each other on `GaugeDom`; `exists_gaugeDom`: this is a neighbourhood of the centre in `{r ≥ 0}`.
* **`GaugeOps.isSmoothFam_tgt`**, **`GaugeOps.isStrongBundleIso_tgt`**: `(p, η) ↦ (p, Θ(p) η)` is a strong bundle isomorphism, `(r, a) = 0` included.
* `GaugeOps.evM_tgtInv`: the forms are not changed off the middle parts of the necks; **`GaugeOps.readsPair_tgtInv`**: if `η` is read at `j` as `Θ_a x`, then `Θ'(p) η` is read as `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)
open SFT.Orbit (vecE)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- The pairs are finitely many. -/
local instance fintypePairs : Fintype (Pr X.B) := Fintype.ofFinite _

/-! ## 1. Reading and insertion -/

/-- The pair space at the pair `j`. -/
abbrev pairY (X : ChartData δ) (j : Pr X.B) : ScBanach := pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))

/-- **The reading of the forms at the pair `j`**, with a cutoff: an operator which gives the functions `k(s) (±Dκ_j(u₀) η(∂_s))`, `k = 1` for `s ≥ s₁ + 1` and `k = 0` for `s ≤ s₁`. -/
theorem exists_readE (C : SecCoord X 𝒜 h) (j : Pr X.B) {s₁ : ℝ} (hs : 0 ≤ s₁) : ∃ R : ScOperator ((mapBundle 𝒜 h).sp 2 le_rfl) (pairY X j), ∀ (hk : 2 ≤ 2 + 0) η g, IsRep hk (R 0 η) g →
    ∀ b (z : ℝ × ℝ), 0 < z.1 → g (!b) z = cutAt s₁ z.1 • pairSide C j b η z := by
  have hp := fun b => pairPt_mem_pts X (j, b)
  let 𝓔 : PairEnds (endSystem δ X.hB) (wtP X j) :=
    { x := fun b => pairPt (j, !b)
      φ := fun b => X.𝓕.𝔅.chart (pairPt (j, !b))
      mem := fun b => hp _
      disk := fun b => X.𝓕.𝔅.isDisk X.hB (hp _)
      disj := disc_disjoint X.𝓕.𝔅 X.hB (q := (j, false)) (q' := (j, true)) (by simp)
      wt := fun b m => w_pairPt X j _ m }
  let L : Bool → (NodedSurface.sigma X.Y).S → (ℝ × (Fin X.N → ℝ)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E)) := fun _ y => SFT.idProd (C.Λ.Θ j (emC X.L (X.B.u y)))
  have hL : ∀ b, (endSystem δ X.hB).IsCoeff (L b) := fun _ =>
    h.coeff 𝒜 (M := fun w => SFT.idProd (C.Λ.Θ j w)) (contDiff_iff_contDiffAt.2 fun w => contDiffAt_idProd (C.Λ.smooth_Θ j).contDiffAt)
  obtain ⟨R, hR⟩ := exists_formRho (B := mapBundle 𝒜 h) 𝓔 (le_refl 2) (wtP_pos X j).le (wtP_mono X j) (isRamp_cutAt hs) hL
  refine ⟨R, fun hk η g hg b z hz => ?_⟩
  obtain ⟨f, hf, h2⟩ := hR 0 hk η
  rw [hg.eq_on hf (!b) hz, h2 (!b) z hz]
  have e : (!(!b)) = b := Bool.not_not b
  change (sgn (!b) * cutAt s₁ z.1) • SFT.idProd (C.Λ.Θ j (emC X.L (X.B.u (pairPol X j (!(!b)) z)))) (evM 𝒜 h (pairPol X j (!(!b)) z) η ((NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart (pairPt (j, !(!b)))) (pairPol X j (!(!b)) z))) = _
  rw [e, mul_comm, mul_smul]
  rfl

/-- **The operators of the change of the target**: `R_j` reads a form at the pair `j`, `T_j` inserts an element of the pair space. -/
structure GaugeOps (Fc : FibreChange C) where
  R : ∀ j, ScOperator ((mapBundle 𝒜 h).sp 2 le_rfl) (pairY X j)
  T : ∀ j, ScOperator (pairY X j) ((mapBundle 𝒜 h).sp 2 le_rfl)
  R_rep : ∀ j (hk : 2 ≤ 2 + 0) η g, IsRep hk (R j 0 η) g → ∀ b (z : ℝ × ℝ), 0 < z.1 → g (!b) z = cutAt (Fc.s₀ + 2) z.1 • pairSide C j b η z
  T_rep : ∀ j (hk : 2 ≤ 2 + 0) x g, IsRep hk x g → (∀ b z, Fc.s₀ + 2 ≤ z.1 → pairSide C j b (T j 0 x) z = g (!b) z) ∧
    ∀ y ∉ (endSystem δ X.hB).pts, (∀ b z, 0 < z.1 → y = pairPol X j b z → g (!b) z = 0) → evM 𝒜 h y (T j 0 x) = 0

theorem nonempty_gaugeOps (Fc : FibreChange C) : Nonempty (GaugeOps Fc) := by
  have h1 := Fc.one_le
  choose R hR using fun j => exists_readE C j (s₁ := Fc.s₀ + 2) (by linarith)
  choose T hT using fun j => exists_insE C Fc j (wtP_pos X j).le (wtP_mono X j) (w_pairPt X j)
  exact ⟨⟨R, T, hR, hT⟩⟩

/-! ## 2. The gluing parameters -/

/-- **The gluing parameter `a_j(p)` is sc-smooth in all parameters**, `(r, a) = 0` included. -/
theorem isScSmooth_aK {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsScDomain (KSrc X 𝒜 h) U) (hd : ∀ p ∈ U, DomK C p) (j : Pr X.B) :
    IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const ℂ) U (aK C j) := by
  have s0 : IsScSmooth (E := KSrc X 𝒜 h) (F := PSrc X 𝒜 h) U inclK := isScSmooth_inclK.of_subset hU (subset_univ _)
  have s1 : IsScSmooth (E := KSrc X 𝒜 h) (F := Src 𝒜 h) U fun p => (inclK p).1 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) s0 (mapsTo_univ _ _)
  rcases j with z | e
  · have s3 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (Fin X.B.top → ℝ)) U fun p => (inclK p).1.1 := IsScSmooth.comp hU (isScDomain_univ _) isScSmooth_srcR s1 (mapsTo_univ _ _)
    have s5 : IsScSmooth (E := KSrc X 𝒜 h) (F := SecSp 𝒜 h) U fun p => (inclK p).1.2.2 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.2) hU (isScDomain_univ _) isScSmooth_srcS s1 (mapsTo_univ _ _)
    have h1 := isScSmooth_coreIn C.Λ (toRN (finrank ℝ E)) z hU s3 (C.T.smooth_rd_comp hU s5 (.inl z))
    have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const (ℝ × W4)) (WeightedOrbit.sc (kOrb C.Λ (toRN (finrank ℝ E)) z))).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
    obtain ⟨Z⟩ := nonempty_ifaceChart C z
    exact (isScSmooth_contDiffOn_comp (f := vIf C z) hU h2 (Z.nk 0).isOpen_D (Z.nk 0).smooth_a fun p hp => (Z.mem_D (hd p hp)).1).congr hU fun p _ => Z.a_eq p
  · have s4 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (FloorNode X.B → ℂ)) U fun p => (inclK p).1.2.1 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.1) hU (isScDomain_univ _) isScSmooth_srcA s1 (mapsTo_univ _ _)
    exact isScSmooth_contDiff_comp hU s4 (g := fun a : FloorNode X.B → ℂ => a e) (contDiff_apply _ _ _)

/-- **The parameters for which the target is changed**: the necks are defined, and `S ≤ R_j/2 - 3` for all `j` with `a_j ≠ 0`. -/
def GaugeDom (C : SecCoord X 𝒜 h) (S : ℝ) (p : (KSrc X 𝒜 h) 0) : Prop := DomK C p ∧ ∀ j, aK C j p ≠ 0 → S ≤ glLength (aK C j p) / 2 - 3

lemma aK_kcen (j : Pr X.B) : aK C j (kcen X 𝒜 h) = 0 := C.T.glE_zero _ j

/-- **`GaugeDom` is a neighbourhood of the centre** in `{r ≥ 0}`. -/
theorem exists_gaugeDom (C : SecCoord X 𝒜 h) (S : ℝ) : ∃ W : Set ((KSrc X 𝒜 h) 0), IsOpen W ∧ kcen X 𝒜 h ∈ W ∧ ∀ p ∈ W ∩ kquad X 𝒜 h, GaugeDom C S p := by
  obtain ⟨ρ₀, r0, -⟩ := C.T.exists_kv C.M
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev := ht.eventually (C.T.eventually_isSmall X.hβ C.M X.h₀ r0 one_pos)
  obtain ⟨W, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hd : ∀ p ∈ W ∩ kquad X 𝒜 h, DomK C p := fun p hp => ⟨hp.2, (w1 hp.1 hp.2).dom.1.1.1.2⟩
  have hU := (isRelOpen_kquad w2).isScDomain
  have hcq : kcen X 𝒜 h ∈ W ∩ kquad X 𝒜 h := ⟨w3, fun m => le_of_eq (by rfl)⟩
  have h1 : ∀ᶠ p in 𝓝[W ∩ kquad X 𝒜 h] (kcen X 𝒜 h), ∀ j, aK C j p ≠ 0 → S ≤ glLength (aK C j p) / 2 - 3 := by
    refine eventually_all.2 fun j => ?_
    have h2 : Tendsto (aK C j) (𝓝[W ∩ kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝 0) := by
      have := (isScSmooth_aK hU hd j).isSc1.isSc0.continuousOn_base _ hcq
      rwa [ContinuousWithinAt, aK_kcen] at this
    filter_upwards [h2.eventually (eventually_le_glLength (2 * S + 6))] with p hp h0
    linarith [hp h0]
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (w2.mem_nhds w3))] at h1
  obtain ⟨W', v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
  exact ⟨W ∩ W', w2.inter v2, ⟨w3, v3⟩, fun p hp => ⟨hd p ⟨hp.1.1, hp.2⟩, v1 hp.1.2 hp.2⟩⟩

/-! ## 3. The change of the target -/

namespace GaugeOps

variable {Fc : FibreChange C} (G : GaugeOps Fc)

/-- `D_{a_j(p)}` on the pair space of `j`. -/
def dif (p : (KSrc X 𝒜 h) 0) (j : Pr X.B) : ScOperator (pairY X j) (pairY X j) := gaugeDiff (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (aK C j p)

/-- **`Θ(p) = 1 + ∑_j T_j D_{a_j(p)} R_j`** on the forms along `ũ₀`. -/
def tgt (p : (KSrc X 𝒜 h) 0) : ScOperator ((mapBundle 𝒜 h).sp 2 le_rfl) ((mapBundle 𝒜 h).sp 2 le_rfl) := patchFam G.R G.T (dif (C := C) p)

/-- **`Θ'(p) = 1 - ∑_j T_j D_{a_j(p)} R_j`.** -/
def tgtInv (p : (KSrc X 𝒜 h) 0) : ScOperator ((mapBundle 𝒜 h).sp 2 le_rfl) ((mapBundle 𝒜 h).sp 2 le_rfl) := patchInv G.R G.T (dif (C := C) p)

variable {p : (KSrc X 𝒜 h) 0} {S : ℝ}

lemma dif_sq (hp : GaugeDom C S p) (j : Pr X.B) (x : (pairY X j) 0) : dif (C := C) p j 0 (dif (C := C) p j 0 x) = 0 := by
  have h1 := gaugeInvSc_gaugeSc (h0 := (wtP_pos X j).le) (hmono := wtP_mono X j) X.hβ (norm_glE (hp.1.2 j)) x
  rw [gaugeInvSc_eq, gaugeSc_eq, map_add] at h1
  have h2 : x + dif (C := C) p j 0 x - (dif (C := C) p j 0 x + dif (C := C) p j 0 (dif (C := C) p j 0 x)) = x := h1
  rw [add_comm x, add_sub_add_left_eq_sub] at h2
  rwa [sub_eq_self] at h2

/-- The functions of `D_{a_j(p)} x` are zero for `s ≤ S + 2`. -/
lemma dif_values (hp : GaugeDom C S p) (j : Pr X.B) {hk : 2 ≤ 2 + 0} {x : (pairY X j) 0} {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E))} (hg : IsRep hk (dif (C := C) p j 0 x) g) (b : Bool) {z : ℝ × ℝ} (h0 : 0 < z.1) (hz : z.1 ≤ S + 2) : g b z = 0 :=
  gaugeDiff_values X.hβ (norm_glE (hp.1.2 j)) hg b h0 fun ha => by linarith [hp.2 j ha]

/-- What is inserted at the pair `k` is zero on the discs of the other pairs. -/
lemma evM_T_other {j k : Pr X.B} (hjk : j ≠ k) (x : (pairY X k) 0) (b : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.1) : evM 𝒜 h (pairPol X j b z) (G.T k 0 x) = 0 := by
  obtain ⟨g, hg⟩ := exists_isRep_one (le_refl (2 + 0)) x
  refine (G.T_rep k _ x g hg).2 _ ((X.𝓕.𝔅.isDisk X.hB (pairPt_mem_pts X (j, b))).polar_notMem hz) fun b' z' hz' e => ?_
  exact absurd e fun e => Set.disjoint_left.1 (disc_disjoint X.𝓕.𝔅 X.hB (q := (j, b)) (q' := (k, b')) fun e' => hjk (congrArg Prod.fst e'))
    (polar_mem_disc _ hz) (by rw [show (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, b))) z = pairPol X k b' z' from e]; exact polar_mem_disc _ hz'.le)

/-- `R_j T_k D_k = 0` for `j ≠ k`. -/
lemma R_T_other {j k : Pr X.B} (hjk : j ≠ k) (x : (pairY X k) 0) : G.R j 0 (G.T k 0 x) = 0 := by
  have hk : 2 ≤ 2 + 0 := le_rfl
  obtain ⟨g, hg⟩ := exists_isRep_one hk (G.R j 0 (G.T k 0 x))
  obtain ⟨g₀, hg₀⟩ := exists_isRep_one hk (0 : (pairY X j) 0)
  have h1 : ∀ b (z : ℝ × ℝ), 0 < z.1 → g₀ b z = 0 := fun b z hz => by
    have h := hg₀.eq_on (by simpa using hg₀.lin hg₀ 1 : IsRep hk 0 _) b hz
    simpa using h
  refine hg.unique hg₀ fun b z hz => ?_
  have h2 := G.R_rep j hk _ g hg (!b) z hz
  rw [Bool.not_not] at h2
  rw [h1 b z hz, h2, pairSide_eq_zero (G.evM_T_other hjk x _ hz.le), smul_zero]

/-- `R_j T_j D_j = D_j`. -/
lemma R_T_dif (hS : Fc.s₀ + 3 ≤ S) (hp : GaugeDom C S p) (j : Pr X.B) (x : (pairY X j) 0) : G.R j 0 (G.T j 0 (dif (C := C) p j 0 x)) = dif (C := C) p j 0 x := by
  have hk : 2 ≤ 2 + 0 := le_rfl
  have h1 := Fc.one_le
  obtain ⟨g, hg⟩ := exists_isRep_one hk (G.R j 0 (G.T j 0 (dif (C := C) p j 0 x)))
  obtain ⟨g', hg'⟩ := exists_isRep_one hk (dif (C := C) p j 0 x)
  refine hg.unique hg' fun b z hz => ?_
  have h2 := G.R_rep j hk _ g hg (!b) z hz
  rw [Bool.not_not] at h2
  rw [h2]
  rcases le_total z.1 (Fc.s₀ + 3) with h3 | h3
  · rw [dif_values hp j hg' b hz (by linarith)]
    rcases le_total z.1 (Fc.s₀ + 2) with h4 | h4
    · rw [cutAt_zero h4, zero_smul]
    · rw [(G.T_rep j hk _ g' hg').1 (!b) z h4, Bool.not_not, dif_values hp j hg' b hz (by linarith), smul_zero]
  · rw [cutAt_one (by linarith), one_smul, (G.T_rep j hk _ g' hg').1 (!b) z (by linarith), Bool.not_not]

/-- **`Θ'(p) Θ(p) = 1`.** -/
theorem tgtInv_tgt (hS : Fc.s₀ + 3 ≤ S) (hp : GaugeDom C S p) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : G.tgtInv p 0 (G.tgt p 0 η) = η :=
  patchInv_patchFam (G.R_T_dif hS hp) (fun _ _ hjk _ => G.R_T_other hjk _) (dif_sq hp) η

/-- **`Θ(p) Θ'(p) = 1`.** -/
theorem tgt_tgtInv (hS : Fc.s₀ + 3 ≤ S) (hp : GaugeDom C S p) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : G.tgt p 0 (G.tgtInv p 0 η) = η :=
  patchFam_patchInv (G.R_T_dif hS hp) (fun _ _ hjk _ => G.R_T_other hjk _) (dif_sq hp) η

/-- For `a = 0` on all necks the target is not changed. -/
theorem tgt_of_zero (ha : ∀ j, aK C j p = 0) (m : ℕ) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) m) : G.tgt p m η = η ∧ G.tgtInv p m η = η := by
  have h1 : patchSum G.R G.T (dif (C := C) p) m η = 0 := by
    rw [patchSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [dif, ha j, gaugeDiff_zero, map_zero]
  exact ⟨by rw [tgt, patchFam_apply, h1, add_zero], by rw [tgtInv, patchInv_apply, h1, sub_zero]⟩

/-! ## 4. The strong bundle isomorphism -/

variable {Ct U : Set ((KSrc X 𝒜 h) 0)}

theorem isSmoothFam_sum (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (hd : ∀ p ∈ U, DomK C p) : IsSmoothFam U fun p => patchSum G.R G.T (dif (C := C) p) :=
  isSmoothFam_patchSum (W := fun _ => ℂ) (B := fun _ => ball 0 (1 / 4)) (Dw := fun j => gaugeDiff (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ) (a := aK C) hU (fun _ => isOpen_ball)
    (fun _ n => isScFam_gaugeDiff X.hβ n) (isScSmooth_aK hU.isScDomain hd) fun j p hp => mem_ball_zero_iff.2 (norm_glE ((hd p hp).2 j))

/-- **`(p, η) ↦ Θ(p) η` is sc-smooth for both filtrations**, `(r, a) = 0` included. -/
theorem isSmoothFam_tgt (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (hd : ∀ p ∈ U, DomK C p) : IsSmoothFam U G.tgt := (G.isSmoothFam_sum hU hd).one_add hU

theorem isSmoothFam_tgtInv (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (hd : ∀ p ∈ U, DomK C p) : IsSmoothFam U G.tgtInv := ((G.isSmoothFam_sum hU hd).neg hU).one_add hU

/-- **The change of the target is a strong bundle isomorphism** `(p, η) ↦ (p, Θ(p) η)` over every relatively open set of parameters in `GaugeDom`. -/
theorem isStrongBundleIso_tgt (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (hS : Fc.s₀ + 3 ≤ S) (hd : ∀ p ∈ U, GaugeDom C S p) :
    IsStrongBundleIso (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (E' := KSrc X 𝒜 h) (F' := (mapBundle 𝒜 h).sp 2 le_rfl) U U (fun q => (q.1, G.tgt q.1 0 q.2)) fun q => (q.1, G.tgtInv q.1 0 q.2) :=
  isStrongBundleIso_family hU (G.isSmoothFam_tgt hU fun p hp => (hd p hp).1) (G.isSmoothFam_tgtInv hU fun p hp => (hd p hp).1) (fun p hp => G.tgtInv_tgt hS (hd p hp)) fun p hp => G.tgt_tgtInv hS (hd p hp)

/-! ## 5. The values -/

/-- **The forms are not changed off the middle parts of the necks.** -/
theorem evM_tgtInv (hp : DomK C p) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts)
    (hc : ∀ j b (z : ℝ × ℝ), 0 < z.1 → y = pairPol X j b z → aK C j p ≠ 0 → z.1 ≤ glLength (aK C j p) / 2 - 1) : evM 𝒜 h y (G.tgtInv p 0 η) = evM 𝒜 h y η := by
  have hk : 2 ≤ 2 + 0 := le_rfl
  rw [tgtInv, patchInv_apply, patchSum_apply, map_sub, map_sum, Finset.sum_eq_zero fun j _ => ?_, sub_zero]
  obtain ⟨g, hg⟩ := exists_isRep_one hk (dif (C := C) p j 0 (G.R j 0 η))
  exact (G.T_rep j hk _ g hg).2 y hy fun b z hz0 e => gaugeDiff_values X.hβ (norm_glE (hp.2 j)) hg (!b) hz0 (hc j b z hz0 e)

/-- **If `η` is read at the pair `j` as `Θ_a x`, then `Θ'(p) η` is read as `x`.** -/
theorem readsPair_tgtInv (hS : Fc.s₀ + 3 ≤ S) (hp : GaugeDom C S p) {j : Pr X.B} {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {x : (pairY X j) 0}
    (hr : ReadsPair C j S η (gaugeOp (wtP X j) (wtP_mono X j) X.hβ (wtP_pos X j).le (aK C j p) 0 x)) : ReadsPair C j S (G.tgtInv p 0 η) x := by
  classical
  have hk : 2 ≤ 2 + 0 := le_rfl
  have h1 := Fc.one_le
  have hS0 : 0 < S := by linarith
  -- the difference at `j` is `D_a x`
  have h2 : dif (C := C) p j 0 (G.R j 0 η) = dif (C := C) p j 0 x := by
    obtain ⟨g, hg⟩ := exists_isRep_one hk (G.R j 0 η)
    obtain ⟨g', hg'⟩ := exists_isRep_one hk (gaugeOp (wtP X j) (wtP_mono X j) X.hβ (wtP_pos X j).le (aK C j p) 0 x)
    have h3 : dif (C := C) p j 0 (G.R j 0 η) = dif (C := C) p j 0 (gaugeOp (wtP X j) (wtP_mono X j) X.hβ (wtP_pos X j).le (aK C j p) 0 x) :=
      gaugeDiff_congr X.hβ (norm_glE (hp.1.2 j)) hS0.le (hp.2 j) hg hg' fun b z hz => by
        have h4 := G.R_rep j hk _ g hg (!b) z (hS0.trans hz)
        rw [Bool.not_not, cutAt_one (by linarith), one_smul, hr hk g' hg' (!b) z.1 z.2 hz.le, Bool.not_not] at h4
        exact h4
    rw [h3, ← gaugeSc_apply, gaugeSc_eq, map_add]
    exact (congrArg _ (dif_sq hp j x)).trans (add_zero _)
  -- the summand at `j`
  have h5 : ReadsPair C j S (G.T j 0 (-(dif (C := C) p j 0 (G.R j 0 η)))) (-(dif (C := C) p j 0 (G.R j 0 η))) := fun hk g hg b s t hst => (G.T_rep j hk _ g hg).1 b (s, t) (by change Fc.s₀ + 2 ≤ s; linarith)
  have h6 := (hr.add hS0 h5).add_off (η' := ∑ k ∈ Finset.univ.erase j, G.T k 0 (-(dif (C := C) p k 0 (G.R k 0 η)))) fun b z hz => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun k hk' => G.evM_T_other (Finset.ne_of_mem_erase hk').symm _ b (hS0.le.trans hz)
  rw [add_assoc, Finset.add_sum_erase _ (fun k => G.T k 0 (-(dif (C := C) p k 0 (G.R k 0 η)))) (Finset.mem_univ j), h2] at h6
  have e1 : G.tgtInv p 0 η = η + ∑ k, G.T k 0 (-(dif (C := C) p k 0 (G.R k 0 η))) := by
    rw [tgtInv, patchInv_apply, patchSum_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg (η + ·) (Finset.sum_congr rfl fun k _ => (map_neg _ _).symm)
  have e2 : gaugeOp (wtP X j) (wtP_mono X j) X.hβ (wtP_pos X j).le (aK C j p) 0 x + -(dif (C := C) p j 0 x) = x := by
    rw [← gaugeSc_apply, gaugeSc_eq]
    exact add_neg_cancel_right _ _
  rw [e1]
  rwa [e2] at h6

end GaugeOps

end SFT.Filler
