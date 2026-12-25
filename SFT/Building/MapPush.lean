import SFT.Building.GluedMapFamily

/-!
# Composition of the maps of a building with a smooth map of the target

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939),
Proposition 3.9; blueprint for the stable buildings, 8.1.

The elements of the space `Z_σ` are the maps `ũ = (a, u) : S → ℝ × ℝᴺ` with the asymptotic form of a building at the punctures, given by their parameters (constants, phases, angles) and a map in the
weighted space. For a smooth `g : ℝᴺ → ℝᴹ` which maps the loops at the punctures to the corresponding loops, `(a, u) ↦ (a, g ∘ u)` is a map of these spaces.

* **`exists_mapPush`**: it is given by an sc-smooth map which does not change the parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem
open SFT.Orbit (SobModel)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N M : ℕ} {δ : WeightSequence J}
  (𝔅 : BuildingDisks B) (L : BaseLoops B N) (L' : BaseLoops B M) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-! ## 1. A partition at the punctures -/

section Cut

private lemma mem_ball_of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.1) : expPolar p ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])

/-- The cut-off `β(s - σ)` at the end `e`. -/
def pCut (σ : ℝ) (e : PEnd B) (y : (NodedSurface.sigma Y).S) : ℝ := extFn (𝔅.chart e.pt) (farCut σ) (fun _ => 1) y

variable {𝔅}

include hB in
lemma isCut_far {σ : ℝ} (hσ : 0 ≤ σ) (e : PEnd B) : (endSystem δ hB).IsCut e.pt (farCut σ) :=
  isCut_farCut ((mem_pts_iff hB).2 (Or.inl e.pt_mem)) hσ

include hB in
lemma isDisk_pt (e : PEnd B) : (endSystem δ hB).IsDisk (𝔅.chart e.pt) e.pt := 𝔅.isDisk hB ((mem_pts_iff hB).2 (Or.inl e.pt_mem))

include hB in
lemma contMDiff_pCut {σ : ℝ} (hσ : 0 ≤ σ) (e : PEnd B) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (pCut 𝔅 σ e) :=
  (isDisk_pt hB e).contMDiff_extFn (isCut_far hB hσ e)

include hB in
lemma pCut_eq_zero {σ : ℝ} (hσ : 0 ≤ σ) {e : PEnd B} {y : (NodedSurface.sigma Y).S} (hy : y ∉ (𝔅.chart e.pt).symm '' closedBall 0 1) : pCut 𝔅 σ e y = 0 :=
  ((isDisk_pt hB e).eventually_extFn_zero (isCut_far hB hσ e) _ hy).self_of_nhds

include hB in
/-- In the disc of `e` the cut-off is `β(s - σ)`. -/
lemma pCut_polar (σ : ℝ) (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : pCut 𝔅 σ e ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) = β₀ (p.1 - σ) := by
  have h1 := (isDisk_pt (𝔅 := 𝔅) hB e).target (mem_ball_of_nonneg hp)
  rw [pCut, NodedSurface.polar, extFn_mem ((𝔅.chart e.pt).map_target h1), (𝔅.chart e.pt).right_inv h1, mul_one, farCut_expPolar]

include hB in
lemma pCut_pt (σ : ℝ) (e : PEnd B) : pCut 𝔅 σ e e.pt = 1 := by
  rw [pCut, extFn_mem (isDisk_pt (𝔅 := 𝔅) hB e).hol.1, (isDisk_pt (𝔅 := 𝔅) hB e).hol.2.1, farCut_zero, mul_one]

variable [Fintype (FreePunct B)]

variable (𝔅) in
/-- `1 - Σ β(s - σ)`. -/
def oCut (σ : ℝ) (y : (NodedSurface.sigma Y).S) : ℝ := 1 - ∑ e : PEnd B, pCut 𝔅 σ e y

include hB in
lemma contMDiff_oCut {σ : ℝ} (hσ : 0 ≤ σ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (oCut 𝔅 σ) :=
  contMDiff_const.sub (ContMDiff.sum fun e _ => contMDiff_pCut hB hσ e)

include hB in
/-- In the disc of `e` only the term of `e` is present. -/
lemma oCut_of_mem {σ : ℝ} (hσ : 0 ≤ σ) {e : PEnd B} {y : (NodedSurface.sigma Y).S} (hy : y ∈ (𝔅.chart e.pt).symm '' closedBall 0 1) :
    oCut 𝔅 σ y = 1 - pCut 𝔅 σ e y := by
  rw [oCut, Finset.sum_eq_single e (fun e' _ he => pCut_eq_zero hB hσ fun hy' =>
    Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl e'.pt_mem) (Or.inl e.pt_mem) fun h => he (PEnd.pt_injective hB h)) hy' hy) fun h => absurd (Finset.mem_univ _) h]

include hB in
lemma oCut_of_notMem {σ : ℝ} (hσ : 0 ≤ σ) {y : (NodedSurface.sigma Y).S} (hy : ∀ e : PEnd B, y ∉ (𝔅.chart e.pt).symm '' closedBall 0 1) : oCut 𝔅 σ y = 1 := by
  rw [oCut, Finset.sum_eq_zero fun e _ => pCut_eq_zero hB hσ (hy e), sub_zero]

omit [Fintype (FreePunct B)] in
/-- A point is off the discs, or a puncture, or has polar coordinates in one disc. -/
lemma pt_cases (y : (NodedSurface.sigma Y).S) : (∀ e : PEnd B, y ∉ (𝔅.chart e.pt).symm '' closedBall 0 1) ∨
    ∃ e : PEnd B, y = e.pt ∨ ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p := by
  by_cases h : ∀ e : PEnd B, y ∉ (𝔅.chart e.pt).symm '' closedBall 0 1
  · exact Or.inl h
  push Not at h
  obtain ⟨e, w, hw, rfl⟩ := h
  refine Or.inr ⟨e, ?_⟩
  by_cases h0 : w = 0
  · left
    have h1 := chart_hol (𝔅 := 𝔅) e.pt
    rw [h0, ← h1.2.1, (𝔅.chart e.pt).left_inv h1.1]
  · right
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    have h2 := mem_closedBall_zero_iff.1 hw
    rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff] at h2
    exact ⟨p, by nlinarith [Real.pi_pos], rfl⟩

lemma polar_mem_disc' (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p ∈ (𝔅.chart e.pt).symm '' closedBall 0 1 :=
  ⟨_, mem_ball_of_nonneg hp, rfl⟩

include hB in
/-- **`(1 - Σ β(s - σ)) q_n` in the space of maps.** -/
theorem exists_cutStd {σ : ℝ} (hσ : 0 ≤ σ) : ∃ T : NPar B → ((endSystem δ hB).sp (RN N) 3 (Nat.le_succ 2)) 0,
    IsScSmooth (E := ScBanach.const (NPar B)) (F := (endSystem δ hB).sp (RN N) 3 (Nat.le_succ 2)) univ T ∧
      ∀ m y, (endSystem δ hB).ev (RN N) (Nat.le_succ 2) 0 y (T m) = oCut 𝔅 σ y • (stdMap 𝔅 L m y).2 := by
  have h0 : ∀ e : PEnd B, oCut 𝔅 σ e.pt = 0 := fun e => by
    rw [oCut_of_mem hB hσ (𝔅.mem_disc (Or.inl e.pt_mem)), pCut_pt hB σ, sub_self]
  have hsn : ∀ x ∈ (endSystem δ hB).pts, x ∉ B.punct → ∀ m : NPar B, ∀ y ∈ (𝔅.chart x).symm '' closedBall 0 1, stdMap 𝔅 L m y = 0 := fun x hx hxp m y hy =>
    stdMap_of_notMem m fun z hz hyz => Set.disjoint_left.1 (𝔅.disjoint_disc ((mem_pts_iff hB).1 hx) (Or.inl hz) fun h => hxp (h ▸ hz)) hy hyz
  obtain ⟨T, hT, hv⟩ := (endSystem δ hB).exists_family_decay (RN N) (Nat.le_succ 2) isOpen_univ (f := fun m y => oCut 𝔅 σ y • (stdMap 𝔅 L m y).2)
    (fun m _ y hy => by
      have h1 := contMDiffAt_stdMap hB (𝔅 := 𝔅) (L := L) (q := (m, y)) fun h => hy ((mem_pts_iff hB).2 (Or.inl h))
      have h2 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, RN N) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => (stdMap 𝔅 L q.1 q.2).2) (m, y) :=
        ContMDiffAt.comp (g := (ContinuousLinearMap.snd ℝ ℝ (RN N))) (m, y) (ContinuousLinearMap.snd ℝ ℝ (RN N)).contDiff.contMDiff.contMDiffAt h1
      exact (((contMDiff_oCut hB hσ).comp contMDiff_snd).contMDiffAt).smul h2)
    (fun m _ y hy => by
      by_cases hyp : y ∈ B.punct
      · obtain ⟨e, rfl⟩ := PEnd.exists_pt hyp
        rw [h0, zero_smul]
      · rw [hsn y hy hyp m y (𝔅.mem_disc ((mem_pts_iff hB).1 hy)), Prod.snd_zero, smul_zero])
    fun x hx => ⟨𝔅.chart x, 𝔅.isDisk hB hx, 0, contDiffOn_const, fun _ _ _ _ => rfl, fun _ _ _ => rfl, max 0 (σ + 1), fun m _ q hq => by
      have hq0 : 0 ≤ q.1 := (le_max_left _ _).trans hq
      by_cases hyp : x ∈ B.punct
      · obtain ⟨e, rfl⟩ := PEnd.exists_pt hyp
        rw [oCut_of_mem hB hσ (polar_mem_disc' e hq0), pCut_polar hB σ e hq0,
          Real.smoothTransition.one_of_one_le (by linarith [(le_max_right 0 (σ + 1)).trans hq]), sub_self, zero_smul]; rfl
      · rw [hsn x hx hyp m ((NodedSurface.sigma Y).polar (𝔅.chart x) q) ⟨_, mem_ball_of_nonneg hq0, rfl⟩, Prod.snd_zero, smul_zero]; rfl⟩
  exact ⟨T, hT, fun m y => hv m (mem_univ _) y⟩

end Cut

/-! ## 2. Composition with a smooth map -/

section Push

lemma stdMap_fst (m : NPar B) (y : (NodedSurface.sigma Y).S) [Finite (PEnd B)] : (stdMap 𝔅 L' m y).1 = (stdMap 𝔅 L m y).1 := by
  let _ := Fintype.ofFinite (PEnd B)
  rw [stdMap, stdMap, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Prod.fst_sum, Prod.fst_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [endPart, endPart, endTerm, endTerm]
  split_ifs <;> rfl

/-- **Composition with a smooth map of the target**, Notes II, Proposition 3.9, for all ends at once: let `g : ℝᴺ → ℝᴹ` be smooth and map the base loops of `L` to the
base loops of `L'`. Then `ũ = (a, u) ↦ (a, g ∘ u)` is an sc-smooth map of the spaces of maps. It does not change the parameters `(c, c', m, ϑ)`. -/
theorem exists_mapPush {g : RN N → RN M} (hg : ContDiff ℝ ∞ g) (hL : ∀ z ∈ B.punct, ∀ t, g (L.emb (L.γ z t)) = L'.emb (L'.γ z t)) :
    ∃ G : (ZSp δ hB N) 0 → (ZSp δ hB M) 0, IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB M) univ G ∧ (∀ v, ZSp.par (G v) = ZSp.par v) ∧
      ∀ v, ∀ y ∉ B.punct, mapOf δ 𝔅 L' hB (G v) y = ((mapOf δ 𝔅 L hB v y).1, g (mapOf δ 𝔅 L hB v y).2) := by
  let _ := hB.fintypeFree
  set W := endSystem δ hB with hW
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  have hu := isScDomain_univ (ZSp δ hB N)
  have hpar : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth hu
  -- the map off the discs `{s ≥ 1}`
  obtain ⟨S, hS, hSv⟩ := exists_cutStd (𝔅 := 𝔅) L hB zero_le_one
  let c : (ZSp δ hB N) 0 → (W.sp (RN N) 3 h2) 0 := fun v => restQ hB 0 (ZSp.rest v) + S (ZSp.par v)
  have hc : IsScSmooth (E := ZSp δ hB N) (F := W.sp (RN N) 3 h2) univ c :=
    (isScSmooth_restQ hB).add hu (IsScSmooth.comp hu (isScDomain_univ _) hS hpar (mapsTo_univ _ _))
  have hcv : ∀ v y, oCut 𝔅 1 y = 1 → W.ev (RN N) h2 0 y (c v) = (mapOf δ 𝔅 L hB v y).2 := fun v y hy => by
    rw [map_add, hSv, hy, one_smul, ev_restQ, mapOf_eq]; rfl
  -- the cut-off as an element of the space of functions
  obtain ⟨K, hK⟩ := W.exists_constOp (F := ℝ) h2 (V := ℝ) (fun y => oCut 𝔅 0 y • ContinuousLinearMap.id ℝ ℝ)
    (fun v => ((contMDiff_oCut hB le_rfl).smul contMDiff_const))
    (fun x hx => by
      have h1 : ∀ᶠ y in 𝓝 x, ∀ e : PEnd B, pCut 𝔅 0 e y = pCut 𝔅 0 e x := Filter.eventually_all.2 fun e =>
        (isDisk_pt hB e).eventually_extFn_const (isCut_far hB le_rfl e) hx
      filter_upwards [h1] with y hy
      rw [oCut, oCut, Finset.sum_congr rfl fun e _ => hy e])
    (fun x hx => by
      obtain ⟨e, rfl⟩ := PEnd.exists_pt (B := B) hx
      rw [oCut_of_mem hB le_rfl (𝔅.mem_disc (Or.inl e.pt_mem)), pCut_pt hB, sub_self, zero_smul])
    fun x y hxy => by
      have key : ∀ z ∈ s(x, y), oCut 𝔅 0 z = 1 := fun z hz => oCut_of_notMem hB le_rfl fun e he => by
        have h3 : z ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, W.sub hxy, hz⟩
        exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr h3) (Or.inl e.pt_mem) fun h => W.disj _ hxy z hz (h ▸ e.pt_mem)) (𝔅.mem_disc (Or.inr h3)) he
      rw [key x (Sym2.mem_mk_left _ _), key y (Sym2.mem_mk_right _ _)]
  obtain ⟨i₁, hi₁⟩ := W.exists_clmOp h2 (ContinuousLinearMap.inl ℝ ℝ (RN N))
  obtain ⟨i₂, hi₂⟩ := W.exists_clmOp h2 (ContinuousLinearMap.inr ℝ ℝ (RN N))
  obtain ⟨N₁, hN₁, hNv⟩ := W.exists_superpose h2 (P := NPar B) (F := ℝ × RN N) (Φ := fun q : NPar B × ℝ × RN N => q.2.1 • g q.2.2)
    ((contDiff_fst.comp contDiff_snd).smul (hg.comp (contDiff_snd.comp contDiff_snd))) fun _ p => zero_smul _ _
  let A : (ZSp δ hB N) 0 → (W.sp (RN M) 3 h2) 0 := fun v => N₁ (ZSp.par v, i₁ 0 (K 0 1) + i₂ 0 (c v))
  have hA : IsScSmooth (E := ZSp δ hB N) (F := W.sp (RN M) 3 h2) univ A := by
    refine IsScSmooth.comp hu (isScDomain_univ _) hN₁ (hpar.scPair hu (IsScSmooth.add hu ?_
      (IsScSmooth.comp hu (isScDomain_univ _) (i₂.isScSmooth (isScDomain_univ _)) hc (mapsTo_univ _ _)))) (mapsTo_univ _ _)
    have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const ℝ) univ fun _ => (1 : ℝ) := isScSmooth_smooth_comp hpar (g := fun _ => (1 : ℝ)) contDiff_const
    exact IsScSmooth.comp hu (isScDomain_univ _) (i₁.isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hu (isScDomain_univ _) (K.isScSmooth (isScDomain_univ _)) h1
      (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hAv : ∀ v y, W.ev (RN M) h2 0 y (A v) = oCut 𝔅 0 y • g (W.ev (RN N) h2 0 y (c v)) := fun v y => by
    rw [hNv, map_add, hi₁, hi₂, hK]
    simp
  -- the parts at the ends
  have key : ∀ e : PEnd B, ∃ T : (ZSp δ hB N) 0 → (W.sp (RN M) 3 h2) 0, IsScSmooth (E := ZSp δ hB N) (F := W.sp (RN M) 3 h2) univ T ∧
      ∀ v, ∀ y ∉ B.punct, W.ev (RN M) h2 0 y (T v) = pCut 𝔅 0 e y • g (mapOf δ 𝔅 L hB v y).2 - (endPart 𝔅 L' e (ZSp.par v) y).2 := fun e => by
    have hx := (mem_pts_iff hB).2 (Or.inl e.pt_mem)
    set w : ℕ → ℝ := fun m => W.w m e.pt
    have hw0 : 0 ≤ w 0 := W.w_nonneg 0 _
    obtain ⟨h, hh, hhv⟩ := exists_punctRead 𝔅 L hB isSide_pos measurableSet_Ioi hw0 (W.mono e.pt) e fun m => le_rfl
    have hlp := contDiff_punctLoop L hB e
    let Ψ : NPar B × ℝ × (Fin N → ℝ) → RN M := fun q => g (punctLoop L e (q.1, q.2.1) + (crdN N).symm q.2.2) - g (punctLoop L e (q.1, q.2.1))
    have hΨ : ContDiff ℝ ∞ Ψ := by
      have h1 : ContDiff ℝ ∞ fun q : NPar B × ℝ × (Fin N → ℝ) => punctLoop L e (q.1, q.2.1) := hlp.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
      exact (hg.comp (h1.add ((crdN N).symm.contDiff.comp (contDiff_snd.comp contDiff_snd)))).sub (hg.comp h1)
    obtain ⟨C, hC, hCv⟩ := exists_comp_fnC (P := NPar B) (κ := Fin M) (ι := Fin N) halfPos measurableSet_Ioi h2 (δ := w) (h0 := hw0) (hmono := W.mono e.pt) isOpen_univ
      (Ψ := fun j q => crdN M (Ψ q) j) (fun j => ((contDiff_apply ℝ ℝ j).comp ((crdN M).contDiff.comp hΨ)).contDiffOn)
      (fun j p _ t z => by simp only [Ψ, punctLoop_per]) fun j p _ t => by simp only [Ψ, map_zero, add_zero, sub_self, Pi.zero_apply]
    have hk : ∀ m, 2 ≤ (SobModel.restr 3 w hw0 (W.mono e.pt) (Ioi 0) measurableSet_Ioi).k m := fun m => show 2 ≤ 3 + m by omega
    obtain ⟨η, hη, hη'⟩ := exists_extOp (isDisk_pt (𝔅 := 𝔅) hB e) isSide_pos hk (crdN M) h2 (isCut_far hB le_rfl e) (fun m => le_rfl) fun m _ => le_rfl
    refine ⟨fun v => η 0 (C (ZSp.par v, h v)), IsScSmooth.comp hu (isScDomain_univ _) (η.isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hu
      (Neck.isScDomain_famDom isOpen_univ) hC (hpar.scPair hu hh) fun q _ => mem_univ _) (mapsTo_univ _ _), fun v y hy => ?_⟩
    by_cases hyd : y ∈ (𝔅.chart e.pt).symm '' closedBall 0 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p := by
        rcases pt_cases (𝔅 := 𝔅) y with h5 | ⟨e', h5 | ⟨p, hp, h5⟩⟩
        · exact absurd hyd (h5 e)
        · exact absurd (h5 ▸ e'.pt_mem) hy
        · obtain rfl : e' = e := by
            by_contra hne
            exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl e'.pt_mem) (Or.inl e.pt_mem) fun h => hne (PEnd.pt_injective hB h)) (h5 ▸ polar_mem_disc' e' hp) hyd
          exact ⟨p, hp, h5⟩
      rw [← stdMap_of_mem hB (ZSp.par v) (polar_mem_disc' e hp), stdMap_polar hB (ZSp.par v) e hp, Prod.smul_snd, pCut_polar hB 0 e hp, sub_zero, ← smul_sub]
      refine (crdN M).injective (funext fun j => (hη 0 _ p hp j).trans ?_)
      rw [farCut_expPolar, sub_zero, map_smul, Pi.smul_apply, smul_eq_mul]
      refine congrArg _ ((hCv (ZSp.par v) (mem_univ _) (h v) j ⟨1 * p.1, (isSide_pos.mem _).2 hp⟩ (1 * p.2)).trans ?_)
      have h3 := hhv v ⟨1 * p.1, (isSide_pos.mem _).2 hp⟩ p.2
      rw [show (1 * ((⟨1 * p.1, (isSide_pos.mem _).2 hp⟩ : Ici (0 : ℝ)) : ℝ), 1 * p.2) = p from Prod.ext (by simp) (one_mul _)] at h3
      have h4 : (stdVal e.sgn (perOf B e.pt) (covOf B e.pt) (L'.emb ∘ L'.γ e.pt) (e.cst (ZSp.par v)) (e.phase (ZSp.par v)) p).2 = g (punctLoop L e (ZSp.par v, 1 * p.2)) := by
        rw [one_mul]; exact (hL _ e.pt_mem _).symm
      rw [h3, h4]
      simp only [Ψ, one_mul]
    · rw [pCut_eq_zero hB le_rfl hyd, zero_smul, endPart_eq_zero hyd, Prod.snd_zero, sub_zero]
      refine hη' 0 _ y fun hys => ?_
      by_contra h5
      push Not at h5
      exact hyd ⟨_, mem_closedBall_zero_iff.2 h5.1.le, (𝔅.chart e.pt).left_inv hys⟩
  choose T hT hTv using key
  obtain ⟨j₁, hj₁⟩ := W.exists_clmOp (F := Tgt N) (G := Tgt M) h2 ((ContinuousLinearMap.inl ℝ ℝ (RN M)).comp (ContinuousLinearMap.fst ℝ ℝ (RN N)))
  obtain ⟨j₂, hj₂⟩ := W.exists_clmOp (F := RN M) (G := Tgt M) h2 (ContinuousLinearMap.inr ℝ ℝ (RN M))
  let R : (ZSp δ hB N) 0 → (W.sp (Tgt M) 3 h2) 0 := fun v => j₁ 0 (ZSp.rest v) + j₂ 0 (A v + ∑ e : PEnd B, T e v)
  have hR : IsScSmooth (E := ZSp δ hB N) (F := W.sp (Tgt M) 3 h2) univ R :=
    (IsScSmooth.comp hu (isScDomain_univ _) (j₁.isScSmooth (isScDomain_univ _)) (isScSmooth_rest hB) (mapsTo_univ _ _)).add hu
      (IsScSmooth.comp hu (isScDomain_univ _) (j₂.isScSmooth (isScDomain_univ _)) (hA.add hu (IsScSmooth.finsetSum hu Finset.univ fun e _ => hT e)) (mapsTo_univ _ _))
  refine ⟨fun v => ZSp.mk (ZSp.par v) (R v), hpar.scPair hu hR, fun v => rfl, fun v y hy => ?_⟩
  have hfin := finite_pEnd hB
  have e1 : W.ev (Tgt M) h2 0 y (R v) = ((W.ev (Tgt N) h2 0 y (ZSp.rest v)).1, 0) +
      (0, W.ev (RN M) h2 0 y (A v) + ∑ e : PEnd B, W.ev (RN M) h2 0 y (T e v) ) := by
    rw [map_add, hj₁, hj₂, map_add, map_sum]; rfl
  rw [mapOf_eq, ZSp.rest_mk, ZSp.par_mk]
  refine (congrArg (· + stdMap 𝔅 L' (ZSp.par v) y) e1).trans (Prod.ext ?_ ?_)
  · rw [mapOf_eq]
    simp only [Prod.fst_add, add_zero, stdMap_fst 𝔅 L L']
    rfl
  · have h3 : W.ev (RN M) h2 0 y (A v) = oCut 𝔅 0 y • g (mapOf δ 𝔅 L hB v y).2 := by
      rw [hAv]
      by_cases h4 : oCut 𝔅 1 y = 1
      · rw [hcv v y h4]
      · suffices h5 : oCut 𝔅 0 y = 0 by rw [h5, zero_smul, zero_smul]
        rcases pt_cases (𝔅 := 𝔅) y with h5 | ⟨e, rfl | ⟨p, hp, rfl⟩⟩
        · exact absurd (oCut_of_notMem hB zero_le_one h5) h4
        · exact absurd e.pt_mem hy
        · rw [oCut_of_mem hB zero_le_one (polar_mem_disc' e hp), pCut_polar hB 1 e hp] at h4
          rw [oCut_of_mem hB le_rfl (polar_mem_disc' e hp), pCut_polar hB 0 e hp]
          have h6 : 1 < p.1 := by
            by_contra h6
            exact h4 (by rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero])
          rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    have h5 : ∑ e : PEnd B, pCut 𝔅 0 e y = 1 - oCut 𝔅 0 y := by rw [oCut, sub_sub_cancel]
    have h6 : (stdMap 𝔅 L' (ZSp.par v) y).2 = ∑ e : PEnd B, (endPart 𝔅 L' e (ZSp.par v) y).2 := by rw [stdMap, finsum_eq_sum_of_fintype, Prod.snd_sum]
    simp only [Prod.snd_add, zero_add]
    rw [h3, h6, Finset.sum_congr rfl fun e _ => hTv e v y hy, Finset.sum_sub_distrib, ← Finset.sum_smul, h5, sub_smul, one_smul]
    abel

end Push

end SFT
