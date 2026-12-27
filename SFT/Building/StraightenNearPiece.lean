import SFT.Building.StraightenNear
import SFT.Building.StraightenPieceMap
import SFT.Building.TargetRetraction
import SFT.Building.ConvergesNeckPoints

/-!
# The pieces are near the centre for large depths

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* **`exists_nhds_of_free`**: on a building without interface pairs an element `V` of the space of the maps is near `v₁`, if it is `v₁` off the discs of the free punctures and for `0 ≤ s ≤ 1` on them, and its constants and remainders at the free punctures are near those of `v₁`.
* **`exists_endData_near`**: the data of `exists_endData` at the centre are near those of the given map, for all large `ℓ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength glTwist)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem

/-! ## 1. The space of the maps -/

section Space

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- **Elements near a given one.** -/
theorem exists_nhds_of_free [IsEmpty (IfacePair B)] (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v₁ : (ZSp δ hB N) 0) {U : Set ((ZSp δ hB N) 0)} (hU : U ∈ 𝓝 v₁) :
    ∃ W : ∀ y : FreePunct B, Set (ℝ × ℝ × (frSc N δ B y.1) 0), (∀ y, W y ∈ 𝓝 (((ZSp.par v₁).2 y).1, ((ZSp.par v₁).2 y).2, freeH 𝔅 L hB y v₁)) ∧
      ∀ V : (ZSp δ hB N) 0, (∀ q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (∀ y : FreePunct B, q ∉ 𝔅.disc y.1) → mapOf δ 𝔅 L hB V q = mapOf δ 𝔅 L hB v₁ q) →
        (∀ y : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = mapOf δ 𝔅 L hB v₁ ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)) →
        (∀ y, (((ZSp.par V).2 y).1, ((ZSp.par V).2 y).2, freeH 𝔅 L hB y V) ∈ W y) → V ∈ U := by
  classical
  let _ := hB.fintypeFree
  let Φ : (∀ y : FreePunct B, ℝ × ℝ × (frSc N δ B y.1) 0) → (ZSp δ hB N) 0 := fun x =>
    ZSp.mk (fun i => isEmptyElim i, fun y => ((x y).1, (x y).2.1)) (ZSp.rest v₁ + ∑ y, extFr 𝔅 hB y 0 ((x y).2.2 - freeH 𝔅 L hB y v₁))
  have hΦ : Continuous Φ := by
    refine Continuous.prodMk (f := fun x : ∀ y : FreePunct B, ℝ × ℝ × (frSc N δ B y.1) 0 => (((fun i => isEmptyElim i), fun y => ((x y).1, (x y).2.1)) : NPar B)) ?_ ?_
    · exact continuous_const.prodMk (continuous_pi fun y => (continuous_fst.comp (continuous_apply y)).prodMk (continuous_fst.comp (continuous_snd.comp (continuous_apply y))))
    · exact continuous_const.add (continuous_finsetSum _ fun y _ => (extFr 𝔅 hB y 0).continuous.comp ((continuous_snd.comp (continuous_snd.comp (continuous_apply y))).sub continuous_const))
  -- the value of `Φ` at the data of an element
  have key : ∀ V : (ZSp δ hB N) 0, (∀ q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (∀ y : FreePunct B, q ∉ 𝔅.disc y.1) → mapOf δ 𝔅 L hB V q = mapOf δ 𝔅 L hB v₁ q) →
      (∀ y : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = mapOf δ 𝔅 L hB v₁ ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)) →
      Φ (fun y => (((ZSp.par V).2 y).1, ((ZSp.par V).2 y).2, freeH 𝔅 L hB y V)) = V := fun V h1 h2 => by
    set V' := Φ (fun y => (((ZSp.par V).2 y).1, ((ZSp.par V).2 y).2, freeH 𝔅 L hB y V)) with hV'
    have val : ∀ q, mapOf δ 𝔅 L hB V' q = (endSystem δ hB).ev (Tgt N) (by norm_num) 0 q (ZSp.rest v₁) + ∑ y, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 q (extFr 𝔅 hB y 0 (freeH 𝔅 L hB y V - freeH 𝔅 L hB y v₁)) + stdMap 𝔅 L (ZSp.par V) q := fun q => by
      rw [mapOf_eq, ← map_sum, ← map_add]
      congr 2
      exact Prod.ext (funext fun i => isEmptyElim i) rfl
    have cl : ∀ q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts, mapOf δ 𝔅 L hB V' q = mapOf δ 𝔅 L hB V q := fun q hq => by
      by_cases hd : ∃ y : FreePunct B, q ∈ 𝔅.disc y.1
      · obtain ⟨y, hy⟩ := hd
        obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ q = (NodedSurface.sigma Y).polar (𝔅.chart y.1) p :=
          (𝔅.isDisk hB ((mem_pts_iff hB).2 (Or.inl y.mem_punct))).exists_polar hy fun h => hq (Or.inl (h ▸ y.mem_punct))
        have s1 : stdMap 𝔅 L (ZSp.par V) ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = β₀ p.1 • frStd L y.1 ((ZSp.par V).2 y) p := by
          rw [← frStd_eq]; exact stdMap_polar hB (ZSp.par V) (.inr (.inr y)) hp
        have s2 : stdMap 𝔅 L (ZSp.par v₁) ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = β₀ p.1 • frStd L y.1 ((ZSp.par v₁).2 y) p := by
          rw [← frStd_eq]; exact stdMap_polar hB (ZSp.par v₁) (.inr (.inr y)) hp
        have hv₁ := mapOf_eq (𝔅 := 𝔅) (L := L) hB v₁ ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)
        rw [s2] at hv₁
        rw [val, Finset.sum_eq_single y (fun y' _ hne => (extFr_spec _).2 _ fun h => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl y'.mem_punct) (Or.inl y.mem_punct) fun h => hne (Subtype.ext h)) h hy) (fun h => absurd (Finset.mem_univ _) h),
          (extFr_spec _).1 p hp, s1, eq_sub_of_add_eq hv₁.symm]
        have hs : halfP (freeH 𝔅 L hB y V - freeH 𝔅 L hB y v₁) (upP p) = halfP (freeH 𝔅 L hB y V) (upP p) - halfP (freeH 𝔅 L hB y v₁) (upP p) := by
          rw [eq_sub_iff_add_eq, ← halfP_add, sub_add_cancel]
        have a1 := mapOf_free 𝔅 L hB y V hp
        have a2 := mapOf_free 𝔅 L hB y v₁ hp
        have a3 : β₀ p.1 • (mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) - mapOf δ 𝔅 L hB v₁ ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)) = mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) - mapOf δ 𝔅 L hB v₁ ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) := by
          rcases le_total p.1 1 with h | h
          · rw [h2 y p hp h, sub_self, smul_zero]
          · rw [Real.smoothTransition.one_of_one_le h, one_smul]
        rw [hs, ← sub_add_cancel (mapOf δ 𝔅 L hB V ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)) (mapOf δ 𝔅 L hB v₁ ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)), ← a3, a1, a2]
        module
      · push Not at hd
        have h3 : ∀ m : NPar B, stdMap 𝔅 L m q = 0 := fun m => stdMap_of_notMem m fun z hz h => by
          obtain ⟨y, rfl⟩ : ∃ y : FreePunct B, y.1 = z := by
            obtain ⟨z | z | z, rfl⟩ := PEnd.exists_pt hz
            exacts [isEmptyElim z, isEmptyElim z, ⟨z, rfl⟩]
          exact hd y h
        rw [val, Finset.sum_eq_zero fun y _ => (extFr_spec _).2 _ (hd y), h3, add_zero, add_zero, h1 q hq hd, mapOf_eq hB v₁, h3, add_zero]
    refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) (Prod.ext (funext fun i => isEmptyElim i) rfl) fun q hq => ?_
    by_cases hn : q ∈ (NodedSurface.sigma Y).nodalPts
    · have hne : NeBot (𝓝[≠] q) := by
        have hq1 := (chart_hol (𝔅 := 𝔅) q).1
        have h2 : Tendsto (𝔅.chart q).symm (𝓝[≠] (𝔅.chart q q)) (𝓝[≠] q) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := ((𝔅.chart q).continuousAt_symm ((𝔅.chart q).map_source hq1)).tendsto
            rw [(𝔅.chart q).left_inv hq1] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((𝔅.chart q).open_target.mem_nhds ((𝔅.chart q).map_source hq1))] with z hz hz' h
            exact hz (by rw [← (𝔅.chart q).right_inv hz', h]; rfl)
        exact h2.neBot
      have hF : (B.punct ∪ (NodedSurface.sigma Y).nodalPts).Finite := hB.finite_punct.union (NodedSurface.sigma Y).finite_nodalPts
      have ev : ∀ᶠ q' in 𝓝[≠] q, q' ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := by
        have h3 : ((B.punct ∪ (NodedSurface.sigma Y).nodalPts) \ {q})ᶜ ∈ 𝓝 q := (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with q' a b h
        exact a ⟨h, b⟩
      have ct : ∀ V : (ZSp δ hB N) 0, Tendsto (mapOf δ 𝔅 L hB V) (𝓝[≠] q) (𝓝 (mapOf δ 𝔅 L hB V q)) := fun V =>
        (ContinuousAt.comp (g := fun x : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => mapOf δ 𝔅 L hB x.1 x.2) (f := fun q => (V, q)) (continuousAt_mapOf 𝔅 (L := L) hB hq V) (Continuous.prodMk_right V).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ((ct V').congr' (ev.mono fun q' h => cl q' h)) (ct V)
    · exact cl q fun h => h.elim hq hn
  have h0 := key v₁ (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  have h1 : Φ ⁻¹' U ∈ 𝓝 fun y => (((ZSp.par v₁).2 y).1, ((ZSp.par v₁).2 y).2, freeH 𝔅 L hB y v₁) := hΦ.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU)
  rw [nhds_pi, Filter.mem_pi'] at h1
  obtain ⟨F, W, hW, hs⟩ := h1
  exact ⟨W, hW, fun V a1 a2 a3 => by rw [← key V a1 a2]; exact hs fun y _ => a3 y⟩

end Space

/-! ## 2. The ends at the centre -/

section Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀)
  {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) (Θ : RN N → RN C.N) (Γf Γf' : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)) {v₀ : (ZSp δ hB N) 0}

/-- **The straightened ends at the centre are near the given ends**, for all large `ℓ`. -/
theorem eventually_strVal_near [T2Space Q] [CompactSpace Q] {w : ℕ → ℝ} (w0 : 0 < w 0) (wmono : StrictMono w) (hw2 : ∀ m, w m < 2 * Real.pi) (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : ∀ c, IsOpen (OΛ c))
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.punct) {a b : ℝ} {h : (posSc N w w0.le wmono) 0}
    (hv : ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p) = stdEnd (loopR (L.emb ∘ L.γ y)) (endSgn B y * perOf B y) (endSgn B y * covOf B y) a b p + halfP h (upP p))
    {U : Set (ℝ × ℝ × (posSc N w w0.le wmono) 0)} (hU : U ∈ 𝓝 (a, b, h)) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ x ∈ U, ∀ p : ℝ × ℝ, 0 ≤ p.1 → strVal L β S G Θ Γf Γf' ℓ (τ₀, 𝓕.pZero N hB v₀) y (expPolar p) = stdEnd (loopR (L.emb ∘ L.γ y)) (endSgn B y * perOf B y) (endSgn B y * covOf B y) x.1 x.2.1 p + halfP x.2.2 (upP p) := by
  classical
  obtain ⟨P₁, hP⟩ := hB.exists_orbit hy
  have hsg : endSgn B y = 1 ∨ endSgn B y = -1 := by unfold endSgn; split_ifs <;> simp
  obtain ⟨γ', hγ', hγ⟩ := L.mem _ _ hP
  have hT : perOf B y = P₁.1.T := by simp only [perOf, hP]; rfl
  have hk : covOf B y = P₁.1.k := by simp only [covOf, hP]; rfl
  have hle : IsLoopEmbedding 𝓘(ℝ, RN N) (L.emb ∘ γ'.1) := hγ ▸ L.isLoopEmbedding δ hB hy
  obtain ⟨c, x⟩ := y
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  have hw : (τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))) ∈ OΛ c := by rw [e0]; exact (parO_center_mem (S c)).1
  -- the reading of the centre
  have main : ∀ (pt : ℂ → (Y c).S), (∀ p : ℝ × ℝ, 0 ≤ p.1 → (⟨c, pt (expPolar p)⟩ : (NodedSurface.sigma Y).S) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart ⟨c, x⟩) p) →
      ∀ {Γ Γ' : DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)}, (∀ z, Γ'.G ((τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), Γ.G ((τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), z)) = z) →
      ∀ V : ℂ → ℝ × Q, (∀ ζ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → V ζ = (B.a ⟨c, pt (Γ'.G ((τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ))⟩, B.u ⟨c, pt (Γ'.G ((τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ))⟩)) →
      (∀ᶠ ℓ : ℝ in atTop, ∀ ζ, strVal L β S G Θ Γf Γf' ℓ (τ₀, 𝓕.pZero N hB v₀) ⟨c, x⟩ ζ = L.tgt (orbRhoZ (G P₁) (endSgn B ⟨c, x⟩) ℓ V (Γ.G ((τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ)))) →
      ∀ᶠ ℓ : ℝ in atTop, ∃ x' ∈ U, ∀ p : ℝ × ℝ, 0 ≤ p.1 → strVal L β S G Θ Γf Γf' ℓ (τ₀, 𝓕.pZero N hB v₀) ⟨c, x⟩ (expPolar p) = stdEnd (loopR (L.emb ∘ L.γ ⟨c, x⟩)) (endSgn B ⟨c, x⟩ * perOf B ⟨c, x⟩) (endSgn B ⟨c, x⟩ * covOf B ⟨c, x⟩) x'.1 x'.2.1 p + halfP x'.2.2 (upP p) := by
    intro pt hpt Γ Γ' hΓΓ V hV hstr
    have h1 := eventually_straight_near (G P₁) hsg (e := L.emb) L.smooth hγ' hle hΘs hΘ w0 wmono hw2 (hOΛ c) hw hΓΓ (v := fun ζ => (B.a ⟨c, pt ζ⟩, B.u ⟨c, pt ζ⟩)) (c := a) (m := b) (h := h) (fun p hp => by
      have h2 := hv p hp
      rw [h₀.1 _ (fun h => polar_notMem_special 𝓕.𝔅 (Or.inl hy) hp (Or.inl h)), ← hpt p hp, hT, hk, hγ] at h2
      exact h2) hU
    filter_upwards [h1, hstr, eventually_ge_atTop 0] with ℓ ⟨x', hx', h2⟩ h3 hℓ
    refine ⟨x', hx', fun p hp => ?_⟩
    obtain ⟨q, hq, hqe⟩ := Γ.exists_polar hw (expPolar_ne_zero' p) (by rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
    rw [h3, hT, hk, hγ, ← h2 p hp, ← hqe, orbRhoZ_congr_disc (G P₁) _ hℓ (v' := fun ζ => (B.a ⟨c, pt (Γ'.G ((τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ))⟩, B.u ⟨c, pt (Γ'.G ((τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ))⟩)) (fun p hp => hV _ (expPolar_ne_zero' p) (by rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos])) hq]
    rfl
  by_cases h1 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos
  · refine main (fun ζ => (pieceChart c (𝓕.𝔅.free _ h1)).symm ζ) (fun p hp => (freePt 𝓕 hB h1 hp).2.1) (fun z => (hΓ c x _ hw z).2) (freeVal L β (S c) C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ h1)) (Γf' c x) (τ₀, 𝓕.pZero N hB v₀)) (fun ζ a1 a2 => ?_) (Eventually.of_forall fun ℓ ζ => ?_)
    · rw [(freeVal_center (S c) h1 (Γ' := Γf' c x) hβ h₀ hΘ a1 a2).2, e0]
    · rw [strVal, dif_pos h1, hP]; rfl
  · have hx : x ∈ nodalPts (Y c) := by
      rcases hy with (h2 | ⟨z', h2⟩) | (h2 | ⟨z', h2⟩)
      exacts [absurd (Or.inr h2) h1, mem_nodalPts_sigma.1 h2.mem_nodalPts.1, absurd (Or.inl h2) h1, mem_nodalPts_sigma.1 h2.mem_nodalPts.2]
    have hd : 𝓕.𝔅.𝒟 c = (𝓕.T.F c).𝒟 := 𝓕.discs c
    refine main (fun ζ => (𝓕.T.F c).𝒟.pt ⟨x, hx⟩ ζ) (fun p hp => ?_) (Γ := (D c).Γ ⟨x, hx⟩) (Γ' := (D c).Γ' ⟨x, hx⟩) (fun z => (D c).left ⟨x, hx⟩ _ hw z) (cutVal L β (S c) C Θ (flo hB ⟨c, x⟩) ⟨x, hx⟩ (τ₀, 𝓕.pZero N hB v₀)) (fun ζ a1 a2 => ?_) (Eventually.of_forall fun ℓ ζ => ?_)
    · rw [← hd]; exact (polar_chart 𝓕.𝔅 ⟨x, hx⟩ p hB).symm
    · rw [(cutVal_center (S c) hβ h₀ hΘ ⟨x, hx⟩ a1 a2).2, e0]
      rfl
    · rw [strVal, dif_neg h1, dif_pos hx, hP]; rfl

/-- **The data of the straightened ends**, sc-smooth and at the centre near those of the given map. -/
theorem exists_endData_near [T2Space Q] [CompactSpace Q] {w : ℕ → ℝ} (w0 : 0 < w 0) (wmono : StrictMono w) (hw2 : ∀ m, w m < 2 * Real.pi) (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : ∀ c, IsOpen (OΛ c))
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.punct) {a b : ℝ} {h : (posSc N w w0.le wmono) 0}
    (hv : ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p) = stdEnd (loopR (L.emb ∘ L.γ y)) (endSgn B y * perOf B y) (endSgn B y * covOf B y) a b p + halfP h (upP p))
    {U : Set (ℝ × ℝ × (posSc N w w0.le wmono) 0)} (hU : U ∈ 𝓝 (a, b, h)) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧
      ∃ (k m : Λ × (𝓕.PSp N hB) 0 → ℝ) (h : Λ × (𝓕.PSp N hB) 0 → (posSc N w w0.le wmono) 0), IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O k ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O m ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) O h ∧
        (k (τ₀, 𝓕.pZero N hB v₀), m (τ₀, 𝓕.pZero N hB v₀), h (τ₀, 𝓕.pZero N hB v₀)) ∈ U ∧
        ∀ z ∈ O, ∀ p : ℝ × ℝ, 0 ≤ p.1 → strVal L β S G Θ Γf Γf' ℓ z y (expPolar p) = stdEnd (loopR (L.emb ∘ L.γ y)) (endSgn B y * perOf B y) (endSgn B y * covOf B y) (k z) (m z) p + halfP (h z) (upP p) := by
  obtain ⟨P₁, hP⟩ := hB.exists_orbit hy
  have hsg : endSgn B y = 1 ∨ endSgn B y = -1 := by unfold endSgn; split_ifs <;> simp
  have hT : perOf B y = P₁.1.T := by simp only [perOf, hP]; rfl
  have hk : covOf B y = P₁.1.k := by simp only [covOf, hP]; rfl
  filter_upwards [exists_endData (w0 := w0.le) (wmono := wmono) S G Θ Γf Γf' hw2 hβ h₀ hΘs hΘ hOΛ hΓ hy, eventually_strVal_near S G Θ Γf Γf' w0 wmono hw2 hβ h₀ hΘs hΘ hOΛ hΓ hy hv hU] with ℓ ⟨O, hO, hO₀, k, m, r, hks, hms, hr, key⟩ ⟨x, hx, h2⟩
  obtain ⟨e1, ⟨j, e2⟩, e3⟩ := stdEnd_add_unique P₁.1 hsg (L.isLoopEmbedding δ hB hy) w0 wmono (c := k (τ₀, 𝓕.pZero N hB v₀)) (m := m (τ₀, 𝓕.pZero N hB v₀)) (h := r (τ₀, 𝓕.pZero N hB v₀)) (c' := x.1) (m' := x.2.1) (h' := x.2.2) fun p hp => by
    rw [← hT, ← hk]
    exact (key _ hO₀ p hp).symm.trans (h2 p hp)
  refine ⟨O, hO, hO₀, k, fun z => m z + ((-j : ℤ) : ℝ), r, hks, isScSmooth_contDiff_comp (isScDomain_open (X := 𝓕.TSp Λ N hB) hO) hms (g := fun q : ℝ => q + ((-j : ℤ) : ℝ)) (by fun_prop), hr, ?_, fun z hz p hp => ?_⟩
  · have : (k (τ₀, 𝓕.pZero N hB v₀), m (τ₀, 𝓕.pZero N hB v₀) + ((-j : ℤ) : ℝ), r (τ₀, 𝓕.pZero N hB v₀)) = x := Prod.ext e1 (Prod.ext (by rw [e2]; push_cast; ring) e3)
    rw [this]; exact hx
  · rw [stdEnd_loop_add_int]; exact key z hz p hp

end Ends

end SFT
