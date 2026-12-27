import SFT.Building.MapAssembly

/-!
# The change of the asymptotic constants at finite depth

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and Theorem 2.55.

An element `v` of the space of maps over a building has asymptotic constants and phases `m` at the punctures. For parameters `m'` near `m` there is an element with the parameters `m'` which is the map `v` at all points of depth at most `ℓ`: the difference
`q_m - q_{m'}` of the standard maps is multiplied with a cut-off function which is `1` up to the depth `ℓ` and `0` from the depth `ℓ + 1` on. Its norm, with the weights, tends to `0` for `m' → m` and fixed `ℓ`; no rate in `ℓ` is asked.

* `exists_stdDiff`: the element `χ_ℓ (q_m - q_{m'})` depends sc-smoothly on `(m, m')`.
* **`exists_changePar`**: the change of the parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **The difference of two standard maps, cut off at the depth `ℓ`**, as an element of the space of maps with the weights. -/
theorem exists_stdDiff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (m₀ : NPar B) : ∃ (O : Set (NPar B × NPar B)) (R : NPar B × NPar B → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0),
    IsOpen O ∧ (m₀, m₀) ∈ O ∧ ContinuousOn R O ∧ R (m₀, m₀) = 0 ∧
    ∀ x ∈ O, ∀ y, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y (R x) = (1 - ptsCut 𝔅 hB ℓ y) • (stdMap 𝔅 L x.1 y - stdMap 𝔅 L x.2 y) := by
  classical
  let _ := hB.fintypeFree
  set W := endSystem δ hB with hW
  let Z : ScBanach := ScBanach.const (NPar B × NPar B)
  let x₀ : Z 0 := (m₀, m₀)
  let χ : (NodedSurface.sigma Y).S → ℝ := fun y => 1 - ptsCut 𝔅 hB ℓ y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub (contMDiff_ptsCut 𝔅 hB hℓ)
  let Φ : (NPar B × NPar B) × (NodedSurface.sigma Y).S → Tgt N := fun q => χ q.2 • (stdMap 𝔅 L q.1.1 q.2 - stdMap 𝔅 L q.1.2 q.2)
  have hpt : ∀ y ∈ W.pts, χ y = 0 := fun y hy => by
    simp only [χ, ptsCut_deep 𝔅 hB hℓ (mem_of_mem_nhds (deep_mem_nhds 𝔅 hB (s₀ := ℓ + 1) hy)), sub_self]
  have hop : IsOpen {y : (NodedSurface.sigma Y).S | y ∉ W.pts} := W.finite_pts.isClosed.isOpen_compl
  have hs : ∀ (m : NPar B) (y : (NodedSurface.sigma Y).S), y ∉ W.pts → ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN N) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (m, y) :=
    fun m y hy => contMDiffAt_stdMap hB (q := (m, y)) fun h => hy ((mem_pts_iff hB).2 (Or.inl h))
  have hΦ : ∀ (q : (NPar B × NPar B) × (NodedSurface.sigma Y).S), q.2 ∉ W.pts → ContMDiffAt (𝓘(ℝ, NPar B × NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, Tgt N) ∞ Φ q := fun q hq => by
    have p1 : ContMDiffAt (𝓘(ℝ, NPar B × NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, NPar B) ∞ (fun q : (NPar B × NPar B) × (NodedSurface.sigma Y).S => q.1.1) q :=
      (contDiff_fst.contMDiff (n := ∞)).contMDiffAt.comp q contMDiffAt_fst
    have p2 : ContMDiffAt (𝓘(ℝ, NPar B × NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, NPar B) ∞ (fun q : (NPar B × NPar B) × (NodedSurface.sigma Y).S => q.1.2) q :=
      (contDiff_snd.contMDiff (n := ∞)).contMDiffAt.comp q contMDiffAt_fst
    have s1 := ContMDiffAt.comp q (hs q.1.1 q.2 hq) (p1.prodMk contMDiffAt_snd)
    have s2 := ContMDiffAt.comp q (hs q.1.2 q.2 hq) (p2.prodMk contMDiffAt_snd)
    exact ((hχ.contMDiffAt).comp q contMDiffAt_snd).smul (s1.sub s2)
  have hZ : IsScSmooth (E := Z) (F := ScBanach.const (NPar B × NPar B)) univ (fun x => x) := isScSmooth_id (isScDomain_univ Z)
  let w : ℕ → ℝ := fun m => m
  have w0 : 0 ≤ w 0 := le_of_eq Nat.cast_zero.symm
  have wm : StrictMono w := Nat.strictMono_cast
  have cut : ∀ y ∉ W.pts, SurfScAt (A := E2) (E := Tgt N) w w0 wm (fun x : Z 0 => fun y => Φ (x, y)) x₀ y := fun y hy =>
    surfScAt_const (X := Z) isOpen_univ (mem_univ x₀) (θ := fun x => x) hZ (Φ := Φ) (by
      filter_upwards [(continuous_snd.tendsto ((m₀, m₀), y)).eventually (hop.mem_nhds hy)] with q hq using hΦ q hq)
  obtain ⟨O, hO, hx, -, R, hR, hv⟩ := W.exists_isScSmooth_of_local (F := Tgt N) (ℓ := 3) (by norm_num) (δ := w) (h0 := w0) (hmono := wm) (Z := Z) (f := fun x y => Φ (x, y)) (x₀ := x₀) isOpen_univ (mem_univ _)
    (fun c φ hφ z hz hp => ScAt.scFormAt (scAt_chart hφ.smooth hφ.smooth_symm hz (cut _ hp))) (fun y hy => eventually_continuousAt_of_surfScAt (cut y hy))
    (fun x _ y hy => by simp only [Φ, hpt y ((mem_pts_iff hB).2 (Or.inl hy)), zero_smul])
    (fun x _ y y' hy => by
      have h1 : y ∈ W.pts := (mem_pts_iff hB).2 (Or.inr ⟨_, hy.1, Sym2.mem_mk_left _ _⟩)
      have h2 : y' ∈ W.pts := (mem_pts_iff hB).2 (Or.inr ⟨_, hy.1, Sym2.mem_mk_right _ _⟩)
      simp only [Φ, hpt y h1, hpt y' h2, zero_smul])
    (fun z hz => by simp only [Φ, hpt z hz, zero_smul]; exact isScSmooth_const_val (isScDomain_open isOpen_univ) (0 : ℝ × RN N))
    (fun z hz => ⟨𝔅.chart z, ℓ + 1, fun _ _ => 0, 𝔅.isDisk hB hz, by linarith, isScCyl_zero (by norm_num) (isScDomain_open isOpen_univ), fun x _ => ⟨⟨continuous_const, fun _ _ => rfl⟩, fun p hp => by
      have h1 : χ ((NodedSurface.sigma Y).polar (𝔅.chart z) p) = 0 := by
        simp only [χ, ptsCut_polar 𝔅 hB hℓ hz (by linarith : (0 : ℝ) ≤ p.1), Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ p.1 - ℓ), sub_self]
      simp only [Φ, hpt z hz, h1, zero_smul, sub_self]⟩⟩)
  refine ⟨O, R, hO, hx, hR.isSc1.isSc0.continuousOn_base, ev_injective fun y => ?_, hv⟩
  rw [hv _ hx y, map_zero]
  simp only [Φ, x₀, sub_self, smul_zero]

/-- **The change of the parameters at finite depth.** Let `v_i` be elements of the space of maps which converge to `v₀`, and `m_i` parameters which converge to the parameters of `v₀`. For every `ℓ` there are elements `v'_i → v₀` with the parameters `m_i` which, for almost all `i`, are the maps
`v_i` off the parts `{s ≥ ℓ}` of the discs at the punctures and nodal points, and at all points at which the two standard maps are equal. -/
theorem exists_changePar {ι : Type*} {l : Filter ι} {v₀ : (ZSp δ hB N) 0} {v : ι → (ZSp δ hB N) 0} (hv : Tendsto v l (𝓝 v₀)) {m : ι → NPar B} (hm : Tendsto m l (𝓝 (ZSp.par v₀))) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ v' : ι → (ZSp δ hB N) 0, Tendsto v' l (𝓝 v₀) ∧ (∀ i, ZSp.par (v' i) = m i) ∧
      ∀ᶠ i in l, ∀ y, (y ∉ deep 𝔅 hB ℓ ∨ stdMap 𝔅 L (ZSp.par (v i)) y = stdMap 𝔅 L (m i) y) → mapOf δ 𝔅 L hB (v' i) y = mapOf δ 𝔅 L hB (v i) y := by
  let _ := hB.fintypeFree
  obtain ⟨O, R, hO, hx, hR, hR0, hRv⟩ := exists_stdDiff 𝔅 L hB hℓ (ZSp.par v₀)
  have h1 : Tendsto (fun i => (ZSp.par (v i), m i)) l (𝓝 (ZSp.par v₀, ZSp.par v₀)) := ((continuous_fst.tendsto v₀).comp hv).prodMk_nhds hm
  have h2 : Tendsto (fun i => R (ZSp.par (v i), m i)) l (𝓝 0) := by
    have := (hR.continuousAt (hO.mem_nhds hx)).tendsto.comp h1
    rwa [hR0] at this
  refine ⟨fun i => ZSp.mk (m i) (ZSp.rest (v i) + R (ZSp.par (v i), m i)), ?_, fun i => ZSp.par_mk _ _, ?_⟩
  · have h3 := hm.prodMk_nhds (((continuous_snd.tendsto v₀).comp hv).add h2)
    rw [add_zero] at h3
    exact h3
  · filter_upwards [h1.eventually (hO.mem_nhds hx)] with i hi y hy
    rw [mapOf_eq, mapOf_eq, ZSp.par_mk, ZSp.rest_mk, map_add, hRv _ hi]
    rcases hy with hy | hy
    · rw [ptsCut_of_notMem 𝔅 hB hy, sub_zero, one_smul]; abel
    · change _ + _ • (stdMap 𝔅 L (ZSp.par (v i)) y - stdMap 𝔅 L (m i) y) + _ = _
      rw [hy, sub_self, smul_zero, add_zero]

end SFT
