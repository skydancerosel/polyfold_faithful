import SFT.Building.GluedStability
import SFT.Building.TargetRetraction

/-!
# Regularity of maps with values in `ℝ × Q`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2, Lecture 8.3; blueprint for the stable buildings, 3.5 and 8.1.

* **`isHlocNear_of_proj`**: a map on the glued surface has the class `H^m_loc` at the point `[p]` if its composition with `S° → S_a` has it at `p`.
* `isClassNear_of_endClass`: the class `(k, δ)` at a nodal point, read in one given holomorphic coordinate.
* `BaseLoops.exists_read`: the charts of `Q` as smooth functions on `ℝᴺ`.
* **`IsMapWith.hloc_u`, `IsMapWith.class_u`, `IsMapWith.endRep_u`**: let `f = (a, φ ∘ u)` be a map with the regularity of the elements of `Z_σ` and values in `ℝ × φ(Q)`. Then `(a, u)` is of class
  `H^{3+l}_loc`, of class `(3+l, δ_l)` at the nodes, and asymptotic to the periodic orbits at the punctures, with the constants and phases of `f`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. The class `H^k_loc` under local diffeomorphisms -/

/-- **The class `H^k_loc` at `π(x)`** for a local diffeomorphism `π` with the local inverse `g`. -/
theorem sobInvHloc_of_local {M M' : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M'] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {π : M → M'} {g : M' → M} {x : M} (h1 : g (π x) = x) (hπ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ π y)
    (hg : ∀ᶠ ζ in 𝓝 (π x), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g ζ) (h2 : ∀ᶠ ζ in 𝓝 (π x), π (g ζ) = ζ) {f : M' → F}
    (hf : SobInvHloc k (fun y => f (π y)) x) : SobInvHloc k f (π x) := by
  set e := extChartAt 𝓘(ℝ, E2) x
  set e' := extChartAt 𝓘(ℝ, E2) (π x)
  have hx : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hx' : e'.symm (e' (π x)) = π x := e'.left_inv (mem_extChartAt_source (π x))
  have hc' : Tendsto e'.symm (𝓝 (e' (π x))) (𝓝 (π x)) := by
    have := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) (π x)
    rw [ContinuousAt, hx'] at this
    exact this
  have hgc : Tendsto g (𝓝 (π x)) (𝓝 x) := by
    have := hg.self_of_nhds.continuousAt
    rwa [ContinuousAt, h1] at this
  have hev : ∀ᶠ w in 𝓝 (e' (π x)), w ∈ e'.target ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (e'.symm w) ∧ π (g (e'.symm w)) = e'.symm w ∧ g (e'.symm w) ∈ e.source ∧
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ π (g (e'.symm w)) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) (π x), hc'.eventually hg, hc'.eventually h2,
      (hgc.comp hc').eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x), (hgc.comp hc').eventually hπ] with w a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  have key := SobInvAt.comp (L₁ := sobInv_LE2) (ψ := fun w => e (g (e'.symm w))) (φ := fun w => e' (π (e.symm w))) (w := e' (π x))
    (z := e x) hf (by simp only [hx', h1]) ?_
  · refine SobInvAt.congr key ?_
    filter_upwards [hev] with w ⟨_, _, a3, a4, _⟩
    simp only [comp_apply]
    rw [e.left_inv a4, a3]
  · filter_upwards [hev] with w ⟨a1, a2, a3, a4, a5⟩
    have b1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e'.symm w := (contMDiffOn_extChartAt_symm (π x) w a1).contMDiffAt ((isOpen_extChartAt_target (π x)).mem_nhds a1)
    have b2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e (g (e'.symm w)) := contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
    have b3 : e.symm (e (g (e'.symm w))) = g (e'.symm w) := e.left_inv a4
    refine ⟨contMDiffAt_iff_contDiffAt.1 (b2.comp w (a2.comp w b1)), by simp only [b3, a3]; exact e'.right_inv a1, ?_⟩
    have b4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.symm (e (g (e'.symm w))) :=
      (contMDiffOn_extChartAt_symm x _ (e.map_source a4)).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds (e.map_source a4))
    have b5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e' (π (e.symm (e (g (e'.symm w))))) :=
      contMDiffAt_extChartAt' (by rw [b3, a3, ← extChartAt_source 𝓘(ℝ, E2)]; exact e'.map_target a1)
    have b6 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun w => e' (π (e.symm w))) (e (g (e'.symm w))) :=
      ContMDiffAt.comp (g := e') (f := fun w => π (e.symm w)) _ b5 (ContMDiffAt.comp (g := π) (f := e.symm) _ (by rw [b3]; exact a5) b4)
    exact (contMDiffAt_iff_contDiffAt.1 b6).differentiableAt (by simp)

section Glued

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}
  (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The class `H^k_loc` on the glued surface** is tested on `S`. -/
theorem hloc_of_proj {p : (NodedSurface.sigma Y).S} (hp : p ∈ 𝒟.dom a) {m : ℕ} {f : (𝒟.glued a hk).S → F}
    (hf : SobInvHloc m (fun q => f (𝒟.proj a hk q)) p) : SobInvHloc m f (𝒟.proj a hk p) := by
  obtain ⟨g, h1, h2, h3, h4⟩ := MultiDisks.exists_local_inverse hk hp
  refine sobInvHloc_of_local (π := 𝒟.proj a hk) h1 ?_ ?_ (h4.mono fun _ h => h.2) hf
  · filter_upwards [MultiDisks.isOpen_dom.mem_nhds hp] with q hq using MultiDisks.contMDiffAt_proj hk hq
  · rw [MultiDisks.eventually_nhds_proj hk hp]
    filter_upwards [MultiDisks.isOpen_dom.mem_nhds hp, eventually_eventually_nhds.2 h3] with q hq hq'
    refine (MultiDisks.contMDiffAt_iff_comp_proj hk (n := ⊤) hq).2 (contMDiffAt_id.congr_of_eventuallyEq ?_)
    exact hq'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Type} [TopologicalSpace R] [ChartedSpace E R]

theorem isHlocNear_of_proj {p : (NodedSurface.sigma Y).S} (hp : p ∈ 𝒟.dom a) {m : ℕ} {f : (𝒟.glued a hk).S → R}
    (hc : ∀ᶠ q in 𝓝 p, ContinuousAt (fun q => f (𝒟.proj a hk q)) q)
    (hf : (NodedSurface.sigma Y).IsHlocNear (F := E) m (fun q => f (𝒟.proj a hk q)) p) : (𝒟.glued a hk).IsHlocNear (F := E) m f (𝒟.proj a hk p) := by
  refine NodedSurface.isHlocNear_of_sobInvHloc ((MultiDisks.continuousAt_iff_comp_proj hk hp).2 hc.self_of_nhds) ?_
  exact hloc_of_proj hk hp ((NodedSurface.isHlocNear_iff hc).1 hf)

end Glued

/-! ## 2. The class at the ends -/

section Ends

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {δ : ℝ}

/-- **`F(g) - F(w)` is of class `(k, δ)` at the end** with `g - w`, for smooth `F` and a smooth periodic `w(t)`. -/
theorem end_comp_sub (hk : 2 ≤ k) {g : ℝ × ℝ → V} {w : ℝ → V} (h : P1WiEnd k δ fun p => g p - w p.2) (hw : ContDiff ℝ ∞ w) (hwp : ∀ t, w (t + 1) = w t)
    {F : V → ℝ} (hF : ContDiff ℝ ∞ F) : P1WiEnd k δ fun p => F (g p) - F (w p.2) := by
  have hδ := h.nonneg
  obtain ⟨s₀, h0⟩ := end_comp_loop hk h hw hwp
  obtain ⟨s₂, h2, h3, -⟩ := h
  have hwc : Continuous fun p : ℝ × ℝ => w p.2 := hw.continuous.comp continuous_snd
  refine p1wi_end_of hδ (s₀ := max s₀ s₂) (fun p hp => ?_) (fun s t hs => ?_) fun ℓ => ?_
  · have h4 : ContinuousAt g p := ((h2 p ((le_max_right _ _).trans hp)).add hwc.continuousAt).congr (Eventually.of_forall fun q => sub_add_cancel _ _)
    exact (hF.continuous.continuousAt.comp h4).sub (hF.continuous.continuousAt.comp hwc.continuousAt)
  · have h4 := h3 s t ((le_max_right _ _).trans hs)
    simp only [hwp, sub_left_inj] at h4
    simp only [h4, hwp]
  · have h4 := h0 (fun y => ℓ (F y)) (ℓ.contDiff.comp hF) _ (le_max_left s₀ s₂)
    refine (congrArg (MemH k δ) (funext fun p => ?_)).mp h4.memH
    simp only [add_sub_cancel, map_sub]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R : Type} [TopologicalSpace R] [ChartedSpace E R]
  {X : NodedSurface} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ}

/-- **The class `(k, δ)` at `x`** of a map into a manifold from its reading in a chart of the target. -/
theorem isClassNear_of_endClass (hδ : 0 ≤ δ) (hφ : X.IsHolChart φ x) {u : X.S → R} (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y)
    (h : EndClass k δ (fun p => extChartAt 𝓘(ℝ, E) (u x) (u (X.polar φ p))) (extChartAt 𝓘(ℝ, E) (u x) (u x))) :
    X.IsClassNear (F := E) k δ u x := by
  have hs := hu.self_of_nhds.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (u x)).mem_nhds (mem_extChartAt_source (u x)))
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) y := by
    filter_upwards [hu, hs] with y hy hy'
    exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (u x)) (continuousAt_extChartAt' hy') hy
  obtain ⟨φ', s₀, ⟨hφ', hs₀⟩, -, h2⟩ := (isClassNear_iff_exists hδ hc).2 ⟨φ, hφ, h⟩
  obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_nhds hs
  set s := max (s₀ + 1) s₁
  have hs' : s₀ ≤ s := by linarith [le_max_left (s₀ + 1) s₁]
  refine ⟨φ', s, ⟨hφ', fun p hp => hs₀ p (hs'.trans hp)⟩, fun p hp => (hs₁ p ((le_max_right _ _).trans hp)).2, fun ℓ => ?_⟩
  refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (memH_cut hδ (h2 ℓ) s)
  refine (p1wi_beta_mul (le_max_left _ _) _).trans ?_
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  rfl

end Ends

/-! ## 3. Maps into `Q` whose image under the embedding is given -/

section Emb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

variable [CompactSpace Q] [T2Space Q] (L : BaseLoops B N)

theorem BaseLoops.isProperEmbedding : IsProperEmbedding E L.emb := .of_compactSpace L.smooth L.embedding.injective L.immersion

/-- The chart of `Q` at `q` as a smooth function on `ℝᴺ`. -/
theorem BaseLoops.exists_read (q : Q) : ∃ G : RN N → E, (∀ᶠ w in 𝓝 (L.emb q), ContDiffAt ℝ ∞ G w) ∧ ∀ q', G (L.emb q') = extChartAt 𝓘(ℝ, E) q q' := by
  have : Nonempty Q := ⟨q⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction L.isProperEmbedding
  have hs : ∀ w ∈ O, ContMDiffAt 𝓘(ℝ, RN N) 𝓘(ℝ, E) ∞ π w := fun w hw => (h3 w hw).contMDiffAt (hO.mem_nhds hw)
  refine ⟨fun w => extChartAt 𝓘(ℝ, E) q (π w), ?_, fun q' => by simp only [h2]⟩
  have h4 : ∀ᶠ w in 𝓝 (L.emb q), π w ∈ (extChartAt 𝓘(ℝ, E) q).source :=
    (hs _ (h1 q)).continuousAt.eventually (by rw [h2]; exact extChartAt_source_mem_nhds q)
  filter_upwards [hO.mem_nhds (h1 q), h4] with w hw hw'
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E) q) w (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])) (hs w hw))

variable {L} {𝔅 : BuildingDisks B} {hB : B.IsBuilding 3 (δ.δ 0).δ} {l : ℕ} {m : NPar B} {f : (NodedSurface.sigma Y).S → ℝ × RN N} (hf : IsMapWith 𝔅 L δ l m f)
  {u : (NodedSurface.sigma Y).S → Q} (hu : ∀ y ∉ B.punct, L.emb (u y) = (f y).2)
include hB hf hu

theorem IsMapWith.continuousAt_u {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : ContinuousAt u y := by
  rw [L.embedding.continuousAt_iff]
  refine (continuous_snd.continuousAt.comp (hf.cont y hy)).congr ?_
  filter_upwards [hB.eventually_nhds hy] with z hz using (hu z hz.1).symm

theorem IsMapWith.eventually_continuousAt_u {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : ∀ᶠ z in 𝓝 y, ContinuousAt u z :=
  (hB.eventually_nhds hy).mono fun _ hz => hf.continuousAt_u (hB := hB) hu hz.1

omit [CompactSpace Q] [T2Space Q] hu in
theorem IsMapWith.eventually_continuousAt {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : ∀ᶠ z in 𝓝 y, ContinuousAt f z :=
  (hB.eventually_nhds hy).mono fun _ hz => hf.cont _ hz.1

/-- **The class `H^{3+l}_loc`** of the two components. -/
theorem IsMapWith.hloc_u {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hn : y ∉ (NodedSurface.sigma Y).nodalPts) :
    (NodedSurface.sigma Y).IsHlocNear (F := ℝ) (3 + l) (fun z => (f z).1) y ∧ (NodedSurface.sigma Y).IsHlocNear (F := E) (3 + l) u y := by
  have hc := hf.eventually_continuousAt (hB := hB) hy
  have h1 := (NodedSurface.isHlocNear_iff_model hc).1 (hf.hloc y hy hn)
  refine ⟨(NodedSurface.isHlocNear_iff_model (hc.mono fun z hz => continuous_fst.continuousAt.comp hz)).2 (hloc_clm h1 (ContinuousLinearMap.fst ℝ ℝ (RN N))), ?_⟩
  have h2 : SobInvHloc (3 + l) (fun z => (f z).2) y := hloc_clm h1 (ContinuousLinearMap.snd ℝ ℝ (RN N))
  obtain ⟨G, hG, hG'⟩ := L.exists_read (u y)
  rw [hu y hy] at hG
  obtain ⟨U, hUG, hU, hxU⟩ := _root_.eventually_nhds_iff.1 hG
  have h3 : SobInvHloc (3 + l) (fun z => G (f z).2) y := nodeQH_sobInvAt_comp (Nat.le_add_right 3 l) h2 hU
    (by simpa only [comp_apply, extChartAt_to_inv] using hxU) hUG
  refine NodedSurface.isHlocNear_of_sobInvHloc (hf.continuousAt_u (hB := hB) hu hy) (hloc_congr h3 ?_)
  filter_upwards [hB.eventually_nhds hy] with z hz
  rw [← hu z hz.1, hG']

/-- **The class at the nodes**, in the coordinate of `𝔅`. -/
theorem IsMapWith.class_u {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hn : y ∈ (NodedSurface.sigma Y).nodalPts) :
    EndClass (3 + l) ((δ.δ l).δ none) (fun p => (f ((NodedSurface.sigma Y).polar (𝔅.chart y) p)).1) (f y).1 ∧
    EndClass (3 + l) ((δ.δ l).δ none) (fun p => extChartAt 𝓘(ℝ, E) (u y) (u ((NodedSurface.sigma Y).polar (𝔅.chart y) p))) (extChartAt 𝓘(ℝ, E) (u y) (u y)) := by
  have hc := hf.eventually_continuousAt (hB := hB) hy
  have h1 := (hf.nodal y hy hn).read ((δ.δ l).pos _).le hc (chart_hol (𝔅 := 𝔅) y)
  refine ⟨h1.clm (ContinuousLinearMap.fst ℝ ℝ (RN N)), ?_⟩
  obtain ⟨G, hG, hG'⟩ := L.exists_read (u y)
  rw [hu y hy] at hG
  have h2 := endClass_comp (Nat.le_add_right 3 l) (h1.clm (ContinuousLinearMap.snd ℝ ℝ (RN N))) hG
  obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) y).exists_polar_nhds (hB.eventually_nhds hy)
  have e : G ((ContinuousLinearMap.snd ℝ ℝ (RN N)) (f y)) = extChartAt 𝓘(ℝ, E) (u y) (u y) := by rw [← hG', hu y hy]; rfl
  rw [e] at h2
  refine h2.congr (s₁ := s) fun p hp => ?_
  rw [← hG', hu _ (hs p hp).2.1]; rfl

/-- **The condition at the punctures**, in the coordinate of `𝔅`. -/
theorem IsMapWith.endRep_u (a : PEnd B) {P : orbits H} (hP : B.orbit a.pt = some P) :
    ∃ γ : EmbeddedLoop E Q, γ ∈ P.1.reps ∧ L.γ a.pt = γ.1 ∧ (NodedSurface.sigma Y).EndRep (3 + l) ((δ.δ l).δ (some P)) a.sgn P.1 (fun z => (f z).1) u (𝔅.chart a.pt)
      (a.cst m) (loopRot γ (a.phase m : S¹)) := by
  obtain ⟨P', γ, hP', hγ, h1, h2, h3⟩ := L.exists_rep (z := a.pt) fun h => (hB.orbit_none _).1 h a.pt_mem
  obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
  refine ⟨γ, hγ, h1, ?_⟩
  have h4 := hf.ends a
  rw [h1, h2, h3, hP] at h4
  have h5 := P1WiEnd.clm h4 (ContinuousLinearMap.fst ℝ ℝ (RN N))
  have h6 := P1WiEnd.clm h4 (ContinuousLinearMap.snd ℝ ℝ (RN N))
  simp only [stdVal_loopRot, map_sub] at h5 h6
  refine ⟨h5, fun F hF => ?_⟩
  obtain ⟨F', hF', hF''⟩ := exists_contDiff_extension L.isProperEmbedding hF
  set γ' := loopRot γ (a.phase m : S¹)
  have hw : ContDiff ℝ ∞ fun t : ℝ => L.emb (γ'.1 ((a.sgn * P.1.k * t : ℝ) : S¹)) := by
    have : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, RN N) ∞ fun t : ℝ => L.emb (γ'.1 (t : S¹)) := L.smooth.comp γ'.2.smooth
    exact this.contDiff.comp (contDiff_const.mul contDiff_id)
  have h7 := end_comp_sub (by omega) (g := fun p => (f ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) p)).2) h6 hw (fun t => by
    rw [a.isEndSign.coe_add_one]) hF'
  obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) a.pt).exists_polar_mem ((hB.eventually_punct a.pt).mono fun _ h => h.1)
  refine P1WiEnd.congr h7 (s₁ := s) fun p hp => ?_
  rw [hF'', ← hu _ (hs p hp).2, hF'']

end Emb

end SFT
