import SFT.Building.LimitGlue
import SFT.Building.GluedTarget
import SFT.Building.BuildingFamily
import GWMemoir.General.StructureCharts

/-!
# Convergent data for the gluing of buildings: families, and an example in which a floor breaks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.2 and Lecture 10.1.

The limit theorem `GlueSeq.exists_limit_iso` is stated for data `x_n → x₀` of the kind `GlueSeq`. Such data are given by convergent points of the image of the retraction `P` onto the maps
into `ℝ × Q`, and by convergent parameters of a family of domains.

* **`GlueSeq.of_tgt`**: data from points `x_n = P(x_n) → x₀ = P(x₀)` and structures `k_n → k₀`.
* **`BuildingFamily.glueSeq`**: the structures `j(v_n)` of a family of domains, `v_n → v₀`.
* **`exists_breaking_ellipsoid`**: buildings of height one over the ellipsoid `S³` which converge to a building of height two.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist IsCutoff expProfile)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {ι : Type} {𝒰 : Ultrafilter ι}

section Tgt

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {R : TargetProj L} {hβ : IsCutoff β}

/-- On the image of `P` the map of the glued building has values in `ℝ × Q`. -/
theorem glueMap_mem_of_tgt_eq {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0} (hx : x ∈ tgtDom hβ 𝔅 R hB)
    (h : tgt hβ 𝔅 R hB x = x) : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb := fun ζ hζ => by
  have hd := mem_glueDom_of_tauDom hx.1.1
  obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
  have hp' : p ∉ B.punct := fun h => hζ ((glueBuilding_mem_punct hd hp).2 h)
  exact glueAt_mem_of_tgt_eq hk hx h hp hp'

/-- **Data for the gluing from points of the image of `P`.** -/
theorem GlueSeq.of_tgt {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)} {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S}
    {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0} (hx : Tendsto x 𝒰 (𝓝 x₀)) (h₀ : x₀ ∈ tgtDom hβ 𝔅 R hB)
    (h₀' : tgt hβ 𝔅 R hB x₀ = x₀) (h : ∀ n, x n ∈ tgtDom hβ 𝔅 R hB) (h' : ∀ n, tgt hβ 𝔅 R hB (x n) = x n) (hk : ∀ c, Tendsto (fun n => kk n c) 𝒰 (𝓝 (k₀ c)))
    (hf : ∀ n z hz, ∀ p ∈ (𝔅.free z hz).symm '' ball 0 1, (kk n p.1).J p.2 = (Y p.1).j.J p.2) : GlueSeq β L 𝒰 hk₀ hkk x x₀ where
  tendsto := .of_tendsto hx
  mem₀ := mem_glueDom_of_tauDom h₀.1.1
  mem n := mem_glueDom_of_tauDom (h n).1.1
  charts c := chartsConverge_of_tendsto (hk c)
  free := hf
  val₀ := glueMap_mem_of_tgt_eq hk₀ h₀ h₀'
  val := Eventually.of_forall fun n => glueMap_mem_of_tgt_eq (hkk n) (h n) (h' n)

/-- **Data for the gluing from a family of domains**: `o_n → o₀` are parameters of the family, and `x_n = P(x_n) → x₀ = P(x₀)`. -/
theorem BuildingFamily.glueSeq {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {R : TargetProj L} {o : ι → 𝓕.T.Par} {o₀ : 𝓕.T.Par} (ho : Tendsto o 𝒰 (𝓝 o₀))
    {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0} (hx : Tendsto x 𝒰 (𝓝 x₀)) (h₀ : x₀ ∈ tgtDom hβ 𝓕.𝔅 R hB) (h₀' : tgt hβ 𝓕.𝔅 R hB x₀ = x₀)
    (h : ∀ n, x n ∈ tgtDom hβ 𝓕.𝔅 R hB) (h' : ∀ n, tgt hβ 𝓕.𝔅 R hB (x n) = x n) :
    GlueSeq β L 𝒰 (k₀ := fun c => (𝓕.S.G c).𝔡.j (o₀ c).1.2) (𝓕.agrees_nodal o₀) (fun n => 𝓕.agrees_nodal (o n)) x x₀ := by
  refine .of_tgt hx h₀ h₀' h h' (fun c => ?_) fun n z hz p hp => ?_
  · have h3 : Continuous fun o : 𝓕.T.Par => (o c).1.2 := continuous_snd.comp (continuous_subtype_val.comp (continuous_apply c))
    exact ((𝓕.S.G c).𝔡.smooth _ ((𝓕.T.F c).v_mem (o₀ c))).continuousAt.tendsto.comp ((h3.tendsto o₀).comp ho)
  · exact 𝓕.free_agrees z hz p.1 p.2 (image_mono ball_subset_closedBall hp) _ ((𝓕.T.F p.1).v_mem (o n p.1))

end Tgt

/-! ## An example -/

open Ellipsoid in
/-- **An example in which a floor breaks.** Over the ellipsoid `S³` there are data `x_n → x₀` for the gluing of a building with an interface pair, `r_n > 0` and `r_n → 0`: the glued buildings
of the `x_n` have height one, and the glued building of the limit has height two. All are stable buildings, and the data satisfy the hypotheses of `GlueSeq.exists_limit_iso`. -/
theorem exists_breaking_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y))
      (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x : ℕ → (GSp δ hB N) 0) (x₀ : (GSp δ hB N) 0) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j),
      (∀ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ (atTop : Filter ℕ) → GlueSeq Neck.stdCutoff L 𝒰 (k₀ := fun c => (Y c).j) hk (fun _ => hk) x x₀) ∧ (∀ n m, 0 < (x n).1 m) ∧ x₀.1 = 0 ∧
      (∀ n, (glueBuilding Neck.stdCutoff 𝔅 L hk (x n)).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding Neck.stdCutoff 𝔅 L hk (x n)).top = 0) ∧
      (glueBuilding Neck.stdCutoff 𝔅 L hk x₀).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding Neck.stdCutoff 𝔅 L hk x₀).top = 1 := by
  obtain ⟨δ, I, hI, Y, B, hB, -, -, -, -, -, h1, h2, -⟩ := exists_mapSpace_ellipsoid hb hirr
  obtain ⟨U, hU, h⟩ := exists_isBuilding_glueBuilding_tgt hB
  obtain ⟨𝔅, h𝔅⟩ := exists_buildingDisks hB hU
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB
  obtain ⟨R⟩ := nonempty_targetProj L
  obtain ⟨v₀, hv₀, -⟩ := exists_center 𝔅 L hB
  have hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have hv₀' : v₀ ∈ tgtSet 𝔅 L hB (range L.emb) := fun y hy => ⟨_, (congrArg Prod.snd (hv₀ y hy)).symm⟩
  have hc : Continuous fun s : ℝ => ((fun _ => s, 0, v₀) : (GSp δ hB N) 0) := (continuous_pi fun _ => continuous_id).prodMk continuous_const
  have h3 := h 𝔅 h𝔅 L R Neck.isCutoff_stdCutoff fun y hy => congrArg Prod.snd (hv₀ y hy)
  -- a sequence `s_n → 0`, `s_n > 0`, such that all glued data are buildings
  have hs0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 := hs0.eventually ((hc.tendsto 0).eventually h3)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 h4
  set s : ℕ → ℝ := fun n => 1 / (((n + m₀ : ℕ) : ℝ) + 1) with hs
  have hsp : ∀ n, 0 < s n := fun n => by positivity
  have hsl : Tendsto s atTop (𝓝 0) := hs0.comp (tendsto_add_atTop_nat m₀)
  have h5 := fun n => hm₀ (n + m₀) (Nat.le_add_left _ _) fun _ => (hsp n).le
  obtain ⟨h6, h7⟩ := tgt_center (hβ := Neck.isCutoff_stdCutoff) (𝔅 := 𝔅) (R := R) (hB := hB) hv₀'
  have h8 := h3.self_of_nhds fun _ => le_rfl
  rw [h7] at h8
  set y : ℕ → (GSp δ hB N) 0 := fun n => (fun _ => s n, 0, v₀) with hy
  have hyl : Tendsto y atTop (𝓝 ((0, 0, v₀) : (GSp δ hB N) 0)) := (hc.tendsto 0).comp hsl
  have hxl : Tendsto (fun n => tgt Neck.isCutoff_stdCutoff 𝔅 R hB (y n)) atTop (𝓝 ((0, 0, v₀) : (GSp δ hB N) 0)) := by
    refine tendsto_def.2 fun W hW => ?_
    filter_upwards [hyl.eventually (eventually_tgtDom (hβ := Neck.isCutoff_stdCutoff) (𝔅 := 𝔅) (R := R) (hB := hB) hv₀' hW)] with n hn
    exact (hn fun _ => (hsp n).le).2
  refine ⟨δ, I, hI, Y, B, hB, N, 𝔅, L, fun n => tgt Neck.isCutoff_stdCutoff 𝔅 R hB (y n), (0, 0, v₀), hk, fun 𝒰 h𝒰 => ?_, fun n _ => hsp n, rfl, fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact .of_tgt (hxl.mono_left h𝒰) h6 h7 (fun n => (h5 n).1) (fun n => (h5 n).2.1) (fun c => tendsto_const_nhds) fun _ _ _ _ _ => rfl
  · exact (h5 n).2.2 hk (fun c i y _ => rfl) (fun z _ => Eventually.of_forall fun _ => rfl)
  · refine (floorIndex_last (n := B.top) (r := fun _ => s n)).trans ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ => (hsp n).ne'
  · exact h8.2.2 hk (fun c i y _ => rfl) (fun z _ => Eventually.of_forall fun _ => rfl)
  · exact (floorIndex_const_zero le_rfl).trans h1

end SFT
