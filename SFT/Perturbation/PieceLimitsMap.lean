import SFT.Perturbation.PieceLimitsPar
import SFT.Building.PartGlueMap
import SFT.Perturbation.EndDepth

/-!
# The glued maps with and without the trivial floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, (2.4) to (2.6).

`B` is a building, `C` the building of the kept floors of a range of floors, `ε` the inclusion, and `x`, `x'` are parameters of the two spaces which correspond to each other. At a point `y` of `C` which has depth `≤ ℓ` in the discs at the punctures, for
necks at the interfaces with `ℓ ≤ R/2 - 1`, the weight of the gluing at the interfaces is `1`; at the nodal pairs inside the floors the gluing parameters are the same.

* `glueAt_one`, `glueAt_nodal`, `mem_dom_iff_chart`: the glued map in the discs of the whole surface.
* **`RemovalData.glueAt_eq`**: the glued maps at `y` and `ε(y)` differ by a shift, if the maps `ũ'` and `ũ ∘ ε` are equal at `y` and in the discs of the nodal pairs inside the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure
open Polyfold Polyfold.CylinderSobolev SFT.Orbit
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {hC : C.IsBuilding 3 (δ.δ 0).δ}

/-! ## 1. The glued map in the discs of the whole surface -/

section One

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0}

include hβ in
/-- The weight is `1` at the points of depth `≤ R/2 - 1`. -/
theorem weight_one {a w : ℂ} (h : radius w ≤ radius a / 2 - 1) : weight β a w = 1 := hβ.one_of_le _ (by linarith)

theorem radius_le_iff {w : ℂ} (hw : w ≠ 0) (s : ℝ) : radius w ≤ s ↔ Real.exp (-2 * Real.pi * s) ≤ ‖w‖ := by
  rw [← Real.le_log_iff_exp_le (norm_pos_iff.2 hw), radius, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

include hB in
/-- `S°` in the coordinates of the discs. -/
theorem mem_dom_iff_chart {a : MultiPar Y} {p : (NodedSurface.sigma Y).S} : p ∈ MultiDisks.dom 𝔅.𝒟 a ↔
    ∀ z ∈ (NodedSurface.sigma Y).nodalPts, a.at' z ≠ 0 → ∀ w : ℂ, ‖w‖ ≤ ‖a.at' z‖ → p ≠ (𝔅.chart z).symm w := by
  rw [MultiDisks.mem_dom_iff_pt]
  constructor
  · rintro h ⟨c, z⟩ hz h0 w hw
    have h1 := h c ⟨z, mem_nodalPts_sigma.1 hz⟩ w (by rwa [← MultiPar.at_mk]) (by rwa [← MultiPar.at_mk])
    rwa [← BuildingData.Agree.symm_chart_nodal 𝔅 hB] at h1
  · intro h c z w h0 hw
    have h1 := h ⟨c, z.1⟩ (mem_nodalPts_sigma.2 z.2) (by rwa [MultiPar.at_mk]) w (by rwa [MultiPar.at_mk])
    rwa [BuildingData.Agree.symm_chart_nodal 𝔅 hB] at h1

omit [T2Space Q] in
include hB in
/-- The floor of a disc. -/
theorem floor_end {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {w : ℂ} (hw : ‖w‖ ≤ 1) : B.floor ((𝔅.chart z).symm w) = B.floor z :=
  hB.floor_const.apply_eq_of_isPreconnected (((convex_closedBall (0 : ℂ) 1).isPreconnected).image _ ((𝔅.chart z).continuousOn_symm.mono (𝔅.isHolChart hz).2)) ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩ (𝔅.mem_disc hz)

omit [T2Space Q] in
/-- The discs at the nodal points inside the floors contain no puncture. -/
theorem notMem_punct_end {z : (NodedSurface.sigma Y).S} (hz : z ∈ (NodedSurface.sigma Y).nodalPts) (hzp : z ∉ B.punct) {w : ℂ} (hw : ‖w‖ ≤ 1) : (𝔅.chart z).symm w ∉ B.punct := fun h =>
  disjoint_left.1 (𝔅.disjoint_disc (Or.inr hz) (Or.inl h) fun e => hzp (e ▸ h)) ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩ (𝔅.mem_disc (Or.inl h))

include hβ in
/-- **Where the weights are `1`**, the glued map is the shifted map. -/
theorem glueAt_one {p : (NodedSurface.sigma Y).S} (hd : p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hp : p ∉ B.punct)
    (h : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, (gluePar x).at' z ≠ 0 → ∀ w : ℂ, ‖w‖ < 1 → p = (𝔅.chart z).symm w → weight β ((gluePar x).at' z) w = 1) :
    glueAt β 𝔅 L hk x p = tShift (gluedShift x.1 (flo hB p)) (mapOf δ 𝔅 L hB x.2.2 p) := by
  rw [← shiftedMap_apply 𝔅 L x hp]
  obtain ⟨c, p⟩ := p
  refine (glueMap_proj 𝔅 L hk hβ x hd).trans ?_
  by_cases h1 : ∃ z : nodalPts (Y c), (gluePar x c).at' z ≠ 0 ∧ p ∈ (𝔅.𝒟 c).disk z 1
  · obtain ⟨z, h0, hz⟩ := h1
    have h2 := h ⟨c, z.1⟩ (mem_nodalPts_sigma.2 z.2) (by rwa [MultiPar.at_mk]) ((𝔅.𝒟 c).chart z p) hz.2 (by rw [BuildingData.Agree.symm_chart_nodal 𝔅 hB, pt_chart hz.1])
    have h3 : weight β ((gluePar x c).at' z) ((𝔅.𝒟 c).chart z p) = 1 := by rwa [MultiPar.at_mk] at h2
    rw [preVec_of_mem h0 hz, h3, one_smul, sub_self, zero_smul, add_zero]
  · exact preVec_of_notMem fun z h0 hz => h1 ⟨z, h0, hz⟩

include hβ in
/-- **The glued map in the discs of a nodal pair.** -/
theorem glueAt_nodal {z z' : (NodedSurface.sigma Y).S} (hz : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (h0 : (gluePar x).at' z ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) (hd : (𝔅.chart z).symm w ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) :
    ‖(gluePar x).at' z / w‖ < 1 ∧ w ≠ 0 ∧ glueAt β 𝔅 L hk x ((𝔅.chart z).symm w) = weight β ((gluePar x).at' z) w • shiftedMap 𝔅 L x ((𝔅.chart z).symm w) +
      (1 - weight β ((gluePar x).at' z) w) • shiftedMap 𝔅 L x ((𝔅.chart z').symm ((gluePar x).at' z / w)) := by
  obtain ⟨c, z, rfl, rfl⟩ := mem_nodes_sigma.1 hz
  rw [MultiPar.at_mk] at h0 ⊢
  rw [BuildingData.Agree.symm_chart_nodal 𝔅 hB] at hd ⊢
  have h1 : ‖(gluePar x c).at' z‖ < ‖w‖ := by
    have := (SmallDiskStructure.mem_dom_iff (pt_mem_cdisk hw.le hw.le)).1 hd h0
    rwa [chart_pt hw.le] at this
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  refine ⟨by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hw0)).2 h1, hw0, ?_⟩
  refine (glueMap_proj 𝔅 L hk hβ x hd).trans ?_
  rw [preVec_of_mem h0 (pt_mem_disk hw.le hw), SmallDiskStructure.trans, chart_pt hw.le, BuildingData.Agree.symm_chart_nodal 𝔅 hB]

end One

/-! ## 2. The comparison -/

namespace RemovalData

variable {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {𝔅' : BuildingDisks C} {L' : BaseLoops C N} {κ : IfacePair C → ℤ} {v₀ : (ZSp δ hB N) 0}
  {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ} (X : RemovalData hB hC W l h ε 𝔅 L 𝔅' L' κ v₀ Λ)
include X

/-- **The necks at the punctures are longer than `2ℓ + 2`.** -/
def Long (_X : RemovalData hB hC W l h ε 𝔅 L 𝔅' L' κ v₀ Λ) (x : (GSp δ hB N) 0) (x' : (GSp δ hC N) 0) (ℓ : ℝ) : Prop :=
  (∀ z ∈ B.punct, (gluePar x).at' z ≠ 0 → ℓ ≤ radius ((gluePar x).at' z) / 2 - 1) ∧ ∀ z ∈ C.punct, (gluePar x').at' z ≠ 0 → ℓ ≤ radius ((gluePar x').at' z) / 2 - 1

variable {x : (GSp δ hB N) 0} {x' : (GSp δ hC N) 0} (hx : x ∈ glueDom hB) (hx' : x' ∈ glueDom hC) (ha : ∀ p, x'.2.1 p = x.2.1 (X.resNode p))

include hx hx' ha in
/-- The gluing constants at the nodal pairs inside the floors are the same. -/
theorem at_node {z : (NodedSurface.sigma Y').S} (hz : z ∈ (NodedSurface.sigma Y').nodalPts) (hzp : z ∉ C.punct) : (gluePar x').at' z = (gluePar x).at' (ε z) := by
  obtain ⟨p, hp, hzz⟩ := hz
  obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.1 hzz
  have h1 := notMem_punct_of_node hC hp hzp
  have hn := (X.drop.node z z').1 ⟨hp, h1.2⟩
  have hq : ∀ y ∈ s(z, z'), y ∉ C.punct := fun y hy => by
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact hzp
    · exact h1.1
  rw [gluePar_at_nodes hx' hp, gluePar_at_nodes hx hn.1]
  exact congrArg gluingConst ((glPar_node x' ⟨s(z, z'), hp, hq⟩).trans ((ha _).trans (glPar_node x (X.resNode ⟨s(z, z'), hp, hq⟩)).symm))

/-- A nodal point of `B` whose disc contains `ε(y)` comes from `C`. -/
theorem exists_end {y : (NodedSurface.sigma Y').S} {z : (NodedSurface.sigma Y).S} (hz : z ∈ (NodedSurface.sigma Y).nodalPts) {w : ℂ} (hw : ‖w‖ ≤ 1) (h : ε y = (𝔅.chart z).symm w) :
    ∃ z', z' ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts ∧ ε z' = z ∧ y = (𝔅'.chart z').symm w := by
  have h1 : IsPreconnected ((𝔅.chart z).symm '' closedBall 0 1) := ((convex_closedBall (0 : ℂ) 1).isPreconnected).image _ ((𝔅.chart z).continuousOn_symm.mono (𝔅.isHolChart (Or.inr hz)).2)
  obtain ⟨z', rfl⟩ := h1.subset_isClopen X.drop.emb.isClopen_range ⟨_, ⟨w, mem_closedBall_zero_iff.2 hw, h.symm⟩, y, rfl⟩ (𝔅.mem_disc (Or.inr hz))
  have h2 := X.isRestr.of_mem_ends hB (Or.inr hz)
  exact ⟨z', h2, rfl, X.drop.emb.injective (h.trans (X.disc z' h2 w (mem_closedBall_zero_iff.2 hw)).symm)⟩

variable {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hlong : X.Long x x' ℓ)

omit [T2Space Q] X in
/-- The depth at a point off the parts `{s > ℓ}`. -/
theorem le_norm_of_notMem {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {𝔅 : BuildingDisks B} {ℓ : ℝ} {y z : (NodedSurface.sigma Y).S} (hy : y ∉ discPart 𝔅.chart B.punct ℓ) (hz : z ∈ B.punct) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (h : y = (𝔅.chart z).symm w) : Real.exp (-2 * Real.pi * ℓ) ≤ ‖w‖ := by
  by_contra h1
  have h2 := (𝔅.isHolChart (Or.inl hz)).2 (mem_closedBall_zero_iff.2 hw)
  refine hy ⟨z, hz, h ▸ (𝔅.chart z).map_target h2, ?_⟩
  rw [h, (𝔅.chart z).right_inv h2]
  exact not_le.1 h1

omit [T2Space Q] X in
theorem norm_at_lt_of_long {I : Type} [Finite I] {Y : I → NodalSurface 0} {a : MultiPar Y} {z : (NodedSurface.sigma Y).S} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h0 : a.at' z ≠ 0) (h : ℓ ≤ radius (a.at' z) / 2 - 1) {w : ℂ} (hw : Real.exp (-2 * Real.pi * ℓ) ≤ ‖w‖) : ‖a.at' z‖ < ‖w‖ := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hw)
  by_contra h1
  have h2 := (radius_le_iff h0 (radius w)).2 (by
    have := (radius_le_iff hw0 (radius w)).1 le_rfl
    have h3 : Real.exp (-2 * Real.pi * radius w) = ‖w‖ := ((radius_eq_iff hw0).1 rfl).symm
    rw [h3]; exact not_lt.1 h1)
  have h4 := (radius_le_iff hw0 ℓ).2 hw
  linarith

include hx hx' ha hℓ hlong in
/-- **The sets `S°` correspond** off the parts `{s > ℓ}` at the punctures. -/
theorem mem_dom {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x')) (hyℓ : y ∉ discPart 𝔅'.chart C.punct ℓ) : ε y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
  refine (mem_dom_iff_chart (hB := hB)).2 fun z hz h0 w hw h1 => ?_
  have hw1 : ‖w‖ ≤ 1 := by
    obtain ⟨c, z⟩ := z
    have h2 := (gluePar x c).norm_lt ⟨z, mem_nodalPts_sigma.1 hz⟩
    rw [← MultiPar.at_mk] at h2
    exact hw.trans h2.le
  obtain ⟨z, h2, rfl, h3⟩ := X.exists_end hz hw1 h1
  by_cases hzp : z ∈ C.punct
  · exact absurd (norm_at_lt_of_long hℓ h0 (hlong.1 _ ((X.isRestr.punct z).2 hzp) h0) (le_norm_of_notMem hyℓ hzp hw1 h3)) (not_lt.2 hw)
  · have h4 := h2.resolve_left hzp
    have h5 := X.at_node hx hx' ha h4 hzp
    exact (mem_dom_iff_chart (hB := hC)).1 hy z h4 (h5 ▸ h0) w (h5 ▸ hw) h3

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} (hk' : ∀ c, (𝔅'.𝒟 c).AgreesOn (k' c)) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hx hx' ha hℓ hlong hβ in
/-- **The glued maps differ by a shift.** -/
theorem glueAt_eq {y : (NodedSurface.sigma Y').S} (hy : y ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar x')) (hyp : y ∉ C.punct) (hyℓ : y ∉ discPart 𝔅'.chart C.punct ℓ) {d : ℝ}
    (hd : ∀ y₁, C.floor y₁ = C.floor y → gluedShift x'.1 (flo hC y₁) + d = gluedShift x.1 (flo hB (ε y₁)))
    (hm : ∀ y₁ ∉ C.punct, (y₁ = y ∨ ∃ z ∈ (NodedSurface.sigma Y').nodalPts, z ∉ C.punct ∧ y₁ ∈ (𝔅'.chart z).symm '' closedBall 0 1) → mapOf δ 𝔅' L' hC x'.2.2 y₁ = mapOf δ 𝔅 L hB x.2.2 (ε y₁)) :
    glueAt β 𝔅 L hk x (ε y) = tShift d (glueAt β 𝔅' L' hk' x' y) := by
  have hyd := X.mem_dom hx hx' ha hℓ hlong hy hyℓ
  have hpe : ∀ y₁ ∉ C.punct, ε y₁ ∉ B.punct := fun y₁ h1 h2 => h1 ((X.isRestr.punct y₁).1 h2)
  have hsh : ∀ y₁ ∉ C.punct, C.floor y₁ = C.floor y → mapOf δ 𝔅' L' hC x'.2.2 y₁ = mapOf δ 𝔅 L hB x.2.2 (ε y₁) → shiftedMap 𝔅 L x (ε y₁) = tShift d (shiftedMap 𝔅' L' x' y₁) := fun y₁ h1 h2 h3 => by
    rw [shiftedMap_apply 𝔅 L x (hpe y₁ h1), shiftedMap_apply 𝔅' L' x' h1, h3, tShift_tShift, add_comm d, hd y₁ h2]
  by_cases hcase : ∃ z ∈ (NodedSurface.sigma Y').nodalPts, z ∉ C.punct ∧ (gluePar x').at' z ≠ 0 ∧ ∃ w : ℂ, ‖w‖ < 1 ∧ y = (𝔅'.chart z).symm w
  · obtain ⟨z, hz, hzp, h0, w, hw, rfl⟩ := hcase
    have h5 := X.at_node hx hx' ha hz hzp
    have h0' : (gluePar x).at' (ε z) ≠ 0 := h5 ▸ h0
    obtain ⟨p, hp, hzz⟩ := hz
    obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.1 hzz
    have h1 := notMem_punct_of_node hC hp hzp
    have hn := (X.drop.node z z').1 ⟨hp, h1.2⟩
    have hz' : z ∈ (NodedSurface.sigma Y').nodalPts ∧ z' ∈ (NodedSurface.sigma Y').nodalPts := ⟨⟨_, hp, Sym2.mem_mk_left _ _⟩, ⟨_, hp, Sym2.mem_mk_right _ _⟩⟩
    have e1 := X.disc z (Or.inr hz'.1) w (mem_closedBall_zero_iff.2 hw.le)
    obtain ⟨g1, hw0, g2⟩ := glueAt_nodal (L := L') hβ hk' hp h0 hw hy
    rw [e1] at hyd ⊢
    obtain ⟨-, -, g3⟩ := glueAt_nodal (L := L) hβ hk hn.1 h0' hw hyd
    have e2 := X.disc z' (Or.inr hz'.2) _ (mem_closedBall_zero_iff.2 g1.le)
    have hn1 := notMem_punct_end (𝔅 := 𝔅') hz'.1 hzp hw.le
    have hn2 := notMem_punct_end (𝔅 := 𝔅') hz'.2 h1.1 g1.le
    have f1 : ∀ z₁ ∈ (NodedSurface.sigma Y').nodalPts, ∀ w₁ : ℂ, ‖w₁‖ ≤ 1 → C.floor ((𝔅'.chart z₁).symm w₁) = C.floor z₁ := fun z₁ h2 w₁ h3 => floor_end (hB := hC) (Or.inr h2) h3
    rw [g3, g2, tShift_convex (by ring), ← hsh _ hn1 rfl (hm _ hn1 (Or.inl rfl)), ← hsh _ hn2 (by rw [f1 _ hz'.2 _ g1.le, f1 _ hz'.1 _ hw.le, h1.2]) (hm _ hn2 (Or.inr ⟨z', hz'.2, h1.1, mem_image_of_mem _ (mem_closedBall_zero_iff.2 g1.le)⟩)), e1, e2, h5]
  · push Not at hcase
    rw [glueAt_one hβ hk hyd (hpe y hyp) fun z hz h0 w hw h1 => ?_, glueAt_one hβ hk' hy hyp fun z hz h0 w hw h1 => ?_, ← shiftedMap_apply 𝔅 L x (hpe y hyp), ← shiftedMap_apply 𝔅' L' x' hyp]
    · exact hsh y hyp rfl (hm y hyp (Or.inl rfl))
    · by_cases hzp : z ∈ C.punct
      · have h2 := le_norm_of_notMem hyℓ hzp hw.le h1
        have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h2)
        exact weight_one hβ (((radius_le_iff hw0 ℓ).2 h2).trans (hlong.2 z hzp h0))
      · exact absurd h1 (hcase z hz hzp h0 w hw)
    · obtain ⟨z, h2, rfl, h3⟩ := X.exists_end hz hw.le h1
      by_cases hzp : z ∈ C.punct
      · have h4 := le_norm_of_notMem hyℓ hzp hw.le h3
        have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h4)
        exact weight_one hβ (((radius_le_iff hw0 ℓ).2 h4).trans (hlong.1 _ ((X.isRestr.punct z).2 hzp) h0))
      · have h4 := h2.resolve_left hzp
        exact absurd h3 (hcase z h4 hzp (X.at_node hx hx' ha h4 hzp ▸ h0) w hw)

end RemovalData

end SFT
