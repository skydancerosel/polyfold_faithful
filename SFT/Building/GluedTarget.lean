import SFT.Building.MapRegular
import SFT.Building.MapSpaceExample

/-!
# The glued buildings near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2, Lecture 8.3; *Polyfold and SFT Notes II*
(arXiv 1808.04939), Proposition 3.9 and Theorem 3.28; blueprint for the stable buildings, 3.5 and 8.1.

`P` is the retraction `tgt` of `TargetRetraction.lean`, and `glueBuilding β 𝔅 L hk x` are the glued data of `x = (r, a, ũ)`.

* `Kept`, `exists_kept`: every point of the glued surface has a representative in `S` which lies in the first half of its neck, up to `1`. **`glueAt_kept`**: if `τ(x) = x`, then at these
  points the glued map is `ũ`, shifted by the constant of the floor.
* `qOf`, **`isEndMapOf_qOf`**: the `Q`-component of an element of `Z_σ` with values in `ℝ × Q` is a map with the ends of `B`.
* **`isRegular_glueBuilding`**, **`exists_dirLimit_glue`**, **`glueMaps_glueQ`**: if `P(x) = x`, then the glued data have the regularity of a stable building, their directional limits agree along
  the angles, and the glued map is `u₁ = ℛ ∘ u` on the core and maps the necks near the orbits and the nodal values.
* `eventually_pair`: maps `ũ` near `ũ₀` are uniformly close to `ũ₀`, also at the punctures.
* **`exists_isBuilding_glueBuilding`**: for `x` near the centre `(0, 0, v₀)`, `r ≥ 0` and `P(x) = x`, the glued data are a stable building. The discs have to lie in neighbourhoods which depend
  on `B` only. The structure `k` agrees with `j` on the discs and near the free punctures and induces the same orientation, as the structures `j(v)` of a family of domains do for small `v`.
* **`exists_isBuilding_glueBuilding_tgt`**: the glued data of `P(x)` are a stable building for all `x` near the centre with `r ≥ 0`.
* **`exists_isBuilding_glue_ellipsoid`**: an example of height two in which the interface pair is glued, `0 < r`; the result has height one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The points at which the glued map is one of the two maps -/

section Kept

variable {𝔅 : BuildingDisks B} {hB : B.IsBuilding 3 (δ.δ 0).δ} {x : (GSp δ hB N) 0}

/-- **The points which are kept**: the points of `S` which lie in no disc `{s ≥ R/2 + 1}` of a glued pair. On the image of `τ` the glued map is there `s_i ∗ ũ_i`. -/
def Kept (𝔅 : BuildingDisks B) (x : (GSp δ hB N) 0) : Set (NodedSurface.sigma Y).S :=
  {q | ∀ j, pairGl x j ≠ 0 → ∀ b, q ∉ (𝔅.chart (pairPt (j, b))).symm '' closedBall 0 (Real.exp (-2 * Real.pi * (glLength (pairGl x j) / 2 + 1)))}

theorem isOpen_kept (h1 : ∀ j, pairGl x j ≠ 0 → 0 ≤ glLength (pairGl x j) / 2 + 1) : IsOpen (Kept 𝔅 x) := by
  let _ := hB.fintypeFree
  have : Kept 𝔅 x = ⋂ (j) (_ : pairGl x j ≠ 0) (b), ((𝔅.chart (pairPt (j, b))).symm '' closedBall 0 (Real.exp (-2 * Real.pi * (glLength (pairGl x j) / 2 + 1))))ᶜ := by
    ext q; simp [Kept]
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h0 => isOpen_iInter_of_finite fun b => ?_
  refine IsClosed.isOpen_compl (self := IsCompact.isClosed ((isCompact_closedBall _ _).image_of_continuousOn ((𝔅.chart _).continuousOn_symm.mono ?_)))
  refine (closedBall_subset_closedBall ?_).trans (𝔅.isHolChart (pairPt_mem (j, b))).2
  rw [Real.exp_le_one_iff]
  nlinarith [Real.pi_pos, h1 j h0]

theorem kept_of_offGlued (h1 : ∀ j, pairGl x j ≠ 0 → 0 ≤ glLength (pairGl x j) / 2 + 1) {q : (NodedSurface.sigma Y).S} (h : OffGlued 𝔅 x q) : q ∈ Kept 𝔅 x := fun j h0 b hq =>
  h j h0 b (image_mono (closedBall_subset_closedBall (by rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, h1 j h0])) hq)

theorem kept_polar {j : IfacePair B ⊕ FloorNode B} {b : Bool} {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < glLength (pairGl x j) / 2 + 1)
    (h1 : ∀ j, pairGl x j ≠ 0 → 0 ≤ glLength (pairGl x j) / 2 + 1) : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∈ Kept 𝔅 x := fun j' h0 b' hq => by
  have hq' : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∈ 𝔅.disc (pairPt (j', b')) :=
    image_mono (closedBall_subset_closedBall (by rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, h1 j' h0])) hq
  by_cases hj : (j, b) = (j', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hj
    obtain ⟨w, hw, h2⟩ := hq
    have ht := (𝔅.isHolChart (pairPt_mem (j, b))).2
    have h3 : expPolar p ∈ (𝔅.chart (pairPt (j, b))).target := ht (expPolar_mem_ball hp)
    have h4 : w ∈ (𝔅.chart (pairPt (j, b))).target :=
      ht (closedBall_subset_closedBall (by rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos, h1 j h0]) hw)
    have h5 : w = expPolar p := (𝔅.chart (pairPt (j, b))).symm.injOn h4 h3 h2
    rw [h5, mem_closedBall_zero_iff, norm_expPolar', Real.exp_le_exp] at hw
    nlinarith [Real.pi_pos]
  · exact Set.disjoint_left.1 (disc_disjoint 𝔅 hB hj) (polar_mem_disc _ hp) hq'

theorem kept_cases {q : (NodedSurface.sigma Y).S} (h : q ∈ Kept 𝔅 x) : OffGlued 𝔅 x q ∨
    ∃ j b, ∃ p : ℝ × ℝ, pairGl x j ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 < glLength (pairGl x j) / 2 + 1 ∧ q = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p := by
  by_cases h1 : OffGlued 𝔅 x q
  · exact Or.inl h1
  rw [OffGlued] at h1
  push Not at h1
  obtain ⟨j, h0, b, hd⟩ := h1
  have hh := chart_hol (𝔅 := 𝔅) (pairPt (j, b))
  rcases disc_cases hd with rfl | ⟨p, hp, rfl⟩
  · exact absurd ⟨0, mem_closedBall_self (Real.exp_pos _).le, by rw [← hh.2.1]; exact (𝔅.chart _).left_inv hh.1⟩ (h j h0 b)
  · refine Or.inr ⟨j, b, p, h0, hp, ?_, rfl⟩
    by_contra h2
    refine h j h0 b ⟨expPolar p, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_expPolar', Real.exp_le_exp]
    nlinarith [Real.pi_pos]

theorem kept_subset_dom (hx : x ∈ glueDom hB) (h1 : ∀ j, pairGl x j ≠ 0 → 3 < glLength (pairGl x j) / 2) : Kept 𝔅 x ⊆ MultiDisks.dom 𝔅.𝒟 (gluePar x) := fun q hq => by
  rcases kept_cases hq with h | ⟨j, b, p, h0, hp, hp', rfl⟩
  · exact MultiDisks.core_subset_dom ((offGlued_iff hx).1 h)
  · exact polar_mem_dom hx h0 hp (by linarith [h1 j h0])

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

/-- **Two points of a neck with the same image** in polar coordinates. -/
theorem proj_polar_eq (hx : x ∈ glueDom hB) {j : IfacePair B ⊕ FloorNode B} {b : Bool} {p : ℝ × ℝ} (h0 : pairGl x j ≠ 0) (hp : 0 < p.1) (hp' : p.1 < glLength (pairGl x j)) :
    MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, !b))) (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2)) =
      MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) := by
  have hd := polar_mem_dom (𝔅 := 𝔅) (b := b) hx h0 hp.le hp'
  have hd' := polar_mem_dom (𝔅 := 𝔅) (b := !b) (p := (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2)) hx h0 (by simp only; linarith) (by simp only; linarith)
  refine ((MultiDisks.proj_eq_iff hk hd hd').2 (Or.inr ?_)).symm
  obtain ⟨c, y, h1, h2, ha⟩ := pair_piece hx j b
  rw [h1, h2, polar_chart 𝔅 y p hB, polar_chart 𝔅 (partner y) _ hB]
  have h3 := (MultiDisks.rel_polar_iff (𝒟 := 𝔅.𝒟) (a := gluePar x) y (R := glLength (pairGl x j)) (ϑ := glTwist (pairGl x j)) (s := p.1) (t := p.2)
    (s' := p.1 - glLength (pairGl x j)) (t' := p.2 - glTwist (pairGl x j)) (by rw [ha, gluingConst_eq h0]) hp (by linarith)).2 ⟨by ring, 0, by simp⟩
  have e : (-(p.1 - glLength (pairGl x j), p.2 - glTwist (pairGl x j)) : ℝ × ℝ) = (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2) :=
    Prod.ext (neg_sub _ _) (neg_sub _ _)
  rw [e] at h3
  exact h3

/-- **Every point of the glued surface has a representative which is kept.** -/
theorem exists_kept (hx : x ∈ glueDom hB) (h1 : ∀ j, pairGl x j ≠ 0 → 3 < glLength (pairGl x j) / 2) {q : (NodedSurface.sigma Y).S}
    (hq : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) : ∃ q' ∈ Kept 𝔅 x, MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q' = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q ∧
      (q ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) → q' = q) ∧ (q ∉ B.punct → q' ∉ B.punct) ∧ (q ∉ MultiDisks.core 𝔅.𝒟 (gluePar x) → ∃ (j : IfacePair B ⊕ FloorNode B) (b : Bool), q' ∈ 𝔅.disc (pairPt (j, b))) := by
  have h2 : ∀ j, pairGl x j ≠ 0 → 0 ≤ glLength (pairGl x j) / 2 + 1 := fun j h0 => by linarith [h1 j h0]
  rcases dom_cases (𝔅 := 𝔅) hx hq with h | ⟨j, b, p, h0, hp, hp', rfl⟩
  · exact ⟨q, kept_of_offGlued h2 h, rfl, fun _ => rfl, id, fun h3 => absurd ((offGlued_iff hx).1 h) h3⟩
  have h3 : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∉ MultiDisks.core 𝔅.𝒟 (gluePar x) := fun h =>
    (offGlued_iff hx).2 h j h0 b (polar_mem_disc _ hp)
  by_cases h4 : p.1 ≤ glLength (pairGl x j) / 2
  · exact ⟨_, kept_polar hp (by linarith) h2, rfl, fun h => absurd h h3, id, fun _ => ⟨j, b, polar_mem_disc _ hp⟩⟩
  · have hp2 : 0 ≤ glLength (pairGl x j) - p.1 := by linarith
    exact ⟨_, kept_polar (j := j) (b := !b) (p := (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2)) hp2 (by simp only; linarith) h2,
      proj_polar_eq hk hx h0 (by linarith [h1 j h0]) hp', fun h => absurd h h3, fun _ => polar_pair_notMem (hB := hB) j _ (p := (_, _)) hp2, fun _ => ⟨j, !b, polar_mem_disc _ (p := (_, _)) hp2⟩⟩

end Kept

section Tau

variable {β : ℝ → ℝ} {hβ : IsCutoff β} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {x : (GSp δ hB N) 0}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

theorem three_lt_pair (hx : x ∈ tauDom hβ 𝔅 L hB) (j : IfacePair B ⊕ FloorNode B) (h0 : pairGl x j ≠ 0) : 3 < glLength (pairGl x j) / 2 := by
  rcases j with z | e
  · exact three_lt_iface hx z ((pairGl_iface_ne (mem_glueDom_of_tauDom hx)).1 h0)
  · exact three_lt_node hx e h0

lemma flo_disc {j : IfacePair B ⊕ FloorNode B} {b : Bool} {q : (NodedSurface.sigma Y).S} (hq : q ∈ 𝔅.disc (pairPt (j, b))) : flo hB q = flo hB (pairPt (j, b)) :=
  Fin.ext (hB.floor_const.apply_eq_of_isPreconnected ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
    ((𝔅.chart _).continuousOn_symm.mono (𝔅.isHolChart (pairPt_mem (j, b))).2)) hq (𝔅.mem_disc (pairPt_mem (j, b))))

/-- **On the image of `τ` the glued map is `s_i ∗ ũ_i` at the points which are kept.** -/
theorem glueAt_kept (hx : x ∈ tauDom hβ 𝔅 L hB) (ht : tau hβ 𝔅 L hB x = x) {q : (NodedSurface.sigma Y).S} (hq : q ∈ Kept 𝔅 x) (hq' : q ∉ B.punct) :
    glueAt β 𝔅 L hk x q = tShift (gluedShift x.1 (flo hB q)) (mapOf δ 𝔅 L hB x.2.2 q) := by
  have hx' := mem_glueDom_of_tauDom hx
  have ht' : tauV hβ 𝔅 L hB x = x.2.2 := congrArg (fun y : (GSp δ hB N) 0 => y.2.2) ht
  rcases kept_cases hq with h | ⟨j, b, p, h0, hp, hp', rfl⟩
  · exact glueAt_off hβ hk hx' h hq'
  have h3 := three_lt_pair hx j h0
  have hf := flo_disc (hB := hB) (polar_mem_disc (𝔅.chart (pairPt (j, b))) hp : _ ∈ 𝔅.disc (pairPt (j, b)))
  rw [hf, ← ht']
  rcases j with z | e
  · have hr := (pairGl_iface_ne hx').1 h0
    have hr' : 0 < x.1 (ifaceIdx hB z) := (hx.2 _).lt_of_ne' hr
    have h1 := glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hx' z hr hp (by linarith)
    cases b
    · refine h1.1.trans ?_
      rw [show (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, false))) p = (NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p from rfl, mapOf_tau_lower hx z hp]
      refine congrArg₂ tShift (congrArg (gluedShift x.1) (Fin.ext rfl)) ?_
      exact (ifX_ifCo _ hβ (ifRad_good L hB z) hr' (mem_corePar hx z) _ hp hp'.le).symm
    · refine h1.2.trans ?_
      rw [show (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inl z, true))) p = (NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p from rfl, mapOf_tau_upper hx z hp,
        show flo hB (pairPt (B := B) (.inl z, true)) = (ifaceIdx hB z).succ from Fin.ext z.2.2, (gluedShift_succ _).2 hr, add_comm (gluedShift _ _), ← tShift_add]
      refine congrArg _ ?_
      exact (ifY_ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) hr' (mem_corePar hx z) (ifaceH 𝔅 L hB z x.2.2) hp hp'.le).symm
  · have h4 : p.1 < glLength (pairGl x (.inr e)) := by linarith
    have h1 := glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hx' e h0 hp h4
    cases b
    · refine h1.1.trans (congrArg _ ?_)
      exact (nodeX_nodeCo hβ h0 (hx.1.2.1 e) _ _ hp hp'.le).symm.trans (mapOf_tau_nodeL hx e hp).symm
    · refine h1.2.trans (congrArg₂ tShift (congrArg (gluedShift x.1) (Fin.ext ?_)) ?_)
      · exact (notMem_punct_of_node hB (node_mem e) (nodeL_notMem e)).2
      · exact (nodeY_nodeCo hβ h0 (hx.1.2.1 e) _ _ hp hp'.le).symm.trans (mapOf_tau_nodeR hx e hp).symm

end Tau

/-! ## 2. Maps into `Q` from elements of the space of maps -/

section Values

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- Every element of the space of maps has the regularity of `IsMapWith`. -/
theorem isMapWith_self (v : (ZSp δ hB N) 0) : IsMapWith 𝔅 L δ 0 (ZSp.par v) (mapOf δ 𝔅 L hB v) := isMapWith_mapOf hB 0 (ZSp.par v) (ZSp.rest v)

open Classical in
variable (𝔅 L hB) in
/-- The `Q`-component of a map with values in `ℝ × Q`; the map of `B` at the other points. -/
def qOf (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : Q := if h : ∃ q, L.emb q = (mapOf δ 𝔅 L hB v y).2 then h.choose else B.u y

theorem emb_qOf {v : (ZSp δ hB N) 0} (hv : v ∈ tgtSet 𝔅 L hB (range L.emb)) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) :
    L.emb (qOf 𝔅 L hB v y) = (mapOf δ 𝔅 L hB v y).2 := by
  have h : ∃ q, L.emb q = (mapOf δ 𝔅 L hB v y).2 := hv y hy
  rw [qOf, dif_pos h]
  exact h.choose_spec

/-- The points at a node inside a floor are no punctures. -/
theorem _root_.SFT.BuildingData.IsShape.notMem_punct_of_isNode {X : NodedSurface} {D : BuildingData H X} (h : D.IsShape) {x y : X.S} (hxy : D.IsNode x y) : x ∉ D.punct := by
  intro hx
  have hn : x ∈ X.nodalPts := ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩
  have hf : x ∉ D.neg ∪ D.mark ∪ D.pos := fun h1 => Set.disjoint_left.1 h.free_nodal h1 hn
  rcases hx with (hx | ⟨z, hz⟩) | (hx | ⟨z, hz⟩)
  · exact hf (Or.inr hx)
  · obtain rfl := nodes_unique hxy.1 hz.1
    have h1 := hz.2; have h2 := hxy.2; omega
  · exact hf (Or.inl (Or.inl hx))
  · obtain rfl := nodes_unique hxy.1 (Sym2.eq_swap ▸ hz.1)
    have h1 := hz.2; have h2 := hxy.2; omega

/-- The signs at the punctures. -/
theorem PEnd.sgn_eq (hB : B.IsShape) (e : PEnd B) : (e.pt ∈ B.posAll → e.sgn = 1) ∧ (e.pt ∈ B.negAll → e.sgn = -1) := by
  have hf : ∀ {x y}, s(x, y) ∈ (NodedSurface.sigma Y).nodes → x ∉ B.neg ∪ B.pos := fun {x y} h h1 =>
    Set.disjoint_left.1 hB.free_nodal (h1.elim (fun h => Or.inl (Or.inl h)) Or.inr) ⟨_, h, Sym2.mem_mk_left _ _⟩
  rcases e with z | z | z
  · refine ⟨fun _ => rfl, fun h => ?_⟩
    rcases h with h | ⟨w, hw⟩
    · exact absurd (Or.inl h) (hf z.2.1)
    · have h1 : z.1.2 = w := nodes_unique z.2.1 (Sym2.eq_swap ▸ hw.1)
      have h2 := hw.2; have h3 := z.2.2
      change B.floor z.1.1 = _ at h2
      rw [← h1] at h2; omega
  · refine ⟨fun h => ?_, fun _ => rfl⟩
    have h0 : s(z.1.2, z.1.1) ∈ (NodedSurface.sigma Y).nodes := Sym2.eq_swap ▸ z.2.1
    rcases h with h | ⟨w, hw⟩
    · exact absurd (Or.inr h) (hf h0)
    · have h1 : z.1.1 = w := nodes_unique h0 hw.1
      have h2 := hw.2; have h3 := z.2.2
      change _ = B.floor z.1.2 + 1 at h2
      rw [← h1] at h2; omega
  · constructor
    · intro h
      rcases h with h | ⟨w, hw⟩
      · exact if_pos h
      · exact absurd z.2 (hf hw.1)
    · intro h
      rcases h with h | ⟨w, hw⟩
      · exact if_neg fun h1 => Set.disjoint_left.1 hB.neg_pos h h1
      · exact absurd z.2 (hf (Sym2.eq_swap ▸ hw.1))

variable [CompactSpace Q] [T2Space Q]

/-- **The `Q`-component of an element of the space of maps is a map with the ends of `B`.** -/
theorem isEndMapOf_qOf {v : (ZSp δ hB N) 0} (hv : v ∈ tgtSet 𝔅 L hB (range L.emb)) : B.IsEndMapOf 3 (δ.δ 0).δ (qOf 𝔅 L hB v) := by
  have hf := isMapWith_self (𝔅 := 𝔅) (L := L) v
  have hu : ∀ y ∉ B.punct, L.emb (qOf 𝔅 L hB v y) = (mapOf δ 𝔅 L hB v y).2 := fun y hy => emb_qOf hv hy
  refine ⟨fun y hy => (hf.continuousAt_u (hB := hB) hu hy).continuousWithinAt, fun y hy hn => (hf.hloc_u (hB := hB) hu hy hn).2, fun y hy hn => ?_, fun z hz P hP => ?_⟩
  · exact isClassNear_of_endClass ((δ.δ 0).pos _).le (chart_hol (𝔅 := 𝔅) y) (hf.eventually_continuousAt_u (hB := hB) hu hy) (hf.class_u (hB := hB) hu hy hn).2
  · obtain ⟨e, rfl⟩ := PEnd.exists_pt hz
    obtain ⟨γ, hγ, -, h⟩ := hf.endRep_u (hB := hB) hu e hP
    refine ⟨e.sgn, _, e.isEndSign, ?_, h.hasEnd e.isEndSign le_rfl (chart_hol (𝔅 := 𝔅) e.pt) (loopRot_mem hγ _)⟩
    exact (hB.eventually_punct e.pt).mono fun y hy => continuous_fst.continuousAt.comp (hf.cont y hy.1)

omit [CompactSpace Q] [T2Space Q] in
lemma circle_mul_eq {a b : ℝ} (h : ((a : ℝ) : S¹) = b) (k : ℕ) (ε c : ℝ) (hε : IsEndSign ε) : ((ε * k * a + c : ℝ) : S¹) = ((ε * k * b + c : ℝ) : S¹) := by
  obtain ⟨m, rfl⟩ := circle_eq_iff.1 h
  rw [AddCircle.coe_add, hε.coe_add, ← AddCircle.coe_add]

/-- **The limits along the directions of the angles agree** at an interface pair, for the map `ũ` with its own angles. -/
theorem exists_dir_match {v : (ZSp δ hB N) 0} (hv : v ∈ tgtSet 𝔅 L hB (range L.emb)) (z : IfacePair B) {w : E2 × E2} (hw : w ∈ angleOf δ 𝔅 hB v z.1.1 z.1.2)
    {P : orbits H} (hP : B.orbit z.1.1 = some P) : ∃ (γ γ' : EmbeddedLoop E Q) (r₀ θ₀ r₁ θ₁ : ℝ), 0 < r₀ ∧ 0 < r₁ ∧ γ ∈ P.1.reps ∧ γ' ∈ P.1.reps ∧
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) 1 P.1 (fun y => (mapOf δ 𝔅 L hB v y).1) (qOf 𝔅 L hB v) (𝔅.chart z.1.1) (PEnd.cst (.inl z) (ZSp.par v)) γ ∧
      (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) (-1) P.1 (fun y => (mapOf δ 𝔅 L hB v y).1) (qOf 𝔅 L hB v) (𝔅.chart z.1.2) (PEnd.cst (.inr (.inl z)) (ZSp.par v)) γ' ∧
      (NodedSurface.sigma Y).dφ (𝔅.chart z.1.1) z.1.1 w.1 = r₀ * Complex.exp (-2 * Real.pi * θ₀ * Complex.I) ∧
      (NodedSurface.sigma Y).dφ (𝔅.chart z.1.2) z.1.2 w.2 = r₁ * Complex.exp (-2 * Real.pi * θ₁ * Complex.I) ∧
      γ.1 ((1 * P.1.k * θ₀ : ℝ) : S¹) = γ'.1 ((-1 * P.1.k * θ₁ : ℝ) : S¹) := by
  have hf := isMapWith_self (𝔅 := 𝔅) (L := L) v
  have hu : ∀ y ∉ B.punct, L.emb (qOf 𝔅 L hB v y) = (mapOf δ 𝔅 L hB v y).2 := fun y hy => emb_qOf hv hy
  obtain ⟨γ, hγ, h1, h2⟩ := hf.endRep_u (hB := hB) hu (.inl z) hP
  obtain ⟨γ', hγ', h1', h2'⟩ := hf.endRep_u (hB := hB) hu (.inr (.inl z)) (P := P) ((hB.orbit_iface _ _ z.2).symm.trans hP)
  obtain rfl : γ = γ' := Subtype.ext (h1.symm.trans ((L.iface _ _ z.2).trans h1'))
  obtain ⟨hz, r, hr, hrw⟩ := (mem_angleOf _).1 hw
  have hh := chart_hol (𝔅 := 𝔅) z.1.1
  have hh' := chart_hol (𝔅 := 𝔅) z.1.2
  have hne : (NodedSurface.sigma Y).dφ (𝔅.chart z.1.1) z.1.1 w.1 * (NodedSurface.sigma Y).dφ (𝔅.chart z.1.2) z.1.2 w.2 ≠ 0 := by
    rw [hrw]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  obtain ⟨r₀, hr₀, θ₀, h3⟩ := hh.exists_dir (v := w.1) fun h => hne (by rw [h, map_zero, zero_mul])
  obtain ⟨r₁, hr₁, θ₁, h4⟩ := hh'.exists_dir (v := w.2) fun h => hne (by rw [h, map_zero, mul_zero])
  refine ⟨_, _, r₀, θ₀, r₁, θ₁, hr₀, hr₁, loopRot_mem hγ _, loopRot_mem hγ _, h2, h2', h3, h4, ?_⟩
  set ϑ : ℝ := ((ZSp.par v).1 ⟨(z.1.1, z.1.2), z.2⟩).2.2.2 with hϑ
  have h5 : ((θ₀ + θ₁ : ℝ) : S¹) = (ϑ : ℝ) := by
    rw [h3, h4] at hrw
    have h6 : expPolar (-Real.log (r₀ * r₁) / (2 * Real.pi), θ₀ + θ₁) = expPolar (-Real.log r / (2 * Real.pi), ϑ) := by
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have e1 : ((r₀ * r₁ : ℝ) : ℂ) = Complex.exp (Real.log (r₀ * r₁)) := by rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]
      have e2 : (r : ℂ) = Complex.exp (Real.log r) := by rw [← Complex.ofReal_exp, Real.exp_log hr]
      have e3 : ((r₀ * r₁ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I) = r * Complex.exp (-2 * Real.pi * ϑ * Complex.I) := by
        refine Eq.trans ?_ hrw
        rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul]
        congr 2; push_cast; ring
      rw [e1, e2, ← Complex.exp_add, ← Complex.exp_add] at e3
      rw [expPolar, expPolar]
      convert e3 using 2
      · push_cast; field_simp; ring
      · push_cast; field_simp; ring
    obtain ⟨-, n, hn⟩ := expPolar_injOn h6
    exact circle_eq_iff.2 ⟨n, hn⟩
  rw [loopRot_apply, loopRot_apply, ← AddCircle.coe_add, ← AddCircle.coe_add]
  refine congrArg γ.1 ?_
  have h6 := circle_mul_eq h5 P.1.k 1 (PEnd.phase (B := B) (.inl z) (ZSp.par v) - P.1.k * θ₁) (Or.inl rfl)
  have h7 : covOf B z.1.1 = P.1.k := by rw [covOf, hP]; rfl
  have e1 : (1 * P.1.k * θ₀ + PEnd.phase (B := B) (.inl z) (ZSp.par v) : ℝ) = 1 * P.1.k * (θ₀ + θ₁) + (PEnd.phase (B := B) (.inl z) (ZSp.par v) - P.1.k * θ₁) := by ring
  have e2 : (-1 * P.1.k * θ₁ + PEnd.phase (B := B) (.inr (.inl z)) (ZSp.par v) : ℝ) = 1 * P.1.k * ϑ + (PEnd.phase (B := B) (.inl z) (ZSp.par v) - P.1.k * θ₁) := by
    simp only [PEnd.phase, h7, hϑ]; ring
  rw [e1, e2, h6]

end Values

/-! ## 3. The glued building of a point of the image of `P` -/

section Chart

variable {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- **Coordinates of the glued surface at a point of the core**: near the point `k = j`; the polar coordinates and the derivative are the ones of the coordinate `φ` of `S`. -/
theorem exists_coreChart {p : (NodedSurface.sigma Y).S} (hp : p ∈ 𝒟.core a) (hkp : ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 p, (k y.1).J y.2 = (Y y.1).j.J y.2)
    {φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} (hφ : (NodedSurface.sigma Y).IsHolChart φ p) :
    ∃ φ' : OpenPartialHomeomorph (𝒟.glued a hk).S ℂ, (𝒟.glued a hk).IsHolChart φ' (𝒟.proj a hk p) ∧
      (∀ s, (𝒟.glued a hk).polar φ' s = 𝒟.proj a hk ((NodedSurface.sigma Y).polar φ s)) ∧
      ∀ v, (𝒟.glued a hk).dφ φ' (𝒟.proj a hk p) (𝒟.D a hk p v) = (NodedSurface.sigma Y).dφ φ p v := by
  have : Nonempty (NodedSurface.sigma Y).S := ⟨p⟩
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hkp
  set φ₁ := φ.restrOpen U hUo with hφ₁
  have hs : φ₁.source = φ.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have h1 : (NodedSurface.sigma Y).IsHolChart φ₁ p := ⟨hs ▸ ⟨hφ.1, hpU⟩, hφ.2.1, fun y hy => hφ.2.2 y (hs ▸ hy : y ∈ φ.source ∩ U).1⟩
  have h2 : (MultiDisks.withK k).IsHolChart φ₁ p := MultiDisks.isHolChart_withK h1 fun y hy => hU y (hs ▸ hy : y ∈ φ.source ∩ U).2
  exact ⟨𝒟.pushChart a hk φ₁, MultiDisks.pushChart_isHolChart hk hp h2, fun s => rfl,
    fun v => MultiDisks.mfderiv_pushChart hk hp (hφ.2.2 p hφ.1).1 v⟩

include hk in
/-- **On the discs at the nodal points** `k = j`. -/
theorem eventually_agrees_nodal {z : (NodedSurface.sigma Y).S} (hz : z.2 ∈ nodalPts (Y z.1)) : ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2 := by
  obtain ⟨c, z⟩ := z
  refine (Topology.IsOpenEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).map_nhds_eq z ▸ eventually_map.2 ?_
  filter_upwards [((𝒟 c).isOpen_disk ⟨z, hz⟩ 1).mem_nhds ((𝒟 c).self_mem_disk ⟨z, hz⟩ one_pos)] with y hy
  exact hk c ⟨z, hz⟩ y (SmallDiskStructure.disk_subset_cdisk _ _ hy)

end Chart

section Reg

variable [CompactSpace Q] [T2Space Q] {β : ℝ → ℝ} {hβ : IsCutoff β} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {R : TargetProj L} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {x : (GSp δ hB N) 0} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hx : x ∈ tgtDom hβ 𝔅 R hB) (ht : tgt hβ 𝔅 R hB x = x)
include hx ht

omit [CompactSpace Q] [T2Space Q] in
/-- The map `(Id × ℛ) ∘ ũ` has values in `ℝ × Q`. -/
theorem pushV_mem_tgtSet : pushV 𝔅 R hB x.2.2 ∈ tgtSet 𝔅 L hB (range L.emb) := fun y hy => by
  have h1 : tau hβ 𝔅 L hB x = x := ((tgt_eq_iff (fun c => (SmallDiskStructure.agreesOn_j : (𝔅.𝒟 c).AgreesOn (Y c).j)) hx.1).1 ht).1
  have h2 : tauV hβ 𝔅 L hB x = x.2.2 := congrArg (fun y : (GSp δ hB N) 0 => y.2.2) h1
  have h3 := hx.1.2.1 y hy
  rw [h2] at h3
  rw [mapOf_pushV 𝔅 R hB _ hy]
  exact R.mem_range _ h3

omit [CompactSpace Q] [T2Space Q] in
/-- **The glued map at the points which are kept**, in terms of the map `(a₁, u₁) = (Id × ℛ) ∘ ũ` on `S` with values in `ℝ × Q`. -/
theorem glue_local {q : (NodedSurface.sigma Y).S} (hq : q ∈ Kept 𝔅 x) (hq' : q ∉ B.punct) :
    (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q)).1 = (mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) q).1 + gluedShift x.1 (flo hB q) ∧
      glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q) = qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2) q := by
  obtain ⟨h1, h2⟩ := (tgt_eq_iff hk hx.1).1 ht
  have hxt := hx.1.1
  have h3 := glueAt_kept hk hxt h1 hq hq'
  have h4 := h2 q (kept_subset_dom (mem_glueDom_of_tauDom hxt) (three_lt_pair hxt) hq) hq'
  have h4' : (mapOf δ 𝔅 L hB x.2.2 q).2 ∈ range L.emb := by
    have h6 : (glueAt β 𝔅 L hk x q).2 ∈ range L.emb := h4
    rw [h3] at h6; exact h6
  have h5 : mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) q = mapOf δ 𝔅 L hB x.2.2 q := by
    rw [mapOf_pushV 𝔅 R hB _ hq']; exact Prod.ext rfl (R.apply_of_mem h4')
  refine ⟨?_, glueQ_eq hk ?_⟩
  · rw [h5]; exact congrArg Prod.fst h3
  · rw [emb_qOf (pushV_mem_tgtSet hx ht) hq', h5]; have h7 := congrArg Prod.snd h3; exact h7

omit [CompactSpace Q] [T2Space Q] in
/-- Near a point which is kept this holds with a constant shift; also near the punctures of `S°`. -/
theorem eventually_glue_local {q : (NodedSurface.sigma Y).S} (hq : q ∈ Kept 𝔅 x) : ∀ᶠ y in 𝓝 q, y ∉ B.punct →
    (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).1 = (mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) y).1 + gluedShift x.1 (flo hB q) ∧
      glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2) y := by
  have h1 : IsOpen (Kept 𝔅 x) := isOpen_kept fun j h0 => by linarith [three_lt_pair hx.1.1 j h0]
  filter_upwards [h1.mem_nhds hq, (IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const q] with y hy hf hy'
  have h2 := glue_local hk hx ht hy hy'
  rwa [show flo hB y = flo hB q from Fin.ext hf] at h2

/-- **The asymptotic form of the glued map at a puncture**, in the coordinate of `S`: the one of `ũ`, the constant shifted. -/
theorem exists_glued_endRep (hkf : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2)
    (e : PEnd B) {P : orbits H} (hd : e.pt ∈ MultiDisks.core 𝔅.𝒟 (gluePar x)) {c : ℝ} {γ : EmbeddedLoop E Q}
    (h3 : (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) e.sgn P.1 (fun y => (mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) y).1) (qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2)) (𝔅.chart e.pt) c γ) :
    ∃ φ', (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsHolChart φ' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk e.pt) ∧
      (∀ v, (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).dφ φ' (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk e.pt) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk e.pt v) =
        (NodedSurface.sigma Y).dφ (𝔅.chart e.pt) e.pt v) ∧
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).EndRep 3 ((δ.δ 0).δ (some P)) e.sgn P.1 (glueBuilding β 𝔅 L hk x).a (glueBuilding β 𝔅 L hk x).u φ'
        (c + gluedShift x.1 (flo hB e.pt)) γ := by
  have hkp : ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 e.pt, (k y.1).J y.2 = (Y y.1).j.J y.2 := by
    rcases free_or_nodal (Or.inl e.pt_mem) with hz | hz
    · exact hkf _ hz
    · exact eventually_agrees_nodal (𝒟 := 𝔅.𝒟) hk hz
  have hK : e.pt ∈ Kept 𝔅 x := kept_of_offGlued (fun j h0 => by linarith [three_lt_pair hx.1.1 j h0]) ((offGlued_iff (mem_glueDom_of_tauDom hx.1.1)).2 hd)
  obtain ⟨φ', h1, h2, h2'⟩ := exists_coreChart hk hd hkp (chart_hol (𝔅 := 𝔅) e.pt)
  obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) e.pt).exists_polar_mem
    (((hB.eventually_punct e.pt).mono fun _ h => h.1).and (nhdsWithin_le_nhds (eventually_glue_local hk hx ht hK)))
  refine ⟨φ', h1, h2', ⟨h3.a_cls.congr (s₁ := s) fun p hp => ?_, fun F hF => (h3.u_cls F hF).congr (s₁ := s) fun p hp => ?_⟩⟩
  · rw [h2, show (glueBuilding β 𝔅 L hk x).a _ = _ from ((hs p hp).2.2 (hs p hp).2.1).1]
    ring
  · rw [h2, show (glueBuilding β 𝔅 L hk x).u _ = _ from ((hs p hp).2.2 (hs p hp).2.1).2]

/-- **The glued data of a point of the image of `P` are regular**: the map is of class `H³_loc`, of class `(3, δ₀)` at the nodes, and asymptotic to the orbits at the
punctures. -/
theorem isRegular_glueBuilding (hkf : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2) :
    (glueBuilding β 𝔅 L hk x).IsRegular 3 (δ.δ 0).δ := by
  have hxg := mem_glueDom_of_tauDom hx.1.1
  have h3l := three_lt_pair hx.1.1
  have hw := pushV_mem_tgtSet hx ht
  set w := pushV 𝔅 R hB x.2.2 with hwdef
  have hf := isMapWith_self (𝔅 := 𝔅) (L := L) w
  have hu : ∀ y ∉ B.punct, L.emb (qOf 𝔅 L hB w y) = (mapOf δ 𝔅 L hB w y).2 := fun y hy => emb_qOf hw hy
  have hBs := isShape_withAngles 𝔅 x.2.2
  have hadm := admissible_withAngles (𝔅 := 𝔅) hxg
  have hfree := 𝔅.free_subset_core (gluePar x)
  have hDs := isShape_glueBuilding (β := β) (𝔅 := 𝔅) (L := L) hk hxg
  set D := glueBuilding β 𝔅 L hk x with hD
  have hP : ∀ {p}, p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p ∈ D.punct ↔ p ∈ B.punct) := fun hp => hBs.proj_mem_glue_punct hk hadm hfree hp
  have hpc : ∀ {p}, p ∈ B.punct → p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → p ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) := fun h1 h2 => hBs.punct_subset_core hfree ⟨h1, h2⟩
  have hcK : ∀ {p}, p ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) → p ∈ Kept 𝔅 x := fun hp => kept_of_offGlued (fun j h0 => by linarith [h3l j h0]) ((offGlued_iff hxg).2 hp)
  have hrep : ∀ ζ ∉ D.punct, ∃ q ∈ Kept 𝔅 x, q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) ∧ q ∉ B.punct ∧ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q = ζ := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    obtain ⟨q, hq, h1, -, h2, -⟩ := exists_kept hk hxg h3l hp
    exact ⟨q, hq, kept_subset_dom hxg h3l hq, h2 fun h => hζ ((hP hp).2 h), h1⟩
  have hnear : ∀ {q}, q ∈ Kept 𝔅 x → q ∉ B.punct → ∀ᶠ y in 𝓝 q, D.a (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = (mapOf δ 𝔅 L hB w y).1 + gluedShift x.1 (flo hB q) ∧
      D.u (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = qOf 𝔅 L hB w y := fun hq hq' => by
    filter_upwards [eventually_glue_local hk hx ht hq, hB.eventually_nhds hq'] with y h1 h2 using h1 h2.1
  have hca : ∀ {q}, q ∉ B.punct → ∀ᶠ y in 𝓝 q, ContinuousAt (fun z => (mapOf δ 𝔅 L hB w z).1) y := fun hq =>
    (hf.eventually_continuousAt (hB := hB) hq).mono fun y hy => continuous_fst.continuousAt.comp hy
  have hcu : ∀ {q}, q ∉ B.punct → ∀ᶠ y in 𝓝 q, ContinuousAt (qOf 𝔅 L hB w) y := fun hq => hf.eventually_continuousAt_u (hB := hB) hu hq
  have hcont : ∀ ζ ∉ D.punct, ContinuousAt D.a ζ ∧ ContinuousAt D.u ζ := fun ζ hζ => by
    obtain ⟨q, hq, hd, hq', rfl⟩ := hrep ζ hζ
    refine ⟨(MultiDisks.continuousAt_iff_comp_proj hk hd).2 ?_, (MultiDisks.continuousAt_iff_comp_proj hk hd).2 ?_⟩
    · exact ((hca hq').self_of_nhds.add continuousAt_const).congr ((hnear hq hq').mono fun y hy => hy.1.symm)
    · exact (hcu hq').self_of_nhds.congr ((hnear hq hq').mono fun y hy => hy.2.symm)
  have hcev : ∀ {ζ}, ζ ∉ D.punct → ∀ᶠ y in 𝓝 ζ, ContinuousAt D.a y ∧ ContinuousAt D.u y := fun hζ =>
    Filter.Eventually.mono (hDs.finite_punct.isClosed.isOpen_compl.mem_nhds hζ) fun y hy => hcont y hy
  have hends : ∀ (e : PEnd B) (P : orbits H), e.pt ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → B.orbit e.pt = some P →
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).HasEnd 3 ((δ.δ 0).δ (some P)) e.sgn P.1 D.a D.u (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk e.pt) := fun e P hd hPo => by
    obtain ⟨γ, hγ, -, h3⟩ := hf.endRep_u (hB := hB) hu e hPo
    obtain ⟨φ', h1, -, h2⟩ := exists_glued_endRep hk hx ht hkf e (hpc e.pt_mem hd) h3
    exact h2.hasEnd e.isEndSign le_rfl h1 (loopRot_mem hγ _)
  refine ⟨fun ζ hζ => (hcont ζ hζ).1.continuousWithinAt, fun ζ hζ => (hcont ζ hζ).2.continuousWithinAt, fun ζ hζ hn => ?_, fun ζ ζ' hζ => ?_, fun ζ hζ P hPo => ?_,
    fun ζ hζ P hPo => ?_⟩
  · obtain ⟨q, hq, hd, hq', rfl⟩ := hrep ζ hζ
    have hn' : q ∉ (NodedSurface.sigma Y).nodalPts := fun h => hn ((MultiDisks.mem_nodalPts_glued hk).2 ⟨q, h, (MultiDisks.nodal_mem_dom_iff h).1 hd, rfl⟩)
    obtain ⟨h1, h2⟩ := hf.hloc_u (hB := hB) hu hq' hn'
    have h3 := (MultiDisks.eventually_nhds_proj hk hd).1 (hcev hζ)
    have h4 : ∀ᶠ y in 𝓝 q, ContinuousAt (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk) y := by
      filter_upwards [MultiDisks.isOpen_dom.mem_nhds hd] with y hy using MultiDisks.continuousAt_proj hk hy
    refine ⟨isHlocNear_of_proj hk hd ?_ ?_, isHlocNear_of_proj hk hd ?_ ?_⟩
    · filter_upwards [h3, h4] with y hy hy' using ContinuousAt.comp (g := D.a) hy.1 hy'
    · exact (h1.add_const (hca hq') (gluedShift x.1 (flo hB q))).congr_near ((hca hq').mono fun y hy => hy.add continuousAt_const) ((hnear hq hq').mono fun y hy => hy.1)
    · filter_upwards [h3, h4] with y hy hy' using ContinuousAt.comp (g := D.u) hy.2 hy'
    · exact h2.congr_near (hcu hq') ((hnear hq hq').mono fun y hy => hy.2)
  · have hζP := hDs.notMem_punct_of_isNode hζ
    obtain ⟨z, z', h1, h0, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 hζ.1
    obtain ⟨hc, hc'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) h1 h0
    have hzP : z ∉ B.punct := fun h => hζP ((hP (MultiDisks.core_subset_dom hc)).2 h)
    have hfl : B.IsNode z z' := by
      refine ⟨h1, ?_⟩
      rcases hB.floor_node z z' h1 with h | h | h
      · exact h
      · exact absurd (Or.inl (Or.inr ⟨z', h⟩)) hzP
      · exact absurd (Or.inr (Or.inr ⟨z', h⟩)) hzP
    have hzP' : z' ∉ B.punct := hB.isShape.notMem_punct_of_isNode ⟨Sym2.eq_swap ▸ h1, hfl.2.symm⟩
    have hzn : z ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, h1, Sym2.mem_mk_left _ _⟩
    have e1 := (hnear (hcK hc) hzP).self_of_nhds
    have e2 := (hnear (hcK hc') hzP').self_of_nhds
    have e3 : mapOf δ 𝔅 L hB w z = mapOf δ 𝔅 L hB w z' := hf.node z z' h1 hzP
    have e4 : flo hB z = flo hB z' := Fin.ext hfl.2
    obtain ⟨φ', h2, h3, -⟩ := exists_coreChart hk hc (eventually_agrees_nodal (𝒟 := 𝔅.𝒟) hk (nodal_piece.1 hzn)) (chart_hol (𝔅 := 𝔅) z)
    obtain ⟨h4, h5⟩ := hf.class_u (hB := hB) hu hzP hzn
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) z).exists_polar_mem_nhds (hnear (hcK hc) hzP)
    refine ⟨isClassNear_of_endClass ((δ.δ 0).pos _).le h2 ((hcev hζP).mono fun _ h => h.1) ?_,
      isClassNear_of_endClass ((δ.δ 0).pos _).le h2 ((hcev hζP).mono fun _ h => h.2) ?_, ?_, ?_⟩
    · refine P1WiEnd.congr (s₁ := s) h4 fun p hp => ?_
      simp only [h3, (hs p hp).1, e1.1, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      ring
    · rw [e1.2]
      refine P1WiEnd.congr (s₁ := s) h5 fun p hp => ?_
      simp only [h3, (hs p hp).2]
    · rw [e1.1, e2.1, e3, e4]
    · rw [e1.2, e2.2]
      exact L.embedding.injective (by rw [hu _ hzP, hu _ hzP', e3])
  · obtain ⟨z, ⟨hz, hd⟩, rfl⟩ := (hBs.glue_posAll hk hadm hfree).subset hζ
    obtain ⟨e, rfl⟩ := PEnd.exists_pt (Or.inl hz : z ∈ B.punct)
    rw [← (e.sgn_eq hB.isShape).1 hz]
    exact hends e P hd ((hBs.glue_orbit hk hfree hd).symm.trans hPo)
  · obtain ⟨z, ⟨hz, hd⟩, rfl⟩ := (hBs.glue_negAll hk hadm hfree).subset hζ
    obtain ⟨e, rfl⟩ := PEnd.exists_pt (Or.inr hz : z ∈ B.punct)
    rw [← (e.sgn_eq hB.isShape).2 hz]
    exact hends e P hd ((hBs.glue_orbit hk hfree hd).symm.trans hPo)

/-- **The directional limits of the glued map agree along the angles** of the interface pairs which remain. -/
theorem exists_dirLimit_glue (hkf : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2)
    (ζ ζ' : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S) (v : E2 × E2) (hv : v ∈ (glueBuilding β 𝔅 L hk x).angle ζ ζ') :
    ∃ q, (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsDirLimit (glueBuilding β 𝔅 L hk x).u ζ v.1 q ∧
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsDirLimit (glueBuilding β 𝔅 L hk x).u ζ' v.2 q := by
  obtain ⟨z, z', hz, h0, rfl, rfl, w, hw, rfl⟩ := hv
  have hz1 : B.IsIface z z' := hz
  obtain ⟨hc, hc'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) hz1.1 h0
  obtain ⟨P, hP⟩ := hB.exists_orbit (Or.inl (Or.inr ⟨z', hz1⟩) : z ∈ B.punct)
  have hw' : w ∈ angleOf δ 𝔅 hB (pushV 𝔅 R hB x.2.2) z z' := by
    have h1 : angleOf δ 𝔅 hB (pushV 𝔅 R hB x.2.2) z z' = angleOf δ 𝔅 hB x.2.2 z z' := by simp only [angleOf, par_pushV]
    rw [h1]; exact hw
  obtain ⟨γ, γ', r₀, θ₀, r₁, θ₁, hr₀, hr₁, -, -, h1, h2, h3, h4, h5⟩ := exists_dir_match (pushV_mem_tgtSet hx ht) ⟨(z, z'), hz1⟩ hw' hP
  obtain ⟨φ, g1, g2, g3⟩ := exists_glued_endRep hk hx ht hkf (.inl ⟨(z, z'), hz1⟩) hc h1
  obtain ⟨φ', g1', g2', g3'⟩ := exists_glued_endRep hk hx ht hkf (.inr (.inl ⟨(z, z'), hz1⟩)) hc' h2
  refine ⟨γ.1 ((1 * P.1.k * θ₀ : ℝ) : S¹), ?_, ?_⟩
  · exact (g3.isDirLimit_iff (Or.inl rfl) le_rfl ((δ.δ 0).lt _) g1 hr₀ ((g2 w.1).trans h3)).2 rfl
  · exact (g3'.isDirLimit_iff (Or.inr rfl) le_rfl ((δ.δ 0).lt _) g1' hr₁ ((g2' w.2).trans h4)).2 h5

/-- **The conditions `GlueMaps`**, if `u₁` maps the discs into `W`. -/
theorem glueMaps_glueQ {W : Set Q} (hW : ∀ y ∉ B.punct, (∃ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∈ 𝔅.disc z) → qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2) y ∈ W) :
    GlueMaps 𝔅.𝒟 (gluePar x) hk W B.punct (glueBuilding β 𝔅 L hk x).punct (qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2)) (glueQ β 𝔅 L hk x) := by
  have hxg := mem_glueDom_of_tauDom hx.1.1
  have h3l := three_lt_pair hx.1.1
  have hP : ∀ {p}, p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) → (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p ∈ (glueBuilding β 𝔅 L hk x).punct ↔ p ∈ B.punct) := fun hp =>
    (isShape_withAngles 𝔅 x.2.2).proj_mem_glue_punct hk (admissible_withAngles (𝔅 := 𝔅) hxg) (𝔅.free_subset_core (gluePar x)) hp
  refine ⟨fun p hp hp' => ?_, fun p hp hp' => ?_, fun p hd hp hp' => ?_⟩
  · exact (glue_local hk hx ht (kept_of_offGlued (fun j h0 => by linarith [h3l j h0]) ((offGlued_iff hxg).2 hp)) hp').2
  · have h1 : ¬ OffGlued 𝔅 x p := fun h => hp ((offGlued_iff hxg).1 h)
    rw [OffGlued] at h1
    push Not at h1
    obtain ⟨j, -, b, h2⟩ := h1
    exact hW p hp' ⟨_, pairPt_mem _, h2⟩
  · obtain ⟨q, hq, h1, -, h2, h3⟩ := exists_kept hk hxg h3l hd
    obtain ⟨j, b, h4⟩ := h3 hp
    have h5 := h2 fun h => hp' ((hP hd).2 h)
    rw [← h1, (glue_local hk hx ht hq h5).2]
    exact hW q h5 ⟨_, pairPt_mem _, h4⟩

end Reg

/-! ## 4. The glued data near the centre are a building -/

section Main

variable [CompactSpace Q] [T2Space Q] {β : ℝ → ℝ}

omit [CompactSpace Q] in
/-- **The values of `ũ` are uniformly close to those of `ũ₀`** for `ũ` near `ũ₀`. -/
theorem eventually_pair {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {O : Set (RN N × RN N)} (hO : IsOpen O) (hs : ∀ q, (L.emb q, L.emb q) ∈ O)
    {v₀ : (ZSp δ hB N) 0} (hv₀ : v₀ ∈ tgtSet 𝔅 L hB (range L.emb)) :
    ∀ᶠ v in 𝓝 v₀, ∀ y ∉ B.punct, ((mapOf δ 𝔅 L hB v₀ y).2, (mapOf δ 𝔅 L hB v y).2) ∈ O := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := v₀) (P := fun v y => y ∉ B.punct → ((mapOf δ 𝔅 L hB v₀ y).2, (mapOf δ 𝔅 L hB v y).2) ∈ O)
    fun z _ => ?_).mono fun v hv y => hv y (mem_univ _)
  by_cases hz : z ∈ B.punct
  · obtain ⟨e, rfl⟩ := PEnd.exists_pt hz
    have hγ : Continuous fun t : S¹ => L.emb (L.γ e.pt t) := continuous_coinduced_dom.2 (L.contDiff hB e.pt_mem).continuous
    obtain ⟨ε, hε, h1⟩ := (isCompact_range (hγ.prodMk hγ)).exists_thickening_subset_open hO (by rintro _ ⟨t, rfl⟩; exact hs _)
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hγ) (ε / 2) (half_pos hε)
    have h2 : (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 e.pt (ZSp.rest v₀) = 0 :=
      (EndSystem.mem_maps.1 (EndSystem.ev_mem (W := endSystem δ hB) (hℓ := by norm_num) (ZSp.rest v₀))).2.1 e.pt e.pt_mem
    have h3 : ∀ᶠ q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S in 𝓝 (v₀, e.pt), ‖(endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 q.2 (ZSp.rest q.1)‖ < ε / 2 := by
      refine (continuous_evT hB).norm.continuousAt.eventually_lt continuousAt_const ?_
      simp only [h2, norm_zero, half_pos hε]
    have h3' : ∀ᶠ q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S in 𝓝 (v₀, e.pt), ‖(endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 q.2 (ZSp.rest v₀)‖ < ε / 2 :=
      (((continuous_const (y := v₀)).prodMk continuous_snd).tendsto (v₀, e.pt)).eventually h3
    let _ := hB.fintypeFree
    have hph : Continuous fun v : (ZSp δ hB N) 0 => ((e.phase (ZSp.par v) : ℝ) : S¹) :=
      (AddCircle.continuous_mk' 1).comp ((e.contDiff_phase.continuous).comp (continuous_fst : Continuous fun v : (ZSp δ hB N) 0 => ZSp.par v))
    have h4 : ∀ᶠ q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S in 𝓝 (v₀, e.pt), dist ((e.phase (ZSp.par q.1) : ℝ) : S¹) (e.phase (ZSp.par v₀) : ℝ) < η :=
      (continuous_fst.tendsto (v₀, e.pt)).eventually ((hph.tendsto v₀).eventually (ball_mem_nhds _ hη))
    filter_upwards [h3, h3', h4, (continuous_snd.tendsto (v₀, e.pt)).eventually (eventually_polar_of_pt 𝔅 e)] with q hq hq₀ hqη ⟨p, hp⟩ hq'
    rcases hp with hp | ⟨hp, hp'⟩
    · exact absurd (hp ▸ e.pt_mem) hq'
    · have h5 : ∀ v : (ZSp δ hB N) 0, (mapOf δ 𝔅 L hB v q.2).2 = ((endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 q.2 (ZSp.rest v)).2 +
          L.emb (L.γ e.pt (((e.sgn * covOf B e.pt * p.2 : ℝ) : S¹) + (e.phase (ZSp.par v) : ℝ))) := fun v => by
        rw [mapOf_eq, Prod.snd_add, ← AddCircle.coe_add]
        congr 1
        rw [hp', stdMap_polar hB _ e (by linarith), Real.smoothTransition.one_of_one_le hp, one_smul]; rfl
      refine h1 (mem_thickening_iff.2 ⟨_, mem_range_self (((e.sgn * covOf B e.pt * p.2 : ℝ) : S¹) + (e.phase (ZSp.par v₀) : ℝ)), ?_⟩)
      rw [h5, h5, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, add_sub_cancel_right]
        exact ((norm_snd_le _).trans_lt hq₀).trans (half_lt_self hε)
      · have h6 := hu (a := ((e.sgn * covOf B e.pt * p.2 : ℝ) : S¹) + (e.phase (ZSp.par q.1) : ℝ)) (b := ((e.sgn * covOf B e.pt * p.2 : ℝ) : S¹) + (e.phase (ZSp.par v₀) : ℝ))
          (by rw [dist_add_left]; exact hqη)
        refine (dist_triangle _ (L.emb (L.γ e.pt (((e.sgn * covOf B e.pt * p.2 : ℝ) : S¹) + (e.phase (ZSp.par q.1) : ℝ)))) _).trans_lt ?_
        have h7 := (norm_snd_le ((endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 q.2 (ZSp.rest q.1))).trans_lt hq
        rw [dist_eq_norm, add_sub_cancel_right]
        linarith
  · have h1 : ContinuousAt (fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => ((mapOf δ 𝔅 L hB v₀ q.2).2, (mapOf δ 𝔅 L hB q.1 q.2).2)) (v₀, z) := by
      have h2 := continuous_snd.continuousAt.comp (continuousAt_mapOf 𝔅 (L := L) hB hz v₀)
      have h3 : ContinuousAt (fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => (v₀, q.2)) (v₀, z) := (continuous_const.prodMk continuous_snd).continuousAt
      exact (ContinuousAt.comp (f := fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => (v₀, q.2)) (x := (v₀, z)) h2 h3).prodMk h2
    obtain ⟨q, hq⟩ := hv₀ z hz
    refine (h1.eventually (hO.mem_nhds ?_)).mono fun q hq _ => hq
    simp only [← hq, hs]

/-- **The glued data near the centre are a building.** For a building `B` with compact target there are neighbourhoods `U z` with the property: for all discs in them, all loops, projections and
cut-offs, and every centre `v₀`, the points `x = (r, a, ũ)` near `(0, 0, v₀)` with `r ≥ 0` lie in the domain of `P`, and if `P(x) = x`, then the glued data over `x` are a stable building, for all
structures `k` which agree with `j` on the discs and near the free punctures and induce the same orientation. -/
theorem exists_isBuilding_glueBuilding (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) ∧
      ∀ (𝔅 : BuildingDisks B) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝔅.chart z).symm '' closedBall 0 1 ⊆ U z)
        {N : ℕ} (L : BaseLoops B N) (R : TargetProj L) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : ∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v₀ y).2 = L.emb (B.u y)),
        ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), (∀ m, 0 ≤ x.1 m) → x ∈ tgtDom hβ 𝔅 R hB ∧ (tgt hβ 𝔅 R hB x = x →
          ∀ {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), (∀ c, PreservesOrientation (Y c) (k c)) →
            (∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2) →
            (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) := by
  classical
  have hBs := hB.isShape
  have hδ := (δ.δ 0).pos
  have hBu := hB.isRegular.isEndMapOf hBs
  obtain ⟨W, 𝒰, M, hW, h𝒰, hdiag, hM, -, hWn, hWo, key⟩ := hB.exists_glue_isBuilding le_rfl hδ
  -- a smaller neighbourhood of the orbits and of the values at the nodes
  have := hB.finite_punct.to_subtype
  choose P hP using fun z : B.punct => hB.exists_orbit z.2
  choose γ hγ using fun z : B.punct => (P z).1.reps_nonempty
  set F : Set Q := B.u '' ((NodedSurface.sigma Y).nodalPts \ B.punct) with hF
  have hK : IsCompact ((⋃ z, range (γ z).1) ∪ F) :=
    (isCompact_iUnion fun z => isCompact_range (γ z).2.continuous).union (((NodedSurface.sigma Y).finite_nodalPts.subset sdiff_subset).image _).isCompact
  have hKW : (⋃ z, range (γ z).1) ∪ F ⊆ W := union_subset (iUnion_subset fun z => hWo z z.2 (P z) (hP z) _ (hγ z)) (by rintro _ ⟨z, hz, rfl⟩; exact hWn z hz.1 hz.2)
  obtain ⟨W₁, hW₁, hKW₁, hWW⟩ := normal_exists_closure_subset hK.isClosed hW hKW
  have hnear : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ᶠ y in 𝓝 z, y ∉ B.punct → B.u y ∈ W₁ := fun z hz => by
    by_cases hzP : z ∈ B.punct
    · have h1 := hBu.eventually_mem hBs le_rfl hδ hzP (hP ⟨z, hzP⟩) (hγ ⟨z, hzP⟩) hW₁
        (Subset.trans (subset_iUnion (fun z => range (γ z).1) ⟨z, hzP⟩) (subset_union_left.trans hKW₁))
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy hy'
      exact hy fun h => hy' (h ▸ hzP)
    · exact ((hB.continuousAt hzP).2.eventually (hW₁.mem_nhds (hKW₁ (Or.inr ⟨z, ⟨hz.resolve_left hzP, hzP⟩, rfl⟩)))).mono fun y hy _ => hy
  refine ⟨fun z => M z ∩ {y | z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts → y ∉ B.punct → B.u y ∈ W₁}, fun z => inter_mem (hM z) ?_, fun 𝔅 h𝔅 N L R β hβ v₀ hv₀ => ?_⟩
  · by_cases hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts
    · exact (hnear z hz).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h => absurd h hz
  have hv₀' : v₀ ∈ tgtSet 𝔅 L hB (range L.emb) := fun y hy => ⟨_, (hv₀ y hy).symm⟩
  -- the pairs which are close
  set 𝒰' : Set (Q × Q) := 𝒰 ∩ ((closure W₁)ᶜ ×ˢ univ ∪ univ ×ˢ W) with h𝒰'
  have hO' : IsOpen 𝒰' := h𝒰.inter ((isClosed_closure.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hW))
  obtain ⟨O, hO, hO𝒰⟩ := (L.embedding.isInducing.prodMap L.embedding.isInducing).isOpen_iff.1 hO'
  have hOd : ∀ q, (L.emb q, L.emb q) ∈ O := fun q => by
    have : (q, q) ∈ Prod.map L.emb L.emb ⁻¹' O := by
      rw [hO𝒰]
      refine ⟨hdiag q, ?_⟩
      by_cases h : q ∈ closure W₁
      · exact Or.inr ⟨mem_univ _, hWW h⟩
      · exact Or.inl ⟨h, mem_univ _⟩
    exact this
  have hc1 : Continuous fun x : (GSp δ hB N) 0 => pushV 𝔅 R hB x.2.2 := (continuous_of_isScSmooth (isScSmooth_pushV 𝔅 R hB)).comp (continuous_snd.comp continuous_snd)
  have h1 : ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), ∀ y ∉ B.punct, ((mapOf δ 𝔅 L hB v₀ y).2, (mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) y).2) ∈ O := by
    have h3 := hc1.tendsto ((0, 0, v₀) : (GSp δ hB N) 0)
    simp only [pushV_eq_self 𝔅 R hB hv₀'] at h3
    exact h3.eventually (eventually_pair hO hOd hv₀')
  filter_upwards [h1, eventually_tgtDom (hβ := hβ) (𝔅 := 𝔅) (R := R) (hB := hB) hv₀' univ_mem] with x hx h2 hr
  refine ⟨(h2 hr).1, fun ht k hk ho hkf => ?_⟩
  have hxd := (h2 hr).1
  have hw := pushV_mem_tgtSet hxd ht
  have hxg := mem_glueDom_of_tauDom hxd.1.1
  have hcl : ∀ y ∉ B.punct, (B.u y, qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2) y) ∈ 𝒰' := fun y hy => by
    rw [← hO𝒰]
    have h3 := hx y hy
    rw [hv₀ y hy, ← emb_qOf hw hy] at h3
    exact h3
  refine key (angleOf δ 𝔅 hB x.2.2) (isShape_withAngles 𝔅 x.2.2) 𝔅.𝒟 (fun c z => ?_) (gluePar x) x.1 hk ho (admissible_gluePar hxg) (longNecks_gluePar hxg) (𝔅.free_subset_core _)
    (qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2)) (isEndMapOf_qOf hw) (fun y hy => (hcl y hy).1) _ _ (isRegular_glueBuilding hk hxd ht hkf) (exists_dirLimit_glue hk hxd ht hkf) (glueMaps_glueQ hk hxd ht ?_)
  · have hz : (⟨c, z.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h => Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (nodal_piece.2 z.2)
    have h3 := h𝔅 ⟨c, z.1⟩ (Or.inr (nodal_piece.2 z.2))
    rw [chart_nodal' z hz, image_nodal] at h3
    exact h3.trans inter_subset_left
  · rintro y hy ⟨z, hz, hyz⟩
    rcases (hcl y hy).2 with h | h
    · exact absurd (subset_closure ((h𝔅 z hz hyz).2 hz hy)) h.1
    · exact h.2

/-- **The corollary for `P(x)`**: for every `x` near `(0, 0, v₀)` with `r ≥ 0` the glued data over `P(x)` are a stable building. -/
theorem exists_isBuilding_glueBuilding_tgt (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) ∧
      ∀ (𝔅 : BuildingDisks B) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝔅.chart z).symm '' closedBall 0 1 ⊆ U z)
        {N : ℕ} (L : BaseLoops B N) (R : TargetProj L) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : ∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v₀ y).2 = L.emb (B.u y)),
        ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), (∀ m, 0 ≤ x.1 m) → tgt hβ 𝔅 R hB x ∈ tgtDom hβ 𝔅 R hB ∧ tgt hβ 𝔅 R hB (tgt hβ 𝔅 R hB x) = tgt hβ 𝔅 R hB x ∧
          ∀ {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), (∀ c, PreservesOrientation (Y c) (k c)) →
            (∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2) →
            (glueBuilding β 𝔅 L hk (tgt hβ 𝔅 R hB x)).IsBuilding 3 (δ.δ 0).δ := by
  obtain ⟨U, hU, h⟩ := exists_isBuilding_glueBuilding hB
  refine ⟨U, hU, fun 𝔅 h𝔅 N L R β hβ v₀ hv₀ => ?_⟩
  have hv₀' : v₀ ∈ tgtSet 𝔅 L hB (range L.emb) := fun y hy => ⟨_, (hv₀ y hy).symm⟩
  filter_upwards [eventually_tgtDom (hβ := hβ) (𝔅 := 𝔅) (R := R) (hB := hB) hv₀' (h 𝔅 h𝔅 L R hβ hv₀)] with x hx hr
  obtain ⟨h1, h2⟩ := hx hr
  obtain ⟨h3, h4⟩ := h2 hr
  have h5 := tgt_tgt (fun c => (SmallDiskStructure.agreesOn_j : (𝔅.𝒟 c).AgreesOn (Y c).j)) h1
  exact ⟨h3, h5, h4 h5⟩

end Main

/-! ## 5. An example -/

open Ellipsoid in
/-- **An example in which an interface pair is glued**: a building of height two over the ellipsoid `S³` with an interface pair, and a point `x = P(x)` with `0 < r`; the glued data over `x` are a
stable building, and it has height one. -/
theorem exists_isBuilding_glue_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y))
      (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (R : TargetProj L) (x : (GSp δ hB N) 0) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j),
      B.top = 1 ∧ Nonempty (IfacePair B) ∧ x ∈ tgtDom Neck.isCutoff_stdCutoff 𝔅 R hB ∧ tgt Neck.isCutoff_stdCutoff 𝔅 R hB x = x ∧ (∀ m, 0 < x.1 m) ∧
        (glueBuilding Neck.stdCutoff 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ ∧ (glueBuilding Neck.stdCutoff 𝔅 L hk x).top = 0 := by
  obtain ⟨δ, I, hI, Y, B, hB, -, -, -, -, -, h1, h2, -⟩ := exists_mapSpace_ellipsoid hb hirr
  obtain ⟨U, hU, h⟩ := exists_isBuilding_glueBuilding_tgt hB
  obtain ⟨𝔅, h𝔅⟩ := exists_buildingDisks hB hU
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB
  obtain ⟨R⟩ := nonempty_targetProj L
  obtain ⟨v₀, hv₀, -⟩ := exists_center 𝔅 L hB
  have hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have hc : Continuous fun s : ℝ => ((fun _ => s, 0, v₀) : (GSp δ hB N) 0) := (continuous_pi fun _ => continuous_id).prodMk continuous_const
  have h3 := (hc.tendsto 0).eventually (h 𝔅 h𝔅 L R Neck.isCutoff_stdCutoff fun y hy => congrArg Prod.snd (hv₀ y hy))
  obtain ⟨s, h4, hs⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨h5, h6, h7⟩ := h4 fun _ => (le_of_lt hs)
  refine ⟨δ, I, hI, Y, B, hB, N, 𝔅, L, R, _, hk, h1, h2, h5, h6, fun _ => hs, h7 hk (fun c i y _ => rfl) (fun z _ => Eventually.of_forall fun _ => rfl), ?_⟩
  change floorIndex (fun _ => s) B.top = 0
  refine (floorIndex_last (n := B.top) (r := fun _ => s)).trans ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ => (mem_Ioi.1 hs).ne'

end SFT
