import SFT.Building.InterleaveRead
import SFT.Orbit.StraightenSwap
import SFT.Perturbation.PieceLimitsMap
import SFT.Building.ConvergesFamConv
import SFT.Building.PiecesConverge

/-!
# Interleaving: the nodal pairs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.

* `nodeFlip`: the exchange of the two half-cylinders at a node, `(h^x, h^y) ↦ (h^y(-s, -t), h^x(-s, -t))`; `nodeLow_flip`, `nodeUp_flip`.
* **`InterleaveData.IsRead.eventually_rd`**: at the points of the part over `W_c` the reading of `(a₂, u₂)` is the reading of `z_c`.
* `InterleaveData.exists_node`: every nodal pair inside a floor of `B` lies in one of the parts.
* **`InterleaveData.IsRead.exists_nodes`**: the coordinates of `(a₂, u₂)` at the nodal pairs, and their limits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev _root_.Polyfold.GroupoidalCategory
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData CylEnd Building

/-! ## 1. The exchange of the two ends of a node -/

section Flip

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The exchange of the two half-cylinders at a node.** -/
theorem exists_nodeFlip : ∃ F : (orbitSc N δ h0 hmono) 0 → (orbitSc N δ h0 hmono) 0, Continuous F ∧ ∀ w,
    (∀ p, valP (F w) p = valN w (flipNP.symm p)) ∧ ∀ p, valN (F w) p = valP w (flipNP p) := by
  let R : (orbitSc N δ h0 hmono) 0 → (orbitSc N δ h0 hmono) 0 := fun w i => (if i = none then (-1 : ℝ) else 1) • w i
  have hR : Continuous R := continuous_pi fun i => (show Continuous fun w : (orbitSc N δ h0 hmono) 0 => w i from continuous_apply i).const_smul (if i = none then (-1 : ℝ) else 1)
  have h1 : ∀ w p, valP (R w) p = reflT (valP w p) := fun w p => crd_ext fun i => by
    rw [crd_reflT]
    simp only [valP, crd_ofCrd]
    exact congrFun (congrArg Subtype.val ((fnEquiv (modP δ h0 hmono) halfPos 0 (two_le_three_add 0)).map_smul _ (w i).1)) p
  have h2 : ∀ w p, valN (R w) p = reflT (valN w p) := fun w p => crd_ext fun i => by
    rw [crd_reflT]
    simp only [valN, crd_ofCrd]
    exact congrFun (congrArg Subtype.val ((fnEquiv (modN δ h0 hmono) halfNeg 0 (two_le_three_add 0)).map_smul _ (w i).2)) p
  refine ⟨fun w => R (flipSc N δ h0 hmono 0 w), hR.comp (flipSc N δ h0 hmono 0).continuous, fun w => ⟨fun p => ?_, fun p => ?_⟩⟩
  · rw [h1, valP_flipSc, reflT_reflT]
  · rw [h2, valN_flipSc, reflT_reflT]

/-- `(h^x, h^y) ↦ (h^y(-s, -t), h^x(-s, -t))`. -/
def nodeFlip (w : (orbitSc N δ h0 hmono) 0) : (orbitSc N δ h0 hmono) 0 := exists_nodeFlip.choose w

theorem continuous_nodeFlip : Continuous (nodeFlip (N := N) (δ := δ) (h0 := h0) (hmono := hmono)) := exists_nodeFlip.choose_spec.1

lemma flipNP_dnP (p : ℝ × ℝ) : flipNP (dnP p) = upP p := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change -(clampN p.1 : Iic (0 : ℝ)).1 = (clampP p.1 : Ici (0 : ℝ)).1
    exact neg_neg _
  · change -(((-p.2 : ℝ) : S1)) = ((p.2 : ℝ) : S1)
    rw [AddCircle.coe_neg, neg_neg]

theorem valP_nodeFlip (w : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : valP (nodeFlip w) (upP p) = valN w (dnP p) := by
  rw [nodeFlip, (exists_nodeFlip.choose_spec.2 w).1, ← flipNP_dnP, Homeomorph.symm_apply_apply]

theorem valN_nodeFlip (w : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : valN (nodeFlip w) (dnP p) = valP w (upP p) := by
  rw [nodeFlip, (exists_nodeFlip.choose_spec.2 w).2, flipNP_dnP]

theorem nodeX_flip (b : Tgt N) (w : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : nodeX b (nodeFlip w) p = nodeY b w p := by rw [nodeX, nodeY, valP_nodeFlip]

theorem nodeY_flip (b : Tgt N) (w : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : nodeY b (nodeFlip w) p = nodeX b w p := by rw [nodeX, nodeY, valN_nodeFlip]

theorem nodeZ_flip (β : ℝ → ℝ) (a : ℂ) (b : Tgt N) (w : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : nodeZ β a b (nodeFlip w) p = nodeZ β a b w (glLength a - p.1, glTwist a - p.2) := by
  simp only [nodeZ, nodeX_flip, nodeY_flip]
  rw [add_comm, show glLength a - p.1 - glLength a / 2 = -(p.1 - glLength a / 2) by ring, neg_neg, sub_sub_cancel, sub_sub_cancel]

theorem nodeLow_flip (β : ℝ → ℝ) (a : ℂ) (b : Tgt N) (w : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : nodeLow β a b (nodeFlip w) p = nodeUp β a b w p := by
  rw [nodeLow, nodeUp, nodeX_flip, nodeZ_flip]

theorem nodeUp_flip (β : ℝ → ℝ) (a : ℂ) (b : Tgt N) (w : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : nodeUp β a b (nodeFlip w) p = nodeLow β a b w p := by
  rw [nodeLow, nodeUp, nodeY_flip, nodeZ_flip, sub_sub_cancel, sub_sub_cancel]

/-- The element at a node is determined by the values on the discs. -/
theorem node_ext {b b' : Tgt N} {w w' : (orbitSc N δ h0 hmono) 0} (hb : b = b') (hx : ∀ p : ℝ × ℝ, 0 ≤ p.1 → nodeX b w p = nodeX b' w' p) (hy : ∀ p : ℝ × ℝ, 0 ≤ p.1 → nodeY b w p = nodeY b' w' p) : w = w' := by
  subst hb
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · obtain ⟨p, hp, rfl, -⟩ := exists_upP z
    exact add_left_cancel (hx p hp)
  · obtain ⟨p, hp, h⟩ : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ dnP p = z := by
      obtain ⟨p, hp, h, -⟩ := exists_upP (flipNP z)
      exact ⟨p, hp, flipNP.injective ((flipNP_dnP p).trans h)⟩
    rw [← h]
    exact add_left_cancel (hy p hp)

end Flip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace InterleaveData

variable {K S : Type} [Finite K] {𝒰 : Ultrafilter ℕ} {z : K → ℕ → Building H 3 (δ.δ 0).δ} {col : S → orbits H} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D : InterleaveData 𝒰 z col hβ} {βs : ℕ → Building H 3 (δ.δ 0).δ} {C₀ : FamConv D.𝓕 D.L β D.v₀ (𝒰 : Filter ℕ) βs}
  {γ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → EmbeddedLoop E Q} {τ : ∀ (s : S) (i : ℕ), ColumnData D.B (D.U s) D.𝓕.𝔅 (gluePar (C₀.pp i).1) (D.str C₀ i) → ℝ}
  {a₂ : ∀ i, (C₀.srf i).S → ℝ} {u₂ : ∀ i, (C₀.srf i).S → Q}

/-- **The reading on the part over `W_c`.** -/
theorem IsRead.eventually_rd (h : D.IsRead C₀ γ τ a₂ u₂) (c : K) : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ y ∉ (D.C c).punct, y ∈ MultiDisks.dom (D.𝓕' c).𝔅.𝒟 (gluePar ((D.conv c).pp i).1) → D.ε c y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (C₀.pp i).1) →
    C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) (D.ε c y) = (D.𝓕' c).readMap (δ := δ) (hB := D.hC c) (D.L.restr D.hL (D.hR c) (D.hC c)) ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i) y := by
  filter_upwards [h.part c, (D.conv c).eventually_dom] with i h1 h2 y hy hy1 hy2
  obtain ⟨Φ, h3, -, t, h4, h5⟩ := h1
  refine rdH_eq h4 h5 (h3.proj y hy1 hy2) rfl fun h6 => hy ?_
  exact ((isShape_withAngles (D.𝓕' c).𝔅 ((D.conv c).pp i).1.2.2).proj_mem_glue_punct ((D.𝓕' c).agrees_parO _) (admissible_withAngles h2) ((D.𝓕' c).𝔅.free_subset_core _) hy1).1 h6

variable (D) in
/-- **Every nodal pair inside a floor lies in one of the parts.** -/
theorem exists_node (e : FloorNode D.B) : ∃ (c : K) (p : FloorNode (D.C c)), (D.removal c).resNode p = e := by
  have hB := D.hB
  -- the nodal points inside the floors do not lie on trivial cylinders
  have h1 : ∀ x ∈ e.1, ∃ c, x ∈ D.W c ∧ D.B.Kept (D.W c) (D.B.floor x) := fun x hx => by
    have hn : x ∈ (NodedSurface.sigma D.Y).nodalPts := ⟨e.1, e.2.1, hx⟩
    have ht : ¬ D.B.IsTrivialCyl x := fun ht => by
      obtain ⟨-, w, hw, w', hw', -, hsp, -⟩ := ht
      have h2 : x ∈ ({w, w'} : Set _) := hsp ▸ ⟨Or.inr hn, mem_connectedComponent⟩
      rcases h2 with rfl | rfl
      · exact e.2.2 _ hx (Or.inl hw)
      · exact e.2.2 _ hx (Or.inr hw')
    rcases D.placed.cover x with ⟨c, hc⟩ | ⟨s, hs⟩
    · exact ⟨c, hc, x, hc, rfl, ht⟩
    · exact absurd (D.placed.col_trivial s x hs) ht
  have hne : D.B.IsNode (nodeL e) (nodeR e) := ⟨node_mem e, FloorNode.floor_eq hB.isShape e⟩
  obtain ⟨c, h2, h3⟩ := h1 _ (nodeL_mem e)
  obtain ⟨c', h4, h5⟩ := h1 _ (nodeR_mem e)
  obtain rfl : c = c' := by
    by_contra hc
    exact disjoint_left.1 (D.placed.disj c c' hc) ((D.placed.range c).node _ _ hne h2) h4
  have hD := (D.removal c).drop
  obtain ⟨y, hy⟩ : nodeL e ∈ range (D.ε c) := hD.range.symm ▸ ⟨h2, hB.floor_le _, h3⟩
  obtain ⟨y', hy'⟩ : nodeR e ∈ range (D.ε c) := hD.range.symm ▸ ⟨h4, hB.floor_le _, h5⟩
  have h6 : (D.C c).IsNode y y' := (hD.node y y').2 (by rw [hy, hy']; exact ⟨node_mem e, hne.2⟩)
  refine ⟨c, ⟨s(y, y'), h6.1, fun w hw => ?_⟩, Subtype.ext ?_⟩
  · rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact fun h => nodeL_notMem e (hy ▸ ((D.hR c).punct _).2 h)
    · exact fun h => nodeR_notMem e (hy' ▸ ((D.hR c).punct _).2 h)
  · change s(D.ε c y, D.ε c y') = e.1
    rw [hy, hy', node_mk]

/-- The points of the discs at a nodal pair inside a floor lie in the glued surface. -/
theorem node_mem_dom {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} (𝔅 : BuildingDisks B) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (e : FloorNode B) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (h : x.2.1 e ≠ 0 → p.1 < glLength (x.2.1 e)) : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (.inr e, b))) p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
  by_cases h0 : x.2.1 e = 0
  · obtain ⟨c, y, h1, -, h2⟩ := pair_piece hx (.inr e) b
    rw [h1, polar_chart 𝔅 y p hB]
    have hz : ‖expPolar p‖ ≤ 1 := mem_closedBall_zero_iff.1 (expPolar_mem_ball hp)
    refine (SmallDiskStructure.mem_dom_iff (SmallDiskStructure.pt_mem_cdisk hz hz)).2 fun h3 => absurd ?_ h3
    rw [h2, show pairGl x (.inr e) = 0 from h0, gluingConst_zero]
  · exact polar_mem_dom hx h0 hp (h h0)

theorem node_mem_dom_zero {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} (𝔅 : BuildingDisks B) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (e : FloorNode B) (b : Bool)
    (h : x.2.1 e = 0) : pairPt (B := B) (.inr e, b) ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
  obtain ⟨c, y, h1, -, h2⟩ := pair_piece hx (.inr e) b
  rw [h1]
  refine (MultiDisks.nodal_mem_dom_iff (mem_nodalPts_sigma.2 y.2)).2 ?_
  rw [MultiPar.at_mk, h2, show pairGl x (.inr e) = 0 from h, gluingConst_zero]

/-- **The coordinates of `(a₂, u₂)` at the nodal pairs.** -/
theorem IsRead.exists_nodes (h : D.IsRead C₀ γ τ a₂ u₂) :
    ∃ hn : ℕ → FloorNode D.B → (nvSc D.N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0, (∀ e, Tendsto (fun i => hn i e) (𝒰 : Filter ℕ) (𝓝 (ndIn D.𝓕.𝔅 D.L D.hB e (D.𝓕.pZero D.N D.hB D.v₀).1))) ∧
      (∀ᶠ i in (𝒰 : Filter ℕ), ∀ e : FloorNode D.B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (C₀.a i e ≠ 0 → p.1 < glLength (C₀.a i e)) →
        C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (nodeL e)) p) = nodeLow β (C₀.a i e) (hn i e).1 (hn i e).2 p ∧
        C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (nodeR e)) p) = nodeUp β (C₀.a i e) (hn i e).1 (hn i e).2 p) ∧
      ∀ᶠ i in (𝒰 : Filter ℕ), ∀ e : FloorNode D.B, C₀.a i e = 0 → C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) (nodeL e) = (hn i e).1 ∧
        C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) (nodeR e) = (hn i e).1 := by
  have hfin : Finite (FloorNode D.B) := inferInstance
  suffices H : ∀ e : FloorNode D.B, ∃ hn : ℕ → (nvSc D.N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0, Tendsto hn (𝒰 : Filter ℕ) (𝓝 (ndIn D.𝓕.𝔅 D.L D.hB e (D.𝓕.pZero D.N D.hB D.v₀).1)) ∧
      ∀ᶠ i in (𝒰 : Filter ℕ), (∀ p : ℝ × ℝ, 0 ≤ p.1 → (C₀.a i e ≠ 0 → p.1 < glLength (C₀.a i e)) →
        C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (nodeL e)) p) = nodeLow β (C₀.a i e) (hn i).1 (hn i).2 p ∧
        C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (nodeR e)) p) = nodeUp β (C₀.a i e) (hn i).1 (hn i).2 p) ∧
      (C₀.a i e = 0 → C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) (nodeL e) = (hn i).1 ∧ C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) (nodeR e) = (hn i).1) by
    choose hn h1 h2 using H
    have h3 := eventually_all.2 h2
    exact ⟨fun i e => hn e i, h1, h3.mono fun i h e => (h e).1, h3.mono fun i h e => (h e).2⟩
  intro e
  obtain ⟨c, p, rfl⟩ := D.exists_node e
  set e := (D.removal c).resNode p with he
  have hR := D.hR c
  have hl : ∀ y ∈ p.1, ∀ q : ℝ × ℝ, 0 ≤ q.1 → D.ε c ((NodedSurface.sigma (D.Y' c)).polar ((D.𝓕' c).𝔅.chart y) q) = (NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (D.ε c y)) q ∧
      (NodedSurface.sigma (D.Y' c)).polar ((D.𝓕' c).𝔅.chart y) q ∉ (D.C c).punct := fun y hy q hq =>
    ⟨DiscRestr.polar (D.disc c) (.inr ⟨p.1, p.2.1, hy⟩) hq, notMem_punct_end ⟨p.1, p.2.1, hy⟩ (p.2.2 y hy) (mem_closedBall_zero_iff.1 (expPolar_mem_ball hq))⟩
  -- the two points of the pair
  have hs : s(D.ε c (nodeL p), D.ε c (nodeR p)) = s(nodeL e, nodeR e) := by
    rw [node_mk, he]
    change _ = p.1.map (D.ε c)
    rw [← node_mk p, Sym2.map_mk]
  have hm : ∀ b, pairPt (B := D.C c) (.inr p, b) ∈ p.1 := fun b => by
    cases b
    · exact nodeL_mem p
    · exact nodeR_mem p
  have hb : ∀ b, ∃ b', D.ε c (pairPt (B := D.C c) (.inr p, b)) = pairPt (B := D.B) (.inr e, b') := fun b => by
    rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · cases b
      · exact ⟨false, e1⟩
      · exact ⟨true, e2⟩
    · cases b
      · exact ⟨true, e1⟩
      · exact ⟨false, e2⟩
  -- the readings
  have hrd : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ (b : Bool) (q : ℝ × ℝ), 0 ≤ q.1 → (C₀.a i e ≠ 0 → q.1 < glLength (C₀.a i e)) →
      C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (D.ε c (pairPt (.inr p, b)))) q) =
        (D.𝓕' c).readMap (δ := δ) (hB := D.hC c) (D.L.restr D.hL (D.hR c) (D.hC c)) ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i) ((NodedSurface.sigma (D.Y' c)).polar ((D.𝓕' c).𝔅.chart (pairPt (.inr p, b))) q) := by
    filter_upwards [h.eventually_rd c, h.par c, C₀.eventually_dom, (D.conv c).eventually_dom] with i r1 r2 d1 d2 b q hq hq'
    obtain ⟨b', hb'⟩ := hb b
    have e₀ := hl _ (hm b) q hq
    rw [← e₀.1]
    refine r1 _ e₀.2 (node_mem_dom (D.𝓕' c).𝔅 d2 p b hq fun h0 => ?_) ?_
    · have h1 : ((D.conv c).pp i).1.2.1 p = C₀.a i e := r2 p
      rw [h1] at h0 ⊢
      exact hq' h0
    · rw [e₀.1, hb']
      exact node_mem_dom D.𝓕.𝔅 d1 e b' hq hq'
  have hrd0 : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ b : Bool, C₀.a i e = 0 → C₀.rdH i (C₀.r i) (a₂ i) (u₂ i) (D.ε c (pairPt (.inr p, b))) =
        (D.𝓕' c).readMap (δ := δ) (hB := D.hC c) (D.L.restr D.hL (D.hR c) (D.hC c)) ((D.conv c).pp i) ((D.conv c).a' i) ((D.conv c).u' i) (pairPt (.inr p, b)) := by
    filter_upwards [h.eventually_rd c, h.par c, C₀.eventually_dom, (D.conv c).eventually_dom] with i r1 r2 d1 d2 b h0
    obtain ⟨b', hb'⟩ := hb b
    refine r1 _ (p.2.2 _ (hm b)) (node_mem_dom_zero (D.𝓕' c).𝔅 d2 p b ((r2 p).trans h0)) ?_
    rw [hb']
    exact node_mem_dom_zero D.𝓕.𝔅 d1 e b' h0
  have hlim := (D.conv c).hn_lim p
  -- the maps of the two limits
  have mz : ∀ y ∉ (D.C c).punct, mapOf δ (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀) y = mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ (D.ε c y) :=
    fun y hy => (D.hR c).mapOf_resZ (D.hC c) D.hB (D.disc c) (D.L.loopRestr D.hL (D.hR c) (D.hC c)) (D.κ c) D.v₀ hy
  have mL : ∀ q : ℝ × ℝ, 0 ≤ q.1 → nodeX (mapOf δ (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀) (nodeL p)) (nodeH (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) (node_mem p) (nodeL_notMem p) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀)) q =
      mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (D.ε c (nodeL p))) q) := fun q hq => by
    rw [← mapOf_nodeX (D.𝓕' c).𝔅 _ (node_mem p) (nodeL_notMem p) _ hq, mz _ (hl _ (nodeL_mem p) q hq).2, (hl _ (nodeL_mem p) q hq).1]
  have mR : ∀ q : ℝ × ℝ, 0 ≤ q.1 → nodeY (mapOf δ (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀) (nodeL p)) (nodeH (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) (node_mem p) (nodeL_notMem p) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀)) q =
      mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart (D.ε c (nodeR p))) q) := fun q hq => by
    rw [← mapOf_nodeY (D.𝓕' c).𝔅 _ (node_mem p) (nodeL_notMem p) _ hq, mz _ (hl _ (nodeR_mem p) q hq).2, (hl _ (nodeR_mem p) q hq).1]
  rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have hv : mapOf δ (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀) (nodeL p) = mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ (nodeL e) := (mz _ (nodeL_notMem p)).trans (congrArg _ e1)
    refine ⟨fun i => (D.conv c).hn i p, ?_, ?_⟩
    · refine hlim.trans_eq (congrArg _ (Prod.ext hv (node_ext hv (fun q hq => ?_) fun q hq => ?_)))
      · exact (mL q hq).trans ((congrArg (fun x => mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart x) q)) e1).trans (mapOf_nodeX D.𝓕.𝔅 D.L (node_mem e) (nodeL_notMem e) D.v₀ hq))
      · exact (mR q hq).trans ((congrArg (fun x => mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart x) q)) e2).trans (mapOf_nodeY D.𝓕.𝔅 D.L (node_mem e) (nodeL_notMem e) D.v₀ hq))
    · filter_upwards [hrd, hrd0, (D.conv c).node, (D.conv c).node_zero, h.par c] with i r1 r2 r3 r4 r5
      have r4 := r4 p
      have r3 := r3 p
      rw [r5 p] at r4
      rw [r5 p] at r3
      refine ⟨fun q hq hq' => ?_, fun h0 => ?_⟩
      · rw [← e1, ← e2]
        exact ⟨(r1 false q hq hq').trans (r3 q hq hq').1, (r1 true q hq hq').trans (r3 q hq hq').2⟩
      · rw [← e1, ← e2]
        exact ⟨(r2 false h0).trans (r4 h0).1, (r2 true h0).trans (r4 h0).2⟩
  · have hv : mapOf δ (D.𝓕' c).𝔅 (D.L.restr D.hL (D.hR c) (D.hC c)) (D.hC c) ((D.hR c).resZ (D.hC c) D.hB (D.κ c) D.v₀) (nodeL p) = mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ (nodeL e) := (mz _ (nodeL_notMem p)).trans ((congrArg _ e1).trans (mapOf_node D.𝓕.𝔅 D.L (node_mem e) (nodeL_notMem e) D.v₀))
    refine ⟨fun i => (((D.conv c).hn i p).1, nodeFlip ((D.conv c).hn i p).2), ?_, ?_⟩
    · refine (((continuous_fst.tendsto _).comp hlim).prodMk_nhds ((continuous_nodeFlip.tendsto _).comp ((continuous_snd.tendsto _).comp hlim))).trans_eq (congrArg _ (Prod.ext hv (node_ext hv (fun q hq => ?_) fun q hq => ?_)))
      · exact (nodeX_flip _ _ q).trans ((mR q hq).trans ((congrArg (fun x => mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart x) q)) e2).trans (mapOf_nodeX D.𝓕.𝔅 D.L (node_mem e) (nodeL_notMem e) D.v₀ hq)))
      · exact (nodeY_flip _ _ q).trans ((mL q hq).trans ((congrArg (fun x => mapOf δ D.𝓕.𝔅 D.L D.hB D.v₀ ((NodedSurface.sigma D.Y).polar (D.𝓕.𝔅.chart x) q)) e1).trans (mapOf_nodeY D.𝓕.𝔅 D.L (node_mem e) (nodeL_notMem e) D.v₀ hq)))
    · filter_upwards [hrd, hrd0, (D.conv c).node, (D.conv c).node_zero, h.par c] with i r1 r2 r3 r4 r5
      have r4 := r4 p
      have r3 := r3 p
      rw [r5 p] at r4
      rw [r5 p] at r3
      refine ⟨fun q hq hq' => ?_, fun h0 => ?_⟩
      · rw [← e1, ← e2, nodeLow_flip, nodeUp_flip]
        exact ⟨(r1 true q hq hq').trans (r3 q hq hq').2, (r1 false q hq hq').trans (r3 q hq hq').1⟩
      · rw [← e1, ← e2]
        exact ⟨(r2 true h0).trans (r4 h0).2, (r2 false h0).trans (r4 h0).1⟩

end InterleaveData

end SFT
