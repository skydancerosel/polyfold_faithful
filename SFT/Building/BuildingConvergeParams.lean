import SFT.Building.BuildingConvergeFamily
import SFT.Building.BuildingClosure
import SFT.Building.BuildingInvariants

/-!
# Convergence in the coordinates of a chart is convergence in the space of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Theorem 3.4; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and
Proposition 4.9.

* `glueAt_coords`: the glued map, read on the core, on the necks and at the free punctures.
* **`ChartConv.nonempty_of_params`**: glued buildings for parameters which tend to the centre converge in the coordinates of the chart.
* **`tendsto_orbitTop_iff`**: a sequence of buildings converges to the building at the centre of a full chart in the topology of the space of buildings if and only if it converges in the coordinates of
  the chart.
* `exists_chartConv_ellipsoid`: over the ellipsoid there are such sequences of buildings of height one which converge to a building of height two.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

/-! ## 1. The glued map in the coordinates -/

section Coords

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
include hβ hx

/-- A disc at a special point which does not belong to a glued pair contains no points of the discs of the glued pairs. -/
theorem offGlued_polar {a : (NodedSurface.sigma Y).S} (ha : a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (h : ∀ j b, pairPt (B := B) (j, b) = a → pairGl x j = 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    OffGlued 𝔅 x ((NodedSurface.sigma Y).polar (𝔅.chart a) p) := fun j hj b hq =>
  Set.disjoint_left.1 (𝔅.disjoint_disc ha (pairPt_mem _) fun e => hj (h j b e.symm)) (polar_mem_disc (𝔅.chart a) hp) hq

/-- **The glued map in the coordinates**, up to the shifts of the floors, if the necks are longer than `6`. -/
theorem glueAt_coords (hlen : ∀ j, pairGl x j ≠ 0 → 6 < glLength (pairGl x j)) {w : (NodedSurface.sigma Y).S → Tgt N}
    (hw : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x q = tShift (gluedShift x.1 (flo hB q)) (w q)) :
    (∀ y ∉ deep 𝔅 hB 2, y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) ∧ mapOf δ 𝔅 L hB x.2.2 y = w y) ∧
    (∀ z : IfacePair B, IsIfaceVal β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) ((ZSp.par x.2.2).1 z) (ifaceH 𝔅 L hB z x.2.2)
      (fun ζ => w ((𝔅.chart z.1.1).symm ζ)) (fun ζ => w ((𝔅.chart z.1.2).symm ζ))) ∧
    (∀ e : FloorNode B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (x.2.1 e ≠ 0 → p.1 < glLength (x.2.1 e)) →
      w ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = nodeLow β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p ∧
      w ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = nodeUp β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p) ∧
    (∀ e : FloorNode B, x.2.1 e = 0 → w (nodeL e) = (ndIn 𝔅 L hB e x).1 ∧ w (nodeR e) = (ndIn 𝔅 L hB e x).1) ∧
    ∀ z : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → w ((NodedSurface.sigma Y).polar (𝔅.chart z.1) p) = frStd L z.1 ((ZSp.par x.2.2).2 z) p + halfP (freeH 𝔅 L hB z x.2.2) (upP p) := by
  -- off the glued necks
  have off : ∀ q, OffGlued 𝔅 x q → q ∉ B.punct → q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) ∧ mapOf δ 𝔅 L hB x.2.2 q = w q := fun q hq hqp => by
    have hd := MultiDisks.core_subset_dom ((offGlued_iff hx).1 hq)
    exact ⟨hd, tShift_injective _ ((glueAt_off hβ hk hx hq hqp).symm.trans (hw q hd hqp))⟩
  have hmem : ∀ j b, pairPt (B := B) (j, b) ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun j b => pairPt_mem _
  have uniq : ∀ {j j' : IfacePair B ⊕ FloorNode B} {b b' : Bool}, pairPt (B := B) (j, b) = pairPt (j', b') → j = j' := fun h => congrArg Prod.fst (pairPt_injective hB h)
  have np : ∀ {a : (NodedSurface.sigma Y).S}, a ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts → ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart a) p ∉ B.punct :=
    fun ha p hp h => (𝔅.isDisk hB ((mem_pts_iff hB).2 ha)).polar_notMem hp ((mem_pts_iff hB).2 (Or.inl h))
  have fl : ∀ j b {p : ℝ × ℝ}, 0 ≤ p.1 → flo hB ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (B := B) (j, b))) p) = flo hB (pairPt (B := B) (j, b)) :=
    fun j b p hp => flo_polar 𝔅 hB ((mem_pts_iff hB).2 (pairPt_mem _)) hp
  have val : ∀ j b {p : ℝ × ℝ}, pairGl x j ≠ 0 → 0 ≤ p.1 → p.1 < glLength (pairGl x j) → glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (B := B) (j, b))) p) =
      tShift (gluedShift x.1 (flo hB (pairPt (B := B) (j, b)))) (w ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (B := B) (j, b))) p)) := fun j b p h0 hp hp' =>
    (hw _ (polar_mem_dom hx h0 hp hp') (np (hmem j b) hp)).trans (by rw [fl j b hp])
  have hR : ∀ e, flo hB (nodeR e) = flo hB (nodeL e) := fun e => Fin.ext (notMem_punct_of_node hB (node_mem e) (nodeL_notMem e)).2.symm
  -- the necks at the interfaces
  have il : ∀ z, x.1 (ifaceIdx hB z) ≠ 0 → ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → p.1 < glLength (pairGl x (.inl z)) →
      w ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) = ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p := fun z h0 p hp hp' => by
    have h1 := (glueAt_iface (𝔅 := 𝔅) (L := L) hβ hk hx z h0 hp hp').1
    have h2 := val (.inl z) false ((pairGl_iface_ne hx).2 h0) hp hp'
    rw [show flo hB (pairPt (B := B) (.inl z, false)) = (ifaceIdx hB z).castSucc from Fin.ext rfl] at h2
    exact tShift_injective _ (h2.symm.trans h1)
  have iu : ∀ z, x.1 (ifaceIdx hB z) ≠ 0 → ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → p.1 < glLength (pairGl x (.inl z)) →
      tShift (expProfile (x.1 (ifaceIdx hB z))) (w ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p)) =
        ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2)
          (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2) := fun z h0 p hp hp' => by
    have h1 := (glueAt_iface (𝔅 := 𝔅) (L := L) hβ hk hx z h0 hp hp').2
    have h2 := val (.inl z) true ((pairGl_iface_ne hx).2 h0) hp hp'
    rw [show flo hB (pairPt (B := B) (.inl z, true)) = (ifaceIdx hB z).succ from Fin.ext z.2.2, (gluedShift_succ _).2 h0, ← tShift_tShift] at h2
    exact tShift_injective _ (h2.symm.trans h1)
  have nn : ∀ e, x.2.1 e ≠ 0 → ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → p.1 < glLength (x.2.1 e) →
      w ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p ∧
      w ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 (glLength (x.2.1 e) - p.1, glTwist (x.2.1 e) - p.2) := fun e h0 p hp hp' => by
    obtain ⟨h1, h2⟩ := glueAt_node hβ hk hx (𝔅 := 𝔅) (L := L) e h0 hp hp'
    have h3 := val (.inr e) false h0 hp hp'
    have h4 := val (.inr e) true h0 hp hp'
    rw [show flo hB (pairPt (B := B) (.inr e, true)) = flo hB (nodeL e) from hR e] at h4
    exact ⟨tShift_injective _ (h3.symm.trans h1), tShift_injective _ (h4.symm.trans h2)⟩
  have offI : ∀ z b, x.1 (ifaceIdx hB z) = 0 → ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → OffGlued 𝔅 x ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (B := B) (.inl z, b))) p) := fun z b h0 p hp =>
    offGlued_polar hβ hx (hmem _ _) (fun j b' e => by rw [uniq e]; by_contra h; exact (pairGl_iface_ne hx).1 h h0) hp
  have offN : ∀ e b, x.2.1 e = 0 → ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → OffGlued 𝔅 x ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (B := B) (.inr e, b))) p) := fun e b h0 p hp =>
    offGlued_polar hβ hx (hmem _ _) (fun j b' e' => by rw [uniq e']; exact h0) hp
  refine ⟨fun y hy => ?_, fun z => ⟨fun h0 p hp => ?_, fun h0 p hp hp' => ?_, fun h0 p hp hp' => ?_⟩, fun e p hp hp' => ?_, fun e h0 => ?_, fun z p hp => ?_⟩
  · -- the core
    have hyp : y ∉ B.punct := fun h => hy (mem_of_mem_nhds (deep_mem_nhds 𝔅 hB (s₀ := 2) ((mem_pts_iff hB).2 (Or.inl h))))
    by_cases ho : OffGlued 𝔅 x y
    · exact off y ho hyp
    rw [OffGlued] at ho
    push Not at ho
    obtain ⟨j, h0, b, hd⟩ := ho
    have hne : y ≠ pairPt (j, b) := fun h => hy (h ▸ mem_of_mem_nhds (deep_mem_nhds 𝔅 hB (s₀ := 2) ((mem_pts_iff hB).2 (hmem j b))))
    obtain ⟨p, hp, rfl⟩ := (𝔅.isDisk hB ((mem_pts_iff hB).2 (hmem j b))).exists_polar hd hne
    have hp2 : p.1 < 2 := by
      by_contra h
      refine hy (mem_iUnion₂.2 ⟨_, (endSystem δ hB).finite_pts.mem_toFinset.2 ((mem_pts_iff hB).2 (hmem j b)), expPolar p, ?_, rfl⟩)
      rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_exp]
      nlinarith [Real.pi_pos, not_lt.1 h]
    have h6 := hlen j h0
    refine ⟨polar_mem_dom hx h0 hp (by linarith), ?_⟩
    rcases j with z | e
    · have hr := (pairGl_iface_ne hx).1 h0
      cases b
      · refine (mapOf_lower 𝔅 L z x.2.2 hp).trans (Eq.trans ?_ (il z hr hp (by linarith)).symm)
        have b1 : β (p.1 - glLength (pairGl x (.inl z)) / 2) = 1 := hβ.one_of_le _ (by linarith)
        have b2 : β (-(p.1 - glLength (pairGl x (.inl z)) / 2)) = 0 := hβ.zero_of_ge (by linarith)
        rw [ifNeck, show parGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) = pairGl x (.inl z) from rfl, b1, b2, one_smul, zero_smul, add_zero]
        rfl
      · refine (mapOf_upper 𝔅 L z x.2.2 hp).trans (tShift_injective (expProfile (x.1 (ifaceIdx hB z))) (Eq.trans ?_ (iu z hr hp (by linarith)).symm))
        have b1 : β (glLength (pairGl x (.inl z)) - p.1 - glLength (pairGl x (.inl z)) / 2) = 0 := hβ.zero_of_ge (by linarith)
        have b2 : β (-(glLength (pairGl x (.inl z)) - p.1 - glLength (pairGl x (.inl z)) / 2)) = 1 := hβ.one_of_le _ (by linarith)
        rw [ifNeck, show parGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) = pairGl x (.inl z) from rfl]
        simp only [b1, b2, one_smul, zero_smul, zero_add, sub_sub_cancel]
        rfl
    · have h6' : 6 < glLength (x.2.1 e) := h6
      obtain ⟨h1, h2⟩ := nn e h0 hp (by linarith)
      have b1 : β (p.1 - glLength (x.2.1 e) / 2) = 1 := hβ.one_of_le _ (by linarith)
      have b2 : β (-(p.1 - glLength (x.2.1 e) / 2)) = 0 := hβ.zero_of_ge (by linarith)
      have b3 : β (glLength (x.2.1 e) - p.1 - glLength (x.2.1 e) / 2) = 0 := hβ.zero_of_ge (by linarith)
      have b4 : β (-(glLength (x.2.1 e) - p.1 - glLength (x.2.1 e) / 2)) = 1 := hβ.one_of_le _ (by linarith)
      cases b
      · refine (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp).trans (Eq.trans ?_ h1.symm)
        simp only [nodeZ, b1, b2, one_smul, zero_smul, add_zero]
        rfl
      · refine (mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp).trans (Eq.trans ?_ h2.symm)
        simp only [nodeZ, b3, b4, one_smul, zero_smul, zero_add, sub_sub_cancel]
        rfl
  · exact ⟨(off _ (offI z false h0 hp) (np (hmem (.inl z) false) hp)).2.symm.trans (mapOf_lower 𝔅 L z x.2.2 hp),
      (off _ (offI z true h0 hp) (np (hmem (.inl z) true) hp)).2.symm.trans (mapOf_upper 𝔅 L z x.2.2 hp)⟩
  · exact il z h0.ne' hp hp'
  · change 0 < p.1 at hp
    change p.1 < glLength (pairGl x (.inl z)) at hp'
    refine (il z h0.ne' hp.le hp').trans (Eq.trans ?_ (iu z h0.ne' (p := (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2)) (by simp only; linarith) (by simp only; linarith)).symm)
    simp only [sub_sub_cancel]
  · by_cases h0 : x.2.1 e = 0
    · rw [nodeLow, nodeUp, if_pos h0, if_pos h0]
      exact ⟨(off _ (offN e false h0 hp) (np (hmem (.inr e) false) hp)).2.symm.trans (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp),
        (off _ (offN e true h0 hp) (np (hmem (.inr e) true) hp)).2.symm.trans (mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp)⟩
    · rw [nodeLow, nodeUp, if_neg h0, if_neg h0]
      exact nn e h0 hp (hp' h0)
  · have hc : ∀ b, OffGlued 𝔅 x (pairPt (B := B) (.inr e, b)) := fun b j hj b' hq => by
      by_cases h : pairPt (B := B) (.inr e, b) = pairPt (j, b')
      · rw [← uniq h] at hj; exact hj h0
      · exact Set.disjoint_left.1 (𝔅.disjoint_disc (hmem _ _) (hmem _ _) h) (𝔅.mem_disc (hmem _ _)) hq
    exact ⟨(off _ (hc false) (nodeL_notMem e)).2.symm, (off _ (hc true) (nodeR_notMem e)).2.symm.trans (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2)⟩
  · refine (off _ (offGlued_polar hβ hx (Or.inl (PEnd.pt_mem (.inr (.inr z)))) (fun j b e => ?_) hp) (np (Or.inl (PEnd.pt_mem (.inr (.inr z)))) hp)).2.symm.trans (mapOf_free 𝔅 L hB z x.2.2 hp)
    rcases j with z' | e'
    · cases b
      · exact absurd (PEnd.pt_injective hB (a₁ := .inr (.inr z)) (a₂ := .inl z') e.symm) (by simp)
      · exact absurd (PEnd.pt_injective hB (a₁ := .inr (.inr z)) (a₂ := .inr (.inl z')) e.symm) (by simp)
    · have h1 : pairPt (B := B) (.inr e', b) ∈ B.punct := e ▸ PEnd.pt_mem (.inr (.inr z))
      cases b
      · exact absurd h1 (nodeL_notMem e')
      · exact absurd h1 (nodeR_notMem e')

end Coords

/-! ## 2. Glued buildings which tend to the centre -/

/-- If properties `P k i` hold for every `k` for all large `i`, then `P (φ i) i` holds for large `i`, for some `φ` which tends to infinity. -/
theorem exists_seq_of_forall_eventually {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ i in atTop, P k i) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᶠ i in atTop, P (φ i) i := by
  classical
  let φ : ℕ → ℕ := fun i => Nat.findGreatest (fun k => P k i) i
  refine ⟨φ, tendsto_atTop.2 fun k => ?_, ?_⟩
  · filter_upwards [h k, eventually_ge_atTop k] with i h1 h2 using Nat.le_findGreatest h2 h1
  · filter_upwards [h 0] with i h1 using Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le _) h1


section Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0}

/-- Maps on glued surfaces with the same parameters. -/
theorem MultiDisks.exists_transport (𝒟 : MultiDisks Y) {m m' : MultiPar Y} (em : m = m') {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S} (ek : k = k') (hk : ∀ c, (𝒟 c).AgreesOn (k c))
    (hk' : ∀ c, (𝒟 c).AgreesOn (k' c)) (a : (𝒟.glued m hk).S → ℝ) (u : (𝒟.glued m hk).S → Q) :
    ∃ (a' : (𝒟.glued m' hk').S → ℝ) (u' : (𝒟.glued m' hk').S → Q), ∀ q, a' (𝒟.proj m' hk' q) = a (𝒟.proj m hk q) ∧ u' (𝒟.proj m' hk' q) = u (𝒟.proj m hk q) := by
  subst em ek
  exact ⟨a, u, fun _ => ⟨rfl, rfl⟩⟩

end Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The necks get long.** -/
theorem eventually_long (X : ChartData δ) {ι : Type*} {l : Filter ι} {p : ι → X.Sp 0} (hp : Tendsto p l (𝓝 X.center)) : ∀ᶠ i in l, ∀ j, pairGl (p i).1 j ≠ 0 → 6 < glLength (pairGl (p i).1 j) := by
  have h1 : ∀ j, Tendsto (fun y : X.Sp 0 => pairGl y.1 j) (𝓝 X.center) (𝓝 0) := fun j => by
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    have h2 : GlueTendsto 𝒰 (fun y : X.Sp 0 => y.1) X.center.1 := .of_tendsto ((continuous_fst.tendsto X.center).comp h𝒰)
    have h3 := h2.glPar (ChartData.mem_glueDom X.center_mem) s(pairPt (j, false), pairPt (j, true))
    have h4 : glPar X.center.1 s(pairPt (j, false), pairPt (j, true)) = 0 := by
      rw [← pairGl_eq]
      rcases j with z | e
      · exact orbitGluing_zero _ _ _
      · rfl
    rw [h4] at h3
    exact h3.congr fun y => (pairGl_eq _ _).symm
  suffices h : ∀ᶠ y : X.Sp 0 in 𝓝 X.center, ∀ j, pairGl y.1 j ≠ 0 → 6 < glLength (pairGl y.1 j) from hp.eventually h
  refine eventually_all.2 fun j => ?_
  have h5 := (h1 j).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < glSmall 6 by rw [norm_zero]; exact glSmall_pos _))
  filter_upwards [h5] with y hy h0 using lt_glLength h0 hy

/-- **Glued buildings for parameters which tend to the centre converge in the coordinates of the chart.** -/
theorem ChartConv.nonempty_of_params (X : ChartData δ) {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {p : ι → X.Sp 0} (hp : Tendsto p l (𝓝 X.center)) (hO : ∀ i, p i ∈ X.O)
    (e : ∀ᶠ i in l, Nonempty (Building.Iso (ChartData.glued (p i) (hO i)) (αs i))) : Nonempty (ChartConv X l αs) := by
  let _ := X.hB.fintypeFree
  have hv : Tendsto (fun i => (p i).1.2.2) l (𝓝 X.v₀) := ((continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto X.center).comp hp
  have cont : ∀ {F : ScBanach} {f : (ZSp δ X.hB X.N) 0 → F 0}, IsScSmooth (E := ZSp δ X.hB X.N) (F := F) univ f → Tendsto (fun i => f (p i).1.2.2) l (𝓝 (f X.v₀)) :=
    fun hf => ((continuousOn_of_isScSmooth hf).continuousAt univ_mem).tendsto.comp hv
  obtain ⟨c, hc, hc'⟩ := exists_coreMapT X.𝓕.𝔅 X.L X.hB
  let p' : ι → X.Sp 0 := fun i => X.parPt (p i).1.1 (p i).1.2.1 (ZSp.par (p i).1.2.2) (p i).2
  -- the parameters are the same
  have eP : ∀ i z, ifPar X.hB z (p i).1.2.2 = ifPar X.hB z (p' i).1.2.2 := fun _ _ => rfl
  have e1 : ∀ i e, glPar (p i).1 e = glPar (p' i).1 e := fun i e => by
    unfold glPar
    split_ifs with h h'
    · rw [eP]; rfl
    · rfl
    · rfl
  have e2 : ∀ i, gluePar (p i).1 = gluePar (p' i).1 := fun i => funext fun c => Subtype.ext (funext fun e => by simp only [gluePar, e1])
  have e3 : ∀ i, X.𝓕.parO (p i) = X.𝓕.parO (p' i) := fun i => funext fun c => by
    have h7 : X.𝓕.famPar (p i) c = X.𝓕.famPar (p' i) c := Prod.ext (funext fun e => e1 _ _) rfl
    unfold BuildingFamily.parO; rw [h7]
  have e4 : ∀ i, angleOf δ X.𝓕.𝔅 X.hB (p i).1.2.2 = angleOf δ X.𝓕.𝔅 X.hB (p' i).1.2.2 := fun i => funext fun z => funext fun z' => Set.ext fun w => by
    rw [mem_angleOf, mem_angleOf]
    exact exists_congr fun h => by rw [show (ZSp.par (p i).1.2.2).1 ⟨(z, z'), h⟩ = (ZSp.par (p' i).1.2.2).1 ⟨(z, z'), h⟩ from eP _ _]
  have tr := fun i => MultiDisks.exists_transport X.𝓕.𝔅.𝒟 (e2 i) (funext fun c => by rw [e3]) (X.𝓕.agrees_parO (p i)) (X.𝓕.agrees_parO (p' i))
    (fun ζ => (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 ζ).1) (glueQ X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1)
  choose a' u' tr using tr
  have hx : ∀ i, (p i).1 ∈ glueDom X.hB := fun i => ChartData.mem_glueDom (hO i)
  have hw : ∀ i, ∀ q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p i).1), q ∉ X.B.punct →
      glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 q = tShift (gluedShift (p i).1.1 (flo X.hB q)) (X.readMap (p' i) (a' i) (u' i) q) := fun i q hq hqp => by
    have h1 : MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar (p i).1) (X.𝓕.agrees_parO (p i)) q ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1).punct := fun h =>
      hqp (((isShape_withAngles X.𝓕.𝔅 _).proj_mem_glue_punct (X.𝓕.agrees_parO (p i)) (admissible_withAngles (hx i)) (X.𝓕.𝔅.free_subset_core _) hq).1 h)
    obtain ⟨y, hy⟩ := ChartData.mem_range (hO i) _ h1
    refine Prod.ext ?_ ?_
    · exact ((sub_add_cancel _ _).trans (tr i q).1).symm
    · exact hy.symm.trans (congrArg X.L.emb ((glueQ_eq _ hy.symm).symm.trans (tr i q).2.symm))
  have hlen := eventually_long X hp
  have co := fun i (h : ∀ j, pairGl (p i).1 j ≠ 0 → 6 < glLength (pairGl (p i).1 j)) => glueAt_coords X.hβ (X.𝓕.agrees_parO (p i)) (hx i) h (hw i)
  refine ⟨{ r := fun i => (p i).1.1
            a := fun i => (p i).1.2.1
            P := fun i => ZSp.par (p i).1.2.2
            v := fun i => (p i).2
            r_nonneg := .of_forall fun i => (hx i).2
            r_lim := ((continuous_fst.comp continuous_fst).tendsto X.center).comp hp
            a_lim := ((continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto X.center).comp hp
            P_lim := (continuous_fst.tendsto X.v₀).comp hv
            v_lim := (continuous_snd.tendsto X.center).comp hp
            a' := a'
            u' := u'
            iso := ?_
            core := fun i => c (p i).1.2.2
            core₀ := c X.v₀
            core_lim := cont hc
            core_eq := ?_
            core₀_eq := fun y hy => (hc' _ y hy).symm
            hi := fun i z => ifaceH X.𝓕.𝔅 X.L X.hB z (p i).1.2.2
            hi_lim := fun z => cont (isScSmooth_ifaceH X.𝓕.𝔅 X.L X.hB z)
            iface := hlen.mono fun i h => (co i h).2.1
            hn := fun i e => ndIn X.𝓕.𝔅 X.L X.hB e (p i).1
            hn_lim := fun e => ((continuousOn_of_isScSmooth (isScSmooth_ndIn X.𝓕.𝔅 X.L X.hB e)).continuousAt univ_mem).tendsto.comp ((continuous_fst.tendsto X.center).comp hp)
            node := hlen.mono fun i h => (co i h).2.2.1
            node_zero := hlen.mono fun i h => (co i h).2.2.2.1
            hf := fun i z => freeH X.𝓕.𝔅 X.L X.hB z (p i).1.2.2
            hf_lim := fun z => cont (isScSmooth_freeH X.𝓕.𝔅 X.L X.hB z)
            free := hlen.mono fun i h => (co i h).2.2.2.2 }⟩
  · filter_upwards [e] with i ⟨Φ⟩
    obtain ⟨hb, ⟨Ψ⟩⟩ := BuildingData.exists_glueIso (fun o => ((δ.δ 0).pos o).le) X.B (e4 i).symm (isShape_withAngles X.𝓕.𝔅 (p' i).1.2.2) X.𝓕.𝔅.𝒟 (e2 i).symm (rfl : (p' i).1.1 = (p i).1.1)
      (e2 i ▸ admissible_withAngles (hx i)) (X.𝓕.𝔅.free_subset_core _) (funext fun c => by rw [e3]) (X.𝓕.agrees_parO (p' i)) (X.𝓕.agrees_parO (p i))
      (a := a' i) (u := u' i) (a' := fun ζ => (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1 ζ).1) (u' := glueQ X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (p i)) (p i).1)
      (fun q _ _ => tr i q) (ChartData.isBuilding (hO i))
    exact ⟨hb, ⟨Ψ.trans Φ⟩⟩
  · filter_upwards [hlen] with i h y hy
    exact (hc' _ y hy).symm.trans ((co i h).1 y hy).2

/-! ## 3. The equivalence -/

variable [CompactSpace Q]

/-- **Convergence in the space of buildings is convergence in the coordinates of a chart at the limit**, for sequences and a full chart. -/
theorem tendsto_orbitTop_iff {X : ChartData δ} (hX : X.IsFull) {αs : ℕ → Building H 3 (δ.δ 0).δ} :
    Tendsto (fun i => buildingClass δ (αs i)) atTop (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ (bld X.hB))) ↔ Nonempty (ChartConv X atTop αs) := by
  refine ⟨fun h => ?_, fun ⟨C⟩ => C.tendsto_buildings⟩
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have h1 : ∀ k : ℕ, ∀ᶠ i in atTop, ∃ q : X.Space, q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued q.down.1 q.down.2) (αs i)) := fun k => by
    have h2 : IsOpen {q : X.Space | q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1))} := isOpen_ball.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
    have h3 := isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h2
    have h4 : buildingClass δ (bld X.hB) ∈ (fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ ball X.center (1 / ((k : ℝ) + 1))} :=
      ⟨X.centerPt, mem_ball_self (by positivity), ((buildingClass_eq_iff _).2 ⟨Φc⟩).symm⟩
    filter_upwards [h.eventually (h3.mem_nhds h4)] with i ⟨q, hq, hq'⟩
    obtain ⟨Θ⟩ := (buildingClass_eq_iff _).1 hq'.symm
    exact ⟨q, hq, ⟨Θ.symm⟩⟩
  -- a sequence of points
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᶠ i in atTop, ∃ q : X.Space, q.down.1 ∈ ball X.center (1 / ((φ i : ℝ) + 1)) ∧
      Nonempty (Building.Iso (ChartData.glued q.down.1 q.down.2) (αs i)) := exists_seq_of_forall_eventually h1
  classical
  let q : ℕ → X.Space := fun i => if h : ∃ q : X.Space, q.down.1 ∈ ball X.center (1 / ((φ i : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued q.down.1 q.down.2) (αs i)) then h.choose else X.centerPt
  have h5 : ∀ᶠ i in atTop, (q i).down.1 ∈ ball X.center (1 / ((φ i : ℝ) + 1)) ∧ Nonempty (Building.Iso (ChartData.glued (q i).down.1 (q i).down.2) (αs i)) := by
    filter_upwards [hφ'] with i hi
    have e : q i = hi.choose := dif_pos hi
    rw [e]; exact hi.choose_spec
  refine ChartConv.nonempty_of_params X (p := fun i => (q i).down.1) ?_ (fun i => (q i).down.2) (h5.mono fun _ h => h.2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (h5.mono fun i hi => (mem_ball.1 hi.1).le) ?_)
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ

/-! ## 4. An example -/

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there is a sequence of buildings of height one which converges, in the coordinates of a chart, to a building of height two. -/
theorem exists_chartConv_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (αs : ℕ → Building _ 3 (δ.δ 0).δ), X.IsFull ∧ X.B.top = 1 ∧ (∀ i, (αs i).data.top = 0) ∧ Nonempty (ChartConv X atTop αs) := by
  obtain ⟨δ, X, h1, h2, -⟩ := exists_full_chartData_ellipsoid hb hirr
  have h4 : ∀ n : ℕ, ∃ p, p ∈ X.O ∧ p ∈ ball X.center (1 / ((n : ℝ) + 1)) ∧ ∀ m, 0 < p.1.1 m := fun n => X.exists_pos_mem (ball_mem_nhds _ (by positivity))
  choose p hp hp' hr using h4
  refine ⟨δ, X, fun i => ChartData.glued (p i) (hp i), h2, h1, fun i => ?_, ChartConv.nonempty_of_params X ?_ hp (.of_forall fun i => ⟨Building.Iso.refl _⟩)⟩
  · rw [ChartData.glued_top, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun m _ => (hr i m).ne'
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => (mem_ball.1 (hp' i)).le) tendsto_one_div_add_atTop_nhds_zero_nat)

end SFT
