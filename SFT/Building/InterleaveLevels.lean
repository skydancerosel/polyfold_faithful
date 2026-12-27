import SFT.Building.PiecesReplace
import SFT.Perturbation.PieceLimitsTransition
import SFT.Perturbation.DecompositionForward

/-!
# Interleaving: the levels of the floors in two families

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, Theorem 3.12, Lecture 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3.

Let buildings `α_i` of one floor converge to a building `B` in the coordinates of a family. The floor `j` of `B` has a level `σ_j(i) ∈ ℝ` in `α_i`: near a point of the floor `j` the `ℝ`-component of `α_i` is that of `B` plus `σ_j(i)`.

* `tendsto_member`: the maps of members of a family which tend to the centre converge at points which converge, up to the levels of the floors.
* `FamConv.IsLev`: the levels.
* **`FamTarget.exists_change_levels`**: in the coordinates of another family, at a building isomorphic to `B`, the levels are the same up to the constants of the isomorphism and a term which tends to `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S} {N N' : ℕ}
  {𝓕 : BuildingFamily B P F} {𝓕' : BuildingFamily B' P' F'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ}

/-- **The maps of members which tend to the centre**, at points `q_i → q₀`. -/
theorem tendsto_member {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → (𝓕.PSp N hB) 0} (hp : ∀ i, IsMember 𝓕 L β (p i)) (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (hl : Tendsto p 𝒰 (𝓝 (𝓕.pZero N hB v₀)))
    {q : ι → (NodedSurface.sigma Y).S} {q₀ : (NodedSurface.sigma Y).S} (hq : Tendsto q 𝒰 (𝓝 q₀)) (hq₀ : q₀ ∉ B.punct) (hn : q₀ ∉ (NodedSurface.sigma Y).nodalPts) :
    Tendsto (fun i => (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (p i)) (p i).1 (𝓕.prP (p i) (q i))).1 - gluedShift (p i).1.1 (flo hB q₀)) 𝒰 (𝓝 (B.a q₀)) := by
  obtain ⟨c, w⟩ := q₀
  obtain ⟨q', h1, h2⟩ := exists_sigma_seq hq
  have S := IsMember.glueSeq hp hβ h₀ hl
  have hn' : w ∉ nodalPts (Y c) := fun h => hn (mem_nodalPts_sigma.2 h)
  have h3 := (continuous_fst.tendsto _).comp (S.tendsto.glueMap (L := L) (hk₀ := 𝓕.agrees_parO (𝓕.pZero N hB v₀)) (hkk := fun i => 𝓕.agrees_parO (p i)) hβ S.mem₀ S.mem (c := c) (p := w)
    (fun x hx => absurd (by rw [show gluePar (𝓕.pZero N hB v₀).1 = 0 from gluePar_center v₀]; rfl) hx) hn' hq₀ h1 (e := flo hB ⟨c, w⟩) rfl)
  have h4 : (tShift (-gluedShift (𝓕.pZero N hB v₀).1.1 (flo hB ⟨c, w⟩)) (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1 ⟨c, (𝓕.𝔅.𝒟 c).proj (gluePar (𝓕.pZero N hB v₀).1 c) w⟩)).1 = B.a ⟨c, w⟩ := by
    have h5 : glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (𝓕.pZero N hB v₀).1 ⟨c, (𝓕.𝔅.𝒟 c).proj (gluePar (𝓕.pZero N hB v₀).1 c) w⟩ = mapOf δ 𝓕.𝔅 L hB v₀ ⟨c, w⟩ := glueMap_zero (𝓕.agrees_parO (𝓕.pZero N hB v₀)) hβ v₀ hq₀
    rw [h5, h₀.1 _ hq₀]
    change B.a ⟨c, w⟩ + -gluedShift (0 : Fin B.top → ℝ) _ = _
    rw [gluedShift_zero_fun]; exact (congrArg (B.a ⟨c, w⟩ + ·) neg_zero).trans (add_zero _)
  refine (h3.mono_right (le_of_eq (congrArg 𝓝 h4))).congr' ?_
  filter_upwards [h2] with i hi
  rw [hi]; exact (sub_eq_add_neg _ _).symm

/-- A point which is no puncture and no nodal point does not lie in small discs. -/
theorem exists_depth_point (𝔅 : BuildingDisks B) {q₀ : (NodedSurface.sigma Y).S} (h : q₀ ∉ (endSystem δ hB).pts) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ x ∈ (endSystem δ hB).pts, q₀ ∉ (𝔅.chart x).symm '' closedBall 0 (Real.exp (-2 * Real.pi * ℓ)) := by
  have h1 : ∀ x ∈ (endSystem δ hB).pts, ∀ᶠ ℓ : ℝ in atTop, q₀ ∉ (𝔅.chart x).symm '' closedBall 0 (Real.exp (-2 * Real.pi * ℓ)) := fun x hx => by
    have hc := 𝔅.isHolChart ((mem_pts_iff hB).1 hx)
    have h0 : (0 : ℂ) ∈ (𝔅.chart x).target := hc.2 (mem_closedBall_self zero_le_one)
    have h2 : (𝔅.chart x).symm 0 = x := by rw [← hc.1.2.1]; exact (𝔅.chart x).left_inv hc.1.1
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), (𝔅.chart x).symm z ∈ ({q₀} : Set (NodedSurface.sigma Y).S)ᶜ := ((𝔅.chart x).continuousAt_symm h0).eventually (isClosed_singleton.isOpen_compl.mem_nhds (by rw [h2]; exact fun h' => h (mem_singleton_iff.1 h' ▸ hx)))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    have h5 : Tendsto (fun ℓ : ℝ => Real.exp (-2 * Real.pi * ℓ)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
    filter_upwards [h5.eventually (gt_mem_nhds hε)] with ℓ hℓ
    rintro ⟨z, hz, e⟩
    exact h4 (lt_of_le_of_lt (mem_closedBall.1 hz) hℓ) e
  obtain ⟨ℓ, h2, h3⟩ := (((eventually_all_finite (endSystem δ hB).finite_pts).2 h1).and (eventually_ge_atTop 0)).exists
  exact ⟨ℓ, h3, h2⟩

/-- Points which converge to a point which is not nodal lie in the glued surfaces. -/
theorem eventually_mem_dom {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → (𝓕.PSp N hB) 0} {v₀ : (ZSp δ hB N) 0} (hl : Tendsto p 𝒰 (𝓝 (𝓕.pZero N hB v₀)))
    {q : ι → (NodedSurface.sigma Y).S} {q₀ : (NodedSurface.sigma Y).S} (hq : Tendsto q 𝒰 (𝓝 q₀)) (hn : q₀ ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) : ∀ᶠ i in (𝒰 : Filter ι), q i ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (p i).1) := by
  obtain ⟨ℓ, h1, h2⟩ := exists_depth_point (hB := hB) 𝓕.𝔅 fun h => hn ((mem_pts_iff hB).1 h)
  have h3 : ∀ᶠ i in (𝒰 : Filter ι), q i ∉ deep 𝓕.𝔅 hB ℓ := hq.eventually ((isClosed_deep 𝓕.𝔅 hB h1).isOpen_compl.mem_nhds fun h => by
    obtain ⟨x, hx, h4⟩ := mem_iUnion₂.1 h
    exact h2 x ((endSystem δ hB).finite_pts.mem_toFinset.1 hx) h4)
  have h4 : ∀ᶠ i in (𝒰 : Filter ι), ∀ c (x : nodalPts (Y c)), ‖(gluePar (p i).1 c).at' x‖ ≤ Real.exp (-2 * Real.pi * ℓ) := eventually_all.2 fun c => eventually_all.2 fun x => by
    have h5 := (((PlumbingPar.continuous_at' x).tendsto _).comp ((SFT.Perturbation.tendsto_gluePar (mem_glueDom_of_zero (x := (𝓕.pZero N hB v₀).1) rfl rfl) c).comp ((continuous_fst.tendsto _).comp hl))).norm
    rw [show gluePar (𝓕.pZero N hB v₀).1 = 0 from gluePar_center v₀] at h5
    exact (h5.eventually (gt_mem_nhds (show ‖(0 : MultiPar Y) c |>.at' x‖ < Real.exp (-2 * Real.pi * ℓ) from (norm_zero (E := ℂ)).le.trans_lt (Real.exp_pos _)))).mono fun i h => h.le
  filter_upwards [h3, h4] with i a b
  exact fun x hx => mem_dom_of_disc (hB := hB) (𝔅 := 𝓕.𝔅) (Necks.exp_le_one h1) b (c := (q i).1) (y := (q i).2) (fun x hx => a (mem_iUnion₂.2 ⟨_, (endSystem δ hB).finite_pts.mem_toFinset.2 ((mem_pts_iff hB).2 (.inr (mem_nodalPts_sigma.2 x.2))), hx⟩)) x hx

/-- Every floor contains points off the smaller discs. -/
theorem exists_notMem_deep (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ) (j : Fin (B.top + 1)) : ∃ w ∉ deep 𝔅 hB 2, flo hB w = j := by
  obtain ⟨x, hxj, -⟩ := hB.nontrivial j (Nat.lt_succ_iff.1 j.2)
  by_cases h : x ∈ deep 𝔅 hB 2
  · obtain ⟨z, hz, w, hw, e⟩ := mem_iUnion₂.1 h
    have hz := (endSystem δ hB).finite_pts.mem_toFinset.1 hz
    have hz' := (mem_pts_iff hB).1 hz
    have k : ∀ u ∈ closedBall (0 : ℂ) 1, B.floor ((𝔅.chart z).symm u) = B.floor z := fun u hu => hB.floor_const.apply_eq_of_isPreconnected ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      ((𝔅.chart z).continuousOn_symm.mono (𝔅.isHolChart hz').2)) (mem_image_of_mem _ hu) (𝔅.mem_disc hz')
    refine ⟨(NodedSurface.sigma Y).polar (𝔅.chart z) 0, polar_notMem_deep 𝔅 hB hz' (by norm_num) le_rfl (by norm_num), Fin.ext ?_⟩
    have h1 := k w (closedBall_subset_closedBall (Necks.exp_le_one (by norm_num)) hw)
    rw [e, hxj] at h1
    exact (k _ (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by simp)))).trans h1.symm
  · exact ⟨x, h, Fin.ext hxj⟩

namespace FamConv

variable {v₀ : (ZSp δ hB N) 0} {ι : Type} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- **The levels of the floors** of `B` in the building `α_i` of one floor: `σ_j = s + ∑_{m < j} φ(r_m)`, where the `ℝ`-components of the glued building and of `α_i` differ by `s`. -/
def IsLev (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (σ : Fin (B.top + 1) → ℝ) : Prop :=
  ∃ (hb : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ) (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i)) (s : ℝ),
    (∀ ζ ∉ (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).punct, (αs i).data.a (Θ.φ.φ ζ) = C.a' i ζ + s) ∧ ∀ j, σ j = s + gluedShift (C.r i) j

lemma exists_shift_of_top {α α' : Building H 3 (δ.δ 0).δ} (Θ : Building.Iso α α') (h : α'.data.top = 0) : ∃ s : ℝ, ∀ ζ ∉ α.data.punct, α'.data.a (Θ.φ.φ ζ) = α.data.a ζ + s := by
  obtain ⟨c, hc⟩ := Θ.rel.comm_a
  refine ⟨c 0, fun ζ hζ => ?_⟩
  have h1 : α.data.floor ζ = 0 := by
    have h2 := congrFun Θ.rel.floor ζ
    have h3 := α'.isBuilding.floor_le (Θ.φ.φ ζ)
    rw [h] at h3
    exact h2.symm.trans (Nat.le_zero.1 h3)
  have h2 := hc ζ hζ
  rw [h1] at h2; exact h2

/-- Buildings of one floor have levels. -/
theorem exists_isLev (C : FamConv 𝓕 L β v₀ l αs) (h : ∀ᶠ i in l, (αs i).data.top = 0) : ∃ σ : ι → Fin (B.top + 1) → ℝ, ∀ᶠ i in l, C.IsLev i (σ i) := by
  classical
  have key : ∀ᶠ i in l, ∃ σ, C.IsLev i σ := by
    filter_upwards [C.iso, h] with i ⟨hb, ⟨Θ⟩⟩ h1
    obtain ⟨s, hs⟩ := exists_shift_of_top Θ h1
    exact ⟨_, hb, Θ, s, hs, fun j => rfl⟩
  refine ⟨fun i => if h : ∃ σ, C.IsLev i σ then h.choose else 0, key.mono fun i hi => ?_⟩
  simp only [dif_pos hi]; exact hi.choose_spec

lemma IsLev.diff {C : FamConv 𝓕 L β v₀ l αs} {i : ι} {σ : Fin (B.top + 1) → ℝ} (h : C.IsLev i σ) (hr : ∀ m, C.r i m ≠ 0) (m : Fin B.top) : σ m.succ - σ m.castSucc = expProfile (C.r i m) := by
  obtain ⟨-, -, s, -, h⟩ := h
  rw [h, h, (gluedShift_succ (r := C.r i) m).2 (hr m)]; ring

end FamConv

/-- **The levels in another family.** Let the buildings `α_i` of one floor converge to `B` in the coordinates of `𝓕`, with the levels `σ_i`, and let `Φ` be an isomorphism from `B` to the building `B'` of the family `𝓕'`. Then they converge to `B'` in the coordinates of `𝓕'`, with levels `σ'_i`,
and `σ'_i - σ_i` tends to the difference of the `ℝ`-components of `B` and `B'` at corresponding points. -/
theorem FamTarget.exists_change_levels [CompactSpace Q] {hβ' : IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀') (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (Φ : Building.Iso (bld hB) (bld hB'))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {αs : ℕ → Building H 3 (δ.δ 0).δ} (C : FamConv 𝓕 L β v₀ 𝒰 αs) {σ : ℕ → Fin (B.top + 1) → ℝ} (hσ : ∀ᶠ i in (𝒰 : Filter ℕ), C.IsLev i (σ i)) (htop : ∀ᶠ i in (𝒰 : Filter ℕ), (αs i).data.top = 0) :
    ∃ (C' : FamConv 𝓕' L' β' v₀' 𝒰 αs) (σ' : ℕ → Fin (B'.top + 1) → ℝ), (∀ᶠ i in (𝒰 : Filter ℕ), C'.IsLev i (σ' i)) ∧
      ∀ w ∉ deep 𝓕.𝔅 hB 2, Tendsto (fun i => σ' i (flo hB' (Φ.φ.φ w)) - σ i (flo hB w)) 𝒰 (𝓝 (B.a w - B'.a (Φ.φ.φ w))) := by
  classical
  obtain ⟨p, hp, h1⟩ := C.exists_params_proj hβ
  obtain ⟨O, f, G, o1, o2, f0, fs, key, near⟩ := 𝔗.exists_transition_all 𝓕 L hβ h₀ Φ
  have hO : ∀ᶠ i in (𝒰 : Filter ℕ), p i ∈ O := hp.eventually (o1.mem_nhds o2)
  have hp' : Tendsto (fun i => f (p i)) 𝒰 (𝓝 (𝓕'.pZero N' hB' v₀')) := by
    have h2 := continuousOn_of_isScSmooth fs _ ⟨o2, fun _ => le_rfl⟩
    rw [ContinuousWithinAt, f0] at h2
    exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨hp, by filter_upwards [hO, h1] with i a b using ⟨a, b.1⟩⟩)
  have hg' : ∀ᶠ i in (𝒰 : Filter ℕ), (f (p i)).1 ∈ glueOpen hB' := hp'.eventually (((isOpen_glueOpen hB').preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1)
  -- the isomorphisms
  have h2 : ∀ᶠ i in (𝒰 : Filter ℕ), IsMember 𝓕' L' β' (f (p i)) ∧ ∃ (hb₀ : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ) (Θ : Building.Iso (⟨_, _, hb₀⟩ : Building H 3 (δ.δ 0).δ) (αs i)) (s : ℝ),
      (∀ ζ ∉ (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).punct, (αs i).data.a (Θ.φ.φ ζ) = C.a' i ζ + s) ∧ (∀ j, σ i j = s + gluedShift (C.r i) j) ∧
      ∃ (hb : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f (p i))) (f (p i)).1).IsBuilding 3 (δ.δ 0).δ) (Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (αs i)) (e : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (p i).1) (𝓕.agrees_parO (p i))).Iso (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar (f (p i)).1) (𝓕'.agrees_parO (f (p i))))),
        G (p i) e ∧ ∀ y, Ψ.φ.φ (e.φ (𝓕.prP (p i) y)) = Θ.φ.φ (𝓕.prP (C.pp i) y) := by
    filter_upwards [hO, h1, hσ, hg'] with i a ⟨b1, hb, b2, _, b3⟩ ⟨hb₀, Θ, s, c1, c2⟩ hg
    obtain ⟨Θ₁, d1⟩ := b3 hb₀
    obtain ⟨k1, hb', k2, Ψ, k3⟩ := key _ a b1 hb b2
    refine ⟨⟨⟨hg, k1⟩, hb', k2⟩, hb₀, Θ, s, c1, c2, hb', (Ψ.symm.trans Θ₁).trans Θ, Ψ.φ, k3, fun y => ?_⟩
    rw [← d1]
    exact congrArg (fun ζ => Θ.φ.φ (Θ₁.φ.φ ζ)) (Ψ.φ.φ.symm_apply_apply _)
  obtain ⟨C', c1, c2, c3⟩ := FamConv.exists_of_params (αs := αs) hβ' hp' (h2.mono fun i ⟨a, _, _, _, _, _, hb, Ψ, _⟩ => ⟨a.dom.2, hb, a.value, ⟨Ψ⟩⟩)
  -- the levels
  have h3 : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ σ' : Fin (B'.top + 1) → ℝ, C'.IsLev i σ' ∧ ∃ e, G (p i) e ∧ ∀ (w : (NodedSurface.sigma Y).S) (w' : (NodedSurface.sigma Y').S), w ∉ B.punct → w' ∉ B'.punct → w ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) →
      w' ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (f (p i)).1) → e.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) w' →
      σ' (flo hB' w') - σ i (flo hB w) = (C.rd i w).1 - ((glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f (p i))) (f (p i)).1 (𝓕'.prP (f (p i)) w')).1 - gluedShift (f (p i)).1.1 (flo hB' w')) := by
    filter_upwards [h2, c2, c3, htop, C.eventually_dom, C'.eventually_dom] with i ⟨hm, hb₀, Θ, s, a1, a2, hb, Ψ, e, a3, a4⟩ b2 b3 ht hd hd'
    obtain ⟨hb', Θ', b4⟩ := b3 hb
    obtain ⟨s', hs'⟩ := FamConv.exists_shift_of_top (Θ'.trans Ψ) ht
    refine ⟨_, ⟨hb', Θ'.trans Ψ, s', hs', fun j => rfl⟩, e, a3, fun w w' hw hw' hwd hwd' hww => ?_⟩
    have k1 := a1 (𝓕.prP (C.pp i) w) fun h => hw ((glueBuilding_mem_punct (β := β) (L := L) hd hwd).1 h)
    have hwd'' : w' ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (C'.pp i).1) := by rw [(c1 i).2]; exact hwd'
    have k2 := hs' (𝓕'.prP (C'.pp i) w') fun h => hw' ((glueBuilding_mem_punct (β := β') (L := L') hd' hwd'').1 h)
    have k3 : (Θ'.trans Ψ).φ.φ (𝓕'.prP (C'.pp i) w') = Θ.φ.φ (𝓕.prP (C.pp i) w) := by
      refine (congrArg Ψ.φ.φ (b4 w')).trans ?_
      rw [← hww]; exact a4 w
    have k4 := congrArg Prod.fst (b2 w' hwd' hw')
    rw [k3] at k2
    have k5 := k1.symm.trans k2
    rw [a2, (c1 i).1]
    change s' + _ - (s + _) = C.a' i (𝓕.prP (C.pp i) w) - gluedShift (C.r i) (flo hB w) - _
    change _ = C'.a' i (𝓕'.prP (C'.pp i) w') + s' at k5
    change (glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f (p i))) (f (p i)).1 (𝓕'.prP (f (p i)) w')).1 = _ at k4
    rw [k4]; linarith
  let σ' : ℕ → Fin (B'.top + 1) → ℝ := fun i => if h : ∃ σ' : Fin (B'.top + 1) → ℝ, C'.IsLev i σ' ∧ ∃ e, G (p i) e ∧ ∀ (w : (NodedSurface.sigma Y).S) (w' : (NodedSurface.sigma Y').S), w ∉ B.punct → w' ∉ B'.punct → w ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) →
      w' ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (f (p i)).1) → e.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) w' →
      σ' (flo hB' w') - σ i (flo hB w) = (C.rd i w).1 - ((glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f (p i))) (f (p i)).1 (𝓕'.prP (f (p i)) w')).1 - gluedShift (f (p i)).1.1 (flo hB' w')) then h.choose else 0
  have h4 := h3.mono fun i hi => (show σ' i = hi.choose from dif_pos hi) ▸ hi.choose_spec
  refine ⟨C', σ', h4.mono fun i h => h.1, fun w hw => ?_⟩
  have hwp : w ∉ (endSystem δ hB).pts := fun h => hw (pts_subset_deep 𝓕.𝔅 h)
  have hwp' : Φ.φ.φ w ∉ B'.punct ∪ (NodedSurface.sigma Y').nodalPts := fun h => hwp ((mem_pts_iff hB).2 (h.imp (fun h => by
    rw [show B.punct = Φ.φ.φ ⁻¹' B'.punct from (Φ.rel.punct).symm.trans (BuildingData.punct_pull (B := B') Φ.φ)]; exact h) fun h => (Set.ext_iff.1 Φ.φ.preimage_nodalPts w).1 h))
  have hwp := fun h => hwp ((mem_pts_iff hB).2 h)
  have : SecondCountableTopology (NodedSurface.sigma Y').S := ChartedSpace.secondCountable_of_sigmaCompact E2 _
  obtain ⟨ww, k1, k2⟩ := exists_tendsto_of_forall_nhds (S := (NodedSurface.sigma Y').S) (R := fun i y' => ∃ hi : (∃ e, G (p i) e ∧ ∀ (w : (NodedSurface.sigma Y).S) (w' : (NodedSurface.sigma Y').S), w ∉ B.punct → w' ∉ B'.punct → w ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) →
      w' ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (f (p i)).1) → e.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) w' →
      σ' i (flo hB' w') - σ i (flo hB w) = (C.rd i w).1 - ((glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f (p i))) (f (p i)).1 (𝓕'.prP (f (p i)) w')).1 - gluedShift (f (p i)).1.1 (flo hB' w'))), hi.choose.φ (𝓕.prP (p i) w) = 𝓕'.prP (f (p i)) y') h𝒰 (y₀ := Φ.φ.φ w) fun W hW => by
    obtain ⟨W', w1, w2, w3⟩ := _root_.mem_nhds_iff.1 hW
    filter_upwards [h4, hp.eventually (near (K := {w}) isCompact_singleton (disjoint_singleton_left.2 fun h => hwp (.inr h)) w2 fun y hy => by rw [mem_singleton_iff.1 hy]; exact w3)] with i a b
    obtain ⟨y', c1, c2⟩ := b _ a.2.choose_spec.1 w rfl
    exact ⟨y', w1 c1, a.2, c2⟩
  -- the members
  let q : ℕ → (𝓕'.PSp N' hB') 0 := fun i => if IsMember 𝓕' L' β' (f (p i)) then f (p i) else 𝓕'.pZero N' hB' v₀'
  have hq1 : ∀ i, IsMember 𝓕' L' β' (q i) := fun i => by
    by_cases h : IsMember 𝓕' L' β' (f (p i))
    · rw [show q i = f (p i) from if_pos h]; exact h
    · rw [show q i = _ from if_neg h]; exact isMember_center hβ' 𝔗.center
  have hq2 : ∀ᶠ i in (𝒰 : Filter ℕ), q i = f (p i) := h2.mono fun i h => if_pos h.1
  have l1 := tendsto_member hq1 hβ' 𝔗.center (hp'.congr' (hq2.mono fun i h => h.symm)) k1 (fun h => hwp' (.inl h)) fun h => hwp' (.inr h)
  have l2 : Tendsto (fun i => (C.rd i w).1) 𝒰 (𝓝 (B.a w)) := by
    have h5 := (continuous_fst.tendsto _).comp ((((endSystem δ hB).ev (Tgt N) (by norm_num) 0 w).continuous.tendsto _).comp C.core_lim)
    rw [C.core₀_eq w hw, h₀.1 w fun h => hwp (.inl h)] at h5
    exact h5.congr' (C.core_eq.mono fun i h => congrArg Prod.fst (h w hw))
  refine (l2.sub l1).congr' ?_
  have hfl : ∀ᶠ i in (𝒰 : Filter ℕ), flo hB' (ww i) = flo hB' (Φ.φ.φ w) := by
    filter_upwards [k1.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB'.floor_const (Φ.φ.φ w))] with i h using Fin.ext h
  filter_upwards [hq2, k2, hfl, k1.eventually (hB'.finite_punct.isClosed.isOpen_compl.mem_nhds fun h => hwp' (.inl h)), eventually_mem_dom (𝓕 := 𝓕') hp' k1 hwp', eventually_mem_dom (𝓕 := 𝓕) hp tendsto_const_nhds hwp, h1] with i a1 ⟨hi, a2⟩ a3 a4 a5 a6 ⟨_, _, _, a7, _⟩
  have a8 := hi.choose_spec.2 w (ww i) (fun h => hwp (.inl h)) a4 (by rw [← a7]; exact a6) a5 a2
  rw [a3] at a8
  rw [a8, a1]

end SFT
