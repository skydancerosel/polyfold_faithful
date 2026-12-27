import SFT.Building.GluedFibre
import SFT.Building.PiecesEmbedding

/-!
# The glued surface of a part is a part of the glued surface

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, (2.4) to (2.6); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.2.

Let `e : ⨆ Y' → ⨆ Y` be an open and closed embedding of noded surfaces such that the discs, the gluing parameters and the complex structures of `Y'` are those of `Y`, and such that a nodal pair of `Y` which is glued has both or none of its points in the image.

* `GlueEmb`: these conditions.
* `GlueEmb.mem_dom_iff`, `GlueEmb.rel_iff`: the sets `S°` and the gluing relations correspond.
* **`GlueEmb.exists_emb`**: there is a holomorphic embedding `ψ` of the glued surfaces with `ψ[y] = [e(y)]`; its image is the image of `e`, and the nodal pairs correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open SmallDiskStructure NodedSurface

namespace MultiDisks

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y}

theorem mem_dom_iff_pt {p : (NodedSurface.sigma Y).S} : p ∈ 𝒟.dom a ↔ ∀ c (x : nodalPts (Y c)) (w : ℂ), (a c).at' x ≠ 0 → ‖w‖ ≤ ‖(a c).at' x‖ → p ≠ ⟨c, (𝒟 c).pt x w⟩ := by
  obtain ⟨c, p⟩ := p
  constructor
  · rintro h c₁ x w h0 hw h1
    obtain rfl : c = c₁ := congrArg Sigma.fst h1
    obtain rfl : p = (𝒟 c).pt x w := sigma_mk_injective (β := fun c => (Y c).S) h1
    have h2 : ‖w‖ ≤ 1 := hw.trans ((a c).norm_lt x).le
    exact h x h0 ⟨pt_mem_source h2, by rw [chart_pt h2]; exact hw⟩
  · intro h x h0 hp
    exact h c x ((𝒟 c).chart x p) h0 hp.2 (congrArg (Sigma.mk c) (pt_chart hp.1).symm)

theorem rel_iff_pt {p q : (NodedSurface.sigma Y).S} : 𝒟.Rel a p q ↔ ∃ c, ∃ (x : nodalPts (Y c)) (w w' : ℂ), (a c).at' x ≠ 0 ∧ ‖w‖ < 1 ∧ ‖w'‖ < 1 ∧ w * w' = (a c).at' x ∧ p = ⟨c, (𝒟 c).pt x w⟩ ∧ q = ⟨c, (𝒟 c).pt (partner x) w'⟩ := by
  constructor
  · rintro ⟨c, x, p, q, rfl, rfl, h0, h1, h2, h3⟩
    exact ⟨c, x, _, _, h0, h1.2, h2.2, h3, congrArg (Sigma.mk c) (pt_chart h1.1).symm, congrArg (Sigma.mk c) (pt_chart h2.1).symm⟩
  · rintro ⟨c, x, w, w', h0, h1, h2, h3, rfl, rfl⟩
    refine ⟨c, x, _, _, rfl, rfl, h0, ⟨pt_mem_source h1.le, ?_⟩, ⟨pt_mem_source h2.le, ?_⟩, ?_⟩
    · rw [chart_pt h1.le]; exact h1
    · rw [chart_pt h2.le]; exact h2
    · rw [chart_pt h1.le, chart_pt h2.le]; exact h3

end MultiDisks

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}

/-- **An embedding of noded surfaces which respects the data of the gluing**: the nodal pairs, the discs, the parameters and the structures `k'`, `k`; a glued pair of `Y` has both or none of its points in the image. -/
structure GlueEmb (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (𝒟' : MultiDisks Y') (𝒟 : MultiDisks Y) (a' : MultiPar Y') (a : MultiPar Y)
    (k' : ∀ c, AlmostComplexStructure E2 (Y' c).S) (k : ∀ c, AlmostComplexStructure E2 (Y c).S) : Prop where
  emb : NodedSurface.IsEmb (X := NodedSurface.sigma Y) (Y := NodedSurface.sigma Y') e
  nodes : ∀ y y', s(e y, e y') ∈ (NodedSurface.sigma Y).nodes ↔ s(y, y') ∈ (NodedSurface.sigma Y').nodes
  disc : ∀ c' (x' : nodalPts (Y' c')) c (x : nodalPts (Y c)), e ⟨c', x'.1⟩ = ⟨c, x.1⟩ → ∀ w : ℂ, ‖w‖ ≤ 1 → e ⟨c', (𝒟' c').pt x' w⟩ = ⟨c, (𝒟 c).pt x w⟩
  par : ∀ y ∈ (NodedSurface.sigma Y').nodalPts, a'.at' y = a.at' (e y)
  glued : ∀ y x, s(e y, x) ∈ (NodedSurface.sigma Y).nodes → a.at' (e y) ≠ 0 → x ∈ range e
  holo : ∀ (y : (NodedSurface.sigma Y').S) (v : E2), tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y ((k' y.1).J y.2 v) = (k (e y).1).J (e y).2 (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v)

namespace GlueEmb

variable {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {𝒟' : MultiDisks Y'} {𝒟 : MultiDisks Y} {a' : MultiPar Y'} {a : MultiPar Y}
  {k' : ∀ c, AlmostComplexStructure E2 (Y' c).S} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (h : GlueEmb e 𝒟' 𝒟 a' a k' k)
include h

/-- The nodal points of `Y'` are nodal points of `Y`. -/
theorem exists_node (c' : I') (x' : nodalPts (Y' c')) : ∃ c, ∃ x : nodalPts (Y c), e ⟨c', x'.1⟩ = ⟨c, x.1⟩ ∧ e ⟨c', (partner x').1⟩ = ⟨c, (partner x).1⟩ ∧ (a' c').at' x' = (a c).at' x := by
  obtain ⟨c, x, h1, h2⟩ := mem_nodes_sigma.1 ((h.nodes ⟨c', x'.1⟩ ⟨c', (partner x').1⟩).2 (mem_nodes_sigma.2 ⟨c', x', rfl, rfl⟩))
  refine ⟨c, x, h1, h2, ?_⟩
  have h3 := h.par ⟨c', x'.1⟩ (mem_nodalPts_sigma.2 x'.2)
  rwa [MultiPar.at_mk, h1, MultiPar.at_mk] at h3

/-- A disc of a glued nodal point which meets the image comes from `Y'`. -/
theorem exists_node_of_mem {c : I} (x : nodalPts (Y c)) (h0 : (a c).at' x ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) (hr : (⟨c, (𝒟 c).pt x w⟩ : (NodedSurface.sigma Y).S) ∈ range e) :
    ∃ c', ∃ x' : nodalPts (Y' c'), e ⟨c', x'.1⟩ = ⟨c, x.1⟩ ∧ e ⟨c', (partner x').1⟩ = ⟨c, (partner x).1⟩ ∧ (a' c').at' x' = (a c).at' x := by
  have h1 : Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ range e := (MultiDisks.isPreconnected_disc c x).subset_isClopen h.emb.isClopen_range
    ⟨_, ⟨_, ⟨pt_mem_source hw, by rw [chart_pt hw]; exact hw⟩, rfl⟩, hr⟩
  obtain ⟨y, hy⟩ := h1 ⟨x.1, self_mem_cdisk x zero_le_one, rfl⟩
  have hn : s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩
  obtain ⟨y₂, hy₂⟩ := h.glued y ⟨c, (partner x).1⟩ (hy ▸ hn) (by rw [hy, MultiPar.at_mk]; exact h0)
  obtain ⟨c', x', rfl, rfl⟩ := mem_nodes_sigma.1 ((h.nodes y y₂).1 (by rw [hy, hy₂]; exact hn))
  refine ⟨c', x', hy, hy₂, ?_⟩
  have h3 := h.par ⟨c', x'.1⟩ (mem_nodalPts_sigma.2 x'.2)
  rwa [MultiPar.at_mk, hy, MultiPar.at_mk] at h3

/-- **The sets `S°` correspond.** -/
theorem mem_dom_iff (y : (NodedSurface.sigma Y').S) : e y ∈ 𝒟.dom a ↔ y ∈ 𝒟'.dom a' := by
  rw [MultiDisks.mem_dom_iff_pt, MultiDisks.mem_dom_iff_pt]
  constructor
  · rintro h1 c' x' w h0 hw rfl
    obtain ⟨c, x, h2, -, h3⟩ := h.exists_node c' x'
    exact h1 c x w (h3 ▸ h0) (h3 ▸ hw) (h.disc c' x' c x h2 w (hw.trans ((a' c').norm_lt x').le))
  · intro h1 c x w h0 hw h2
    have hw1 := hw.trans ((a c).norm_lt x).le
    obtain ⟨c', x', h3, -, h4⟩ := h.exists_node_of_mem x h0 hw1 ⟨y, h2⟩
    exact h1 c' x' w (h4 ▸ h0) (h4 ▸ hw) (h.emb.injective (h2.trans (h.disc c' x' c x h3 w hw1).symm))

/-- **The gluing relations correspond.** -/
theorem rel_iff (y y' : (NodedSurface.sigma Y').S) : 𝒟.Rel a (e y) (e y') ↔ 𝒟'.Rel a' y y' := by
  rw [MultiDisks.rel_iff_pt, MultiDisks.rel_iff_pt]
  constructor
  · rintro ⟨c, x, w, w', h0, h1, h2, h3, h4, h5⟩
    obtain ⟨c', x', h6, h7, h8⟩ := h.exists_node_of_mem x h0 h1.le ⟨y, h4⟩
    exact ⟨c', x', w, w', h8 ▸ h0, h1, h2, h3.trans h8.symm, h.emb.injective (h4.trans (h.disc c' x' c x h6 w h1.le).symm), h.emb.injective (h5.trans (h.disc c' (partner x') c (partner x) h7 w' h2.le).symm)⟩
  · rintro ⟨c', x', w, w', h0, h1, h2, h3, rfl, rfl⟩
    obtain ⟨c, x, h6, h7, h8⟩ := h.exists_node c' x'
    exact ⟨c, x, w, w', h8 ▸ h0, h1, h2, h3.trans h8, h.disc c' x' c x h6 w h1.le, h.disc c' (partner x') c (partner x) h7 w' h2.le⟩

/-- A point of `S°` which is identified with a point of the image lies in the image. -/
theorem mem_range_of_rel {y : (NodedSurface.sigma Y').S} {q : (NodedSurface.sigma Y).S} (hq : 𝒟.Rel a (e y) q) : q ∈ range e := by
  obtain ⟨c, x, w, w', h0, h1, h2, h3, h4, rfl⟩ := MultiDisks.rel_iff_pt.1 hq
  obtain ⟨c', x', h6, h7, h8⟩ := h.exists_node_of_mem x h0 h1.le ⟨y, h4⟩
  exact ⟨_, h.disc c' (partner x') c (partner x) h7 w' h2.le⟩

variable (hk' : ∀ c, (𝒟' c).AgreesOn (k' c)) (hk : ∀ c, (𝒟 c).AgreesOn (k c))

theorem proj_eq_iff {y y' : (NodedSurface.sigma Y').S} (hy : y ∈ 𝒟'.dom a') (hy' : y' ∈ 𝒟'.dom a') : 𝒟.proj a hk (e y) = 𝒟.proj a hk (e y') ↔ 𝒟'.proj a' hk' y = 𝒟'.proj a' hk' y' := by
  rw [MultiDisks.proj_eq_iff hk ((h.mem_dom_iff y).2 hy) ((h.mem_dom_iff y').2 hy'), MultiDisks.proj_eq_iff hk' hy hy', h.rel_iff, h.emb.injective.eq_iff]

/-- **The embedding of the glued surfaces**: `ψ[y] = [e(y)]`. -/
theorem exists_emb : ∃ ψ : (𝒟'.glued a' hk').S → (𝒟.glued a hk).S, NodedSurface.IsEmb (X := 𝒟.glued a hk) (Y := 𝒟'.glued a' hk') ψ ∧
    (∀ y ∈ 𝒟'.dom a', ψ (𝒟'.proj a' hk' y) = 𝒟.proj a hk (e y)) ∧
    (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ range ψ ↔ p ∈ range e) ∧
    (∀ ζ ζ', s(ψ ζ, ψ ζ') ∈ (𝒟.glued a hk).nodes ↔ s(ζ, ζ') ∈ (𝒟'.glued a' hk').nodes) ∧
    ∀ y ∈ 𝒟'.dom a', ∀ v, tm (𝒟'.glued a' hk') (𝒟.glued a hk) ψ (𝒟'.proj a' hk' y) (𝒟'.D a' hk' y v) = 𝒟.D a hk (e y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v) := by
  classical
  choose r hr hr' using fun ζ => MultiDisks.exists_rep hk' (a := a') ζ
  let ψ : (𝒟'.glued a' hk').S → (𝒟.glued a hk).S := fun ζ => 𝒟.proj a hk (e (r ζ))
  have hψ : ∀ y ∈ 𝒟'.dom a', ψ (𝒟'.proj a' hk' y) = 𝒟.proj a hk (e y) := fun y hy => (h.proj_eq_iff hk' hk (hr _) hy).2 (hr' _)
  have hed : ∀ y ∈ 𝒟'.dom a', e y ∈ 𝒟.dom a := fun y hy => (h.mem_dom_iff y).2 hy
  have hψe : ∀ y ∈ 𝒟'.dom a', (ψ ∘ 𝒟'.proj a' hk') =ᶠ[𝓝 y] fun z => 𝒟.proj a hk (e z) := fun y hy => by
    filter_upwards [MultiDisks.isOpen_dom.mem_nhds hy] with z hz using hψ z hz
  have hinj : Injective ψ := fun ζ ζ' h1 => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    obtain ⟨y', hy', rfl⟩ := MultiDisks.exists_rep hk' ζ'
    rw [hψ y hy, hψ y' hy'] at h1
    exact (h.proj_eq_iff hk' hk hy hy').1 h1
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ := fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    refine (MultiDisks.contMDiffAt_iff_comp_proj hk' (n := ⊤) hy).2 (ContMDiffAt.congr_of_eventuallyEq ?_ (hψe y hy))
    exact ContMDiffAt.comp (g := 𝒟.proj a hk) y (MultiDisks.contMDiffAt_proj hk (hed y hy)) (h.emb.smooth y)
  have hopen : IsOpenMap ψ := isOpenMap_iff_nhds_le.2 fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [hψ y hy, ← MultiDisks.map_nhds_proj hk (hed y hy), ← MultiDisks.map_nhds_proj hk' hy, ← h.emb.emb.map_nhds_eq y, Filter.map_map, Filter.map_map]
    exact (Filter.map_congr (hψe y hy)).ge
  have hdiff : ∀ y ∈ 𝒟'.dom a', ∀ v, tm (𝒟'.glued a' hk') (𝒟.glued a hk) ψ (𝒟'.proj a' hk' y) (𝒟'.D a' hk' y v) = 𝒟.D a hk (e y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v) := fun y hy v => by
    have h1 := MultiDisks.mfderiv_comp_proj hk' hy ((hsm (𝒟'.proj a' hk' y)).mdifferentiableAt (by simp)) v
    refine h1.symm.trans ?_
    have h2 := (hψe y hy).mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2))
    have h3 := mfderiv_comp y (MultiDisks.mdifferentiableAt_proj hk (hed y hy)) (h.emb.mdiff y)
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (h2.trans h3)
  refine ⟨ψ, ⟨.of_continuous_injective_isOpenMap hsm.continuous hinj hopen, hsm, fun ζ => ?_, fun ζ v => ?_⟩, hψ, fun p hp => ⟨?_, ?_⟩, fun ζ ζ' => ⟨fun h1 => ?_, fun h1 => ?_⟩, hdiff⟩
  · obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    let g : (𝒟.glued a hk).S → (𝒟'.glued a' hk').S := fun ξ => if h : ∃ ζ, ψ ζ = ξ then h.choose else 𝒟'.proj a' hk' y
    have hg : ∀ ζ, g (ψ ζ) = ζ := fun ζ => by
      have h1 : ∃ ζ', ψ ζ' = ψ ζ := ⟨ζ, rfl⟩
      change (if h : ∃ ζ', ψ ζ' = ψ ζ then h.choose else _) = ζ
      rw [dif_pos h1]
      exact hinj h1.choose_spec
    refine ⟨g, hg, ?_⟩
    obtain ⟨g₀, h1, h2⟩ := h.emb.inv y
    rw [hψ y hy]
    refine (MultiDisks.contMDiffAt_iff_comp_proj hk (n := ⊤) (hed y hy)).2 (ContMDiffAt.congr_of_eventuallyEq (f := fun p => 𝒟'.proj a' hk' (g₀ p)) ?_ ?_)
    · refine ContMDiffAt.comp (g := 𝒟'.proj a' hk') (e y) ?_ h2
      rw [h1]; exact MultiDisks.contMDiffAt_proj hk' hy
    · filter_upwards [h.emb.emb.isOpenMap _ MultiDisks.isOpen_dom |>.mem_nhds ⟨y, hy, rfl⟩] with p hp
      obtain ⟨z, hz, rfl⟩ := hp
      change g (𝒟.proj a hk (e z)) = 𝒟'.proj a' hk' (g₀ (e z))
      rw [← hψ z hz, hg, h1]
  · obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective hk' hy).2 v
    have h1 := MultiDisks.D_J hk' hy v
    have h2 := MultiDisks.D_J hk (hed y hy) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y v)
    have h3 := h.holo y v
    refine (congrArg (tm (𝒟'.glued a' hk') (𝒟.glued a hk) ψ (𝒟'.proj a' hk' y)) h1).symm.trans ?_
    refine (hdiff y hy _).trans ((congrArg (𝒟.D a hk (e y)) h3).trans (h2.trans ?_))
    rw [hdiff y hy v, hψ y hy]
  · rintro ⟨ζ, h1⟩
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [hψ y hy] at h1
    rcases (MultiDisks.proj_eq_iff hk (hed y hy) hp).1 h1 with rfl | h2
    · exact ⟨y, rfl⟩
    · exact h.mem_range_of_rel h2
  · rintro ⟨y, rfl⟩
    exact ⟨_, hψ y ((h.mem_dom_iff y).1 hp)⟩
  · obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    obtain ⟨y', hy', rfl⟩ := MultiDisks.exists_rep hk' ζ'
    rw [hψ y hy, hψ y' hy'] at h1
    obtain ⟨z, z', h2, h3, h4, h5⟩ := (MultiDisks.mem_nodes_glued hk).1 h1
    have hz := MultiDisks.mem_core_of_at (𝒟 := 𝒟) ⟨_, h2, Sym2.mem_mk_left _ _⟩ h3
    have hz' := MultiDisks.mem_core_of_at (𝒟 := 𝒟) ⟨_, h2, Sym2.mem_mk_right _ _⟩ ((a.at_eq_of_mem_nodes h2).symm.trans h3)
    obtain rfl := MultiDisks.eq_of_proj_eq hk hz (hed y hy) h4
    obtain rfl := MultiDisks.eq_of_proj_eq hk hz' (hed y' hy') h5
    have h6 := (h.nodes _ _).1 h2
    exact (MultiDisks.mem_nodes_glued hk').2 ⟨y, y', h6, (h.par y ⟨_, h6, Sym2.mem_mk_left _ _⟩).trans h3, rfl, rfl⟩
  · obtain ⟨y, y', h2, h3, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk').1 h1
    have hy := MultiDisks.core_subset_dom (MultiDisks.mem_core_of_at (𝒟 := 𝒟') ⟨_, h2, Sym2.mem_mk_left _ _⟩ h3)
    have hy' := MultiDisks.core_subset_dom (MultiDisks.mem_core_of_at (𝒟 := 𝒟') ⟨_, h2, Sym2.mem_mk_right _ _⟩ ((a'.at_eq_of_mem_nodes h2).symm.trans h3))
    exact (MultiDisks.mem_nodes_glued hk).2 ⟨e y, e y', (h.nodes _ _).2 h2, (h.par y ⟨_, h2, Sym2.mem_mk_left _ _⟩).symm.trans h3, (hψ y hy).symm, (hψ y' hy').symm⟩

end GlueEmb

end SFT
