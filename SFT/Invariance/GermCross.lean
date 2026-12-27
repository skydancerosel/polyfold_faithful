import SFT.Invariance.MorphismTransfer

/-!
# Two germs of variations with the same parts: the derivatives

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3, Theorem 7.1.13 and §13.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15.

`𝔤` and `𝔤'` are germs of variations of the same object `x`, compatible with the section, and `κ` is an sc¹-map of the variations of `𝔤` to those of `𝔤'` with `pt'(κ(u)) = pt(u)`.

* `VarGerm.exists_isSc1_read`: a germ read in any other chart point at `x`, with its derivative.
* **`VarGerm.dg_cross`**: `Dg'(0) ∘ Dκ(0) = Dg(0)`, up to the transition of the charts.
* **`PartGerm.exists_change`**: both statements together, for two parts.
* **`PartGerm.exists_cross`**: let the part `b'` of `𝔤'` at `κ(u)` and the part `b` of `𝔤` at `u` be isomorphic by morphisms which carry the restrictions of the vectors to each other. Then there is one morphism `σ : x'_{b'} → x_b` such that `Dg_b(0) = Tσ ∘ Dg'_{b'}(0) ∘ Dκ(0)`, and `μ(σ, ·)` carries the restriction `n'_{b'}(0)` to `n_b(0)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.SBLocalization Polyfold.MPolyfold

noncomputable section

namespace Polyfold.SBLocalization

open SFT SFT.Orientation

universe u

variable {A : SEP.{u}} {x : A.X.PObj.Level 1} {B B' : Type} {xb : B → A.X.PObj.Level 1} {xb' : B' → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach} {f : A.Obj → A.W}

/-- The restriction is jointly continuous near `0`. -/
theorem VarGerm.tendsto_n (𝔤 : VarGerm A x xb G) (b : B) {α : Type*} {l : Filter α} {u : α → 𝔤.V 0} {w : α → 𝔤.c.F 0} {w₀ : 𝔤.c.F 0} (hu : Tendsto u l (𝓝 0)) (hw : Tendsto w l (𝓝 w₀)) : Tendsto (fun t => 𝔤.n b (u t) (w t)) l (𝓝 (𝔤.n b 0 w₀)) := by
  have h1 : ContinuousOn (fun p : 𝔤.V 0 × 𝔤.c.F 0 => 𝔤.n b p.1 p.2) (𝔤.U ×ˢ (univ : Set (𝔤.c.F 0))) := (𝔤.smooth_n b).isSc1.isSc0.continuousOn_base
  have h2 := h1.continuousAt ((𝔤.isOpen.prod isOpen_univ).mem_nhds (show ((0 : 𝔤.V 0), w₀) ∈ _ from ⟨𝔤.zero_mem, mem_univ _⟩))
  exact h2.tendsto.comp (hu.prodMk_nhds hw)

/-- **A germ read in another chart point at `x`**: near `0` it is an sc¹-map, and its derivative is the transition of the tangent spaces. -/
theorem VarGerm.exists_isSc1_read (𝔤 : VarGerm A x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) :
    ∃ U₁ ⊆ 𝔤.U, IsOpen U₁ ∧ (0 : 𝔤.V 0) ∈ U₁ ∧ IsSc1 (E := 𝔤.V) (F := p.c.φ.model.E) U₁ (fun u => p.c.φ (𝔤.pt u)) ∧ ∀ v, scDeriv (E := 𝔤.V) (F := p.c.φ.model.E) U₁ (fun u => p.c.φ (𝔤.pt u)) 0 v = ((𝔤.point hx).transferT p (𝔤.dg hx v)).1 := by
  let q := 𝔤.point hx
  have cg : ContinuousAt 𝔤.g 0 := 𝔤.smooth_g.isSc1.isSc0.continuousOn_base.continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
  have cp : Tendsto 𝔤.pt (𝓝 0) (𝓝 (A.X.PObj.levelVal 1 x)) := by
    have h1 := (𝔤.c.φ.continuousOn_invFun (𝔤.g 0) (𝔤.maps_g 𝔤.zero_mem)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨cg.tendsto, mem_of_superset (𝔤.isOpen.mem_nhds 𝔤.zero_mem) 𝔤.maps_g⟩)
    exact (congrArg 𝓝 𝔤.pt_zero) ▸ h1
  obtain ⟨U₁, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 ((𝔤.isOpen.eventually_mem 𝔤.zero_mem).and (cp.eventually (p.c.φ.isOpen_source.eventually_mem p.mem_source)))
  have hs : U₁ ⊆ 𝔤.U := fun u hu => (h1 hu).1
  have hov : ∀ u ∈ U₁, 𝔤.g u ∈ (q.baseRet p).retract := fun u hu => by
    rw [ChartPoint.baseRet_retract]
    have h4 := q.c.φ.mem_overlap p.c.φ (𝔤.c.φ.symm_mapsTo (𝔤.maps_g (hs hu))) (h1 hu).2
    have h5 : 𝔤.c.φ (𝔤.pt u) = 𝔤.g u := 𝔤.c.φ.apply_symm_apply (𝔤.maps_g (hs hu))
    exact h5 ▸ h4
  have hm : MapsTo 𝔤.g U₁ (q.baseRet p).U := fun u hu => (q.baseRet p).retract_subset (hov u hu)
  have hg : IsSc1 (E := 𝔤.V) (F := q.c.φ.model.E) U₁ 𝔤.g := 𝔤.smooth_g.isSc1.of_subset hs
  have heq : (q.c.φ.transition p.c.φ ∘ q.baseRet p) ∘ 𝔤.g = fun u => p.c.φ (q.c.φ.symm (q.baseRet p (𝔤.g u))) := rfl
  have hE : EqOn ((q.c.φ.transition p.c.φ ∘ q.baseRet p) ∘ 𝔤.g) (fun u => p.c.φ (𝔤.pt u)) U₁ := fun u hu =>
    congrArg (fun z => p.c.φ (q.c.φ.symm z)) ((q.baseRet p).apply_eq_self_of_mem_retract (hov u hu))
  have hc := (theorem_1_3_1' (relOpen_univ h2).isScDomain (q.baseRet p).isScDomain hg (q.isSc1_transition p) hm).1
  have hz : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet U₁ 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h3
  have hr : IsSc1 (E := 𝔤.V) (F := p.c.φ.model.E) U₁ (fun u => p.c.φ (𝔤.pt u)) := hc.congr hE
  refine ⟨U₁, hs, h2, h3, hr, fun v => ?_⟩
  have e1 : levelMap (E := 𝔤.V) (F := q.c.φ.model.E) 𝔤.g 1 (0 : 𝔤.V 1) = q.z := levelMap_eq_of_toBase_eq (q.toBase_z.trans (𝔤.g_zero.symm.trans (congrArg 𝔤.g (map_zero _).symm)))
  have e2 := scDeriv_comp_apply' (relOpen_univ h2) (q.baseRet p).relOpen hg (q.isSc1_transition p) hm hz v
  replace e2 := (congrArg (fun z => scDeriv (E := q.c.φ.model.E) (F := p.c.φ.model.E) (q.baseRet p).U (q.c.φ.transition p.c.φ ∘ q.baseRet p) z (scDeriv (E := 𝔤.V) (F := q.c.φ.model.E) U₁ 𝔤.g 0 v)) e1).symm.trans e2
  have e3 := congrArg (fun L : 𝔤.V 0 →L[ℝ] p.c.φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ h2) hc hr subset_rfl subset_rfl hE hz)
  have e4 : scDeriv (E := 𝔤.V) (F := q.c.φ.model.E) U₁ 𝔤.g 0 v = (𝔤.dg hx v).1 := congrArg (fun L : 𝔤.V 0 →L[ℝ] q.c.φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ h2) hg 𝔤.smooth_g.isSc1 subset_rfl hs (fun _ _ => rfl) hz)
  rw [e4] at e2
  exact e3.symm.trans e2.symm

/-- **The derivatives of two germs of the same object**: `pt'(κ(u)) = pt(u)` gives `Dg'(0) ∘ Dκ(0) = Dg(0)`, up to the transition of the charts. -/
theorem VarGerm.dg_cross (𝔤 : VarGerm A x xb G) (𝔤' : VarGerm A x xb' G') (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) {U₁ : Set (𝔤.V 0)} (hU₁ : IsOpen U₁) (h0 : (0 : 𝔤.V 0) ∈ U₁) {κ : 𝔤.V 0 → 𝔤'.V 0} (hκ : IsSc1 (E := 𝔤.V) (F := 𝔤'.V) U₁ κ) (hκU : MapsTo κ U₁ 𝔤'.U) (hκ0 : κ 0 = 0)
    (h : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u) (v : 𝔤.V 0) : (𝔤.point hx).transferT (𝔤'.point hx) (𝔤.dg hx v) = 𝔤'.dg hx (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 v) := by
  obtain ⟨U₂, -, a2, a3, a4, a5⟩ := 𝔤.exists_isSc1_read hx (𝔤'.point hx)
  obtain ⟨U₃, b1, b2, b3⟩ := _root_.mem_nhds_iff.1 (h.and ((hU₁.eventually_mem h0).and (a2.eventually_mem a3)))
  have hz : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet U₃ 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact b3
  have hz₁ : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet U₁ 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hg' : IsSc1 (E := 𝔤'.V) (F := 𝔤'.c.φ.model.E) 𝔤'.U 𝔤'.g := 𝔤'.smooth_g.isSc1
  have hc : IsSc1 (E := 𝔤.V) (F := 𝔤'.c.φ.model.E) U₁ (𝔤'.g ∘ κ) := (theorem_1_3_1' (relOpen_univ hU₁).isScDomain (relOpen_univ 𝔤'.isOpen).isScDomain hκ hg' hκU).1
  have e1 : levelMap κ 1 (0 : 𝔤.V 1) = (0 : 𝔤'.V 1) := levelMap_eq_of_toBase_eq (by rw [map_zero, map_zero, hκ0])
  have e2 := scDeriv_comp_apply' (relOpen_univ hU₁) (relOpen_univ 𝔤'.isOpen) hκ hg' hκU hz₁ v
  rw [e1] at e2
  have hE : EqOn (fun u => 𝔤'.c.φ (𝔤.pt u)) (𝔤'.g ∘ κ) U₃ := fun u hu => by
    change 𝔤'.c.φ (𝔤.pt u) = 𝔤'.g (κ u)
    rw [← (b1 hu).1]
    exact 𝔤'.c.φ.apply_symm_apply (𝔤'.maps_g (hκU (b1 hu).2.1))
  have e3 := congrArg (fun L : 𝔤.V 0 →L[ℝ] 𝔤'.c.φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ b2) a4 hc (fun u hu => (b1 hu).2.2) (fun u hu => (b1 hu).2.1) hE hz)
  exact Subtype.ext ((a5 v).symm.trans (e3.trans e2.symm))

/-- **The parts of two germs of the same object.** One morphism carries the derivatives and the restrictions of the forms of the part `b'` of `𝔤'` to those of the part `b` of `𝔤`. -/
theorem PartGerm.exists_cross (𝔤 : PartGerm A f x xb G) (𝔤' : PartGerm A f x xb' G') (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet) (b : B) (b' : B')
    {U₁ : Set (𝔤.V 0)} (hU₁ : IsOpen U₁) (h0 : (0 : 𝔤.V 0) ∈ U₁) (hs : U₁ ⊆ 𝔤.U) {κ : 𝔤.V 0 → 𝔤'.V 0} (hκ : IsSc1 (E := 𝔤.V) (F := 𝔤'.V) U₁ κ) (hκU : MapsTo κ U₁ 𝔤'.U) (hκ0 : κ 0 = 0)
    (h : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u ∧ ∃ φ : A.Mor, A.X.src φ = 𝔤'.ptb b' (κ u) ∧ A.X.tgt φ = 𝔤.ptb b u ∧ ∀ w, A.P w = 𝔤.pt u →
      ∃ (w₁ w₂ : A.W) (h2 : A.P w₂ = A.X.src φ), ((𝔤.cb b) w₁).2 = 𝔤.n b u (𝔤.c w).2 ∧ ((𝔤'.cb b') w₂).2 = 𝔤'.n b' (κ u) (𝔤'.c w).2 ∧ A.E.μ ⟨(φ, w₂), h2⟩ = w₁) :
    ∃ (σ : A.Mor) (h1 : A.X.src σ = A.X.PObj.levelVal 1 (xb' b')) (h2 : A.X.tgt σ = A.X.PObj.levelVal 1 (xb b)),
      (∀ v, 𝔤.dgb hxb b v = crossT A.E σ h1 h2 (hxb' b') (hxb b) (𝔤'.pointb hxb' b') (𝔤.pointb hxb b) (𝔤'.dgb hxb' b' (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 v))) ∧
      ∀ k, 𝔤.res hx hxb b k = crossK A.E σ h1 h2 (hxb' b') (hxb b) (𝔤'.pointb hxb' b') (𝔤.pointb hxb b) (𝔤'.res hx hxb' b' ((𝔤.point hx).transferK (𝔤'.point hx) k)) := by
  let q := 𝔤.point hx
  let q' := 𝔤'.point hx
  have cg : ContinuousAt 𝔤.g 0 := 𝔤.smooth_g.isSc1.isSc0.continuousOn_base.continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
  have cκ : Tendsto κ (𝓝 0) (𝓝 0) := by
    have h1 := (hκ.choose_spec.isSc0.continuousOn_base.continuousAt (hU₁.mem_nhds h0)).tendsto
    rwa [hκ0] at h1
  have hO : ∀ u ∈ 𝔤.U, 𝔤.g u ∈ 𝔤.c.φ.model.O := 𝔤.maps_g
  -- a family of vectors over `pt(u)`
  let vec : 𝔤.V 0 → ↥q.K → A.W := fun u k => 𝔤.c.toPartialEquiv.symm (𝔤.g u, ρ 𝔤.c.R (𝔤.g u) k.1)
  have hvK : ∀ u ∈ 𝔤.U, ∀ k : ↥q.K, (𝔤.g u, ρ 𝔤.c.R (𝔤.g u) k.1) ∈ 𝔤.c.K := fun u hu k => 𝔤.c.mem_K_ρ (hO u hu) k.1
  have hvP : ∀ u ∈ 𝔤.U, ∀ k, A.P (vec u k) = 𝔤.pt u := fun u hu k => 𝔤.c.proj_symm (hvK u hu k)
  have hvc : ∀ u ∈ 𝔤.U, ∀ k, (𝔤.c (vec u k)).2 = ρ 𝔤.c.R (𝔤.g u) k.1 := fun u hu k => by
    have h1 : 𝔤.c (vec u k) = (𝔤.g u, ρ 𝔤.c.R (𝔤.g u) k.1) := 𝔤.c.apply_symm (hvK u hu k)
    rw [h1]
  have hρ0 : ∀ k : ↥q.K, ρ 𝔤.c.R (𝔤.g 0) k.1 = k.1 := fun k => by
    have h1 := q.mem_K_of_mem k.2
    rw [q.toBase_z] at h1
    have h2 : 𝔤.g 0 = 𝔤.c.φ (A.X.PObj.levelVal 1 x) := 𝔤.g_zero
    rw [h2]
    exact ρ_eq_self_of_mem_K 𝔤.c.isRetraction (q.toBase_z ▸ q.mem_U) h1
  have hρ : ∀ k : ↥q.K, Tendsto (fun u => ρ 𝔤.c.R (𝔤.g u) k.1) (𝓝 0) (𝓝 k.1) := fun k => by
    have h1 : ContinuousOn 𝔤.c.R (𝔤.c.U ×ˢ univ) := 𝔤.c.isRetraction.isScSmooth_zero.isSc1.isSc0.continuousOn_base
    have h2 : Tendsto (fun u => (𝔤.g u, k.1)) (𝓝 0) (𝓝[𝔤.c.U ×ˢ univ] (𝔤.g 0, k.1)) := tendsto_nhdsWithin_iff.2 ⟨cg.tendsto.prodMk_nhds tendsto_const_nhds, mem_of_superset (𝔤.isOpen.mem_nhds 𝔤.zero_mem) fun u hu => ⟨mem_U_of_mem_O 𝔤.c.isRetraction (𝔤.c.r_image ▸ hO u hu), mem_univ _⟩⟩
    have h3 := (continuous_snd.tendsto _).comp ((h1 _ ⟨mem_U_of_mem_O 𝔤.c.isRetraction (𝔤.c.r_image ▸ hO 0 𝔤.zero_mem), mem_univ _⟩).tendsto.comp h2)
    exact (congrArg 𝓝 (hρ0 k)) ▸ h3
  have hv0 : ∀ k, A.P (vec 0 k) = A.X.PObj.levelVal 1 x := fun k => (hvP 0 𝔤.zero_mem k).trans 𝔤.pt_zero
  have hvl : ∀ k, Tendsto (fun u => vec u k) (𝓝 0) (𝓝 (vec 0 k)) := fun k => by
    have h1 : (𝔤.g 0, ρ 𝔤.c.R (𝔤.g 0) k.1) ∈ 𝔤.c.toPartialEquiv.target := by rw [𝔤.c.target_eq]; exact hvK 0 𝔤.zero_mem k
    refine (𝔤.c.continuousOn_invFun _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨cg.tendsto.prodMk_nhds ?_, mem_of_superset (𝔤.isOpen.mem_nhds 𝔤.zero_mem) fun u hu => ?_⟩)
    · rw [hρ0]; exact hρ k
    · change _ ∈ 𝔤.c.toPartialEquiv.target
      rw [𝔤.c.target_eq]; exact hvK u hu k
  have hv' : ∀ k, Tendsto (fun u => (𝔤'.c (vec u k)).2) (𝓝 0) (𝓝 (q.transferK q' k).1) := fun k => by
    have h1 : vec 0 k ∈ 𝔤'.c.toPartialEquiv.source := by rw [𝔤'.c.source_eq, mem_preimage, hv0]; exact 𝔤'.mem
    have hso : IsOpen 𝔤'.c.toPartialEquiv.source := by rw [𝔤'.c.source_eq]; exact 𝔤'.c.φ.isOpen_source.preimage A.B.continuous
    have h2 := (continuous_snd.tendsto _).comp ((𝔤'.c.continuousOn_toFun.continuousAt (hso.mem_nhds h1)).tendsto.comp (hvl k))
    have h3 : (q'.c (vec 0 k)).2 = (q.transferK q' k).1 := by
      rw [← (fiberMap_snd q q' (hv0 k)).2]
      exact congrArg (q.fiberMap q') ((hvc 0 𝔤.zero_mem k).trans (hρ0 k))
    exact (congrArg 𝓝 h3) ▸ h2
  have hray : ∀ v : 𝔤.V 1, Tendsto (fun t : ℝ => t • 𝔤.V.toBase 1 v) (𝓝[≠] 0) (𝓝 0) := fun v => by
    have h3 : Continuous fun t : ℝ => t • 𝔤.V.toBase 1 v := continuous_id.smul continuous_const
    have h4 := h3.tendsto 0
    rw [zero_smul] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hκf : IsSc1 (E := 𝔤.V) (F := (𝔤'.cb b').φ.model.E) U₁ (𝔤'.gb b' ∘ κ) := (theorem_1_3_1' (relOpen_univ hU₁).isScDomain (relOpen_univ 𝔤'.isOpen).isScDomain hκ (𝔤'.smooth_gb b').isSc1 hκU).1
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_mor_of_family A.E (hxb b) (hxb' b') (𝔤.pointb hxb b) (𝔤'.pointb hxb' b') hU₁ h0 (K := ↥q.K) (f := 𝔤.gb b) (f' := 𝔤'.gb b' ∘ κ) ((𝔤.smooth_gb b).isSc1.of_subset hs) hκf
    ((𝔤.maps_gb b).mono_left hs) ((𝔤'.maps_gb b').comp hκU) (𝔤.gb_zero b) ((congrArg (𝔤'.gb b') hκ0).trans (𝔤'.gb_zero b'))
    (m := fun u k => 𝔤.n b u (ρ 𝔤.c.R (𝔤.g u) k.1)) (m' := fun u k => 𝔤'.n b' (κ u) (𝔤'.c (vec u k)).2)
    (m₀ := (𝔤.pointb hxb b).K.subtype ∘ₗ (𝔤.res hx hxb b : ↥q.K →ₗ[ℝ] ↥(𝔤.pointb hxb b).K)) (m₀' := (𝔤'.res hx hxb' b' : ↥q'.K →ₗ[ℝ] ↥(𝔤'.pointb hxb' b').K) ∘ₗ (q.transferK q' : ↥q.K →ₗ[ℝ] ↥q'.K))
    (fun v k => 𝔤.toVarGerm.tendsto_n b (hray v) ((hρ k).comp (hray v))) (fun v k => 𝔤'.toVarGerm.tendsto_n b' (cκ.comp (hray v)) ((hv' k).comp (hray v))) (by
      filter_upwards [h, 𝔤.isOpen.mem_nhds 𝔤.zero_mem] with u hφ hu
      obtain ⟨-, φ, a1, a2, a3⟩ := hφ
      refine ⟨φ, a1, a2, fun k => ?_⟩
      obtain ⟨w₁, w₂, b1, b2, b3, b4⟩ := a3 (vec u k) (hvP u hu k)
      refine ⟨w₂, b1, b3, ?_⟩
      rw [b4]
      exact b2.trans (congrArg (𝔤.n b u) (hvc u hu k)))
  refine ⟨σ, h1, h2, fun v => Subtype.ext ?_, fun k => Subtype.ext (h4 k)⟩
  have hz : (0 : 𝔤.V 1) ∈ 𝔤.V.lvlSet U₁ 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have e1 : levelMap κ 1 (0 : 𝔤.V 1) = (0 : 𝔤'.V 1) := levelMap_eq_of_toBase_eq (by rw [map_zero, map_zero, hκ0])
  have e2 := scDeriv_comp_apply' (relOpen_univ hU₁) (relOpen_univ 𝔤'.isOpen) hκ (𝔤'.smooth_gb b').isSc1 hκU hz v
  rw [e1] at e2
  have e3 : scDeriv (E := 𝔤.V) (F := (𝔤.cb b).φ.model.E) U₁ (𝔤.gb b) 0 v = (𝔤.dgb hxb b v).1 := congrArg (fun L : 𝔤.V 0 →L[ℝ] (𝔤.cb b).φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen (relOpen_univ hU₁) ((𝔤.smooth_gb b).isSc1.of_subset hs) (𝔤.smooth_gb b).isSc1 subset_rfl hs (fun _ _ => rfl) hz)
  have e4 : scDeriv (E := 𝔤.V) (F := (𝔤'.cb b').φ.model.E) U₁ (𝔤'.gb b' ∘ κ) 0 v = (𝔤'.dgb hxb' b' (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 v)).1 := e2.symm
  have hv : scDeriv (E := 𝔤.V) (F := (𝔤'.cb b').φ.model.E) U₁ (𝔤'.gb b' ∘ κ) 0 v ∈ (𝔤'.pointb hxb' b').T := e4 ▸ (𝔤'.dgb hxb' b' _).2
  refine e3.symm.trans ((h3 v hv).trans ?_)
  exact congrArg (fun t => (crossT A.E σ h1 h2 (hxb' b') (hxb b) (𝔤'.pointb hxb' b') (𝔤.pointb hxb b) t).1) (Subtype.ext e4)

/-- Two functionals with the inclusion of the kernels are proportional. -/
theorem exists_factor_of_ker {T : Type*} [AddCommGroup T] [Module ℝ T] (f g : T →ₗ[ℝ] ℝ) (hg : g ≠ 0) (h : ∀ t, f t = 0 → g t = 0) : ∃ c : ℝ, c ≠ 0 ∧ ∀ t, f t = c * g t := by
  obtain ⟨t₀, h0⟩ : ∃ t, g t ≠ 0 := by
    by_contra hc
    exact hg (LinearMap.ext fun t => by simpa using fun h1 => hc ⟨t, h1⟩)
  have h1 : f t₀ ≠ 0 := fun h1 => h0 (h _ h1)
  refine ⟨f t₀ / g t₀, div_ne_zero h1 h0, fun t => ?_⟩
  have h2 := h (t - (f t / f t₀) • t₀) (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
  rw [h2]
  field_simp

/-- **The change of the germ, for two parts.** If the parts `b_u`, `b_v` of `𝔤` and `b_u'`, `b_v'` of `𝔤'` are isomorphic along `κ`, then there are morphisms `σ_u : x'_u → x_u`, `σ_v : x'_v → x_v` with

`Dg(0) = Dg'(0) ∘ Dκ(0)`, `Dg_u(0) = Tσ_u ∘ Dg'_u(0) ∘ Dκ(0)`, `n_u(0) = μ(σ_u, ·) ∘ n'_u(0)`, and the same for `v`,

up to the transition of the charts at `x`. Functionals `ρ`, `ρ' ≠ 0` with the kernels `Dg(0)(V)`, `Dg'(0)(V')` are proportional. -/
theorem PartGerm.exists_change (𝔤 : PartGerm A f x xb G) (𝔤' : PartGerm A f x xb' G') {bu bv : B} {bu' bv' : B'}
    {U₁ : Set (𝔤.V 0)} (hU₁ : IsOpen U₁) (h0U : (0 : 𝔤.V 0) ∈ U₁) (hs : U₁ ⊆ 𝔤.U) {κ : 𝔤.V 0 → 𝔤'.V 0} (hκ : IsSc1 (E := 𝔤.V) (F := 𝔤'.V) U₁ κ) (hκU : MapsTo κ U₁ 𝔤'.U) (hκ0 : κ 0 = 0)
    (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet)
    (hu : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u ∧ ∃ φ : A.Mor, A.X.src φ = 𝔤'.ptb bu' (κ u) ∧ A.X.tgt φ = 𝔤.ptb bu u ∧ ∀ w, A.P w = 𝔤.pt u →
      ∃ (w₁ w₂ : A.W) (h2 : A.P w₂ = A.X.src φ), ((𝔤.cb bu) w₁).2 = 𝔤.n bu u (𝔤.c w).2 ∧ ((𝔤'.cb bu') w₂).2 = 𝔤'.n bu' (κ u) (𝔤'.c w).2 ∧ A.E.μ ⟨(φ, w₂), h2⟩ = w₁)
    (hv : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u ∧ ∃ φ : A.Mor, A.X.src φ = 𝔤'.ptb bv' (κ u) ∧ A.X.tgt φ = 𝔤.ptb bv u ∧ ∀ w, A.P w = 𝔤.pt u →
      ∃ (w₁ w₂ : A.W) (h2 : A.P w₂ = A.X.src φ), ((𝔤.cb bv) w₁).2 = 𝔤.n bv u (𝔤.c w).2 ∧ ((𝔤'.cb bv') w₂).2 = 𝔤'.n bv' (κ u) (𝔤'.c w).2 ∧ A.E.μ ⟨(φ, w₂), h2⟩ = w₁)
    (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ) (hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t) (hne : ρ' ≠ 0) :
    ∃ (j : 𝔤.V 0 →L[ℝ] 𝔤'.V 0) (σu : A.Mor) (u1 : A.X.src σu = A.X.PObj.levelVal 1 (xb' bu')) (u2 : A.X.tgt σu = A.X.PObj.levelVal 1 (xb bu)) (σv : A.Mor) (v1 : A.X.src σv = A.X.PObj.levelVal 1 (xb' bv')) (v2 : A.X.tgt σv = A.X.PObj.levelVal 1 (xb bv)),
      (∀ w, 𝔤.dg hx w = (𝔤'.point hx).transferT (𝔤.point hx) (𝔤'.dg hx (j w))) ∧
      (∀ w, 𝔤.dgb hxb bu w = crossT A.E σu u1 u2 (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu) (𝔤'.dgb hxb' bu' (j w))) ∧
      (∀ w, 𝔤.dgb hxb bv w = crossT A.E σv v1 v2 (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv) (𝔤'.dgb hxb' bv' (j w))) ∧
      (∀ k, 𝔤.res hx hxb bu ((𝔤'.point hx).transferK (𝔤.point hx) k) = crossK A.E σu u1 u2 (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu) (𝔤'.res hx hxb' bu' k)) ∧
      (∀ k, 𝔤.res hx hxb bv ((𝔤'.point hx).transferK (𝔤.point hx) k) = crossK A.E σv v1 v2 (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv) (𝔤'.res hx hxb' bv' k)) ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ t, ρ ((𝔤'.point hx).transferT (𝔤.point hx) t) = c * ρ' t := by
  have cu := PartGerm.exists_cross 𝔤 𝔤' hx hxb hxb' bu bu' hU₁ h0U hs hκ hκU hκ0 hu
  have cv := PartGerm.exists_cross 𝔤 𝔤' hx hxb hxb' bv bv' hU₁ h0U hs hκ hκU hκ0 hv
  have hp : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ u) = 𝔤.pt u := hu.mono fun _ h => h.1
  have hD : ∀ w, 𝔤.dg hx w = (𝔤'.point hx).transferT (𝔤.point hx) (𝔤'.dg hx (scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 w)) := fun w =>
    (((𝔤.point hx).transferT (𝔤'.point hx)).symm_apply_apply _).symm.trans (congrArg ((𝔤'.point hx).transferT (𝔤.point hx)) (𝔤.toVarGerm.dg_cross 𝔤'.toVarGerm hx hU₁ h0U hκ hκU hκ0 hp w))
  have hK : ∀ k, (𝔤.point hx).transferK (𝔤'.point hx) ((𝔤'.point hx).transferK (𝔤.point hx) k) = k := fun k => ((𝔤.point hx).transferK (𝔤'.point hx)).apply_symm_apply k
  obtain ⟨σu, u1, u2, u3, u4⟩ := cu
  obtain ⟨σv, v1, v2, v3, v4⟩ := cv
  refine ⟨scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0, σu, u1, u2, σv, v1, v2, hD, u3, v3, fun k => (u4 _).trans (by rw [hK]), fun k => (v4 _).trans (by rw [hK]), ?_⟩
  refine exists_factor_of_ker (ρ.toLinearMap ∘ₗ ((𝔤'.point hx).transferT (𝔤.point hx)).toLinearMap) ρ'.toLinearMap (fun h => hne (ContinuousLinearMap.ext fun t => LinearMap.congr_fun h t)) fun t ht => ?_
  obtain ⟨w, hw⟩ := (hρ _).1 ht
  refine (hρ' t).2 ⟨scDeriv (E := 𝔤.V) (F := 𝔤'.V) U₁ κ 0 w, ?_⟩
  exact ((𝔤'.point hx).transferT (𝔤.point hx)).injective ((hD w).symm.trans hw)

end Polyfold.SBLocalization
